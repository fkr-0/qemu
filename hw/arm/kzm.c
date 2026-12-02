/*
 * KZM Board System emulation.
 *
 * Copyright (c) 2008 OKL and 2011 NICTA
 * Written by Hans at OK-Labs
 * Updated by Peter Chubb.
 *
 * This code is licensed under the GPL, version 2 or later.
 * See the file `COPYING' in the top level directory.
 *
 * It (partially) emulates a Kyoto Microcomputer
 * KZM-ARM11-01 evaluation board, with a Freescale
 * i.MX31 SoC
 */

#include "qemu/osdep.h"
#include "qapi/error.h"
#include "hw/arm/fsl-imx31.h"
#include "hw/arm/boot.h"
#include "hw/arm/machines-qom.h"
#include "hw/core/boards.h"
#include "qemu/error-report.h"
#include "system/address-spaces.h"
#include "net/net.h"
#include "hw/net/lan9118.h"
#include "hw/char/serial-mm.h"
#include "system/qtest.h"
#include "system/system.h"
#include "qemu/cutils.h"
#include "system/memory.h"
#include "hw/core/cpu.h"
#include "hw/core/or-irq.h"
#include "hw/core/qdev-properties.h"
#include "hw/intc/arm_gic.h"
#include "qemu/timer.h"
#include "system/blockdev.h"
#include "system/dma.h"
#include "system/reset.h"
#include "qemu/bswap.h"

/* Memory map for Kzm Emulation Baseboard:
 * 0x00000000-0x7fffffff See i.MX31 SOC for support
 * 0x80000000-0x8fffffff RAM                  EMULATED
 * 0x90000000-0x9fffffff RAM                  EMULATED
 * 0xa0000000-0xafffffff Flash                IGNORED
 * 0xb0000000-0xb3ffffff Unavailable          IGNORED
 * 0xb4000000-0xb4000fff 8-bit free space     IGNORED
 * 0xb4001000-0xb400100f Board control        IGNORED
 *  0xb4001003           DIP switch
 * 0xb4001010-0xb400101f 7-segment LED        IGNORED
 * 0xb4001020-0xb400102f LED                  IGNORED
 * 0xb4001030-0xb400103f LED                  IGNORED
 * 0xb4001040-0xb400104f FPGA, UART           EMULATED
 * 0xb4001050-0xb400105f FPGA, UART           EMULATED
 * 0xb4001060-0xb40fffff FPGA                 IGNORED
 * 0xb6000000-0xb61fffff LAN controller       EMULATED
 * 0xb6200000-0xb62fffff FPGA NAND Controller IGNORED
 * 0xb6300000-0xb7ffffff Free                 IGNORED
 * 0xb8000000-0xb8004fff Memory control registers IGNORED
 * 0xc0000000-0xc3ffffff PCMCIA/CF            IGNORED
 * 0xc4000000-0xffffffff Reserved             IGNORED
 */

/*
 * OPENSHUTTER HOST-ONLY probe, NOT a CXD4132 model.
 * The only implemented original-source register reads are:
 *   PA 0xf3060000: MISCCTRL_MODEREAD, synthetic DDR2 mode 0x0
 *   PA 0xf3060010: MISCCTRL_READDONE, FREAD_DONE bit 0
 *   PA 0xf3060020: MISCCTRL_TYPEID, synthetic CXD4132 ID 0x0300
 * Device property defaults OFF, ready defaults ON if device enabled.
 * No write, IRQ, timer or flash behavior.
 */
static bool kzm_hx50v_cpuid;
static bool kzm_hx50v_ready = true;
static bool kzm_hx50v_timer_gic;
static bool kzm_hx50v_onenand;
#define HX50V_MENO_IRQ 180
static bool kzm_hx50v_meno;
static bool kzm_hx50v_meno_trace;
static bool hx50v_gic_rom_seeded;
static void hx50v_rom_seed_gic(void *opaque);

/*
 * HOST TEST ONLY: synthetic command-FIFO transaction model for Sony GPE UIO0.
 * Original libObj.so reads GT_CFIFO_STAT and writes command words at +0.
 * The RC-MODULE GPL gshark.h identifies GT_CFIFO_CTRL at +4, but neither
 * it nor original Sony bytes prove any CTRL value or side effect.
 *
 * Never promote this four-slot counter to authentic silicon behavior.
 * Enable solely with -M kzm,hx50v-gshark-cfifo-synth4=on.
 */
#define HX50V_GPE_PA 0xf5060000ULL
#define HX50V_GPE_REGION_SIZE 0x4 /* aperture-only synthetic differential */
#define HX50V_GPE_SYNTH_DEPTH 4
static bool kzm_hx50v_gshark_cfifo_synth4;
static bool kzm_hx50v_gshark_cfifo_drain;
/* MODEL ONLY: startup packet grammar and one event per eligible operation. */
static bool kzm_gpe_lifecycle;
#define GPE_COMPLETION_BIT (1U << 24)
typedef enum GpePhase {
    GPE_IDLE, GPE_PREPARED, GPE_ARMED, GPE_PENDING, GPE_LATCHED, GPE_ACKED
} GpePhase;
/* MODEL ONLY: one word per virtual microsecond, not a Sony measurement. */
#define HX50V_GPE_SYNTH_DRAIN_NS 1000

typedef struct HX50VCfifoSynth {
    MemoryRegion mmio;
    uint32_t words[HX50V_GPE_SYNTH_DEPTH];
    unsigned occupancy;
    QEMUTimer *drain_timer;
    MemoryRegion intr_mmio;
    qemu_irq completion_irq;
    GpePhase phase;
    uint32_t mask, status, header;
    unsigned packet_pos, generation, payload_remaining;
    bool eligible, completion_tags[HX50V_GPE_SYNTH_DEPTH];
} HX50VCfifoSynth;

static void gpe_lifecycle_refuse(const char *why)
{
    error_report("HX50V_GPE_MODEL_ONLY_REFUSE %s", why);
    abort();
}

/* Original 0x48 one-word and 0x49 counted-stream packet grammar with trailer.
 * 0x49 framing is synthetic consumption only; no rendering or completion effect.
 * Eligibility is captured at submission, not retroactively during drain. */
static bool gpe_lifecycle_submit(HX50VCfifoSynth *s, uint32_t word)
{
    switch (s->packet_pos) {
    case 0:
        if ((word & 0xff000fffU) == 0x48000001U) {
            s->payload_remaining = 1;
        } else if ((word & 0xfffff000U) == 0x49000000U &&
                   (word & 0xfffU) && s->phase == GPE_IDLE) {
            s->payload_remaining = word & 0xfffU;
            fprintf(stderr, "HX50V_GPE_MODEL_ONLY_STREAM_BEGIN header=%08x count=%u\n",
                    word, s->payload_remaining);
        } else {
            gpe_lifecycle_refuse("unsupported packet header/count");
        }
        s->header = word;
        s->eligible = s->phase == GPE_ARMED;
        if (s->eligible && word != 0x48022001U) {
            gpe_lifecycle_refuse("unexpected armed command");
        }
        s->packet_pos = 1;
        break;
    case 1:
        if (s->eligible && word != 1) {
            gpe_lifecycle_refuse("unexpected armed payload");
        }
        if (--s->payload_remaining == 0) {
            s->packet_pos = 2;
        }
        break;
    case 2:
        if (word != 0xdecafaceU) {
            gpe_lifecycle_refuse("missing expected trailer");
        }
        s->packet_pos = 0;
        if ((s->header & 0xff000000U) == 0x49000000U) {
            fprintf(stderr, "HX50V_GPE_MODEL_ONLY_STREAM_END header=%08x\n",
                    s->header);
        }
        if (s->eligible) {
            s->eligible = false;
            if (s->phase != GPE_ARMED) {
                gpe_lifecycle_refuse("stale packet eligibility");
            }
            s->phase = GPE_PENDING;
            return true;
        }
        break;
    default:
        gpe_lifecycle_refuse("invalid parser state");
    }
    return false;
}

static uint64_t gpe_lifecycle_read(void *opaque, hwaddr off, unsigned size)
{
    HX50VCfifoSynth *s = opaque;
    switch (off) {
    case 0: return s->mask;   /* GT_INTR_MASK +0xc */
    case 8: return s->status; /* GT_INTR_STAT +0x14 */
    default: gpe_lifecycle_refuse("unsupported interrupt read");
    }
    return 0;
}

static void gpe_lifecycle_write(void *opaque, hwaddr off,
                                uint64_t value, unsigned size)
{
    HX50VCfifoSynth *s = opaque;
    if (off == 4) { /* Synthetic clear semantics, not Sony-silicon proof. */
        if (s->phase == GPE_IDLE && value == UINT32_MAX) {
            s->status = 0;
            return;
        }
        if (value != GPE_COMPLETION_BIT) {
            gpe_lifecycle_refuse("unsupported clear mask");
        }
        if (s->phase == GPE_IDLE) {
            s->phase = GPE_PREPARED;
        } else if (s->phase == GPE_LATCHED) {
            s->status = 0;
            s->phase = GPE_ACKED;
            fprintf(stderr, "HX50V_GPE_MODEL_ONLY_ACK gen=%u status=0\n",
                    s->generation);
        } else {
            gpe_lifecycle_refuse("clear out of sequence");
        }
    } else if (off == 0) {
        if (value == 0 && (s->phase == GPE_IDLE || s->phase == GPE_ACKED)) {
            s->mask = 0;
            s->phase = GPE_IDLE;
        } else if (value == GPE_COMPLETION_BIT && s->phase == GPE_PREPARED
                   && s->packet_pos == 0 && s->status == 0) {
            s->mask = value;
            s->phase = GPE_ARMED;
            ++s->generation;
            fprintf(stderr, "HX50V_GPE_MODEL_ONLY_ARM gen=%u\n", s->generation);
        } else {
            gpe_lifecycle_refuse("mask out of sequence");
        }
    } else {
        gpe_lifecycle_refuse("unsupported interrupt write");
    }
}

static const MemoryRegionOps gpe_lifecycle_ops = {
    .read = gpe_lifecycle_read, .write = gpe_lifecycle_write,
    .endianness = DEVICE_LITTLE_ENDIAN,
    .valid = { .min_access_size = 4, .max_access_size = 4, .unaligned = false },
};

static bool kzm_get_gpe_lifecycle(Object *obj, Error **errp)
{
    return kzm_gpe_lifecycle;
}

static void kzm_set_gpe_lifecycle(Object *obj, bool value, Error **errp)
{
    kzm_gpe_lifecycle = value;
}

static void hx50v_cfifo_drain_tick(void *opaque)
{
    HX50VCfifoSynth *s = opaque;
    uint32_t word;
    bool complete;

    if (!s->occupancy) {
        return;
    }
    word = s->words[0];
    complete = s->completion_tags[0];
    --s->occupancy;
    memmove(s->completion_tags, s->completion_tags + 1,
            s->occupancy * sizeof(s->completion_tags[0]));
    s->completion_tags[s->occupancy] = false;
    memmove(s->words, s->words + 1,
            s->occupancy * sizeof(s->words[0]));
    s->words[s->occupancy] = 0;
    fprintf(stderr,
            "HX50V_GSHARK_MODEL_ONLY_DRAIN word=0x%08" PRIx32
            " occupancy=%u\n", word, s->occupancy);
    if (complete) {
        if (s->phase != GPE_PENDING || s->status || s->mask != GPE_COMPLETION_BIT) {
            gpe_lifecycle_refuse("stale/duplicate completion");
        }
        s->status = GPE_COMPLETION_BIT;
        s->phase = GPE_LATCHED;
        fprintf(stderr, "HX50V_GPE_MODEL_ONLY_COMPLETE gen=%u status=01000000\n",
                s->generation);
        /* REV_11MPCORE latches pending on assert of enabled SPI, even
         * after deassertion. Pulse once, never hold level through EOI. */
        qemu_irq_pulse(s->completion_irq);
        fprintf(stderr, "HX50V_GPE_MODEL_ONLY_IRQ_PULSE gen=%u irq=64\n",
                s->generation);
    }
    if (s->occupancy) {
        timer_mod_ns(s->drain_timer, qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL)
                     + HX50V_GPE_SYNTH_DRAIN_NS);
    }
}

static void hx50v_cfifo_synth_reset(void *opaque)
{
    HX50VCfifoSynth *s = opaque;
    if (s->drain_timer) {
        timer_del(s->drain_timer);
    }
    s->occupancy = 0;
    s->phase = GPE_IDLE;
    s->mask = s->status = s->header = 0;
    s->packet_pos = s->generation = s->payload_remaining = 0;
    s->eligible = false;
    memset(s->completion_tags, 0, sizeof(s->completion_tags));
    memset(s->words, 0, sizeof(s->words));
}

static void hx50v_cfifo_unknown(const char *op, hwaddr off,
                               uint64_t value, unsigned size)
{
    fprintf(stderr,
            "HX50V_GSHARK_UNKNOWN_MMIO op=%s pa=0x%" PRIx64
            " off=0x%" HWADDR_PRIx " size=%u value=0x%" PRIx64
            " GT_CFIFO_CTRL_UNKNOWN=%u\n",
            op, (uint64_t)(HX50V_GPE_PA + off), off, size, value,
            (unsigned)(off == 4));
    abort();
}

static uint64_t hx50v_cfifo_synth_read(void *opaque, hwaddr off,
                                      unsigned size)
{
    HX50VCfifoSynth *s = opaque;
    uint32_t available;
    if (off != 0 || size != 4) {
        hx50v_cfifo_unknown("read", off, 0, size);
    }
    available = HX50V_GPE_SYNTH_DEPTH - s->occupancy;
    fprintf(stderr,
            "HX50V_GSHARK_MODEL_ONLY_READ GT_CFIFO_STAT pa=0x%" PRIx64
            " available=%u occupancy=%u\n",
            (uint64_t)HX50V_GPE_PA, available, s->occupancy);
    return available;
}

static void hx50v_cfifo_synth_write(void *opaque, hwaddr off,
                                   uint64_t value, unsigned size)
{
    HX50VCfifoSynth *s = opaque;
    if (off != 0 || size != 4 || value > UINT32_MAX) {
        hx50v_cfifo_unknown("write", off, value, size);
    }
    if (s->occupancy == HX50V_GPE_SYNTH_DEPTH) {
        fprintf(stderr,
                "HX50V_GSHARK_SYNTH_OVERFLOW_REFUSED word=0x%08" PRIx64
                " occupancy=%u\n", value, s->occupancy);
        abort();
    }
    s->completion_tags[s->occupancy] = kzm_gpe_lifecycle &&
        gpe_lifecycle_submit(s, (uint32_t)value);
    s->words[s->occupancy++] = (uint32_t)value;
    if (s->drain_timer && s->occupancy == 1) {
        timer_mod_ns(s->drain_timer, qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL)
                     + HX50V_GPE_SYNTH_DRAIN_NS);
    }
    fprintf(stderr,
            "HX50V_GSHARK_MODEL_ONLY_WRITE GT_CFIFO pa=0x%" PRIx64
            " word=0x%08" PRIx64 " occupancy=%u\n",
            (uint64_t)HX50V_GPE_PA, value, s->occupancy);
}

/* Reads never drain; optional virtual timer is synthetic. CTRL remains unknown. */
static const MemoryRegionOps hx50v_cfifo_synth_ops = {
    .read = hx50v_cfifo_synth_read,
    .write = hx50v_cfifo_synth_write,
    .endianness = DEVICE_LITTLE_ENDIAN,
    .valid = { .min_access_size = 4, .max_access_size = 4,
               .unaligned = false },
};

static bool kzm_get_hx50v_gshark_cfifo_synth4(Object *obj, Error **errp)
{
    return kzm_hx50v_gshark_cfifo_synth4;
}

static void kzm_set_hx50v_gshark_cfifo_synth4(Object *obj, bool value,
                                              Error **errp)
{
    kzm_hx50v_gshark_cfifo_synth4 = value;
}

static bool kzm_get_hx50v_gshark_cfifo_drain(Object *obj, Error **errp)
{
    return kzm_hx50v_gshark_cfifo_drain;
}

static void kzm_set_hx50v_gshark_cfifo_drain(Object *obj, bool value,
                                            Error **errp)
{
    kzm_hx50v_gshark_cfifo_drain = value;
}

/*
 * OPENSHUTTER HOST-ONLY limited CXD41xx timer + upstream 11MPCore GIC.
 * Actual Sony kernel source: plat-cxd41xx/time.c/timer.S,
 * regs-timer.h, mach-cxd4132/{platform.h,irqs.h}.
 * Timer0: PA f2008000, 1 MHz, IRQ 163. Timer1: PA f2008020, 2 MHz.
 * GIC: dist f8001000, CPU iface f8000100. Sony config has
 * CONFIG_MPCORE_GIC_INIT unset: ROM/bootloader must seed the distributor.
 * We simulate only the minimum enable/target/priority preload, not ROM.
 */
typedef struct HX50VTimerProbe {
    MemoryRegion mr;
    QEMUTimer *qt;
    qemu_irq irq;
    uint32_t ctl[2], cmp[2], load[2];
    int64_t epoch_ns[2];
    unsigned logs;
} HX50VTimerProbe;

static void hx50v_timer_tick(void *opaque);

static void hx50v_timer_rearm(HX50VTimerProbe *s)
{
    timer_del(s->qt);
    if (s->ctl[0] & 0x1000) {
        int64_t ns = qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL);
        int64_t delay = MAX(1, (int64_t)s->cmp[0]) * 1000;
        timer_mod(s->qt, ns + delay);
    }
}

static void hx50v_timer_tick(void *opaque)
{
    HX50VTimerProbe *s = opaque;
    if (!(s->ctl[0] & 0x1000)) {
        return;
    }
    if (s->ctl[0] & 0x100) {
        qemu_set_irq(s->irq, 1);
        if (s->logs++ < 35) {
            fprintf(stderr,
                    "HX50V_TICK_IRQ163 t=%" PRId64
                    " dist=%x enable=%x pending=%x priority=%x target=%x"
                    " cpuctl=%x cpumask=%x\n",
                    qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL),
                    address_space_ldl_le(&address_space_memory, 0xf8001000,
                                         MEMTXATTRS_UNSPECIFIED, NULL),
                    address_space_ldl_le(&address_space_memory, 0xf8001114,
                                         MEMTXATTRS_UNSPECIFIED, NULL),
                    address_space_ldl_le(&address_space_memory, 0xf8001214,
                                         MEMTXATTRS_UNSPECIFIED, NULL),
                    address_space_ldl_le(&address_space_memory, 0xf80014a0,
                                         MEMTXATTRS_UNSPECIFIED, NULL),
                    address_space_ldl_le(&address_space_memory, 0xf80018a0,
                                         MEMTXATTRS_UNSPECIFIED, NULL),
                    address_space_ldl_le(&address_space_memory, 0xf8000100,
                                         MEMTXATTRS_UNSPECIFIED, NULL),
                    address_space_ldl_le(&address_space_memory, 0xf8000104,
                                         MEMTXATTRS_UNSPECIFIED, NULL));
        }
    }
    if ((s->ctl[0] & 0x30) == 0) {
        hx50v_timer_rearm(s);
    }
}

static uint64_t hx50v_timer_read(void *opaque, hwaddr off, unsigned size)
{
    HX50VTimerProbe *s = opaque;
    unsigned ch = off / 0x20, reg = off % 0x20;
    uint32_t value = 0;
    if (!hx50v_gic_rom_seeded) {
        hx50v_rom_seed_gic(NULL);
        hx50v_gic_rom_seeded = true;
    }
    if (size != 4 || ch > 1 || (off & 3)) {
        abort();
    }
    switch (reg) {
    case 0x00: value = s->ctl[ch]; break;
    case 0x08: value = s->cmp[ch]; break;
    case 0x0c:
        value = (uint32_t)((qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) -
                             s->epoch_ns[ch]) / (ch ? 500 : 1000));
        break;
    case 0x10: value = s->load[ch]; break;
    default:
        fprintf(stderr, "HX50V_TIMER_REFUSE_READ off=0x%" HWADDR_PRIx
                "\n", off);
        abort();
    }
    if (s->logs++ < 35) {
        fprintf(stderr, "HX50V_TIMER_READ pa=0x%08" PRIx64
                " value=0x%08x pc=0x%" PRIx64 "\n",
                (uint64_t)(0xf2008000 + off), value,
                current_cpu ? (uint64_t)CPU_GET_CLASS(current_cpu)->
                    get_pc(current_cpu) : 0);
    }
    return value;
}

static void hx50v_timer_write(void *opaque, hwaddr off, uint64_t value,
                              unsigned size)
{
    HX50VTimerProbe *s = opaque;
    unsigned ch = off / 0x20, reg = off % 0x20;
    if (!hx50v_gic_rom_seeded) {
        hx50v_rom_seed_gic(NULL);
        hx50v_gic_rom_seeded = true;
    }
    if (size != 4 || ch > 1 || (off & 3)) {
        abort();
    }
    if (s->logs++ < 35) {
        fprintf(stderr, "HX50V_TIMER_WRITE pa=0x%08" PRIx64
                " value=0x%08" PRIx64 " pc=0x%" PRIx64 "\n",
                (uint64_t)(0xf2008000 + off), value,
                current_cpu ? (uint64_t)CPU_GET_CLASS(current_cpu)->
                    get_pc(current_cpu) : 0);
    }
    switch (reg) {
    case 0x00:
        s->ctl[ch] = value;
        if (ch == 0) {
            hx50v_timer_rearm(s);
        } else if (value & 0x1000) {
            s->epoch_ns[ch] = qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL);
        }
        break;
    case 0x04:
        if (value & 0x1 && ch == 0) {
            qemu_set_irq(s->irq, 0);
        }
        if (value & 0x10) {
            s->epoch_ns[ch] = qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL);
        }
        break;
    case 0x08: s->cmp[ch] = value; break;
    case 0x10: s->load[ch] = value; break;
    default:
        fprintf(stderr, "HX50V_TIMER_REFUSE_WRITE off=0x%" HWADDR_PRIx
                "\n", off);
        abort();
    }
}

static const MemoryRegionOps hx50v_timer_ops = {
    .read = hx50v_timer_read,
    .write = hx50v_timer_write,
    .endianness = DEVICE_LITTLE_ENDIAN,
    .valid = { .min_access_size = 4, .max_access_size = 4,
               .unaligned = false },
};

static bool kzm_get_hx50v_timer_gic(Object *obj, Error **errp)
{
    return kzm_hx50v_timer_gic;
}
static void kzm_set_hx50v_timer_gic(Object *obj, bool value, Error **errp)
{
    kzm_hx50v_timer_gic = value;
}

static void hx50v_rom_seed_gic(void *opaque)
{
    /*
     * Device reset clears distributor control. Apply the emulated ROM
     * preload when Sony's earliest boot.S timer access reaches this
     * model (after QEMU's machine reset but before setup_arch), not
     * during construction. Sony CONFIG_MPCORE_GIC_INIT=n deliberately
     * does not initialize this distributor in cxd4132_init_irq.
     */
    address_space_stl_le(&address_space_memory, 0xf8001400 + (163 / 4) * 4,
                        0xa0a0a0a0, MEMTXATTRS_UNSPECIFIED, NULL);
    address_space_stl_le(&address_space_memory, 0xf8001800 + (163 / 4) * 4,
                        0x01010101, MEMTXATTRS_UNSPECIFIED, NULL);
    if (kzm_hx50v_meno) {
        address_space_stb(&address_space_memory, 0xf8001400 + HX50V_MENO_IRQ,
                          0xa0, MEMTXATTRS_UNSPECIFIED, NULL);
        address_space_stb(&address_space_memory, 0xf8001800 + HX50V_MENO_IRQ,
                          1, MEMTXATTRS_UNSPECIFIED, NULL);
    }
    address_space_stl_le(&address_space_memory, 0xf8001000, 1,
                        MEMTXATTRS_UNSPECIFIED, NULL);
    fprintf(stderr, "HX50V_GIC_BOOTLOADER_SEED_AFTER_RESET dist=%x\n",
            address_space_ldl_le(&address_space_memory, 0xf8001000,
                                 MEMTXATTRS_UNSPECIFIED, NULL));
}

/*
 * HX50V OneNAND (opt-in, -M kzm,hx50v-onenand=on).  The original camera
 * reports "00000000-0001ffff : nand" in /proc/iomem (read live 2026-11-28),
 * i.e. a 16-bit OneNAND on CS0 (shift=1, registers at word 0xF000 =
 * byte 0x1E000).  It overlays the i.MX31 secure ROM at PA 0.  Chip IDs
 * are SYNTHETIC defaults (override with -global onenand.device_id=...);
 * the real HX50V part ID is not yet observed.  Optional -drive if=mtd
 * backs the array; harnesses must pass snapshot=on.  INT is left
 * unconnected: camera IRQ 180 ("meno") belongs to Sony's separate NAND
 * transaction engine (meno_probe requests it), not to the OneNAND pin.
 */

static bool kzm_get_hx50v_onenand(Object *obj, Error **errp)
{
    return kzm_hx50v_onenand;
}

static void kzm_set_hx50v_onenand(Object *obj, bool value, Error **errp)
{
    kzm_hx50v_onenand = value;
}

#define HX50V_ONENAND_PA        0x00000000
/* Chip ID defaults live in hw/block/onenand.c (0x00ec/0x0030, SYNTHETIC). */

static void kzm_hx50v_onenand_init(void)
{
    DeviceState *dev = qdev_new("onenand");
    DriveInfo *dinfo = drive_get(IF_MTD, 0, 0);

    qdev_prop_set_int32(dev, "shift", 1);
    if (dinfo) {
        qdev_prop_set_drive_err(dev, "drive", blk_by_legacy_dinfo(dinfo),
                                &error_fatal);
    }
    sysbus_realize_and_unref(SYS_BUS_DEVICE(dev), &error_fatal);
    memory_region_add_subregion_overlap(get_system_memory(),
        HX50V_ONENAND_PA, sysbus_mmio_get_region(SYS_BUS_DEVICE(dev), 0), 1);
}

static bool kzm_get_hx50v_cpuid(Object *obj, Error **errp)
{
    return kzm_hx50v_cpuid;
}

static void kzm_set_hx50v_cpuid(Object *obj, bool value, Error **errp)
{
    kzm_hx50v_cpuid = value;
}

static bool kzm_get_hx50v_ready(Object *obj, Error **errp)
{
    return kzm_hx50v_ready;
}

static void kzm_set_hx50v_ready(Object *obj, bool value, Error **errp)
{
    kzm_hx50v_ready = value;
}

/*
 * Optional recorded register values, one hex word for each of these offsets
 * in this order, ':' separated. Supplied as a PATH (hx50v-misc-ids=PATH),
 * read once at property-set time, never placed on the command line: the
 * last three words can be unit specific, and a process's argv is visible to
 * other users on the host via ps/proc. Unset keeps the previous behaviour.
 */
#define HX50V_MISC_ID_WORDS 6
static const hwaddr hx50v_misc_id_offsets[HX50V_MISC_ID_WORDS] = {
    0x00, 0x20, 0x30, 0xb0, 0xc0, 0xd0,
};
static uint32_t hx50v_misc_id_values[HX50V_MISC_ID_WORDS];
static bool hx50v_misc_ids_set;

static void kzm_set_hx50v_misc_ids(Object *obj, const char *path,
                                   Error **errp)
{
    uint32_t parsed[HX50V_MISC_ID_WORDS];
    char *text, *at;
    gsize length;
    int i;

    if (!g_file_get_contents(path, &text, &length, NULL)) {
        error_setg(errp, "hx50v-misc-ids: cannot read '%s'", path);
        return;
    }
    at = text;
    for (i = 0; i < HX50V_MISC_ID_WORDS; i++) {
        size_t digits = strspn(at, "0123456789abcdefABCDEF");
        char end = i + 1 < HX50V_MISC_ID_WORDS ? ':' : '\0';

        if (digits != 8 || (at[digits] != end &&
            !(end == '\0' && (at[digits] == '\n' || at[digits] == '\0')))) {
            error_setg(errp, "hx50v-misc-ids: '%s' needs %d words of 8 hex "
                       "digits separated by ':'", path, HX50V_MISC_ID_WORDS);
            g_free(text);
            return;
        }
        parsed[i] = strtoul(at, NULL, 16);
        at += digits + 1;
    }
    g_free(text);
    memcpy(hx50v_misc_id_values, parsed, sizeof(parsed));
    hx50v_misc_ids_set = true;
}

static uint64_t kzm_hx50v_miscctrl_read(void *opaque, hwaddr offset,
                                        unsigned size)
{
    uint64_t value;
    uint64_t guest_pc = current_cpu ?
        (uint64_t)CPU_GET_CLASS(current_cpu)->get_pc(current_cpu) : 0;
    int recorded = -1;
    int i;

    for (i = 0; hx50v_misc_ids_set && i < HX50V_MISC_ID_WORDS; i++) {
        if (offset == hx50v_misc_id_offsets[i]) {
            recorded = i;
        }
    }

    if (size != 4 || (recorded < 0 &&
        offset != 0x00 && offset != 0x10 && offset != 0x20)) {
        fprintf(stderr,
                "HX50V_CPUID_REFUSE_READ offset=0x%" HWADDR_PRIx
                " size=%u guest_pc=0x%" PRIx64 "\n",
                offset, size, guest_pc);
        abort();
    }

    value = offset == 0x00 ? 0 :
            offset == 0x10 ? (kzm_hx50v_ready ? 1 : 0) : 0x0300;
    if (recorded >= 0) {
        value = hx50v_misc_id_values[recorded];
    }
    if (recorded >= 0 && offset >= 0xb0) {
        fprintf(stderr,
                "HX50V_CPUID_READ pa=0x%" HWADDR_PRIx
                " size=%u value=REDACTED guest_pc=0x%" PRIx64 "\n",
                (hwaddr)(0xf3060000 + offset), size, guest_pc);
    } else {
        fprintf(stderr,
                "HX50V_CPUID_READ pa=0x%" HWADDR_PRIx
                " size=%u value=0x%" PRIx64 " guest_pc=0x%" PRIx64 "\n",
                (hwaddr)(0xf3060000 + offset), size, value, guest_pc);
    }
    return value;
}

static void kzm_hx50v_miscctrl_write(void *opaque, hwaddr offset,
                                     uint64_t value, unsigned size)
{
    fprintf(stderr, "HX50V_CPUID_FORBIDDEN_WRITE offset=0x%"
            HWADDR_PRIx " size=%u value=0x%" PRIx64 "\n",
            offset, size, value);
    abort();
}

static const MemoryRegionOps kzm_hx50v_miscctrl_ops = {
    .read = kzm_hx50v_miscctrl_read,
    .write = kzm_hx50v_miscctrl_write,
    .endianness = DEVICE_LITTLE_ENDIAN,
    .valid = { .min_access_size = 4, .max_access_size = 4,
               .unaligned = false },
};

/* Main-P03 MENO, separate from the OneNAND CS0 MMIO device. */
enum {
    MENO_WINDOW_SIZE = 0x3000,
    MENO_FWRAM_START = 0x1000,
    MENO_PREPARE = 0xf80,
    MENO_START = 0xf84,
    MENO_STATUS = 0xf88,
    MENO_POLL = 0xf8c,
    MENO_RING_MODE = 0x28bc,
    MENO_RESULT = 0x28c0,
    MENO_RESULT_A = 0x28c4,
    MENO_RESULT_B = 0x28c8,
    MENO_INDEX = 0x28cc,
    MENO_COUNT = 0x28d0,
    MENO_QUEUE = 0x28d4,
    MENO_ENABLE = 0x28d8,
    MENO_MAX_BATCH = 4,
    ONENAND_ADDR_BLOCK = 0xf100,
    ONENAND_ADDR_SECTOR = 0xf107,
    ONENAND_START_BUFFER = 0xf200,
    ONENAND_COMMAND = 0xf220,
    ONENAND_STATUS = 0xf240,
    ONENAND_INTERRUPT = 0xf241,
    ONENAND_MAIN_BUFFER = 0x0200,
    ONENAND_CMD_READ_MAIN = 0x00,
    ONENAND_SPARE_BUFFER = 0x8010,
    ONENAND_CMD_READ_SPARE = 0x13,
    ONENAND_CMD_ERASE = 0x94,
    ONENAND_INT_COMPLETE = 0x8000,
    ONENAND_INT_READ = 0x80,
    ONENAND_INT_ERASE = 0x20,
    ONENAND_STATUS_ERROR = 0x400,
    MENO_SPARE_SIZE = 64,
};

typedef struct HX50VMeno {
    MemoryRegion window;
    MemoryRegion mmio;
    MemoryRegion fwram;
    QEMUTimer *timer;
    qemu_irq irq;
    uint64_t ram_size;
    uint32_t trace_count;
    uint32_t regs[MENO_FWRAM_START / 4];
} HX50VMeno;

static void hx50v_meno_trace(HX50VMeno *s, const char *op,
                             hwaddr offset, uint64_t value)
{
    if (kzm_hx50v_meno_trace && s->trace_count < 64) {
        fprintf(stderr, "HX50V_MENO_%s seq=%u off=0x%" HWADDR_PRIx
                " value=0x%" PRIx64 "\n", op, s->trace_count++,
                offset, value);
    }
}

/* MENO sees the CXD4132 DDR aperture at CPU PA + 0x10000000. */
static bool hx50v_meno_ram(HX50VMeno *s, uint32_t bus, size_t len)
{
    return bus >= 0x90000000 &&
           (uint64_t)bus - 0x90000000 + len <= s->ram_size;
}

static bool hx50v_meno_dma(HX50VMeno *s, uint32_t bus, void *buf,
                           size_t len, bool write)
{
    if (!hx50v_meno_ram(s, bus, len)) {
        return false;
    }
    return dma_memory_rw(&address_space_memory, bus - 0x10000000, buf, len,
                         write ? DMA_DIRECTION_FROM_DEVICE
                               : DMA_DIRECTION_TO_DEVICE,
                         MEMTXATTRS_UNSPECIFIED) == MEMTX_OK;
}

static void hx50v_meno_chip_write(unsigned reg, uint16_t value)
{
    address_space_stw_le(&address_space_memory, reg * 2, value,
                         MEMTXATTRS_UNSPECIFIED, NULL);
}

static uint16_t hx50v_meno_chip_read(unsigned reg)
{
    return address_space_lduw_le(&address_space_memory, reg * 2,
                                 MEMTXATTRS_UNSPECIFIED, NULL);
}

static bool hx50v_meno_chip_command(uint16_t command, uint16_t interrupt)
{
    hx50v_meno_chip_write(ONENAND_INTERRUPT, 0);
    hx50v_meno_chip_write(ONENAND_COMMAND, command);
    interrupt |= ONENAND_INT_COMPLETE;
    return (hx50v_meno_chip_read(ONENAND_INTERRUPT) & interrupt) == interrupt &&
           !(hx50v_meno_chip_read(ONENAND_STATUS) & ONENAND_STATUS_ERROR);
}

enum {
    MENO_SECTOR_BYTES = 512,
    MENO_PAGE_SECTORS = 4,
    MENO_BLOCK_SECTORS = 256,
    MENO_LDEC_PACKET_BYTES = 4096,
    MENO_LDEC_MAX_PACKETS = 32,
    MENO_LDEC_MAX_SPANS = 3,
};

static bool hx50v_meno_load_main(uint32_t block, uint32_t sector,
                                size_t length, uint8_t *data)
{
    unsigned chip_blocks = 1U << (7 + ((hx50v_meno_chip_read(0xf001) >> 4) & 7));
    size_t offset;

    if (block >= MIN(chip_blocks, 0x1000) || sector >= MENO_BLOCK_SECTORS ||
        !length || length % MENO_SECTOR_BYTES ||
        length / MENO_SECTOR_BYTES > MENO_BLOCK_SECTORS - sector) {
        return false;
    }
    hx50v_meno_chip_write(ONENAND_ADDR_BLOCK, block);
    for (offset = 0; offset < length; ) {
        unsigned sectors = MIN(MENO_PAGE_SECTORS - sector % MENO_PAGE_SECTORS,
                               (length - offset) / MENO_SECTOR_BYTES);
        unsigned bytes = sectors * MENO_SECTOR_BYTES;

        hx50v_meno_chip_write(ONENAND_ADDR_SECTOR, sector);
        hx50v_meno_chip_write(ONENAND_START_BUFFER, 0x0800 | (sectors & 3));
        if (!hx50v_meno_chip_command(ONENAND_CMD_READ_MAIN, ONENAND_INT_READ)) {
            return false;
        }
        for (unsigned i = 0; i < bytes / 2; i++) {
            stw_le_p(data + offset + i * 2,
                     hx50v_meno_chip_read(ONENAND_MAIN_BUFFER + i));
        }
        offset += bytes;
        sector += sectors;
    }
    return true;
}

/* Main-P03 op 1 supplies parallel arrays of destination addresses and lengths. */
static bool hx50v_meno_read_main(HX50VMeno *s, const uint32_t *desc)
{
    uint32_t block = le32_to_cpu(desc[5]);
    uint32_t sector = le32_to_cpu(desc[6]);
    uint32_t count = le32_to_cpu(desc[7]);
    uint32_t addresses[MENO_BLOCK_SECTORS], lengths[MENO_BLOCK_SECTORS];
    g_autofree uint8_t *data = NULL;
    size_t total = 0;
    size_t capacity;
    size_t offset = 0;

    if (sector >= MENO_BLOCK_SECTORS ||
        !count || count > ARRAY_SIZE(addresses) ||
        le32_to_cpu(desc[10]) != 0 ||
        !hx50v_meno_dma(s, le32_to_cpu(desc[8]), addresses,
                       count * sizeof(*addresses), false) ||
        !hx50v_meno_dma(s, le32_to_cpu(desc[9]), lengths,
                       count * sizeof(*lengths), false)) {
        return false;
    }

    capacity = (MENO_BLOCK_SECTORS - sector) * MENO_SECTOR_BYTES;
    for (unsigned i = 0; i < count; i++) {
        addresses[i] = le32_to_cpu(addresses[i]);
        lengths[i] = le32_to_cpu(lengths[i]);
        if (!lengths[i] || lengths[i] > capacity - total ||
            !hx50v_meno_ram(s, addresses[i], lengths[i])) {
            return false;
        }
        total += lengths[i];
    }
    if (total % MENO_SECTOR_BYTES) {
        return false;
    }

    data = g_malloc(total);
    if (!hx50v_meno_load_main(block, sector, total, data)) {
        return false;
    }
    for (unsigned i = 0; i < count; i++) {
        if (!hx50v_meno_dma(s, addresses[i], data + offset, lengths[i], true)) {
            return false;
        }
        offset += lengths[i];
    }
    return true;
}

/* One TPZL LZ77 packet. The original driver requests 4 KiB per packet. */
static bool hx50v_meno_ldec_packet(const uint8_t **cursor, const uint8_t *end,
                                  uint8_t *dst)
{
    static const uint8_t lengths[] = {
        3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 32, 64,
    };
    const uint8_t *p = *cursor;
    size_t written = 0;
    uint8_t type;

    if (p == end) {
        return false;
    }
    type = *p++;
    if (type == 0x0f) {
        if (end - p < 3 + MENO_LDEC_PACKET_BYTES ||
            lduw_le_p(p + 1) != MENO_LDEC_PACKET_BYTES) {
            return false;
        }
        memcpy(dst, p + 3, MENO_LDEC_PACKET_BYTES);
        *cursor = p + 3 + MENO_LDEC_PACKET_BYTES;
        return true;
    }
    if (type != 0xf0) {
        return false;
    }

    while (p < end) {
        uint8_t flags = *p++;

        for (unsigned bit = 0; bit < 8; bit++) {
            if (flags & (1U << bit)) {
                unsigned back, length;

                if (end - p < 2) {
                    return false;
                }
                length = lengths[p[0] >> 4];
                back = ((p[0] & 0xf) << 8) | p[1];
                p += 2;
                if (!back) {
                    *cursor = p;
                    return written == MENO_LDEC_PACKET_BYTES;
                }
                if (back > written || length > MENO_LDEC_PACKET_BYTES - written) {
                    return false;
                }
                for (unsigned i = 0; i < length; i++, written++) {
                    dst[written] = dst[written - back];
                }
            } else {
                if (p == end || written == MENO_LDEC_PACKET_BYTES) {
                    return false;
                }
                dst[written++] = *p++;
            }
        }
    }
    return false;
}

/* Main-P03 op 12 reads mapped NAND spans and decompresses into guest DDR. */
static bool hx50v_meno_ldec(HX50VMeno *s, const uint32_t *desc)
{
    uint32_t spans = le32_to_cpu(desc[5]), skip = le32_to_cpu(desc[9]);
    uint32_t packets = le32_to_cpu(desc[10]), dest = le32_to_cpu(desc[11]);
    uint32_t blocks[MENO_LDEC_MAX_SPANS], sectors[MENO_LDEC_MAX_SPANS];
    uint32_t sizes[MENO_LDEC_MAX_SPANS];
    size_t input_size = 0, output_size, offset = 0;
    g_autofree uint8_t *input = NULL, *output = NULL;
    const uint8_t *cursor;

    if (!spans || spans > ARRAY_SIZE(blocks) || skip >= MENO_SECTOR_BYTES ||
        !packets || packets > MENO_LDEC_MAX_PACKETS || le32_to_cpu(desc[12]) ||
        !hx50v_meno_dma(s, le32_to_cpu(desc[6]), blocks,
                       spans * sizeof(*blocks), false) ||
        !hx50v_meno_dma(s, le32_to_cpu(desc[7]), sectors,
                       spans * sizeof(*sectors), false) ||
        !hx50v_meno_dma(s, le32_to_cpu(desc[8]), sizes,
                       spans * sizeof(*sizes), false)) {
        return false;
    }
    output_size = packets * MENO_LDEC_PACKET_BYTES;
    if (!hx50v_meno_ram(s, dest, output_size)) {
        return false;
    }

    for (unsigned i = 0; i < spans; i++) {
        sizes[i] = le32_to_cpu(sizes[i]);
        if (!sizes[i] || sizes[i] > MENO_BLOCK_SECTORS) {
            return false;
        }
        sizes[i] *= MENO_SECTOR_BYTES;
        input_size += sizes[i];
    }
    input = g_malloc(input_size);
    for (unsigned i = 0; i < spans; i++) {
        if (!hx50v_meno_load_main(le32_to_cpu(blocks[i]),
                                 le32_to_cpu(sectors[i]), sizes[i],
                                 input + offset)) {
            return false;
        }
        offset += sizes[i];
    }

    output = g_malloc(output_size);
    cursor = input + skip;
    for (offset = 0; offset < output_size; offset += MENO_LDEC_PACKET_BYTES) {
        if (!hx50v_meno_ldec_packet(&cursor, input + input_size, output + offset)) {
            return false;
        }
    }
    return hx50v_meno_dma(s, dest, output, output_size, true);
}

static bool hx50v_meno_read_spare(HX50VMeno *s, const uint32_t *desc)
{
    uint32_t block = le32_to_cpu(desc[5]);
    uint32_t sector = le32_to_cpu(desc[6]);
    uint32_t addr_le, size_le, addr, length;
    uint8_t spare[MENO_SPARE_SIZE];
    unsigned i;

    /* Main-P03 read_extra_submit uses one spare SG element. */
    if (block > 0xfff || sector > 0xff ||
        le32_to_cpu(desc[7]) != 1 ||
        le32_to_cpu(desc[10]) != 0 ||
        !hx50v_meno_dma(s, le32_to_cpu(desc[8]), &addr_le, 4, false) ||
        !hx50v_meno_dma(s, le32_to_cpu(desc[9]), &size_le, 4, false)) {
        return false;
    }
    addr = le32_to_cpu(addr_le);
    length = le32_to_cpu(size_le);
    if (!length || length > sizeof(spare) || (length & 15) ||
        (sector & 3) + length / 16 > 4 || !hx50v_meno_ram(s, addr, length)) {
        return false;
    }

    hx50v_meno_chip_write(ONENAND_ADDR_BLOCK, block);
    hx50v_meno_chip_write(ONENAND_ADDR_SECTOR, sector);
    hx50v_meno_chip_write(ONENAND_START_BUFFER, 0x0800 | ((length / 16) & 3));
    if (!hx50v_meno_chip_command(ONENAND_CMD_READ_SPARE, ONENAND_INT_READ)) {
        return false;
    }
    for (i = 0; i < length / 2; i++) {
        stw_le_p(spare + i * 2, hx50v_meno_chip_read(ONENAND_SPARE_BUFFER + i));
    }
    return hx50v_meno_dma(s, addr, spare, length, true);
}

static bool hx50v_meno_erase(HX50VMeno *s, const uint32_t *desc)
{
    uint32_t count = le32_to_cpu(desc[5]);
    uint32_t list = le32_to_cpu(desc[6]);
    unsigned chip_blocks = 1U << (7 + ((hx50v_meno_chip_read(0xf001) >> 4) & 7));
    g_autofree uint32_t *blocks = NULL;
    unsigned i;

    /* Main-P03 expands the block numbers to a DMA list of LE words. */
    if (!count || count > MIN(chip_blocks, 0x1000) ||
        (list & 3) || le32_to_cpu(desc[7]) != 1) {
        return false;
    }
    blocks = g_new(uint32_t, count);
    if (!hx50v_meno_dma(s, list, blocks, count * sizeof(*blocks), false)) {
        return false;
    }
    for (i = 0; i < count; i++) {
        if (le32_to_cpu(blocks[i]) >= MIN(chip_blocks, 0x1000)) {
            return false;
        }
    }
    for (i = 0; i < count; i++) {
        hx50v_meno_chip_write(ONENAND_ADDR_BLOCK, le32_to_cpu(blocks[i]));
        if (!hx50v_meno_chip_command(ONENAND_CMD_ERASE, ONENAND_INT_ERASE)) {
            return false;
        }
    }
    return true;
}

static bool hx50v_meno_dispatch(HX50VMeno *s, const uint32_t *desc)
{
    switch (le32_to_cpu(desc[0])) {
    case 1:
        return hx50v_meno_read_main(s, desc);
    case 2:
        return hx50v_meno_read_spare(s, desc);
    case 10:
        return hx50v_meno_erase(s, desc);
    case 12:
        return hx50v_meno_ldec(s, desc);
    default:
        return false;
    }
}

static void hx50v_meno_update_irq(HX50VMeno *s)
{
    qemu_set_irq(s->irq, s->regs[MENO_STATUS / 4] != 0 &&
                         s->regs[MENO_POLL / 4] == 0);
}

static uint32_t hx50v_meno_fwram_word(const uint8_t *fwram, hwaddr offset)
{
    return ldl_le_p(fwram + offset - MENO_FWRAM_START);
}

static void hx50v_meno_complete(void *opaque)
{
    HX50VMeno *s = opaque;
    const uint8_t *fwram = memory_region_get_ram_ptr(&s->fwram);
    uint32_t count = hx50v_meno_fwram_word(fwram, MENO_COUNT);
    uint32_t ring = hx50v_meno_fwram_word(fwram, MENO_INDEX);
    uint32_t queue = hx50v_meno_fwram_word(fwram, MENO_QUEUE);
    uint32_t addresses[MENO_MAX_BATCH];
    uint32_t desc[13];
    uint32_t success[] = { cpu_to_le32(UINT32_MAX), 0 };
    uint32_t clean = 0;
    unsigned i;
    uint32_t opcode = UINT32_MAX;

    if (!count || count > MENO_MAX_BATCH ||
        !hx50v_meno_ram(s, ring, 0xe8) || (ring & 3) ||
        hx50v_meno_fwram_word(fwram, MENO_RING_MODE) != 0xd ||
        hx50v_meno_fwram_word(fwram, MENO_ENABLE) != 1 || queue != ring + 8 ||
        hx50v_meno_fwram_word(fwram, MENO_RESULT) != ring + 4 ||
        hx50v_meno_fwram_word(fwram, MENO_RESULT_A) != ring + 0x18 ||
        hx50v_meno_fwram_word(fwram, MENO_RESULT_B) != ring + 0x80 ||
        !hx50v_meno_dma(s, queue, addresses, count * 4, false)) {
        goto unsupported;
    }
    for (i = 0; i < count; i++) {
        uint32_t addr = le32_to_cpu(addresses[i]);

        if ((addr & 3) || !hx50v_meno_dma(s, addr, desc, 11 * sizeof(*desc), false)) {
            goto unsupported;
        }
        opcode = le32_to_cpu(desc[0]);
        if (opcode == 12 &&
            !hx50v_meno_dma(s, addr + 11 * sizeof(*desc), desc + 11,
                            2 * sizeof(*desc), false)) {
            goto unsupported;
        }
        if (!hx50v_meno_dispatch(s, desc)) {
            goto unsupported;
        }
        /* Completion reads the two 24-byte-stride result arrays. */
        if (!hx50v_meno_dma(s, ring + 0x20 + 0x18 * i, &clean, 4, true) ||
            !hx50v_meno_dma(s, ring + 0x88 + 0x18 * i, &clean, 4, true)) {
            goto unsupported;
        }
    }
    if (!hx50v_meno_dma(s, ring, success, sizeof(success), true)) {
        goto unsupported;
    }
    s->regs[MENO_START / 4] = 0;
    s->regs[MENO_STATUS / 4] = 1;
    hx50v_meno_update_irq(s);
    return;

unsupported:
    error_report("HX50V_MENO_UNSUPPORTED ring=%#x count=%u opcode=%#x",
                 ring, count, opcode);
}

static void hx50v_meno_reset(void *opaque)
{
    HX50VMeno *s = opaque;

    timer_del(s->timer);
    s->trace_count = 0;
    memset(s->regs, 0, sizeof(s->regs));
    hx50v_meno_update_irq(s);
}

static uint64_t hx50v_meno_read(void *opaque, hwaddr offset, unsigned size)
{
    HX50VMeno *s = opaque;

    hx50v_meno_trace(s, "READ", offset, s->regs[offset / 4]);
    return s->regs[offset / 4];
}

static void hx50v_meno_write(void *opaque, hwaddr offset, uint64_t value,
                             unsigned size)
{
    HX50VMeno *s = opaque;

    hx50v_meno_trace(s, "WRITE", offset, value);
    switch (offset) {
    case MENO_START:
        if (value == 1 && !s->regs[MENO_START / 4] &&
            !s->regs[MENO_STATUS / 4] && !s->regs[MENO_PREPARE / 4]) {
            s->regs[MENO_START / 4] = 1;
            timer_mod_ns(s->timer, qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) + 1);
        }
        break;
    case MENO_STATUS:
        if (value == 0) {
            s->regs[MENO_STATUS / 4] = 0;
            hx50v_meno_update_irq(s);
        }
        break;
    case MENO_POLL:
        s->regs[offset / 4] = value;
        hx50v_meno_update_irq(s);
        break;
    default:
        s->regs[offset / 4] = value;
        break;
    }
}

static const MemoryRegionOps hx50v_meno_ops = {
    .read = hx50v_meno_read,
    .write = hx50v_meno_write,
    .endianness = DEVICE_LITTLE_ENDIAN,
    .valid = { .min_access_size = 4, .max_access_size = 4 },
    .impl = { .min_access_size = 4, .max_access_size = 4 },
};

static bool kzm_get_hx50v_meno(Object *obj, Error **errp)
{
    return kzm_hx50v_meno;
}

static void kzm_set_hx50v_meno(Object *obj, bool value, Error **errp)
{
    kzm_hx50v_meno = value;
}

static bool kzm_get_hx50v_meno_trace(Object *obj, Error **errp)
{
    return kzm_hx50v_meno_trace;
}

static void kzm_set_hx50v_meno_trace(Object *obj, bool value, Error **errp)
{
    kzm_hx50v_meno_trace = value;
}

/* FSP DMAC channel 0, linked memory-to-memory path used by sdmlzp. */
typedef struct HX50VFspDmac {
    MemoryRegion mmio;
    HX50VMeno *board;
    QEMUTimer *timer;
    qemu_irq irq;
    uint32_t config;
    uint32_t channel;
    uint32_t lli;
    bool terminal;
    bool error;
} HX50VFspDmac;

static bool hx50v_fsp_dmac_at(HX50VFspDmac *s, uint32_t phys,
                             void *data, size_t len, bool write)
{
    return phys >= 0x80000000 && phys < 0x90000000 &&
           hx50v_meno_dma(s->board, phys + 0x10000000, data, len, write);
}

static bool hx50v_fsp_dmac_copy(HX50VFspDmac *s)
{
    enum { MAX_LINKS = 256, MAX_BYTES = 8 << 20 };
    uint32_t link = s->lli & ~3U;
    size_t total = 0;

    for (unsigned i = 0; i < MAX_LINKS; i++) {
        uint32_t desc[4], control, src, dst, next;
        unsigned width, transfers;
        size_t bytes;
        g_autofree uint8_t *data = NULL;

        if (!link || !hx50v_fsp_dmac_at(s, link, desc, sizeof(desc), false)) {
            return false;
        }
        src = le32_to_cpu(desc[0]);
        dst = le32_to_cpu(desc[1]);
        next = le32_to_cpu(desc[2]);
        control = le32_to_cpu(desc[3]);
        width = (control >> 23) & 7;
        transfers = control & 0x7ffff;
        if (width > 3 || width != ((control >> 26) & 7) ||
            (control & 0x60000000) != 0x60000000 ||
            ((src | dst) & ((1U << width) - 1)) || (next & 3) ||
            (next == 0) != ((control >> 31) != 0)) {
            return false;
        }
        /* The original driver encodes a full 0x80000 units as zero. */
        bytes = (size_t)(transfers ? transfers : 0x80000) << width;
        if (bytes > MAX_BYTES - total) {
            return false;
        }
        data = g_malloc(bytes);
        if (!hx50v_fsp_dmac_at(s, src, data, bytes, false) ||
            !hx50v_fsp_dmac_at(s, dst, data, bytes, true)) {
            return false;
        }
        total += bytes;
        if (!next) {
            return true;
        }
        link = next;
    }
    return false;
}

static void hx50v_fsp_dmac_irq(HX50VFspDmac *s)
{
    qemu_set_irq(s->irq, s->terminal || s->error);
}

static void hx50v_fsp_dmac_complete(void *opaque)
{
    HX50VFspDmac *s = opaque;

    if (!(s->config & 1) || s->channel != 0x0300c001 ||
        (s->lli & 3) != 2 || !hx50v_fsp_dmac_copy(s)) {
        s->error = true;
    } else {
        s->terminal = true;
    }
    s->channel &= ~1U;
    hx50v_fsp_dmac_irq(s);
}

static uint64_t hx50v_fsp_dmac_read(void *opaque, hwaddr offset, unsigned size)
{
    HX50VFspDmac *s = opaque;

    switch (offset) {
    case 0x00: return s->terminal || s->error;
    case 0x04:
    case 0x14: return s->terminal;
    case 0x0c:
    case 0x18: return s->error;
    case 0x1c: return s->channel & 1;
    case 0x30: return s->config;
    case 0x110: return s->channel;
    case 0x114: return s->lli;
    default: return 0;
    }
}

static void hx50v_fsp_dmac_write(void *opaque, hwaddr offset, uint64_t value,
                                unsigned size)
{
    HX50VFspDmac *s = opaque;

    switch (offset) {
    case 0x08:
        if (value & 1) {
            s->terminal = false;
        }
        break;
    case 0x10:
        if (value & 1) {
            s->error = false;
        }
        break;
    case 0x30:
        s->config = value;
        break;
    case 0x110:
        s->channel = value;
        if (value & 1) {
            timer_mod_ns(s->timer, qemu_clock_get_ns(QEMU_CLOCK_VIRTUAL) + 1);
        } else {
            timer_del(s->timer);
        }
        break;
    case 0x114:
        s->lli = value;
        break;
    }
    hx50v_fsp_dmac_irq(s);
}

static const MemoryRegionOps hx50v_fsp_dmac_ops = {
    .read = hx50v_fsp_dmac_read,
    .write = hx50v_fsp_dmac_write,
    .endianness = DEVICE_LITTLE_ENDIAN,
    .valid.min_access_size = 4,
    .valid.max_access_size = 4,
};

static void hx50v_fsp_dmac_reset(void *opaque)
{
    HX50VFspDmac *s = opaque;

    timer_del(s->timer);
    s->config = 0;
    s->channel = 0;
    s->lli = 0;
    s->terminal = false;
    s->error = false;
    hx50v_fsp_dmac_irq(s);
}

/*
 * Four words the original upm.ko k_dfs_do_init_register polls. Opt-in
 * (hx50v-dfs). This is a stand-in, not a clock model:
 *   0xf5005000, 0xf5002030  hold the last value written. The driver writes and
 *                           then waits to read the same value back.
 *   0xf3020710              holds the last value written.
 *   0xf3020730              FCS_CK_STATUS in Sony regs-clk.h. Read only here:
 *                           bit 5 follows bit 0 of 0xf3020710, which is what the
 *                           driver waits for. All other bits read 0, which the
 *                           header names full speed and not busy.
 * No frequency change, interrupt or coprocessor behaviour is modelled.
 */
enum {
    HX50V_DFS_LATCH_A,
    HX50V_DFS_LATCH_B,
    HX50V_DFS_CONTROL,
    HX50V_DFS_STATUS,
    HX50V_DFS_WORDS,
};
static const hwaddr hx50v_dfs_address[HX50V_DFS_WORDS] = {
    0xf5005000, 0xf5002030, 0xf3020710, 0xf3020730,
};
#define HX50V_DFS_TRACE_LIMIT 32

typedef struct HX50VDfsWord {
    MemoryRegion mr;
    struct HX50VDfs *owner;
    int index;
} HX50VDfsWord;

typedef struct HX50VDfs {
    HX50VDfsWord word[HX50V_DFS_WORDS];
    uint32_t value[HX50V_DFS_WORDS];
    uint32_t traced;
} HX50VDfs;

static bool kzm_hx50v_dfs;

static bool kzm_get_hx50v_dfs(Object *obj, Error **errp)
{
    return kzm_hx50v_dfs;
}

static void kzm_set_hx50v_dfs(Object *obj, bool value, Error **errp)
{
    kzm_hx50v_dfs = value;
}

static uint64_t hx50v_dfs_read(void *opaque, hwaddr offset, unsigned size)
{
    HX50VDfsWord *word = opaque;
    HX50VDfs *s = word->owner;

    if (word->index == HX50V_DFS_STATUS) {
        return (s->value[HX50V_DFS_CONTROL] & 1) << 5;
    }
    return s->value[word->index];
}

static void hx50v_dfs_write(void *opaque, hwaddr offset, uint64_t value,
                            unsigned size)
{
    HX50VDfsWord *word = opaque;
    HX50VDfs *s = word->owner;

    if (word->index == HX50V_DFS_STATUS) {
        fprintf(stderr, "HX50V_DFS_FORBIDDEN_WRITE pa=0x%" HWADDR_PRIx
                " value=0x%" PRIx64 "\n",
                hx50v_dfs_address[word->index], value);
        abort();
    }
    if (s->traced < HX50V_DFS_TRACE_LIMIT) {
        s->traced++;
        fprintf(stderr, "HX50V_DFS_WRITE pa=0x%" HWADDR_PRIx
                " value=0x%" PRIx64 "\n",
                hx50v_dfs_address[word->index], value);
    }
    s->value[word->index] = value;
}

static const MemoryRegionOps hx50v_dfs_ops = {
    .read = hx50v_dfs_read,
    .write = hx50v_dfs_write,
    .endianness = DEVICE_LITTLE_ENDIAN,
    .valid = { .min_access_size = 4, .max_access_size = 4,
               .unaligned = false },
};

static void hx50v_dfs_reset(void *opaque)
{
    HX50VDfs *s = opaque;

    memset(s->value, 0, sizeof(s->value));
    s->traced = 0;
}

static void hx50v_dfs_init(HX50VDfs *s)
{
    int i;

    for (i = 0; i < HX50V_DFS_WORDS; i++) {
        s->word[i].owner = s;
        s->word[i].index = i;
        memory_region_init_io(&s->word[i].mr, NULL, &hx50v_dfs_ops,
                              &s->word[i], "hx50v-dfs-word", 4);
        memory_region_add_subregion(get_system_memory(), hx50v_dfs_address[i],
                                    &s->word[i].mr);
    }
    qemu_register_reset(hx50v_dfs_reset, s);
}

/*
 * Opt-in (hx50v-usb-otg) plain read/write storage for the Synopsys-style
 * HS-OTG controller at PA 0xf0040000 (drivers/usb/scd/scd_sysdep_cxd41xx.c:
 * ADR_START). This is NOT a USB controller model: no interrupts, DMA, host
 * or device bus events, and no reset-value semantics beyond zero. It exists
 * only so the original driver's own self-check in start_regs()
 * (drivers/usb/scd/scd_device.c:271, BUG_ON(SCD__READ(sdev, GINTMSK) !=
 * gintmsk)) sees the value it just wrote. The real platform resource size,
 * per the same file (#define ADR_END ADR_START + SZ_256K), is 0x40000 bytes.
 */
#define HX50V_USB_OTG_BASE 0xf0040000
#define HX50V_USB_OTG_SIZE 0x40000

typedef struct HX50VUsbOtgStub {
    MemoryRegion mr;
    uint8_t storage[HX50V_USB_OTG_SIZE];
} HX50VUsbOtgStub;

static bool kzm_hx50v_usb_otg;

static bool kzm_get_hx50v_usb_otg(Object *obj, Error **errp)
{
    return kzm_hx50v_usb_otg;
}

static void kzm_set_hx50v_usb_otg(Object *obj, bool value, Error **errp)
{
    kzm_hx50v_usb_otg = value;
}

static uint64_t hx50v_usb_otg_read(void *opaque, hwaddr offset, unsigned size)
{
    HX50VUsbOtgStub *s = opaque;

    if (size != 4 || offset + 4 > HX50V_USB_OTG_SIZE) {
        fprintf(stderr, "HX50V_USB_OTG_REFUSE_ACCESS offset=0x%" HWADDR_PRIx
                " size=%u\n", offset, size);
        abort();
    }
    return ldl_le_p(s->storage + offset);
}

static void hx50v_usb_otg_write(void *opaque, hwaddr offset, uint64_t value,
                                unsigned size)
{
    HX50VUsbOtgStub *s = opaque;

    if (size != 4 || offset + 4 > HX50V_USB_OTG_SIZE) {
        fprintf(stderr, "HX50V_USB_OTG_REFUSE_ACCESS offset=0x%" HWADDR_PRIx
                " size=%u\n", offset, size);
        abort();
    }
    stl_le_p(s->storage + offset, value);
}

static const MemoryRegionOps hx50v_usb_otg_ops = {
    .read = hx50v_usb_otg_read,
    .write = hx50v_usb_otg_write,
    .endianness = DEVICE_LITTLE_ENDIAN,
    .valid = { .min_access_size = 4, .max_access_size = 4,
               .unaligned = false },
};

static void hx50v_usb_otg_reset(void *opaque)
{
    HX50VUsbOtgStub *s = opaque;

    memset(s->storage, 0, sizeof(s->storage));
}

static void hx50v_usb_otg_init(HX50VUsbOtgStub *s)
{
    memory_region_init_io(&s->mr, NULL, &hx50v_usb_otg_ops, s,
                          "hx50v-usb-otg-stub", HX50V_USB_OTG_SIZE);
    memory_region_add_subregion(get_system_memory(), HX50V_USB_OTG_BASE, &s->mr);
    qemu_register_reset(hx50v_usb_otg_reset, s);
}

typedef struct IMX31KZM {
    FslIMX31State soc;
    MemoryRegion ram_alias;
    MemoryRegion hx50v_miscctrl_mr;
    HX50VTimerProbe timer;
    HX50VMeno meno;
    HX50VFspDmac fsp_dmac;
    HX50VDfs dfs;
    HX50VUsbOtgStub usb_otg;
    HX50VCfifoSynth cfifo;
} IMX31KZM;

#define KZM_RAM_ADDR            (FSL_IMX31_SDRAM0_ADDR)
#define KZM_FPGA_ADDR           (FSL_IMX31_CS4_ADDR + 0x1040)
#define KZM_LAN9118_ADDR        (FSL_IMX31_CS5_ADDR)

static struct arm_boot_info kzm_binfo = {
    .loader_start = KZM_RAM_ADDR,
    .board_id = 1722,
};

static void kzm_init(MachineState *machine)
{
    IMX31KZM *s = g_new0(IMX31KZM, 1);
    unsigned int ram_size;
    unsigned int alias_offset;
    unsigned int i;

    if (kzm_hx50v_meno && (!kzm_hx50v_onenand || !kzm_hx50v_timer_gic)) {
        error_report("hx50v-meno requires hx50v-onenand and hx50v-timer-gic");
        exit(EXIT_FAILURE);
    }

    object_initialize_child(OBJECT(machine), "soc", &s->soc, TYPE_FSL_IMX31);

    qdev_realize(DEVICE(&s->soc), NULL, &error_fatal);

    if (kzm_gpe_lifecycle &&
        (!kzm_hx50v_timer_gic || !kzm_hx50v_gshark_cfifo_synth4 ||
         !kzm_hx50v_gshark_cfifo_drain)) {
        error_report("GPE lifecycle requires synthetic FIFO, drain and GIC");
        exit(1);
    }
    if (kzm_hx50v_timer_gic) {
        DeviceState *gic = qdev_new(TYPE_ARM_GIC);
        DeviceState *irq_or = qdev_new(TYPE_OR_IRQ);
        SysBusDevice *gic_bus = SYS_BUS_DEVICE(gic);
        qdev_prop_set_uint32(gic, "num-cpu", 1);
        qdev_prop_set_uint32(gic, "num-irq", 256);
        qdev_prop_set_uint32(gic, "revision", 0);
        sysbus_realize_and_unref(gic_bus, &error_fatal);
        sysbus_mmio_map(gic_bus, 0, 0xf8001000);
        sysbus_mmio_map(gic_bus, 1, 0xf8000100);
        qdev_prop_set_uint16(irq_or, "num-lines", 2);
        qdev_realize_and_unref(irq_or, NULL, &error_fatal);
        qdev_connect_gpio_out(irq_or, 0,
            qdev_get_gpio_in(DEVICE(&s->soc.cpu), ARM_CPU_IRQ));
        sysbus_connect_irq(SYS_BUS_DEVICE(&s->soc.avic), 0,
                           qdev_get_gpio_in(irq_or, 0));
        sysbus_connect_irq(gic_bus, 0, qdev_get_gpio_in(irq_or, 1));
        if (kzm_gpe_lifecycle) {
            s->cfifo.completion_irq = qdev_get_gpio_in(gic, 64 - 32);
        }

        /*
         * The regular initial machine reset happens after kzm_init and
         * discards device-construction time writes. Seed on the first
         * Sony timer access (boot.S pre-setup_arch) so that the QEMU
         * reset has actually completed. Strictly host diagnostic.
         */

        if (kzm_hx50v_meno) {
            s->meno.irq = qdev_get_gpio_in(gic, HX50V_MENO_IRQ - 32);
            s->meno.ram_size = machine->ram_size;
            s->meno.timer = timer_new_ns(QEMU_CLOCK_VIRTUAL,
                                         hx50v_meno_complete, &s->meno);
            memory_region_init(&s->meno.window, NULL, "hx50v-meno",
                               MENO_WINDOW_SIZE);
            memory_region_init_io(&s->meno.mmio, NULL, &hx50v_meno_ops,
                                  &s->meno, "hx50v-meno-mmio", MENO_FWRAM_START);
            memory_region_add_subregion(&s->meno.window, 0, &s->meno.mmio);
            /* Firmware and queue configuration share reset-retained RAM. */
            memory_region_init_ram_flags_nomigrate(&s->meno.fwram, NULL,
                                                   "hx50v-meno-fwram",
                                                   MENO_WINDOW_SIZE - MENO_FWRAM_START,
                                                   0, &error_fatal);
            memory_region_add_subregion(&s->meno.window, MENO_FWRAM_START,
                                        &s->meno.fwram);
            memory_region_add_subregion(get_system_memory(), 0xf2002000,
                                        &s->meno.window);
            qemu_register_reset(hx50v_meno_reset, &s->meno);

            s->fsp_dmac.board = &s->meno;
            s->fsp_dmac.irq = qdev_get_gpio_in(gic, 176 - 32);
            s->fsp_dmac.timer = timer_new_ns(QEMU_CLOCK_VIRTUAL,
                                            hx50v_fsp_dmac_complete,
                                            &s->fsp_dmac);
            memory_region_init_io(&s->fsp_dmac.mmio, NULL, &hx50v_fsp_dmac_ops,
                                  &s->fsp_dmac, "hx50v-fsp-dmac", 0x1000);
            memory_region_add_subregion(get_system_memory(), 0xf2001000,
                                        &s->fsp_dmac.mmio);
            qemu_register_reset(hx50v_fsp_dmac_reset, &s->fsp_dmac);
        }

        s->timer.irq = qdev_get_gpio_in(gic, 163 - 32);
        s->timer.qt = timer_new_ns(QEMU_CLOCK_VIRTUAL, hx50v_timer_tick,
                                  &s->timer);
        memory_region_init_io(&s->timer.mr, NULL, &hx50v_timer_ops,
                              &s->timer, "hx50v-timer-source-backed", 0x40);
        memory_region_add_subregion(get_system_memory(), 0xf2008000,
                                    &s->timer.mr);
    }

    /* Check the amount of memory is compatible with the SOC */
    if (machine->ram_size > (FSL_IMX31_SDRAM0_SIZE + FSL_IMX31_SDRAM1_SIZE)) {
        char *sz = size_to_str(FSL_IMX31_SDRAM0_SIZE + FSL_IMX31_SDRAM1_SIZE);
        error_report("RAM size more than %s is not supported", sz);
        g_free(sz);
        exit(EXIT_FAILURE);
    }

    memory_region_add_subregion(get_system_memory(), FSL_IMX31_SDRAM0_ADDR,
                                machine->ram);

    if (kzm_hx50v_onenand) {
        kzm_hx50v_onenand_init();
    }

    if (kzm_hx50v_dfs) {
        hx50v_dfs_init(&s->dfs);
    }

    if (kzm_hx50v_usb_otg) {
        hx50v_usb_otg_init(&s->usb_otg);
    }

    if (kzm_hx50v_cpuid) {
        memory_region_init_io(&s->hx50v_miscctrl_mr, NULL,
                              &kzm_hx50v_miscctrl_ops, NULL,
                              "hx50v-miscctrl-source-backed-probe", 0x1000);
        memory_region_add_subregion(get_system_memory(), 0xf3060000,
                                    &s->hx50v_miscctrl_mr);
    }
    if (kzm_hx50v_gshark_cfifo_drain && !kzm_hx50v_gshark_cfifo_synth4) {
        error_report("HX50V synthetic drain requires hx50v-gshark-cfifo-synth4=on");
        exit(1);
    }
    if (kzm_gpe_lifecycle) {
        memory_region_init_io(&s->cfifo.intr_mmio, NULL, &gpe_lifecycle_ops,
                              &s->cfifo, "hx50v-gpe-model-only-lifecycle", 12);
        memory_region_add_subregion(get_system_memory(), HX50V_GPE_PA + 0xc,
                                    &s->cfifo.intr_mmio);
    }
    if (kzm_hx50v_gshark_cfifo_synth4) {
        if (kzm_hx50v_gshark_cfifo_drain) {
            s->cfifo.drain_timer = timer_new_ns(QEMU_CLOCK_VIRTUAL,
                                               hx50v_cfifo_drain_tick,
                                               &s->cfifo);
        }
        memory_region_init_io(&s->cfifo.mmio, NULL,
                              &hx50v_cfifo_synth_ops, &s->cfifo,
                              "hx50v-gshark-model-only-synthetic4",
                              HX50V_GPE_REGION_SIZE);
        memory_region_add_subregion(get_system_memory(), HX50V_GPE_PA,
                                    &s->cfifo.mmio);
        qemu_register_reset(hx50v_cfifo_synth_reset, &s->cfifo);
    }


    /* initialize the alias memory if any */
    for (i = 0, ram_size = machine->ram_size, alias_offset = 0;
         (i < 2) && ram_size; i++) {
        unsigned int size;
        static const struct {
            hwaddr addr;
            unsigned int size;
        } ram[2] = {
            { FSL_IMX31_SDRAM0_ADDR, FSL_IMX31_SDRAM0_SIZE },
            { FSL_IMX31_SDRAM1_ADDR, FSL_IMX31_SDRAM1_SIZE },
        };

        size = MIN(ram_size, ram[i].size);

        ram_size -= size;

        if (size < ram[i].size) {
            memory_region_init_alias(&s->ram_alias, NULL, "ram.alias",
                                     machine->ram,
                                     alias_offset, ram[i].size - size);
            memory_region_add_subregion(get_system_memory(),
                                        ram[i].addr + size, &s->ram_alias);
        }

        alias_offset += ram[i].size;
    }

    if (qemu_find_nic_info("lan9118", true, NULL)) {
        lan9118_init(KZM_LAN9118_ADDR,
                     qdev_get_gpio_in(DEVICE(&s->soc.avic), 52));
    }

    if (serial_hd(2)) { /* touchscreen */
        serial_mm_init(get_system_memory(), KZM_FPGA_ADDR+0x10, 0,
                       qdev_get_gpio_in(DEVICE(&s->soc.avic), 52),
                       14745600, serial_hd(2), DEVICE_NATIVE_ENDIAN);
    }

    kzm_binfo.ram_size = machine->ram_size;

    if (!qtest_enabled()) {
        arm_load_kernel(&s->soc.cpu, machine, &kzm_binfo);
    }
}

static void kzm_machine_init(MachineClass *mc)
{
    mc->desc = "ARM KZM Emulation Baseboard (ARM1136)";
    mc->init = kzm_init;
    mc->ignore_memory_transaction_failures = true;
    mc->default_ram_id = "kzm.ram";
    object_class_property_add_bool(OBJECT_CLASS(mc), "hx50v-cpuid",
                                   kzm_get_hx50v_cpuid,
                                   kzm_set_hx50v_cpuid);
    object_class_property_add_bool(OBJECT_CLASS(mc), "hx50v-ready",
                                   kzm_get_hx50v_ready,
                                   kzm_set_hx50v_ready);
    object_class_property_add_bool(OBJECT_CLASS(mc), "hx50v-timer-gic",
                                   kzm_get_hx50v_timer_gic,
                                   kzm_set_hx50v_timer_gic);
    object_class_property_add_bool(OBJECT_CLASS(mc), "hx50v-onenand",
                                   kzm_get_hx50v_onenand,
                                   kzm_set_hx50v_onenand);
    object_class_property_add_bool(OBJECT_CLASS(mc), "hx50v-meno",
                                   kzm_get_hx50v_meno, kzm_set_hx50v_meno);
    object_class_property_add_bool(OBJECT_CLASS(mc),
                                   "hx50v-gshark-cfifo-synth4",
                                   kzm_get_hx50v_gshark_cfifo_synth4,
                                   kzm_set_hx50v_gshark_cfifo_synth4);
    object_class_property_add_bool(OBJECT_CLASS(mc),
                                   "hx50v-gshark-cfifo-synth-drain",
                                   kzm_get_hx50v_gshark_cfifo_drain,
                                   kzm_set_hx50v_gshark_cfifo_drain);
    object_class_property_add_bool(OBJECT_CLASS(mc), "hx50v-gpe-lifecycle-synth",
                                   kzm_get_gpe_lifecycle, kzm_set_gpe_lifecycle);
    object_class_property_add_bool(OBJECT_CLASS(mc), "hx50v-dfs",
                                   kzm_get_hx50v_dfs, kzm_set_hx50v_dfs);
    object_class_property_add_bool(OBJECT_CLASS(mc), "hx50v-usb-otg",
                                   kzm_get_hx50v_usb_otg, kzm_set_hx50v_usb_otg);
    object_class_property_add_str(OBJECT_CLASS(mc), "hx50v-misc-ids",
                                  NULL, kzm_set_hx50v_misc_ids);  /* path, see above */
    object_class_property_add_bool(OBJECT_CLASS(mc), "hx50v-meno-trace",
                                   kzm_get_hx50v_meno_trace,
                                   kzm_set_hx50v_meno_trace);
}

DEFINE_MACHINE_ARM("kzm", kzm_machine_init)
