#!/usr/bin/env python3
"""Generate Figure 1: Discovery & Proof Architecture schematic (300 DPI)."""
from __future__ import annotations

import argparse
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches


NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GREEN = "#1E6B45"
GREEN_BG = "#EAF5EF"
TINT = "#EDF3F7"
PANEL = "#F2F4F6"
RULE = "#A6BCCB"
MUTED = "#4A5568"
INK = "#1A1A1A"


def draw_box(ax, x, y, w, h, title, body, header_fc, body_fc, border_ec):
    outer = mpatches.FancyBboxPatch(
        (x, y), w, h,
        boxstyle="round,pad=0.02,rounding_size=0.07",
        facecolor=body_fc, edgecolor=border_ec, linewidth=0.95, zorder=2,
    )
    ax.add_patch(outer)
    hh = 0.34
    hdr = mpatches.FancyBboxPatch(
        (x, y + h - hh), w, hh,
        boxstyle="round,pad=0.02,rounding_size=0.07",
        facecolor=header_fc, edgecolor=header_fc, linewidth=0.5, zorder=3,
    )
    ax.add_patch(hdr)
    ax.add_patch(mpatches.Rectangle(
        (x - 0.02, y + h - hh - 0.02), w + 0.04, 0.14,
        facecolor=header_fc, edgecolor="none", zorder=3,
    ))
    ax.text(x + w / 2, y + h - hh / 2, title, ha="center", va="center",
            color="white", fontsize=7.6, fontweight="bold", zorder=4)
    ax.text(x + w / 2, y + (h - hh) / 2, body, ha="center", va="center",
            color=INK, fontsize=7.2, linespacing=1.32, zorder=4)


def main() -> int:
    parser = argparse.ArgumentParser(description="Build Discovery & Proof Architecture schematic.")
    parser.add_argument("-o", "--outfile", default="figures/discovery_architecture.png",
                        help="Output PNG path")
    args = parser.parse_args()

    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica"],
    })

    width, height = 7.10, 1.45
    fig, ax = plt.subplots(figsize=(width, height), dpi=300, facecolor="white")
    ax.set_xlim(0, 10.6)
    # Same inches per data unit as the 2.13 in version; only padding is cut.
    ax.set_ylim(0.66, 3.01)
    ax.axis("off")

    draw_box(ax, 0.15, 1.42, 3.12, 1.50, "Above the last exception",
             "Set N = LB(c, k).\nReflect about (N + 1)/2.\nThe bridge puts the forcing\ninterval inside [1, N].",
             NAVY, TINT, NAVY)
    draw_box(ax, 3.72, 1.42, 3.12, 1.50, "At the last exception",
             "Set L = LB(c*, k).\nOn [1, L], the reflection gives b = k.\nThe explicit colouring survives\non all L points.",
             GREEN, GREEN_BG, GREEN)
    draw_box(ax, 7.27, 1.42, 3.12, 1.50, "One more point",
             "Keep c = c* and take M = L + 1.\nNow the reflection gives b = 2.\nThe small-b theorem forces\na solution on [1, M].",
             NAVY, TINT, NAVY)
    for x, label in ((1.71, "R(c, k) = LB(c, k)"),
                     (5.28, "R(c*, k) > L"),
                     (8.83, "R(c*, k) = L + 1")):
        ax.annotate("", xy=(x, 1.07), xytext=(x, 1.40),
                    arrowprops=dict(arrowstyle="-|>", color=DARK_NAVY, lw=1.1))
        ax.text(x, 0.76, label, ha="center", fontsize=9, color=DARK_NAVY, fontweight="bold")
    fig.subplots_adjust(left=0.005, right=0.995, top=0.99, bottom=0.01)
    out = Path(args.outfile)
    out.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out, dpi=300, facecolor="white")
    plt.close(fig)

    print(f"wrote {out}: {width:.2f}x{height:.2f}in @ 300 DPI")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
