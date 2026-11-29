"""Reconstruct Bloom's two profiles from exact-model scans, with optional plotting."""

import argparse
import cmath
import math
from pathlib import Path


A = (0, 1, 4, 10, 12, 17)
B = (0, 1, 8, 11, 13, 17)


def intensity(sites, phase, reference=0):
    amplitude = sum(cmath.exp(1j * phase * x) for x in sites)
    return abs(amplitude + reference) ** 2


def recover_from_scans(base, tagged):
    """Inverse cosine transform for the N midpoint angles (m+1/2) pi/N."""
    n = len(base)
    if n == 0 or len(tagged) != n:
        raise ValueError("Both scans must have the same positive length.")
    phases = [math.pi * (m + 0.5) / n for m in range(n)]
    real_parts = [(b - a - 1) / 2 for a, b in zip(base, tagged)]
    return [
        (1 if j == 0 else 2) / n
        * sum(y * math.cos(j * phase) for phase, y in zip(phases, real_parts))
        for j in range(n)
    ]


def demonstrate():
    degree = 17
    count = degree + 1
    phases = [math.pi * (m + 0.5) / count for m in range(count)]
    for name, sites in (("A", A), ("B", B)):
        base = [intensity(sites, phase) for phase in phases]
        tagged = [intensity(sites, phase, reference=1) for phase in phases]
        weights = recover_from_scans(base, tagged)
        error = max(abs(w - int(j in sites)) for j, w in enumerate(weights))
        recovered = [j for j, w in enumerate(weights) if w > 0.5]
        print(f"{name}  sites = {recovered}  max coefficient error = {error:.2e}")
        assert error < 1e-10


def plot(destination):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib import font_manager

    fonts = {font.name for font in font_manager.fontManager.ttflist}
    for family in ("Microsoft YaHei", "Noto Sans CJK SC", "PingFang SC", "WenQuanYi Micro Hei"):
        if family in fonts:
            plt.rcParams["font.family"] = family
            break
    plt.rcParams.update({"font.size": 10, "axes.unicode_minus": False})
    colors = ("#10656a", "#ad4e24")
    ink = "#223636"
    figure = plt.figure(figsize=(10.8, 6.2), facecolor="white")
    grid = figure.add_gridspec(2, 2, height_ratios=(0.8, 1.4), left=0.09, right=0.965,
                               bottom=0.12, top=0.93, wspace=0.24, hspace=0.56)
    sites_ax = figure.add_subplot(grid[0, :])
    sites_ax.set_title("六个散射点的两种排布", loc="left", color=ink, weight="bold", fontsize=14)
    for sites, label, y, color in [(A, "A", 1, colors[0]), (B, "B", 0, colors[1])]:
        sites_ax.hlines(y, 0, 17, color="#c2cdcb", linewidth=1.1)
        sites_ax.scatter(sites, [y] * len(sites), s=54, color=color, zorder=3)
        sites_ax.text(-0.55, y, label, va="center", ha="right", color=color, weight="bold")
        for x in sites:
            sites_ax.annotate(str(x), (x, y), xytext=(0, 9), textcoords="offset points",
                              ha="center", color=ink, fontsize=9)
    sites_ax.set(xlim=(-1, 17.6), ylim=(-0.33, 1.6))
    sites_ax.axis("off")

    phases = [math.pi * i / 900 for i in range(901)]
    ticks = [0, math.pi / 4, math.pi / 2, 3 * math.pi / 4, math.pi]
    for column, (ref, title) in enumerate([(0, "原始强度 · 两条曲线重合"),
                                           (1, "原点加入参考后 · 曲线分开")]):
        ax = figure.add_subplot(grid[1, column])
        for sites, label, color, style in [(A, "A", colors[0], "-"), (B, "B", colors[1], "--")]:
            values = [intensity(sites, phase, ref) for phase in phases]
            ax.plot(phases, values, color=color, linestyle=style, linewidth=2.15, label=label)
        ax.set_title(title, loc="left", color=ink, fontsize=12, weight="bold", pad=9)
        ax.set(xlim=(0, math.pi), ylim=(0, 51), xlabel="相邻格点的相位差（弧度）")
        if column == 0:
            ax.set_ylabel("衍射强度（同一标度）")
        ax.set_xticks(ticks, ["0", "π/4", "π/2", "3π/4", "π"])
        ax.set_yticks([0, 10, 20, 30, 40, 50])
        ax.grid(axis="y", color="#dde5e3", linewidth=0.8)
        ax.spines[["top", "right"]].set_visible(False)
        ax.spines[["left", "bottom"]].set_color("#9aaca8")
        ax.legend(loc="upper right", frameon=False, ncol=2)
    destination.parent.mkdir(parents=True, exist_ok=True)
    figure.savefig(destination, dpi=170, facecolor="white")
    plt.close(figure)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plot", type=Path, help="Save the optional illustration (Matplotlib).")
    args = parser.parse_args()
    demonstrate()
    if args.plot:
        plot(args.plot)
