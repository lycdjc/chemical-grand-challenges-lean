"""Plot the two worked examples in docs/electronic-models.md."""

import math
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import font_manager


def dimer_cost(q):
    """Equal occupations, t = 1, U = 4."""
    return 4 * q - 4 * math.sqrt(q * (1 - q))


def hydride_temperature(ratio):
    """Original Allen–Dynes interpolation with the quoted 250 GPa inputs."""
    coupling, repulsion, log_frequency = 2.89, 0.10, 1075
    s = coupling / (2.46 * (1 + 3.8 * repulsion))
    f1 = (1 + s ** 1.5) ** (1 / 3)
    scale2 = 1.82 * (1 + 6.3 * repulsion) * ratio
    f2 = 1 + (ratio - 1) * coupling**2 / (coupling**2 + scale2**2)
    exponent = 1.04 * (1 + coupling) / (coupling - repulsion * (1 + 0.62 * coupling))
    return f1 * f2 * log_frequency / 1.2 * math.exp(-exponent)


def main():
    fonts = {font.name for font in font_manager.fontManager.ttflist}
    for family in ("Microsoft YaHei", "Noto Sans CJK SC", "PingFang SC", "WenQuanYi Micro Hei"):
        if family in fonts:
            plt.rcParams["font.family"] = family
            break
    plt.rcParams.update({"font.size": 11, "axes.unicode_minus": False})
    fig, (dimer, hydride) = plt.subplots(1, 2, figsize=(11.8, 4.4), layout="constrained")
    teal, rust, grey = "#176771", "#a74321", "#57636b"
    for ax in (dimer, hydride):
        ax.spines[["top", "right"]].set_visible(False)
        ax.spines[["bottom", "left"]].set_color("#8b9799")
        ax.grid(axis="y", color="#dce3e5", linewidth=0.8)
        ax.set_axisbelow(True)

    q_values = [i / 500 for i in range(501)]
    dimer.plot(q_values, [dimer_cost(q) for q in q_values], color=teal, lw=2.5)
    q_min = (1 - 1 / math.sqrt(2)) / 2
    for q, label, offset, color in [
        (q_min, "关联态  −0.828", (0, 20), teal),
        (0.5, "成键单轨道  0", (8, -15), rust),
    ]:
        dimer.scatter(q, dimer_cost(q), color=color, zorder=3)
        dimer.annotate(label, (q, dimer_cost(q)), xytext=offset, textcoords="offset points",
                       fontsize=10, color=color)
    dimer.set(xlabel="双占据概率  q", ylabel="能量（以跃迁能量 t 为单位）",
              xlim=(0, 1), ylim=(-1.15, 4.35))
    dimer.set_title("相同的平均密度，不同的二电子能量", loc="left", fontweight="bold", pad=12)

    ratios = [1 + i / 100 for i in range(401)]
    hydride.plot(ratios, [hydride_temperature(r) for r in ratios], color=teal, lw=2.5,
                 label="原版 Allen–Dynes 公式")
    hydride.axhline(279, color=grey, linestyle=":", lw=1.6, label="严格上界 279 K")
    hydride.axhline(298.15, color=rust, linestyle="--", lw=1.6, label="25 °C")
    hydride.set(xlabel="声子均方根频率 / 对数平均频率", ylabel="转变温度（K）",
                xlim=(1, 5), ylim=(225, 305), yticks=[230, 250, 270, 290, 300])
    hydride.set_title("镧钪氢化物在 250 GPa 的模型温度", loc="left", fontweight="bold", pad=12)
    hydride.legend(frameon=False, loc="lower right", fontsize=9)
    output = Path(__file__).resolve().parents[1] / "docs" / "electronic-models.png"
    fig.savefig(output, dpi=160, facecolor="white")
    plt.close(fig)


if __name__ == "__main__":
    main()
