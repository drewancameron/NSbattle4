"""Rebuild the report figures from the published CSV summaries."""
import csv
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

HERE = Path(__file__).parent
SPLIT = HERE.parent/"research"/"particle-landscape"
INK, BLUE, ORANGE, GREEN = "#183049", "#235ba7", "#ba490e", "#008273"
plt.rcParams.update({"font.size": 10, "text.color": INK, "axes.labelcolor": INK,
                     "axes.spines.top": False, "axes.spines.right": False,
                     "axes.edgecolor": "#97a6b1", "ytick.color": INK, "xtick.color": INK,
                     "svg.fonttype": "none", "svg.hashsalt": "g4"})


def save_svg(fig, path):
    fig.savefig(path, metadata={"Date": None})
    plt.close(fig)
    # Matplotlib leaves trailing spaces on multiline SVG path coordinates.
    lines = path.read_text(encoding="utf-8").splitlines()
    path.write_text("".join(line.rstrip() + "\n" for line in lines), encoding="utf-8")


def mirror():
    with (SPLIT/"split_summary.csv").open() as stream:
        data = [r for r in csv.DictReader(stream) if r["field"] == "total" and r["model"] == "mirror"]
    fig, ax = plt.subplots(figsize=(8, 3.8), layout="constrained")
    ax.axhline(0, color="#93a1ae", lw=1)
    ax.set_axisbelow(True)
    ax.grid(axis="y", color="#e3eaf2")
    ax.axvspan(3.58, 4.35, color="#edf3f8")
    ax.text(4, .48, "Held out", ha="center", fontsize=9)
    for level, label, color, marker, shift in [(math.log(2), "log 2", BLUE, "o", 0.),
                                              (.625, "0.625", ORANGE, "s", -.055),
                                              (.4, "0.400", GREEN, "^", .055)]:
        cell = [r for r in data if float(r["t"]) == level]
        ns = np.array([int(r["N"]) for r in cell])
        ax.errorbar(np.arange(len(ns))+shift, [float(r["scaled_floor"]) for r in cell],
                    yerr=[1.96*math.sqrt(int(r["N"]))*float(r["mcse"]) for r in cell],
                    color=color, marker=marker, capsize=3, markersize=5, lw=1.5, label=label)
    ax.set(xticks=range(len(ns)), xticklabels=[f"{n:,}" for n in ns], xlim=(-.35,4.35),
           ylim=(-.15,.9), xlabel="Live population N", ylabel="√N × mean difference")
    ax.set_title("Mirror split counts at three terminal levels", loc="left", weight="bold", pad=12)
    ax.legend(loc="center", ncols=3, frameon=False)
    save_svg(fig, SPLIT/"split_rates.svg")


def window():
    with (SPLIT/"split_window_summary.csv").open() as stream:
        rows = [r for r in csv.DictReader(stream) if r["field"] == "total"]
    fig, axes = plt.subplots(1, 2, figsize=(10, 3.7), layout="constrained")
    for ax, key, title in zip(axes, ("paired", "residual"),
                              ("Paired change from x = 4", "After the clearance correction")):
        ax.set_title(title, weight="bold", loc="left", pad=10, fontsize=11)
        ax.set_axisbelow(True)
        ax.grid(axis="y", color="#e3eaf2")
        ax.axhline(0, color="#93a1ae", lw=1)
        ax.set(xlabel="Distance x below log 2 in units of 1/√N", xticks=range(5),
               xlim=(-.18, 4.18), ylabel="√N × difference")
        for n, color, marker, offset in [(16384, BLUE, "o", -.035), (65536, ORANGE, "s", .035)]:
            cell = [r for r in rows if int(r["N"]) == n]
            x = np.array([float(r["x"]) for r in cell])
            if n == 65536 and key == "paired":
                ax.plot(x, [float(r["predicted_paired"]) for r in cell],
                        color=INK, lw=1, label="Gaussian prediction")
            ax.errorbar(x+offset, [float(r[key]) for r in cell],
                        yerr=[1.96*float(r[key+"_se"]) for r in cell], color=color,
                        fmt=marker, markersize=4, capsize=2, label=f"N = {n:,}")
    axes[0].legend(frameon=False, loc="upper right", fontsize=9)
    save_svg(fig, SPLIT/"split_window.svg")


def posterior():
    with (HERE/"genealogy_calibration.csv").open() as stream:
        rows = [r for r in csv.DictReader(stream) if r["scenario"] == "base" and
                r["endpoint"] == "strict" and r["contrast"] == "sin_minus_cos"]
    fig, axes = plt.subplots(1,2,figsize=(9,4.4),layout="constrained",sharey=True)
    y = np.arange(len(rows))
    axes[0].set_yticks(y,[f"{r['model']}    {r['H']}    {int(r['N']):>3}" for r in rows],
                       family="monospace", fontsize=9)
    axes[0].invert_yaxis()
    for ax in axes:
        for start in (2.5,8.5):
            ax.axhspan(start,start+3,color="#edf3f8")
        ax.tick_params(axis="y", length=0)
        ax.grid(axis="x",color="#dfe7ef")
    axes[0].axvline(0,color=INK, lw=1)
    axes[0].errorbar([100*float(r["paired_coverage_diff"]) for r in rows], y,
                     xerr=[196*float(r["paired_mcse"]) for r in rows],
                     fmt="o", capsize=2.5, color=BLUE, markersize=4)
    axes[0].set_xlabel("G3 minus anchor coverage (percentage points)", fontsize=9)
    axes[0].set_title("Paired difference with 95% MC intervals", fontsize=10, weight="bold",pad=12)
    axes[1].axvline(1,color=INK,lw=1)
    for key,label,color,marker in (("g3","G3",BLUE,"o"),("other","Anchors",ORANGE,"s")):
        axes[1].plot([float(r[key+"_ratio"]) for r in rows], y, marker=marker, lw=0,
                     color=color, markersize=5,label=label)
    axes[1].set_title("Mean fit / empirical variance",fontsize=10, weight="bold",pad=12)
    axes[1].legend(loc="upper right", frameon=False)
    axes[1].set_xlabel("Variance ratio", fontsize=9)
    fig.suptitle("Sine minus cosine at the strict stop     ·     Rows show model, H and N", weight="bold")
    save_svg(fig, HERE/"genealogy_calibration.svg")


if __name__ == "__main__":
    mirror()
    window()
    posterior()
