"""Shared plotting style for the figures of the paper."""
import logging
import os

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

DEEP, SEA, RUST, GREY = "#143955", "#006862", "#994517", "#8a8a8a"
WIDTH = 6.3  # inches; the text width of the paper is 6.5in

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["cmr10"],
    "mathtext.fontset": "cm",
    "axes.formatter.use_mathtext": True,
    "axes.unicode_minus": False,
    "font.size": 9,
    "axes.labelsize": 9,
    "legend.fontsize": 8,
    "xtick.labelsize": 8,
    "ytick.labelsize": 8,
    "axes.linewidth": 0.6,
    "xtick.major.width": 0.6,
    "ytick.major.width": 0.6,
    "lines.linewidth": 1.4,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "legend.frameon": False,
    "savefig.bbox": "tight",
    "savefig.pad_inches": 0.02,
    "pdf.fonttype": 42,
})


# fontTools warns about the fixed time stamp used for reproducible output.
logging.getLogger("fontTools").setLevel(logging.ERROR)


def save(fig, name):
    """Write figures/<name>.pdf without a time stamp, so reruns give equal bytes."""
    os.environ.setdefault("SOURCE_DATE_EPOCH", "1796328000")
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), name + ".pdf")
    fig.savefig(path, metadata={"CreationDate": None, "ModDate": None,
                                "Producer": None, "Creator": None})
    plt.close(fig)
    return path
