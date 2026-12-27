"""Generate the SVG figures used in the READMEs.

Run from anywhere:  python3 docs/figures/make_figures.py
Writes slab.svg, limits.svg and lean_closure.svg next to this script.
Only the standard library is needed. lean_closure.svg is computed from the
import graph of lean/SlabHeat3D, so it must be regenerated when that changes.
"""
import glob
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
FONT = "font-family='Helvetica, Arial, sans-serif'"
INK, MUTED, GRID = "#1f2328", "#57606a", "#d0d7de"
HOT, COLD, ACCENT = "#d1495b", "#2e86ab", "#3a7d44"


def svg(w, h, body):
    return (f"<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 {w} {h}' "
            f"width='{w}' height='{h}' {FONT}>\n"
            f"<rect width='{w}' height='{h}' fill='white'/>\n{body}\n</svg>\n")


def text(x, y, s, size=14, anchor="start", color=INK, weight="normal", style=""):
    return (f"<text x='{x:.1f}' y='{y:.1f}' font-size='{size}' text-anchor='{anchor}' "
            f"fill='{color}' font-weight='{weight}' {style}>{s}</text>")


def sub(s):
    return f"<tspan baseline-shift='sub' font-size='75%'>{s}</tspan>"


def arrow_defs():
    return ("<defs><marker id='ah' viewBox='0 0 10 10' refX='9' refY='5' markerWidth='7' "
            "markerHeight='7' orient='auto-start-reverse'><path d='M0,0 L10,5 L0,10 z' "
            f"fill='{MUTED}'/></marker></defs>")


# ---------------------------------------------------------------- slab.svg
def slab():
    u, ox, oy = 52, 175, 345
    kx, ky = 0.50, 0.38
    nx, ny, nz = 10, 4, 4

    def P(x, y, z):
        return ox + x * u + z * u * kx, oy - y * u - z * u * ky

    def poly(pts, fill, opacity, stroke=INK, dash=""):
        d = " ".join(f"{a:.1f},{b:.1f}" for a, b in (P(*p) for p in pts))
        da = f" stroke-dasharray='{dash}'" if dash else ""
        return (f"<polygon points='{d}' fill='{fill}' fill-opacity='{opacity}' "
                f"stroke='{stroke}' stroke-width='1.2'{da}/>")

    def line(p, q, color=GRID, width=1, dash=""):
        (a, b), (c, d) = P(*p), P(*q)
        da = f" stroke-dasharray='{dash}'" if dash else ""
        return (f"<line x1='{a:.1f}' y1='{b:.1f}' x2='{c:.1f}' y2='{d:.1f}' "
                f"stroke='{color}' stroke-width='{width}'{da}/>")

    out = [arrow_defs()]
    # hidden edges of the box
    for p, q in [((0, 0, 0), (0, 0, nz)), ((0, 0, nz), (nx, 0, nz)), ((0, 0, nz), (0, ny, nz))]:
        out.append(line(p, q, MUTED, 1, "4 4"))
    # bath faces (translucent so that the far one shows)
    out.append(poly([(0, 0, 0), (0, ny, 0), (0, ny, nz), (0, 0, nz)], HOT, 0.30, HOT))
    out.append(poly([(nx, 0, 0), (nx, ny, 0), (nx, ny, nz), (nx, 0, nz)], COLD, 0.30, COLD))
    # lattice on the front face
    for x in range(nx + 1):
        out.append(line((x, 0, 0), (x, ny, 0)))
    for y in range(ny + 1):
        out.append(line((0, y, 0), (nx, y, 0)))
    for x in range(nx + 1):
        out.append(line((x, ny, 0), (x, ny, nz)))
    for z in range(nz + 1):
        out.append(line((0, ny, z), (nx, ny, z)))
    for y in range(ny + 1):
        out.append(line((nx, y, 0), (nx, y, nz)))
    for z in range(nz + 1):
        out.append(line((nx, 0, z), (nx, ny, z)))
    for x in range(nx + 1):
        for y in range(ny + 1):
            a, b = P(x, y, 0)
            c = HOT if x == 0 else COLD if x == nx else INK
            out.append(f"<circle cx='{a:.1f}' cy='{b:.1f}' r='3.2' fill='{c}'/>")
    # measuring plane between layers j and j+1
    xj = 6.5
    out.append(poly([(xj, 0, 0), (xj, ny, 0), (xj, ny, nz), (xj, 0, nz)], ACCENT, 0.22, ACCENT, "5 3"))
    # visible box edges
    for p, q in [((0, 0, 0), (nx, 0, 0)), ((0, ny, 0), (nx, ny, 0)), ((0, 0, 0), (0, ny, 0)),
                 ((nx, 0, 0), (nx, ny, 0)), ((0, ny, 0), (0, ny, nz)), ((nx, ny, 0), (nx, ny, nz)),
                 ((nx, 0, 0), (nx, 0, nz)), ((0, ny, nz), (nx, ny, nz)), ((nx, 0, nz), (nx, ny, nz))]:
        out.append(line(p, q, INK, 1.4))
    # labels
    a, b = P(0, ny / 2, 0)
    out.append(text(a - 18, b - 10, "bath", 14, "end", HOT, "bold"))
    out.append(text(a - 18, b + 9, "temperature 1 + d/2", 13, "end", HOT))
    out.append(text(a - 18, b + 27, "(Langevin, left face)", 12, "end", MUTED))
    a, b = P(nx, ny / 2, nz)
    out.append(text(a + 16, b - 10, "bath", 14, "start", COLD, "bold"))
    out.append(text(a + 16, b + 9, "temperature 1 − d/2", 13, "start", COLD))
    out.append(text(a + 16, b + 27, "(Langevin, right face)", 12, "start", MUTED))
    (a, b), (c, d) = P(0, -0.55, 0), P(nx, -0.55, 0)
    out.append(f"<line x1='{a}' y1='{b}' x2='{c}' y2='{d}' stroke='{MUTED}' stroke-width='1.2' "
               "marker-start='url(#ah)' marker-end='url(#ah)'/>")
    out.append(text((a + c) / 2, b + 20, "n bonds in the normal direction", 13, "middle", MUTED))
    (a, b), (c, d) = P(nx + 0.35, 0, 0), P(nx + 0.35, 0, nz)
    out.append(f"<line x1='{a}' y1='{b}' x2='{c}' y2='{d}' stroke='{MUTED}' stroke-width='1.2' "
               "marker-start='url(#ah)' marker-end='url(#ah)'/>")
    out.append(text(c + 8, d + 30, "M × M sites per layer,", 12, "start", MUTED))
    out.append(text(c + 8, d + 46, "periodic, M of order n", 12, "start", MUTED))
    a, b = P(xj, ny, nz)
    out.append(text(a, b - 20, "section Y" + sub("j") + ": heat that crossed this plane", 13, "middle", ACCENT, "bold"))
    out.append(f"<line x1='{a:.1f}' y1='{b - 14:.1f}' x2='{a:.1f}' y2='{b - 3:.1f}' stroke='{ACCENT}' stroke-width='1.2'/>")
    out.append(text(480, 438, "Bulk: Hamilton's equations, on-site potential q²/2 + εq⁴/4, unit springs; no noise inside",
                    14, "middle", INK))
    return svg(1000, 455, "\n".join(out))


# ---------------------------------------------------------------- limits.svg
def limits():
    out = [arrow_defs()]
    x0, x1, y = 70, 830, 150
    out.append(f"<line x1='{x0}' y1='{y}' x2='{x1}' y2='{y}' stroke='{INK}' stroke-width='1.5' marker-end='url(#ah)'/>")
    out.append(text(x1, y + 40, "observation time t (logarithmic)", 13, "end", MUTED))
    ticks = [(110, "1"), (250, "n"), (360, "a" + sub("n") + "·n"), (470, "n log n"),
             (590, "n·exp((log n)" + "<tspan baseline-shift='super' font-size='70%'>β</tspan>)")]
    for x, lab in ticks:
        out.append(f"<line x1='{x}' y1='{y - 6}' x2='{x}' y2='{y + 6}' stroke='{INK}' stroke-width='1.3'/>")
        out.append(text(x, y + 24, lab, 13, "middle"))
    # growing-record window
    out.append(f"<rect x='360' y='{y - 46}' width='230' height='40' fill='{ACCENT}' fill-opacity='0.16' stroke='{ACCENT}'/>")
    out.append(text(475, y - 30, "window of Theorem 2.1", 13, "middle", ACCENT, "bold"))
    out.append(text(475, y - 13, "t = ns, a" + sub("n") + " ≤ s ≤ exp((log n)" +
                    "<tspan baseline-shift='super' font-size='70%'>β</tspan>)", 12, "middle", ACCENT))
    out.append(f"<circle cx='470' cy='{y}' r='4.5' fill='{ACCENT}'/>")
    # transit / kinetic time
    out.append(text(250, y - 58, "one transit ≈ n;", 12, "middle", MUTED))
    out.append(text(250, y - 42, "collision time ε" + "<tspan baseline-shift='super' font-size='70%'>−2</tspan>"
                    + " ≈ n/ℓ", 12, "middle", MUTED))
    out.append(f"<line x1='250' y1='{y - 36}' x2='250' y2='{y - 8}' stroke='{MUTED}' stroke-dasharray='3 3'/>")
    # infinite time
    out.append(f"<rect x='690' y='{y - 46}' width='130' height='40' fill='#eaeef2' stroke='{MUTED}' stroke-dasharray='4 3'/>")
    out.append(text(755, y - 30, "t → ∞ on each slab", 12, "middle", MUTED, "bold"))
    out.append(text(755, y - 13, "open (Section 7)", 12, "middle", MUTED))
    # order of limits
    yy = 245
    boxes = [("1. d → 0", "linear response, at fixed n and t"),
             ("2. n → ∞, nε² → ℓ", "uniformly over the window"),
             ("3. ℓ → ∞", "ℓ G" + sub("ℓ") + " → K ∈ (0, ∞)")]
    xs = [70, 330, 590]
    for (h, s), x in zip(boxes, xs):
        out.append(f"<rect x='{x}' y='{yy}' width='230' height='54' rx='6' fill='#f6f8fa' stroke='{GRID}'/>")
        out.append(text(x + 115, yy + 22, h, 14, "middle", INK, "bold"))
        out.append(text(x + 115, yy + 42, s, 12, "middle", MUTED))
    for x in (300, 560):
        out.append(f"<line x1='{x}' y1='{yy + 27}' x2='{x + 30}' y2='{yy + 27}' stroke='{MUTED}' "
                   "stroke-width='1.4' marker-end='url(#ah)'/>")
    out.append(text(450, 30, "Which times and which order of limits the theorem covers", 15, "middle", INK, "bold"))
    out.append(text(450, 225, "Order of limits", 13, "middle", MUTED))
    return svg(900, 320, "\n".join(out))


# ---------------------------------------------------------------- lean_closure.svg
STEPS = [
    ("Model, bath heat, section storage", "Lemma 3.1, Prop. 3.2",
     ["BathNoise", "FaceHeat", "PhysicalHeatResponse", "UniformPlaneResponse"]),
    ("Crossing response", "Appendix A, r25_233", ["Crossing233"]),
    ("Kinetic limit and slab coefficient", "Prop. 4.2, Sections 5–6",
     ["M6Bridge", "M6Width", "M6Width259", "M6Primal", "M7Assembly", "M7Thick", "M7Cell",
      "M7Unique", "NullSpan", "CollisionPSD", "RegularResonance"]),
    ("Growing-degree estimate", "Prop. 4.1, Appendices B–J", ["M4WeakFinal"]),
    ("Theorem 2.1 and Corollary 2.3", "MainTheorem.lean", ["MainTheorem"]),
]


def lean_closure():
    src = os.path.join(REPO, "lean", "SlabHeat3D")
    imports, lines = {}, {}
    for f in glob.glob(os.path.join(src, "**", "*.lean"), recursive=True):
        mod = os.path.relpath(f, src)[:-5].replace(os.sep, ".")
        s = open(f, encoding="utf-8").read()
        imports[mod] = re.findall(r"^import SlabHeat3D\.([\w.]+)", s, re.M)
        lines[mod] = s.count("\n") + 1

    def closure(mods):
        seen, stack = set(), list(mods)
        while stack:
            m = stack.pop()
            if m in seen or m not in imports:
                continue
            seen.add(m)
            stack += imports[m]
        return seen

    rows = []
    for name, ref, mods in STEPS:
        c = closure(mods)
        rows.append((name, ref, len(c), sum(lines[m] for m in c)))
    top = max(r[3] for r in rows)
    x0, w, y0, h = 330, 420, 70, 46
    out = [text(450, 30, "Size of the Lean proof behind each step", 15, "middle", INK, "bold"),
           text(450, 50, "files imported, directly or indirectly, by the step's final theorem "
                "(lines include comments)", 12, "middle", MUTED)]
    for i, (name, ref, nf, nl) in enumerate(rows):
        y = y0 + i * h
        bw = w * nl / top
        out.append(text(x0 - 12, y + 18, name, 13, "end", INK, "bold"))
        out.append(text(x0 - 12, y + 34, ref, 12, "end", MUTED))
        color = ACCENT if i == len(rows) - 1 else COLD
        out.append(f"<rect x='{x0}' y='{y + 6}' width='{bw:.1f}' height='26' fill='{color}' fill-opacity='0.85'/>")
        out.append(text(x0 + bw + 8, y + 24, f"{nl / 1000:.0f}k lines, {nf:,} files", 12, "start", INK))
    out.append(text(450, y0 + len(rows) * h + 22,
                    "The steps share most of their foundations, so the bars overlap rather than add up.",
                    12, "middle", MUTED))
    return svg(900, y0 + len(rows) * h + 40, "\n".join(out)), rows


if __name__ == "__main__":
    for name, content in [("slab.svg", slab()), ("limits.svg", limits())]:
        open(os.path.join(HERE, name), "w", encoding="utf-8").write(content)
    content, rows = lean_closure()
    open(os.path.join(HERE, "lean_closure.svg"), "w", encoding="utf-8").write(content)
    for r in rows:
        print(r)
