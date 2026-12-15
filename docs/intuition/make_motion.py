"""Plot the rank-one perturbation from Petkov, Hexagon 2612.01739v1, Theorem 3E.

Run python make_motion.py with Python 3 and Pillow. No network access needed.
"""

from math import cos, tau
from functools import lru_cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

HERE = Path(__file__).resolve().parent
SCALE = 2
W, H = 840, 420
BG, INK, SOFT, RULE = "#0B192B", "#FFF4DE", "#B6C7D9", "#2B435A"
MINT, GOLD, CORAL = "#51E2CD", "#FFC85C", "#FF8979"


@lru_cache(None)
def font(size, style):
    files = {
        "regular": ("segoeui.ttf", "DejaVuSans.ttf"),
        "bold": ("segoeuib.ttf", "DejaVuSans-Bold.ttf"),
        "mono": ("consola.ttf", "DejaVuSansMono.ttf"),
    }
    for name in files[style]:
        try:
            return ImageFont.truetype(name, size * SCALE)
        except OSError:
            pass
    return ImageFont.load_default(size=size * SCALE)


def xy(x, y):
    return round(x * SCALE), round(y * SCALE)


def label(draw, x, y, value, size=18, color=INK, style="regular", anchor="lm"):
    draw.text(xy(x, y), value, color, font(size, style), anchor=anchor)


def line(draw, points, color=RULE, width=1):
    draw.line([xy(x, y) for x, y in points], color, round(width * SCALE), joint="curve")


def dot(draw, x, y, radius, color):
    draw.ellipse([xy(x - radius, y - radius), xy(x + radius, y + radius)], color)


def palette():
    colors = []
    for fg in (INK, SOFT, RULE, MINT, GOLD, CORAL, "#16484F", "#503F31", "#4B2D3C"):
        for t in range(25):
            for i in (1, 3, 5):
                a, b = int(BG[i:i + 2], 16), int(fg[i:i + 2], 16)
                colors.append(round(a + (b - a) * t / 24))
    result = Image.new("P", (1, 1))
    result.putpalette(colors)
    return result

def ratio(p, t):
    """Schatten norm ratio from the two diagonal moduli in the paper."""
    s = 2 ** (1 - 1 / p)
    a, b = ((s + t) * (1 + t)) ** 0.5, ((s - t) * (1 - t)) ** 0.5
    return ((a**p + (a + b)**p + b**p) /
            ((s + t)**p + 2**p + (s - t)**p)) ** (1 / p)


def curvature_sign(p):
    y, z = 2 ** (1 - 1 / p), 2**p
    return (2*p - z - 4)*y*y + (4*p + 2*z)*y - 2*p*z - 2*p + z


lo, hi = 1.4154, 1.4155
assert curvature_sign(lo) > 0 > curvature_sign(hi)
for _ in range(40):
    mid = (lo + hi) / 2
    if curvature_sign(mid) > 0:
        lo = mid
    else:
        hi = mid
CRITICAL = (lo + hi) / 2
assert abs(ratio(1.25, 0.4) - 1.00305884276) < 1e-10
assert ratio(1.25, 0.4) > ratio(1.25, 0)
assert ratio(1.5, 0.4) < ratio(1.5, 0)


def frame(d, phase):
    p = 1.375 - 0.125 * cos(tau * phase)
    baseline = ratio(p, 0)
    reference = (2 ** ((p - 3) / 2) + 2 ** (-(p + 1) / 2)) ** (1 / p)
    assert abs(baseline - reference) < 1e-12
    label(d, 36, 36, "When one peak splits into two", 28, INK, "bold")
    label(d, 803, 36, f"p = {p:.4f}", 25, GOLD, "mono", "rm")
    line(d, [(36, 65), (804, 65)])
    label(d, 36, 89, "Change in the ratio, in millionths", 18, SOFT)

    def xy_plot(t, gain):
        return 307 + 390*t, 222 - 1.56*gain

    for level in (-40, 0, 40):
        _, y = xy_plot(0, level)
        line(d, [(73, y), (541, y)], SOFT if not level else RULE)
        text = f"{level:+d}" if level else "0"
        label(d, 61, y, text, 16, SOFT, "mono", "rm")
    for tick in (-0.6, -0.3, 0, 0.3, 0.6):
        x, _ = xy_plot(tick, 0)
        line(d, [(x, 111), (x, 306)])
        label(d, x, 323, f"{tick:g}", 16, SOFT, "mono", "mm")

    # The curve is even. Sample a half at 0.001 intervals and reflect it.
    gains = [(ratio(p, j / 1000) - baseline) * 1e6 for j in range(601)]
    peak = max(range(601), key=gains.__getitem__)
    points = [xy_plot(j / 1000, gains[abs(j)]) for j in range(-600, 601)
              if gains[abs(j)] >= -54]
    for x, y in points:
        if y < 222:
            line(d, [(x, y), (x, 221)], "#16484F")
    line(d, points, MINT, 3.5)
    dot(d, 307, 222, 6, CORAL)
    dot(d, 307, 222, 3, BG)
    for sign in (-1, 1):
        x, y = xy_plot(sign*peak / 1000, gains[peak])
        dot(d, x, y, 8, BG)
        dot(d, x, y, 5.5, GOLD)

    line(d, [(569, 90), (569, 322)])
    for y, color, name, value in [
        (101, CORAL, "At symmetry  (t = 0)", f"{baseline:.7f}"),
        (186, GOLD, "Peak on this grid", f"{ratio(p, peak/1000):.7f}"),
        (271, MINT, "Gain in millionths", f"+{gains[peak]:.2f}"),
    ]:
        label(d, 594, y, name, 17, SOFT)
        label(d, 594, y + 34, value, 25, color, "mono")

    label(d, 307, 355, "Perturbation  t", 18, INK, "regular", "mm")
    line(d, [(36, 379), (804, 379)], RULE, 3)
    xstar = 36 + 768*(CRITICAL - 1.25) / 0.25
    line(d, [(xstar, 370), (xstar, 387)], INK, 2)
    dot(d, 36 + 768*(p - 1.25) / 0.25, 379, 7, GOLD)
    label(d, 36, 398, "p = 1.25", 16, SOFT, "mono")
    label(d, 804, 398, "1.50", 16, SOFT, "mono", "rm")
    label(d, xstar, 398, "p* = 1.41546…", 16, INK, "mono", "mm")

if __name__ == "__main__":
    table = palette()
    frames = []
    count = 112
    for index in range(count):
        img = Image.new("RGB", xy(W, H), BG)
        frame(ImageDraw.Draw(img), index / count)
        small = img.resize((W, H), Image.Resampling.LANCZOS)
        frames.append(small.quantize(palette=table, dither=Image.Dither.NONE))
    frames[0].save(HERE / "motion.gif", save_all=True, append_images=frames[1:],
                   duration=80, loop=0, disposal=1, optimize=True)
