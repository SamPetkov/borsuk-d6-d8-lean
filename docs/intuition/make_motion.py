"""Run python make_motion.py with Pillow installed. Output goes beside this file.

The three vertices of a unit equilateral triangle are contacts of the
smallest enclosing disk of its Reuleaux triangle. Compare horizontal slices
of the disk with slices constrained by all three contacts.
"""
from math import cos, dist, pi, sqrt
from functools import lru_cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

W, H, S = 840, 420, 2
NAVY, WHITE, MUTED = "#0B192B", "#FFF4DD", "#A9BDCF"
GOLD, MINT, CORAL = "#FFCC66", "#51E2CC", "#FF8776"
GRID = "#304560"


@lru_cache(None)
def face(size, style):
    pair = {"regular": ("segoeui.ttf", "DejaVuSans.ttf"),
            "bold": ("segoeuib.ttf", "DejaVuSans-Bold.ttf"),
            "mono": ("consola.ttf", "DejaVuSansMono.ttf")}[style]
    for font in pair:
        try:
            return ImageFont.truetype(font, size * S)
        except OSError:
            pass
    return ImageFont.load_default(size=size * S)


def label(draw, x, y, value, size=19, color=WHITE, style="regular", anchor="lm"):
    draw.text((S*x, S*y), value, fill=color, font=face(size, style), anchor=anchor)


def scaled(points):
    return [(round(x*S), round(y*S)) for x, y in points]


def stroke(draw, points, color, width=1.5):
    draw.line(scaled(points), fill=color, width=round(S*width), joint="curve")


def disk(draw, p, radius, fill, outline=None, width=1.5):
    x, y = p
    draw.ellipse(scaled([(x-radius, y-radius), (x+radius, y+radius)]),
                 fill, outline, round(S*width))


def render():
    def small(i):
        return frame(i).resize((W, H), Image.Resampling.LANCZOS)

    # A common palette stabilizes the background and allows small GIF deltas.
    samples = Image.new("RGB", (W, H*4))
    for j in range(4):
        samples.paste(small(j*COUNT//5), (0, j*H))
    palette = samples.quantize(colors=160)
    frames = [small(i).quantize(palette=palette, dither=Image.Dither.NONE)
              for i in range(COUNT)]
    frames[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=frames[1:], loop=0, duration=70, disposal=1)


COUNT = 96
R = 1 / sqrt(3)
CONTACTS = [(0, R), (-0.5, -R/2), (0.5, -R/2)]
assert all(abs(dist(a, b) - 1) < 1e-12
           for a in CONTACTS for b in CONTACTS if a != b)


def on_screen(x, y):
    return 222 + 273*x, 221 - 273*y


def free(y):
    return sqrt(max(0, R*R - y*y))


def constrained(y):
    # Right endpoint lies on the unit circle about the left contact.
    return sqrt(1 - (y + R/2)**2) - 0.5


def cap(y, half_width):
    heights = [y + (R-y)*(1 - (1-j/120)**2) for j in range(121)]
    right = [on_screen(half_width(z), z) for z in heights]
    left = [on_screen(-half_width(z), z) for z in heights]
    return right + left[::-1]


def frame(i):
    image = Image.new("RGB", (W*S, H*S), NAVY)
    d = ImageDraw.Draw(image)
    h = 0.21 + 0.17*cos(2*pi*i/COUNT)
    outer, inner = free(h), constrained(h)
    assert 0 < 2*inner < min(1, 2*outer)
    assert all(dist((inner, h), q) <= 1 + 1e-12 for q in CONTACTS)

    label(d, 222, 29, "Three contacts, one cut", 23, WHITE, "bold", "mm")
    disk(d, on_screen(0, 0), 273*R, "#11233B", GRID)
    d.polygon(scaled(cap(h, free)), "#502E38")
    d.polygon(scaled(cap(-R/2, constrained)), "#133B49")
    d.polygon(scaled(cap(h, constrained)), "#1A6F70")
    stroke(d, cap(h, free), CORAL, 2)
    stroke(d, cap(-R/2, constrained), MINT, 2)
    lower = [on_screen(x/200, R-sqrt(1-(x/200)**2)) for x in range(-100, 101)]
    d.polygon(scaled(lower), "#133B49")
    stroke(d, lower, MINT, 2)
    # Radii identify the three contact points of the enclosing disk.
    for q in CONTACTS:
        stroke(d, [on_screen(0, 0), on_screen(*q)], "#427883", 1)
        disk(d, on_screen(*q), 6, GOLD, NAVY, 1.5)
    disk(d, on_screen(0, 0), 2.7, MUTED)
    for x in range(39, 405, 9):
        stroke(d, [(x, on_screen(0, h)[1]), (x+4, on_screen(0, h)[1])], WHITE, 1)
    for w, tint in [(outer, CORAL), (inner, MINT)]:
        ends = [on_screen(sign*w, h) for sign in (-1, 1)]
        stroke(d, ends, tint, 4)
        for p in ends:
            disk(d, p, 5, tint, NAVY, 1)
    stroke(d, [(438, 54), (438, 371)], GRID, 1)
    label(d, 470, 68, "Width at the cut", 27, WHITE, "bold")
    label(d, 470, 104, "The original diameter is 1.", 19, MUTED)
    # Both bars use the same scale, with a tick at the unit diameter.
    for y, desc, length, tint in [(162, "Enclosing disk", 2*outer, CORAL),
                                  (247, "With all contacts", 2*inner, MINT)]:
        label(d, 470, y, desc, 20, WHITE, "bold")
        label(d, 798, y, f"{length:.3f}", 23, tint, "mono", "rm")
        stroke(d, [(470, y+29), (798, y+29)], GRID, 10)
        stroke(d, [(470, y+29), (470+274*length, y+29)], tint, 10)
        stroke(d, [(744, y+18), (744, y+40)], WHITE, 2)
    disk(d, (477, 334), 5, GOLD)
    label(d, 493, 334, "Each point must lie within", 19, GOLD)
    label(d, 493, 361, "one unit of all three contacts.", 19, GOLD)
    return image


if __name__ == "__main__":
    render()
