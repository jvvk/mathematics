"""Header picture for the README: which root multiplicities M a degree-20 Casas-Alvero counterexample could have.

    python3 visual.py > ../visual.svg

M ranges over 1..19 (M = 20 is the trivial twentieth power). Before this paper the best bound was M <= 10
(Massri); the paper proves M <= 6. Plain SVG, no dependencies.
"""

W, H = 760, 230
X0, STEP, Y = 40, 36, 120
MASSRI, OURS = 10, 6

COPPER, GREY, LIGHT, INK = "#b8622c", "#9a9a9a", "#e6e2dc", "#222222"


def cell(m: int) -> str:
    if m > MASSRI:
        fill, txt = LIGHT, GREY  # excluded before (Massri 2023)
    elif m > OURS:
        fill, txt = COPPER, "#ffffff"  # excluded here
    else:
        fill, txt = "#ffffff", INK  # still possible
    x = X0 + (m - 1) * STEP
    return (
        f'<rect x="{x}" y="{Y}" width="{STEP - 4}" height="34" rx="3" fill="{fill}" stroke="{GREY}"/>'
        f'<text x="{x + (STEP - 4) / 2}" y="{Y + 23}" text-anchor="middle" fill="{txt}">{m}</text>'
    )


def brace(m1: int, m2: int, label: str, colour: str, y: int) -> str:
    xa, xb = X0 + (m1 - 1) * STEP, X0 + m2 * STEP - 4
    return (
        f'<path d="M{xa},{y + 8} V{y} H{xb} V{y + 8}" fill="none" stroke="{colour}" stroke-width="1.5"/>'
        f'<text x="{(xa + xb) / 2}" y="{y - 8}" text-anchor="middle" fill="{colour}">{label}</text>'
    )


def main() -> None:
    assert 1 <= OURS < MASSRI < 20
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" '
        'font-family="Helvetica, Arial, sans-serif" font-size="15">',
        f'<rect width="{W}" height="{H}" fill="#ffffff"/>',
        f'<text x="{X0}" y="34" fill="{INK}" font-size="17">Multiplicity M of a root of a degree-20 counterexample</text>',
        brace(1, OURS, "still possible", INK, 96),
        brace(OURS + 1, MASSRI, "excluded here", COPPER, 96),
        brace(MASSRI + 1, 19, "excluded before (Massri)", GREY, 96),
        *(cell(m) for m in range(1, 20)),
        f'<text x="{X0}" y="{Y + 72}" fill="{GREY}" font-size="13">M = 20 is the trivial case (x - a)^20. '
        "The proof of M &#8804; 6 is computer-assisted, by two independent implementations.</text>",
        "</svg>",
    ]
    print("\n".join(parts))


if __name__ == "__main__":
    main()
