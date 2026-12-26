"""Draw the complete schedule of the 22-letter example."""

# Standard Library
from pathlib import Path

# Third Party
from matplotlib.backends.backend_agg import FigureCanvasAgg
from matplotlib.figure import Figure
from matplotlib.patches import Circle, Rectangle

INK = '#112f49'
DIM = '#476277'
SEA = '#006965'
CLAY = '#a43a13'
BLUE = '#1f5397'
WIDTH, HEIGHT = 3.2, 5.18


def main():
    fig = Figure(figsize=(WIDTH, HEIGHT), dpi=300, facecolor='white')
    FigureCanvasAgg(fig)
    ax = fig.add_axes((0, 0, 1, 1))
    ax.set(xlim=(0, WIDTH * 72), ylim=(-89, HEIGHT * 72 - 89))
    ax.set_axis_off()

    def label(x, y, text, color=INK, bold=False, size=8.7):
        ax.text(x, y, str(text), color=color, ha='center', va='center',
                fontsize=size, fontweight='bold' if bold else 'normal')

    active = [{2, 4, 5}, set(range(0, 15, 3)), {8, 10, 11, 14}]
    columns = (4, 10, 16)
    xs = (62, 127, 192)
    inks = (SEA, BLUE, CLAY)
    counts = [0, 0, 0]
    label(16, 252, 'Row', DIM, True)
    for i, name in enumerate(('Clock 4', 'Data', 'Clock 5')):
        label(xs[i], 271, name, inks[i], True, 9.6)
        label(xs[i], 252, f'Col. {columns[i]}', DIM)
    ax.plot([3, 227], [243, 243], lw=.7, color='#bad0d9')
    for r in range(15):
        y = 233 - 14.4 * r
        if r % 2 == 0:
            ax.add_patch(Rectangle((3, y - 7.1), 224, 14.2,
                                   color='#f1f5f7', lw=0))
        label(16, y, r, DIM)
        for i, j in enumerate(columns):
            z = (2 * (j + 2) // 3 - 2 - r) % 15
            hit = z in active[i]
            x = xs[i]
            if hit:
                counts[i] += 1
                if i == 1:
                    box = Rectangle((x - 12, y - 6.6), 24, 13.2,
                                    color=inks[i], lw=0)
                else:
                    box = Circle((x, y), 7, color=inks[i], lw=0)
                ax.add_patch(box)
            label(x, y, z, 'white' if hit else DIM, hit, 8.1)
    if counts != [3, 5, 4]:
        raise ValueError(counts)
    ax.plot([3, 227], [20, 20], lw=.7, color='#bad0d9')
    for i, count in enumerate(counts):
        event = 'bits' if i == 1 else 'swaps'
        label(xs[i], 9.5, f'{count} {event}', inks[i], True, 8.4)
    ax.plot([3, 227], [-3, -3], color=INK, lw=1)
    label(115, -15, 'From exchanges to growth', INK, True, 9.3)
    label(115, -30, 'Short arms via finite sets and deletion', DIM, False, 8.1)
    label(115, -45, 'Clocks force a gap of 20t blocks', INK, False, 8.3)
    label(115, -60, 'Count the remaining binary choices', BLUE, True, 8.4)
    label(115, -78, 'Lean 4 proves growth for k ≥ 22', SEA, True, 8.6)
    fig.savefig(Path(__file__).with_name('discovery_architecture.png'),
                dpi=300)


if __name__ == '__main__':
    main()

