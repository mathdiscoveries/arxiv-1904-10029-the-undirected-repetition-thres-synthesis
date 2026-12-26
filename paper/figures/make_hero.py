"""Letters at the two clock sites, sampled every fifteen rows."""

# Standard Library
from pathlib import Path

# Third Party
from matplotlib.backends.backend_agg import FigureCanvasAgg
from matplotlib.figure import Figure
from matplotlib.patches import FancyBboxPatch

INK = '#112f49'
SEA = '#006965'
CLAY = '#a43a13'
DIM = '#405d71'
CLOUD = '#ecf2f4'
WIDTH, HEIGHT = 6.50, 1.68


def readings():
    state = list(range(22))
    clock = {4: {2, 4, 5}, 16: {8, 10, 11, 14}}
    for r in range(301):
        for j in clock:
            x = 15 + j // 3
            z = (2 * (j + 2) // 3 - 2 - r) % 15
            if z in clock[j]:
                state[x], state[z] = state[z], state[x]
        if not r % 15:
            yield state[16], state[20]


def main():
    samples = list(readings())
    if samples.index(samples[0], 1) != 20:
        raise ValueError('Unexpected joint period')
    fig = Figure(figsize=(WIDTH, HEIGHT), dpi=300, facecolor='white')
    FigureCanvasAgg(fig)
    ax = fig.add_axes((0, 0, 1, 1))
    ax.set(xlim=(0, WIDTH * 72), ylim=(0, HEIGHT * 72))
    ax.set_axis_off()

    def label(x, y, value, size=9, color=INK, bold=False, align='center'):
        ax.text(x, y, str(value), va='center', ha=align, color=color,
                fontsize=size, fontweight='bold' if bold else 'normal')

    label(5, 111, 'Two clocks on 22 letters', 11, INK, True, 'left')
    label(463, 111, 'One block = 15 rows = 315 letters', 9, DIM,
          align='right')
    ax.plot([5, 463], [98, 98], color='#b5cbd4', lw=.7)
    label(5, 86, 'Block', 9, DIM, False, 'left')
    for n, pair in enumerate(samples):
        x = 84 + 18.35 * n
        label(x, 86, n, 8.3, DIM)
        for i, (column, y, ink) in enumerate(((4, 64, SEA), (16, 39, CLAY))):
            hit = pair[i] == samples[0][i]
            if not n:
                label(5, y, f'Column {column}', 9, ink, True, 'left')
            tile = FancyBboxPatch(
                (x - 8.4, y - 10), 16.8, 20,
                boxstyle='round,pad=0,rounding_size=2.2',
                facecolor=ink if hit else CLOUD, linewidth=0)
            ax.add_patch(tile)
            label(x, y, pair[i], 9.3, 'white' if hit else DIM, hit)
    ax.add_patch(FancyBboxPatch(
        (440.5, 26), 21, 51, boxstyle='round,pad=0,rounding_size=4',
        fill=False, edgecolor=INK, linewidth=1.15))
    label(5, 10, 'Color marks the letter printed in block zero.',
          9.1, DIM, False, 'left')
    label(463, 10, 'First joint return after 20 blocks', 9.1, INK,
          True, 'right')
    fig.savefig(Path(__file__).with_name('hero.png'), dpi=300)


if __name__ == '__main__':
    main()

