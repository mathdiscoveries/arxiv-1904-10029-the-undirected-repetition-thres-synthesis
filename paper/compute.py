"""Check predecessor sets, short arms, and the first clock example."""

# Standard Library
from fractions import Fraction


def schedule(k, row):
    c = k - k // 3
    for j in range(k - 1):
        i, phase = divmod(j, 3)
        if phase == 1:
            yield c + i
        else:
            z = 2 * i + 1 if phase == 2 else 2 * i - 2
            if j == 0:
                z = -1 - (k % 3 == 1)
            yield (z - row) % c


def offsets(k):
    """Trace through two previous rows, including the same-row duplicate."""
    width = k - 1
    last = {}
    for r in (0, 1):
        for j, register in enumerate(schedule(k, r)):
            last[register] = (r - 2) * width + j
    order = list(schedule(k, 2))
    shifts = []
    for j, register in enumerate(order):
        shifts.append({j - last[register] - width})
        last[register] = j
    for j in range(4, width - 4, 6):
        if shifts[j] != {0} or shifts[j + 2] != {4}:
            raise ValueError((k, j, shifts[j], shifts[j + 2]))
        shifts[j].add(2)
        shifts[j + 2].add(2)
    for j, choices in enumerate(shifts):
        base = (4, 0, -1)[j % 3]
        if j == 0:
            base = (3, 4, 2)[k % 3]
        if j == 3 and k % 3 != 1:
            base = 3
        expected = {base}
        if 4 <= j <= 6 * ((k - 4) // 6) and j % 6 in (4, 0):
            expected.add(2)
        if choices != expected:
            raise ValueError((k, j, choices, expected))
    return shifts


def test_width(k):
    """Use finite sets of integers, without packed shifts or bit masks."""
    choices = offsets(k)
    width = len(choices)
    seen = [set() for _ in choices]
    count = 0
    for a in range(1, 12):
        seen = [{
            width + d + u for d in cell
            for u in seen[(j - d) % width] | {0}
        } for j, cell in enumerate(choices)]
        for j, distances in enumerate(seen):
            for reverse in (0, 1):
                space = {x + reverse * (a - 1) for x in distances}
                space = {p for p in space if a <= p < a * (k - 2)}
                for i in range(1, a):
                    if not space:
                        break
                    terms = seen[(j + i) % width]
                    delta = reverse * (2 * i - a + 1)
                    space = {p for p in space if p + delta in terms}
                count += 1
                if space:
                    raise ValueError((k, a, j, reverse, min(space)))
    return count


def example():
    """Follow twenty blocks at k = 22 from the actual register contents."""
    k = 22
    c = 15
    fixed = set(range(1, c, 6))
    group = [z for z in range(c)
             if z % 3 and z not in fixed]
    data = set(range(c)) - fixed - set(group[:7])
    clocks = {4: group[:3], 16: group[3:7]}
    state = list(range(k))
    word = []
    reads = []
    for r in range(21 * c):
        row = list(schedule(k, r))
        for j in (4, 10, 16):
            x, z = row[j], row[j + 2]
            if j == 10:
                if z not in data:
                    continue
                reads.append(r)
                swap = (len(reads) - 1) % 2 == 0
            else:
                swap = z in clocks[j]
            if swap:
                state[x], state[z] = state[z], state[x]
        word.append([state[x] for x in row])
    for i, r in enumerate(reads):
        old = word[r - 1][10] if r else 18
        if (word[r][10] != old) != (i % 2 == 0):
            raise ValueError(('read', i))
    for j, partners in clocks.items():
        h = len(partners) + 1
        for d in range(1, 21):
            for r in range(c):
                if (word[r][j] == word[r + d * c][j]) != (d % h == 0):
                    raise ValueError(('clock', j, d, r))
    return [r for r in reads if r < c], word[0], word[3]


def main():
    # First Party
    from ouropen_emit import Emitter

    out = Emitter()
    total = sum(test_width(k) for k in range(22, 121))
    out.check('intersection_count', total == 22 * sum(range(21, 120)))
    out.emit('intersections', total, note='Empty short-arm tests')
    reads, first, fourth = example()
    out.check('data_rows', reads == [0, 3, 6, 9, 12])
    out.check('swap', first[10] == 6 and first[12] == 18)
    out.check('hold', fourth[10] == 6)
    out.emit('readings', len(reads), note='Bits per block at k=22')
    out.emit('block_len', 15 * len(first), note='Positions in that block')
    beta = Fraction(3, 2)
    budget = Fraction(1, 2) - beta / (beta**4 - 1)
    out.check('slack', budget == Fraction(17, 130))
    out.save()


if __name__ == '__main__':
    main()

