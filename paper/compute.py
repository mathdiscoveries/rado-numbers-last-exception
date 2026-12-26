"""Exact checks for the two-colour last-exception formula."""

from ouropen_emit import Emitter, format_tex_int


def ceil_div(a: int, b: int) -> int:
    assert b > 0
    return -(-a // b)


def valid(c: int, k: int) -> bool:
    return (k % 2 == 1) or (c % 2 == 0)


def lb(c: int, k: int) -> int:
    """Martinelli and Schaal (2007, Lemma 2) lower bound LB(c, k)."""
    return ceil_div(2 * ceil_div(c + 2, k) + c, k)


def cstar(k: int) -> int:
    if k % 2 == 1:
        return k * (k * k + k - 4) // 2
    return k * (k * k - 2) // 2


def nu(k: int) -> int:
    return cstar(k) + (1 if k % 2 == 1 else 2)


def printed_bound(k: int) -> int:
    """Kim, Song, and Hwang (2023, Theorem 1) threshold 2k^3 + 2k^2 - k."""
    return 2 * k**3 + 2 * k**2 - k


def h0(k: int, b: int) -> int:
    return ceil_div(k + b, 2)


def n1(k: int, b: int) -> int:
    return ceil_div(k * h0(k, b) + b, 2)


def j0(k: int, b: int) -> int:
    return k + 1 if (k * (k + 1) + b) % 2 == 0 else k + 2


def n2(k: int, b: int) -> int:
    return (k * j0(k, b) + b) // 2


def n_cstar(k: int) -> int:
    if k % 2 == 1:
        j = (k - 1) // 2
        return k * (j + 2) - 1
    q = k * (k - 2) // 2
    return q + 2 * k - 1


def t2_colouring(k: int) -> list[int | None]:
    n = lb(cstar(k), k)
    col: list[int | None] = [None] * (n + 1)
    if k % 2 == 1:
        j = (k - 1) // 2
        for x in range(1, n + 1):
            r = x % k
            one = (1 <= r <= j) or (r == 0 and x >= k * (j // 2 + 2))
            col[x] = 1 if one else 0
    else:
        q = k * (k - 2) // 2
        zero = {q + 1} | set(range(q + k, q + 2 * k - 1))
        for x in range(1, n + 1):
            col[x] = 0 if x in zero else 1
    return col


def solutions(n: int, c: int, k: int) -> list[tuple[int, int, int]]:
    out = []
    for z in range(max(1, ceil_div(c + 2, k)), min(n, (c + 2 * n) // k) + 1):
        s = k * z - c
        for x in range(max(1, s - n), s // 2 + 1):
            y = s - x
            if 1 <= y <= n:
                out.append((x, y, z))
    return out


def is_good(col: list[int | None], c: int, k: int) -> bool:
    n = len(col) - 1
    for x, y, z in solutions(n, c, k):
        if col[x] == col[y] == col[z]:
            return False
    return True


def admits_colouring(n, c, k):
    """Search for a two-colouring of the solution hypergraph on [1,n]."""
    incident = [[] for _ in range(n + 1)]
    for x, y, z in solutions(n, c, k):
        edge = set((x, y, z))
        if len(edge) == 1:
            return False
        for v in edge:
            other = sorted(edge - {v})
            incident[v].append((other[0], other[-1]))

    # Each pair (a,b) incident to v forbids assigning all three alike.
    order = sorted(range(1, n + 1), key=lambda v: -len(incident[v]))
    def search(col, queue):
        while queue:
            v = queue.pop()
            colour = col[v]
            for a, b in incident[v]:
                if a == b or col[a] == colour:
                    u = b
                elif col[b] == colour:
                    u = a
                else:
                    continue
                if col[u] == colour:
                    return False
                if col[u] == 2:
                    col[u] = 1 - colour
                    queue.append(u)
        for v in order:
            if col[v] == 2 and incident[v]:
                for colour in (0, 1):
                    branch = col.copy()
                    branch[v] = colour
                    if search(branch, [v]):
                        return True
                return False
        return True

    if not order:
        return True
    colours = [2] * (n + 1)
    colours[order[0]] = 0
    return search(colours, [order[0]])


def rado(c, k):
    # The two-block witness at LB-1 supplies the initial good endpoint.
    lo = lb(c, k) - 1
    split = ceil_div(c + 2, k)
    assert is_good([None] + [int(v >= split) for v in range(1, lo + 1)], c, k)
    step = 1
    while admits_colouring(lo + step, c, k):
        lo += step
        step *= 2
    hi = lo + step
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if admits_colouring(mid, c, k):
            lo = mid
        else:
            hi = mid
    return hi


def boundary_witness(k):
    c = cstar(k)
    n = lb(c, k)
    col = t2_colouring(k)
    assert len(col) == n + 1
    assert is_good(col, c, k)
    return c, nu(k), n


def threshold_table(e):
    multipliers = [*range(3, 13), 30, 100, 1000]
    rows = []
    for k in multipliers:
        cs, cutoff = cstar(k), nu(k)
        n = lb(cs, k)
        assert n == n_cstar(k) and valid(cs, k) and valid(cutoff, k)
        cells = [format_tex_int(x) for x in (k, cs, cutoff, n)]
        if k >= 5:
            old = printed_bound(k)
            ratio = f'{old / cutoff:.3f}'
            cells.extend((format_tex_int(old), ratio))
            if k in (5, 30, 1000):
                e.emit(f'ratio{k}', ratio)
        else:
            cells.extend((r'\textendash', r'\textendash'))
        rows.append(' & '.join(cells) + r' \\')
    curve = []
    for k in range(5, 1001):
        cutoff, old = nu(k), printed_bound(k)
        assert valid(cutoff, k) and old > cutoff
        curve.append(f'{k} {cutoff} {old}')
    e.emit('comparisonCurve', '\n'.join(curve), tex='', auxiliary=True)
    e.emit_table('thresholds', '\n'.join(rows))
    e.emit('tableRows', len(rows))
    e.emit('cutoffs', ', '.join(str(nu(k)) for k in range(3, 11)))


def boundary_checks(e):
    total = 0
    for k in range(3, 201):
        cs, n = cstar(k), lb(cstar(k), k)
        assert n == n_cstar(k) and cs % k == 0 and valid(cs, k)
        assert cs - (k - 2) * (n + 1) == k and n + 1 == n2(k, k)
        assert cs - (k - 2) * (n + 2) == 2 and n2(k, 2) <= n + 1
        if k <= 30:
            assert boundary_witness(k) == (cs, nu(k), n)
            total += len(solutions(n, cs, k))
    e.check('boundary-colourings-and-endpoints', True)
    e.emit('boundaryTriples', total)
    checks = 0
    for k in range(3, 41):
        cs = cstar(k)
        for c in range(cs + 1, cs + 3 * k * k + 1):
            if valid(c, k):
                n = lb(c, k)
                b = c - (k - 2) * (n + 1)
                assert b > 0 and valid(b, k)
                assert n >= (n1(k, b) if b > k else n2(k, b))
                checks += 1
    e.emit('bridgeChecks', checks)
    e.check('positive-bridge-and-parity', checks > 0)


def worked_checks(e):
    k = 3
    cs, cutoff, n = boundary_witness(k)
    triples = solutions(n, cutoff, k)
    e.emit('workedTriples', len(triples))
    e.emit('witnessTriples', len(solutions(n, cs, k)))
    e.emit('witnessBits', ','.join(map(str, t2_colouring(k)[1:])))
    e.emit('workedSolutions', ', '.join('(' + ','.join(map(str, t)) + ')' for t in triples),
           auxiliary=True)
    assert is_good([None, 0, 0, 0, 0, 1, 1, 1], cutoff, k)
    trace = [(1,1,5), (1,7,7), (3,5,7), (4,4,7), (1,4,6),
             (2,6,7), (5,6,8), (3,8,8)]
    colours = {1: 0}
    for t in trace[:-1]:
        assert t in triples
        u, = set(t) - colours.keys()
        bit, = {colours[v] for v in t if v in colours}
        colours[u] = 1 - bit
    assert trace[-1] in triples and all(colours[v] == 0 for v in trace[-1])
    b = cutoff - (k - 2) * (n + 1)
    reflected = {(n+1-y, n+1-x, n+1-z) for x,y,z in triples}
    assert reflected == set(solutions(n, -b, k))
    assert n1(k, b) == n
    assert lb(cutoff, k) == n
    e.check('worked-chain-reflection-and-lower-witness', True)

    # The printed classes in the 2023 Example omit one input. Transcribe
    # their bits in order, placing None at the missing entry.
    printed = [None, 0,0,1,1,1,0,0,1,1,None,0,0,1,1,0,0,0,1,1]
    c, cutoff, n = boundary_witness(5)
    missing, = [v for v in range(1, n + 1) if printed[v] is None]
    good_bits = []
    for bit in (0, 1):
        printed[missing] = bit
        if bit == 0:
            assert (missing, missing, 17) in solutions(n, c, 5)
            assert printed[missing] == printed[17] == bit
        if is_good(printed, c, 5):
            good_bits.append(bit)
    assert good_bits == [1]
    assert printed[1:] == [1 - bit for bit in t2_colouring(5)[1:]]
    e.emit('omitted', missing)
    e.check('published-partial-colouring-unique-completion', True)
    e.check('reflected-k5-witness', n1(5, 6) == n2(5, 1) == n - 1 and n2(5, 5) == n + 1)


def grid_checks(e):
    grid = {}
    counts = []
    above = []
    boundary = []
    lowers = []
    for k in range(3, 10):
        cs = cstar(k)
        for c in range(cs + 21):
            if valid(c, k):
                grid[k, c] = rado(c, k)
        counts.append(sum(grid[k, c] > lb(c, k) for c in range(cs + 1) if valid(c, k)))
        above.extend(grid[k, c] - lb(c, k) for c in range(cs + 1, cs + 21) if valid(c, k))
        boundary.append(grid[k, cs])
        lowers.append(lb(cs, k))
    e.check('grid-above-cutoff', set(above) == {0})
    e.check('grid-at-boundary', all(r == n + 1 for r, n in zip(boundary, lowers)))
    e.emit('gridRows', len(grid))
    e.emit('exceptionCounts', ', '.join(map(str, counts)))
    e.emit('boundaryR', ', '.join(map(str, boundary)))
    e.emit('boundaryLB', ', '.join(map(str, lowers)))
    e.emit('fiveRows', sum(k == 5 for k, c in grid))
    e.emit('fiveExceptions', counts[2])
    e.emit('fiveLast', cstar(5))
    e.emit('fiveCutoff', nu(5))
    e.emit('fiveR', grid[5, cstar(5)])
    e.emit('fiveLB', lb(cstar(5), 5))
    e.emit('fiveBefore', cstar(5) - 1)
    e.check('grid-adjacent-values', grid[5, cstar(5)-1] == lb(cstar(5)-1, 5)
            and grid[5, nu(5)] == lb(nu(5), 5))
    # One canonical record for both data figures.
    e.emit('grid', '\n'.join(f'{k} {c} {lb(c, k)} {r}' for (k, c), r in grid.items()),
           tex='', auxiliary=True)
    e.check('three-finite-range', all(rado(c, 3) == lb(c, 3) for c in range(13, 49)))
    e.check('guo-four-residues', all(lb(c,4) == ceil_div(3*c+2,8)
                                     for c in range(0, 8, 2)))
    e.check('published-four-boundaries', all(grid[4,c] == lb(c,4) + int(c == cstar(4))
                                             for c in (cstar(4), nu(4), nu(4)+2)))


def main():
    e = Emitter()
    threshold_table(e)
    boundary_checks(e)
    worked_checks(e)
    grid_checks(e)
    e.save()


if __name__ == '__main__':
    main()
