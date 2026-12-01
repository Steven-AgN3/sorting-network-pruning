"""Independent comparator-by-comparator verification of the proposed N=93 network.

Run with Python 3. No third-party packages or other local source files are used.
All wire labels are zero-based; a gate (lo,hi) sends its larger value to hi.
"""

from collections import Counter, defaultdict
from itertools import permutations


def balanced(lo, stop):
    """Winner is at stop-1; non-winners stay on the remaining wires."""
    if stop - lo == 1:
        return []
    mid = (lo + stop) // 2
    assert mid - lo == stop - mid
    return balanced(lo, mid) + balanced(mid, stop) + [(mid - 1, stop - 1)]


def red_prefixes():
    # In C's first four leaves 5,6,7,8 the branch gate is (6,8).
    # Its smaller output on 6 feeds (6,0), whose larger output replaces A.
    red = balanced(1, 5) + balanced(5, 13)
    assert (6, 8) in red
    red += [(6, 0), (0, 4), (4, 12)]
    yield 13, tuple(red)
    for start, stop in [(13, 29), (29, 61), (61, 93)]:
        red.extend(balanced(start, stop))
        red.append((start - 1, stop - 1))
        yield stop, tuple(red)


def trace(gates, big, second):
    touched = 0
    for lo, hi in gates:
        sees_big = big == lo or big == hi
        sees_second = second == lo or second == hi
        if sees_big or sees_second:
            touched += 1
            if sees_big:
                big = hi
            if sees_second:
                second = lo if sees_big else hi
    return big, second, touched


def blue_profile(n, red):
    cost = {}
    for x, y in permutations(range(n), 2):
        a, b, w = trace(red, x, y)
        assert a == n - 1 and a != b
        cost[b] = max(cost.get(b, 0), w)
    return cost


def blue_tree(lengths):
    pools = defaultdict(list)
    for wire, depth in lengths.items():
        pools[depth].append(wire)
    gates = []
    for depth in range(max(pools), 0, -1):
        at_depth = sorted(pools[depth])
        assert len(at_depth) % 2 == 0
        for lo, hi in zip(at_depth[::2], at_depth[1::2]):
            gates.append((lo, hi))
            pools[depth - 1].append(hi)
    assert len(pools[0]) == 1
    return gates, pools[0][0]


def all_tree_weights(n):
    """Minimum weight at each exact height, retaining even dominated heights."""
    by_size = [{}, {0: 0}]
    for size in range(2, n + 1):
        row = {}
        for left in range(1, size // 2 + 1):
            for h, u in by_size[left].items():
                for k, v in by_size[size - left].items():
                    d = 1 + max(h, k)
                    w = 2 * (u + v + (1 << (h + k)))
                    if d not in row or w < row[d]:
                        row[d] = w
        by_size.append(row)
    return by_size[n]


def selection_sort_suffix(n):
    return [(i, pivot) for pivot in range(n - 3, 0, -1)
            for i in range(pivot)]


def main():
    for n, red in red_prefixes():
        cost = blue_profile(n, red)
        weight = sum(1 << w for w in cost.values())
        print(f"N={n}: red gates={len(red)}, blue ports={len(cost)}, weight={weight}")
    assert n == 93
    k = (weight - 1).bit_length()
    lengths = {wire: k - exp for wire, exp in cost.items()}
    assert sum(1 << (k - d) for d in lengths.values()) == (1 << k)
    print("blue code lengths (length: ascending wire labels):")
    for d in sorted(set(lengths.values())):
        print(d, sorted(wire for wire in lengths if lengths[wire] == d))
    blue, output = blue_tree(lengths)
    assert output == n - 2
    suffix = selection_sort_suffix(n)
    assert all(0 <= i < j < n - 2 for i, j in suffix)
    network = list(red) + blue + suffix
    hist = Counter()
    for x, y in permutations(range(n), 2):
        a, b, w = trace(network, x, y)
        assert (a, b) == (n - 1, n - 2)
        hist[w] += 1
    assert sum(hist.values()) == n * (n - 1) and max(hist) == k
    print("physical pair-cost histogram on the full sorter:", dict(sorted(hist.items())))
    print("network gate counts (red, blue, selection suffix):", len(red), len(blue), len(suffix))
    table = all_tree_weights(n)
    height, value = min(table.items(), key=lambda pair: pair[1])
    print(f"F({n})={value}, minimizing height={height}, feasible heights={len(table)}, 2^p={1 << k}")
    assert (1 << k) < value


if __name__ == "__main__":
    main()
