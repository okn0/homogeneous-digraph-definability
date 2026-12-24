"""Independent finite checks for the directed-frame construction.

Use integers 0,1,2,3 for blank, forward, backward, double. No files,
packages, network requests or random samples. Run with assertions enabled.
"""
from itertools import combinations, permutations, product


def rev(x):
    return (0, 2, 1, 3)[x]


def pairs(n):
    return tuple(combinations(range(n), 2))


def f4_colour(i, j):
    if i == 4 or j == 4:
        return 3
    return {1: 1, 2: 3, 3: 2}[(j-i) % 4]


def five():
    ij = pairs(5)
    copies = {tuple(f4_colour(p[i], p[j]) for i, j in ij)
              for p in permutations(range(5))}
    assert len(copies) == 30
    # Degree characterisation. With one isolated vertex in the
    # single-edge graph there is room only for one directed 4-cycle.
    found = 0
    for t in product(range(4), repeat=10):
        good = False
        if 0 not in t and t.count(3) == 6:
            arcs = [(i, j) if x == 1 else (j, i)
                    for (i, j), x in zip(ij, t) if x != 3]
            src, tgt = (set(col) for col in zip(*arcs))
            good = src == tgt and len(src) == 4
        assert good == (t in copies)
        found += good
    assert found == len(copies)
    # All global palette permutations and all permutations at each
    # endpoint. On finite tables it suffices to preserve the complement.
    perm = list(permutations(range(4)))
    glob = [g for g in perm if
            all(tuple(g[x] for x in c) in copies for c in copies)]
    assert glob == [(0, 1, 2, 3), (0, 2, 1, 3)]
    for mark in (0, 4):
        local = [g for g in perm if all(
            tuple(g[x] if mark in p else x for p, x in zip(ij, c)) in copies
            for c in copies)]
        assert local == [tuple(range(4))]
    # A pair of distinct colours could be collapsed only by a map
    # with unrestricted image, even testing just substitutions into F4.
    surviving = []
    for g in product(range(4), repeat=4):
        if any(g[g[i]] != g[i] for i in range(4)) or len(set(g)) == 4:
            continue
        if any(1 in g and 2 in g and 3 in g and 0 not in g and
               g[0] in c for c in copies):
            continue
        assert {1, 2, 3} - set(g)
        surviving.append(g)
    print("five labels: tables", 4**10, "forbidden", found,
          "global", len(glob), "per endpoint", len(local),
          "proper idempotent maps after substitution test", len(surviving))


def frame(n, orientations, m=0):
    t = {ij: 3 for ij in pairs(n+m)}
    for i in range(n):
        j = (i+1) % n
        x = 1 if orientations >> i & 1 else 2
        t[min(i, j), max(i, j)] = x if i < j else rev(x)
    return t


def get(t, x, y):
    if x == y:
        return 0
    return t[x, y] if x < y else rev(t[y, x])


def has_cycle(t, q):
    """Detect the forbidden single arcs and double pairs on a chosen set."""
    images = {}
    for x in q:
        if any(x != y and get(t, x, y) == 0 for y in q):
            return None
        out = [y for y in q if get(t, x, y) == 1]
        if len(out) > 1:
            return None
        if out:
            images[x] = out[0]
    if not images or set(images.values()) != set(images):
        return None
    a = next(iter(images))
    seen = set()
    while a not in seen:
        seen.add(a)
        a = images[a]
    return len(seen) if len(seen) == len(images) else None


def legal(t, size, schedule):
    return all(has_cycle(t, q) != n
               for n, b in schedule.items()
               for q in combinations(range(size), n+b))


def checks():
    count = 0
    for n in range(4, 10):
        for pad in (1, 2, 3):
            for directions in range(1 << n):
                # Try the full witness extension in both orientations and
                # every inconsistent orientation. Also check one fewer.
                t = frame(n, directions, pad)
                directed = directions in (0, (1 << n)-1)
                assert legal(t, n+pad, {n: pad}) != directed
                assert legal(t, n+pad-1, {n: pad})
                count += 1
    print("frames and sharp witness thresholds", count)


def power():
    # All requirements between an assigned 4-frame and two unassigned
    # elements, including blanks. The free elements may collapse or be
    # sent into the frame. The injection with rank orientation succeeds
    # exactly when some such extension exists. Cover every assignment
    # of the frame directions. Also test a forced B-pair between the two
    # extra points as a potential obstruction to two witnesses.
    count = 0
    for directions in range(16):
        base = frame(4, directions)
        for b in (1, 2):
            schedule = {4: b}
            for u, v in product(product((0, 1, 3), repeat=4), repeat=2):
                for edge in (0, 1, 3):
                    t = dict(base)
                    t.update({(i, 4): u[i] for i in range(4)})
                    t.update({(i, 5): v[i] for i in range(4)})
                    t[4, 5] = edge
                    expected = legal(t, 6, schedule)
                    # Unassigned elements with all required double pairs
                    # have no way to collapse onto a frame point. In the
                    # two-witness case they cannot coincide with each other.
                    can_pad = [all(x == 3 for x in w) for w in (u, v)]
                    blockers = any(can_pad) if b == 1 else all(can_pad) and edge == 3
                    assert expected == (directions not in (0, 15) or not blockers)
                    if not expected:
                        required = {p: x for p, x in t.items() if x != 0}
                        # For a rejection enumerate every possible equality
                        # pattern. A forced forbidden copy must survive.
                        for i, j in product(range(6), repeat=2):
                            f = (0, 1, 2, 3, i, j)
                            if any(f[a] == f[c] for a, c in required):
                                continue
                            pads = {f[4+k] for k in range(2) if can_pad[k]}
                            assert len(pads - set(range(4))) >= b
                    count += 1
    print("partial colour requirements with two extra labels", count)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    five()
    checks()
    power()
