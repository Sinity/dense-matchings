# Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
"""Check the printed torus rotation, local face splits and small counts.

The surface is determined by the rotation. These tests do not decide
the minimum genus of an abstract graph.
"""
from collections import Counter
from itertools import permutations
from pathlib import Path
import re


def enumerate_matchings(rows):
    return [p for p in permutations(range(len(rows)))
            if all(j in rows[i] for i, j in enumerate(p))]


def witness():
    text = (Path(__file__).resolve().parents[1] / "surface-matchings.tex").read_text(
        encoding="utf-8")
    # Read the certificate from the paper, including all ten face walks.
    lines = re.findall(r"\\text\{(?:rows|columns)\}((?:&[0-4]+){5})", text)
    rows, cols = [[list(map(int, s)) for s in line.split("&")[1:]] for line in lines]
    walks = re.findall(r"[0-4]{4}", text.split(
        "alternating between the two classes, are")[1].split("They exhaust")[0])
    assert len(walks) == 10
    edges = Counter((i, j) for i in range(5) for j in rows[i])
    assert edges == Counter((i, j) for j in range(5) for i in cols[j])
    assert len(edges) == 20 and set(edges.values()) == {1}
    assert sorted(rows[2]) == list(range(5)) and all(rows) and all(cols)
    # Row i is vertex 2*i, column j is 2*j+1.
    faces = [[2*int(v)+i%2 for i, v in enumerate(w)] for w in walks]
    links = inspect(faces, 5, 1)
    for side, lists in enumerate((rows, cols)):
        for i, order in enumerate(lists):
            neighbors = [2*j+1-side for j in order]
            assert links[2*i+side] == dict(zip(neighbors, neighbors[1:]+neighbors[:1]))
    counts = Counter(p.index(4) for p in enumerate_matchings(rows))
    assert counts == {0: 18, 2: 14}
    print("Printed torus certificate: 10 faces, 20 edges, matching counts", dict(counts))
    return faces


def inspect(faces, t, genus):
    """Check all darts, cyclic links, connectedness and Euler characteristic."""
    links = {i: {} for i in range(2*t)}
    for quad in faces:
        assert len(set(quad)) == len(quad) == 4
        for k, v in enumerate(quad):
            u, w = quad[k-1], quad[(k+1) % 4]
            assert u not in links[v] and u % 2 != v % 2
            links[v][u] = w
    for v, link in links.items():
        assert link and all(v in links[u] for u in link)
        start = x = min(link)
        seen = set()
        while x not in seen:
            seen.add(x)
            x = link[x]
        assert x == start and seen == link.keys()
    reached = {0}
    for _ in range(2*t-1):
        reached |= {w for v in reached for w in links[v]}
    assert reached == links.keys()
    assert 2*t - sum(map(len, links.values()))//2 + len(faces) == 2-2*genus
    return links


def split_and_count(faces, v, initial_size, genus):
    for t in range(initial_size, 17):
        links = inspect(faces, t, genus)
        assert len(links[v]) == 2
        # Count partial injections from successive rows by used column mask.
        counts = {0: 1}
        for i in range(0, 2*t, 2):
            new = Counter()
            for mask, count in counts.items():
                for j in links[i]:
                    if not mask & (1 << j):
                        new[mask | (1 << j)] += count
            counts = new
        assert sum(counts.values()) == 2**(t-1+genus)
        if t == 16:
            break
        quad = next(f for f in faces if v in f)
        faces.remove(quad)
        i = quad.index(v)
        _, b, c, a = quad[i:]+quad[:i]
        twin, fresh = 2*t+v%2, 2*t+1-v%2
        faces.extend([[a, twin, b, c], [a, v, fresh, twin], [v, b, twin, fresh]])
        v = fresh
    print("Genus", genus, "face splits, links and counts at sizes", initial_size, "to 16")


def small():
    for t in range(1, 6):
        assert len(enumerate_matchings([range(i, t) for i in range(t)])) == 1
    for a, b in ((1, 1), (1, 2), (2, 2)):
        rows = [list(range(3+(i < b))) for i in range(3)] + [list(range(a))]
        assert len(enumerate_matchings(rows)) == 2*a*b
        if a == b == 2:
            rows.append(rows[3][:])
            rows[3].append(4)
            rows[4].append(4)
            assert len(enumerate_matchings(rows)) == 16
    print("Upper triangles of orders 1 to 5 and all small torus examples passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    small()
    split_and_count([[0, 1, 2, 3], [3, 2, 1, 0]], 0, 2, 0)
    split_and_count(witness(), 9, 5, 1)
