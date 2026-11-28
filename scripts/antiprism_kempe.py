"""Enumerate deletion colourings of the square antiprism with all four colours seen at 0."""
from itertools import combinations, product

VERTICES = range(8)
CENTRE = 0
PALETTE = range(4)


def adjacent(a, b):
    return (b - a) % 8 in (1, 2, 6, 7)


def component(start, allowed, edges):
    seen = {start}
    agenda = [start]
    while agenda:
        here = agenda.pop()
        for u, v in edges:
            candidate = v if u == here else u if v == here else None
            if candidate in allowed and candidate not in seen:
                seen.add(candidate)
                agenda.append(candidate)
    return seen


def main():
    remaining = [x for x in VERTICES if x != CENTRE]
    edges = [(u, v) for u, v in combinations(remaining, 2) if adjacent(u, v)]
    neighbors = [x for x in remaining if adjacent(CENTRE, x)]
    proper = all_seen = blocked = 0
    first = None
    for assignment in product(PALETTE, repeat=len(remaining)):
        colour = dict(zip(remaining, assignment))
        if any(colour[u] == colour[v] for u, v in edges):
            continue
        proper += 1
        if len({colour[v] for v in neighbors}) < 4:
            continue
        all_seen += 1
        pairs = []
        for x, y in combinations(neighbors, 2):
            allowed = {v for v, c in colour.items() if c in (colour[x], colour[y])}
            region = component(x, allowed, edges)
            if y not in region:
                pairs.append((x, y, sorted(region)))
        if not pairs:
            blocked += 1
        elif first is None:
            first = (assignment, pairs[0])
    print(f"proper={proper}, all-four-near-centre={all_seen}, no-available-swap={blocked}")
    print(f"witness={first}")
    if first is None:
        raise ValueError("no swap witness found")


if __name__ == "__main__":
    main()

