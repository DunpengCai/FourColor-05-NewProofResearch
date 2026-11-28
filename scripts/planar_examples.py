"""Check explicit straight-line drawings over Z for the two finite examples."""
from itertools import combinations

ANTIPRISM = [(3, 3), (0, 1), (-3, 3), (-1, 0), (-3, -3), (0, -1), (3, -3), (1, 0)]
TWO_BY_FOUR = [(-2, 0), (2, 0), (0, 1), (0, 2), (0, 3), (0, 4)]


def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def on_segment(a, b, c):
    return orient(a, b, c) == 0 and all(
        min(a[i], b[i]) <= c[i] <= max(a[i], b[i]) for i in range(2)
    )


def check_drawing(points, edges):
    if len(set(points)) != len(points):
        raise ValueError("repeated vertex")
    for u, v in edges:
        for x in range(len(points)):
            if x not in (u, v) and on_segment(points[u], points[v], points[x]):
                raise ValueError(f"vertex {x} lies on edge {u, v}")
    for (u, v), (x, y) in combinations(edges, 2):
        a, b, c, d = (points[i] for i in (u, v, x, y))
        if orient(a, b, c) * orient(a, b, d) < 0 and orient(c, d, a) * orient(c, d, b) < 0:
            raise ValueError(f"edges {u, v} and {x, y} cross")


def main():
    fixtures = [
        ("antiprism", ANTIPRISM, lambda u, v: (v - u) % 8 in (1, 2, 6, 7)),
        ("K_{2,4}", TWO_BY_FOUR, lambda u, v: (u < 2) != (v < 2)),
    ]
    for label, points, adjacent in fixtures:
        edges = [e for e in combinations(range(len(points)), 2) if adjacent(*e)]
        check_drawing(points, edges)
        degrees = [sum(v in e for e in edges) for v in range(len(points))]
        print(f"{label}: {len(points)} vertices, {len(edges)} edges, degrees={degrees}, integer segments checked")


if __name__ == "__main__":
    main()

