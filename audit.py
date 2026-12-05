#!/usr/bin/env python3
"""Audit Theorems 1-4 and Propositions 4-5 by exhaustive equilibrium search."""

import argparse
from itertools import combinations, product
from random import Random
from typing import Iterable


Action = int
Profile = tuple[Action, ...]
Edge = tuple[int, int]
NEG_INF = -10**9


def neighborhoods(n: int, edges: Iterable[Edge]) -> tuple[tuple[int, ...], ...]:
    rows: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        rows[u].append(v)
        rows[v].append(u)
    return tuple(tuple(row) for row in rows)


def mismatch(x: Profile, p: Profile) -> int:
    return sum(x_i != p_i for x_i, p_i in zip(x, p))


def equilibria(
    n: int,
    edges: tuple[Edge, ...],
    p: Profile,
    pins: frozenset[int],
    fields: tuple[float, ...],
) -> list[Profile]:
    """Enumerate every pure equilibrium of the reduced-field game."""
    nbrs = neighborhoods(n, edges)
    answer: list[Profile] = []
    for x in product((-1, 1), repeat=n):
        if any(x[i] != p[i] for i in pins):
            continue
        if any(
            i not in pins
            and x[i] * (fields[i] + sum(x[j] for j in nbrs[i])) < 0
            for i in range(n)
        ):
            continue
        answer.append(x)
    return answer


def sign_closure(
    n: int,
    edges: tuple[Edge, ...],
    p: Profile,
    pins: frozenset[int],
    fields: tuple[float, ...],
    sign: Action,
) -> frozenset[int]:
    """Compute one strict same-sign closure from the characterization."""
    nbrs = neighborhoods(n, edges)
    group = {i for i in range(n) if p[i] == sign}
    active = set(pins & group)
    changed = True
    while changed:
        changed = False
        for i in group - active:
            same_support = sum(j in active for j in nbrs[i] if p[j] == sign)
            aligned_field = p[i] * fields[i]
            if 2 * same_support > len(nbrs[i]) - aligned_field:
                active.add(i)
                changed = True
    return frozenset(active)


def predicts_unique_private_profile(
    n: int,
    edges: tuple[Edge, ...],
    p: Profile,
    pins: frozenset[int],
    fields: tuple[float, ...],
) -> bool:
    for sign in (-1, 1):
        group = frozenset(i for i in range(n) if p[i] == sign)
        if sign_closure(n, edges, p, pins, fields, sign) != group:
            return False
    return True


def tree_worst_dp(
    n: int,
    edges: tuple[Edge, ...],
    p: Profile,
    pins: frozenset[int],
    fields: tuple[float, ...],
    root: int = 0,
) -> int:
    """Return max mismatch over PNE on an unweighted public tree."""
    if n == 0:
        return 0
    if len(edges) != n - 1:
        raise ValueError("the public graph must be a tree")

    nbrs = neighborhoods(n, edges)
    parent = [-2] * n
    parent[root] = -1
    order = [root]
    for v in order:
        for u in nbrs[v]:
            if u == parent[v]:
                continue
            if parent[u] != -2:
                raise ValueError("the public graph must be a tree")
            parent[u] = v
            order.append(u)
    if len(order) != n:
        raise ValueError("the public graph must be connected")

    children = [tuple(u for u in nbrs[v] if parent[u] == v) for v in range(n)]
    dp: list[dict[tuple[Action, Action], int]] = [dict() for _ in range(n)]

    def child_knapsack(v: int, own: Action) -> list[int]:
        best = [0]
        for child in children[v]:
            nxt = [NEG_INF] * (len(best) + 1)
            for plus_count, base in enumerate(best):
                if base == NEG_INF:
                    continue
                for child_action in (-1, 1):
                    gain = dp[child][own, child_action]
                    if gain == NEG_INF:
                        continue
                    new_count = plus_count + (child_action == 1)
                    nxt[new_count] = max(nxt[new_count], base + gain)
            best = nxt
        return best

    for v in reversed(order):
        for parent_action, own_action in product((-1, 1), repeat=2):
            if v in pins and own_action != p[v]:
                dp[v][parent_action, own_action] = NEG_INF
                continue
            best = NEG_INF
            values = child_knapsack(v, own_action)
            for plus_count, child_value in enumerate(values):
                if child_value == NEG_INF:
                    continue
                child_sum = 2 * plus_count - len(children[v])
                stable = (
                    v in pins
                    or own_action * (fields[v] + parent_action + child_sum) >= 0
                )
                if stable:
                    best = max(best, child_value + (own_action != p[v]))
            dp[v][parent_action, own_action] = best

    root_best = NEG_INF
    for own_action in (-1, 1):
        if root in pins and own_action != p[root]:
            continue
        values = child_knapsack(root, own_action)
        for plus_count, child_value in enumerate(values):
            if child_value == NEG_INF:
                continue
            child_sum = 2 * plus_count - len(children[root])
            stable = root in pins or own_action * (fields[root] + child_sum) >= 0
            if stable:
                root_best = max(
                    root_best, child_value + (own_action != p[root])
                )
    assert root_best != NEG_INF
    return root_best


def audit_decomposition(samples: int, seed: int) -> None:
    rng = Random(seed)
    for sample in range(1, samples + 1):
        n = rng.randint(2, 9)
        probability = rng.uniform(0.1, 0.9)
        edges = tuple(
            edge
            for edge in combinations(range(n), 2)
            if rng.random() < probability
        )
        p = tuple(rng.choice((-1, 1)) for _ in range(n))
        pins = frozenset(i for i in range(n) if rng.random() < 0.35)
        fields = tuple(rng.randint(-2 * n, 2 * n) / 2 for _ in range(n))
        actual = equilibria(n, edges, p, pins, fields) == [p]
        predicted = predicts_unique_private_profile(n, edges, p, pins, fields)
        if actual != predicted:
            raise AssertionError(
                f"decomposition discrepancy at sample {sample}: "
                f"{(n, edges, p, pins, fields, actual, predicted)}"
            )


def audit_tree_dp(samples: int, seed: int) -> None:
    rng = Random(seed)
    for sample in range(1, samples + 1):
        n = rng.randint(1, 11)
        edges = tuple((v, rng.randrange(v)) for v in range(1, n))
        p = tuple(rng.choice((-1, 1)) for _ in range(n))
        pins = frozenset(i for i in range(n) if rng.random() < 0.35)
        fields = tuple(rng.randint(-2 * n, 2 * n) / 2 for _ in range(n))
        eq = equilibria(n, edges, p, pins, fields)
        expected = max(mismatch(x, p) for x in eq)
        actual = tree_worst_dp(n, edges, p, pins, fields)
        if actual != expected:
            raise AssertionError(
                f"tree-DP discrepancy at sample {sample}: "
                f"{(n, edges, p, pins, fields, expected, actual, eq)}"
            )


def random_cubic_bipartite_graph(side_size: int, rng: Random) -> tuple[Edge, ...]:
    """Generate a simple 3-regular bipartite graph with equal side sizes."""
    if side_size < 3:
        raise ValueError("a simple cubic bipartite graph needs side size at least 3")
    while True:
        matchings = [
            tuple(rng.sample(range(side_size), side_size)) for _ in range(3)
        ]
        if all(
            len({matching[a] for matching in matchings}) == 3
            for a in range(side_size)
        ):
            return tuple(
                (a, side_size + matching[a])
                for matching in matchings
                for a in range(side_size)
            )


def independent_dominating_sets(
    n: int, edges: tuple[Edge, ...]
) -> list[frozenset[int]]:
    """Enumerate all independent dominating sets of a small graph."""
    nbrs = neighborhoods(n, edges)
    answer: list[frozenset[int]] = []
    for mask in range(1 << n):
        chosen = frozenset(i for i in range(n) if mask & (1 << i))
        if any(u in chosen and v in chosen for u, v in edges):
            continue
        if any(
            i not in chosen and not any(j in chosen for j in nbrs[i])
            for i in range(n)
        ):
            continue
        answer.append(chosen)
    return answer


def audit_fixed_audit_reduction(samples: int, seed: int) -> None:
    """Check the equilibrium/independent-dominating-set bijection."""
    rng = Random(seed)
    for sample in range(1, samples + 1):
        side_size = rng.randint(3, 5)
        n = 2 * side_size
        edges = random_cubic_bipartite_graph(side_size, rng)
        p = tuple(1 if i < side_size else -1 for i in range(n))
        fields = tuple(-2 * p_i for p_i in p)
        pins = frozenset()
        eq = equilibria(n, edges, p, pins, fields)
        ids = independent_dominating_sets(n, edges)

        expected_eq = {
            tuple(p[i] * (1 if i in chosen else -1) for i in range(n))
            for chosen in ids
        }
        if set(eq) != expected_eq:
            raise AssertionError(
                f"fixed-audit bijection discrepancy at sample {sample}: "
                f"{(n, edges, eq, expected_eq)}"
            )

        nbrs = neighborhoods(n, edges)
        for x in product((-1, 1), repeat=n):
            if any(fields[i] + sum(x[j] for j in nbrs[i]) == 0 for i in range(n)):
                raise AssertionError(
                    f"unexpected best-response tie at sample {sample}: "
                    f"{(n, edges, p, fields, x)}"
                )

        actual_worst = max(mismatch(x, p) for x in eq)
        predicted_worst = n - min(len(chosen) for chosen in ids)
        if actual_worst != predicted_worst:
            raise AssertionError(
                f"fixed-audit value discrepancy at sample {sample}: "
                f"{(n, edges, actual_worst, predicted_worst)}"
            )


def audit_extremal_interface(samples: int, seed: int) -> None:
    """Check the extremal sandwich, interface equality, and monotonicity."""
    rng = Random(seed)
    for sample in range(1, samples + 1):
        n = rng.randint(2, 9)
        probability = rng.uniform(0.1, 0.9)
        edges = tuple(
            edge
            for edge in combinations(range(n), 2)
            if rng.random() < probability
        )
        p = tuple(rng.choice((-1, 1)) for _ in range(n))
        pins = frozenset(i for i in range(n) if rng.random() < 0.35)
        fields = tuple(rng.randint(-2 * n, 2 * n) / 2 for _ in range(n))

        eq_s = equilibria(n, edges, p, pins, fields)
        x_minus = tuple(min(x[i] for x in eq_s) for i in range(n))
        x_plus = tuple(max(x[i] for x in eq_s) for i in range(n))
        assert x_minus in eq_s and x_plus in eq_s

        def positive_errors(x: Profile) -> int:
            return sum(p[i] == 1 and x[i] == -1 for i in range(n))

        def negative_errors(x: Profile) -> int:
            return sum(p[i] == -1 and x[i] == 1 for i in range(n))

        lower = max(mismatch(x_minus, p), mismatch(x_plus, p))
        upper = positive_errors(x_minus) + negative_errors(x_plus)
        worst = max(mismatch(x, p) for x in eq_s)
        if not (lower <= worst <= upper <= 2 * lower):
            details = (n, edges, p, pins, fields, lower, worst, upper, eq_s)
            raise AssertionError(
                f"extremal-sandwich discrepancy at sample {sample}: {details}"
            )

        cover = set(pins)
        for u, v in edges:
            if p[u] != p[v] and u not in cover and v not in cover:
                cover.add(rng.choice((u, v)))
        cover_pins = frozenset(cover)
        more_pins = cover_pins | frozenset(
            i for i in range(n) if i not in cover_pins and rng.random() < 0.35
        )
        eq_cover = equilibria(n, edges, p, cover_pins, fields)
        eq_more = equilibria(n, edges, p, more_pins, fields)
        actual_cover = max(mismatch(x, p) for x in eq_cover)
        actual_more = max(mismatch(x, p) for x in eq_more)
        predicted_cover = n - sum(
            len(sign_closure(n, edges, p, cover_pins, fields, sign))
            for sign in (-1, 1)
        )
        predicted_more = n - sum(
            len(sign_closure(n, edges, p, more_pins, fields, sign))
            for sign in (-1, 1)
        )
        if (
            actual_cover != predicted_cover
            or actual_more != predicted_more
            or actual_more > actual_cover
        ):
            details = (
                n,
                edges,
                p,
                cover_pins,
                more_pins,
                fields,
                actual_cover,
                predicted_cover,
                actual_more,
                predicted_more,
            )
            raise AssertionError(
                f"interface-cover discrepancy at sample {sample}: {details}"
            )


def audit_counterexamples() -> None:
    paradox_edges = ((0, 1), (0, 3), (0, 4), (1, 2))
    paradox_p = (-1, 1, 1, 1, 1)
    paradox_fields = tuple(0.5 * value for value in paradox_p)
    eq_s = equilibria(5, paradox_edges, paradox_p, frozenset((3, 4)), paradox_fields)
    eq_t = equilibria(
        5, paradox_edges, paradox_p, frozenset((0, 3, 4)), paradox_fields
    )
    assert eq_s == [(1, 1, 1, 1, 1)]
    assert eq_t == [(-1, -1, -1, 1, 1), (-1, 1, 1, 1, 1)]
    assert max(mismatch(x, paradox_p) for x in eq_s) == 1
    assert max(mismatch(x, paradox_p) for x in eq_t) == 2

    interior_edges = ((0, 1), (0, 4), (0, 5), (1, 2), (1, 3))
    interior_p = (-1, 1, 1, 1, -1, -1)
    interior_fields = tuple(0.5 * value for value in interior_p)
    eq = equilibria(6, interior_edges, interior_p, frozenset(), interior_fields)
    expected = [
        (-1, -1, -1, -1, -1, -1),
        (-1, 1, 1, 1, -1, -1),
        (1, -1, -1, -1, 1, 1),
        (1, 1, 1, 1, 1, 1),
    ]
    assert eq == expected
    assert [mismatch(x, interior_p) for x in eq] == [3, 0, 6, 3]


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--decomposition-samples", type=int, default=50_000)
    parser.add_argument("--interface-samples", type=int, default=20_000)
    parser.add_argument("--fixed-audit-samples", type=int, default=20_000)
    parser.add_argument("--tree-samples", type=int, default=20_000)
    parser.add_argument("--decomposition-seed", type=int, default=19)
    parser.add_argument("--interface-seed", type=int, default=23)
    parser.add_argument("--fixed-audit-seed", type=int, default=29)
    parser.add_argument("--tree-seed", type=int, default=31)
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    audit_counterexamples()
    print("Propositions 4 and 5 (counterexamples): PASS")
    audit_decomposition(args.decomposition_samples, args.decomposition_seed)
    print(
        "Theorem 1 (two-sided characterization): PASS "
        f"({args.decomposition_samples} samples)"
    )
    audit_extremal_interface(args.interface_samples, args.interface_seed)
    print(
        "Theorem 2 (extremal sandwich and interface): PASS "
        f"({args.interface_samples} samples)"
    )
    audit_fixed_audit_reduction(
        args.fixed_audit_samples, args.fixed_audit_seed
    )
    print(
        "Theorem 3 (fixed-audit reduction): PASS "
        f"({args.fixed_audit_samples} samples)"
    )
    audit_tree_dp(args.tree_samples, args.tree_seed)
    print(f"Theorem 4 (tree audit): PASS ({args.tree_samples} samples)")


if __name__ == "__main__":
    main()
