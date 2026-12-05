#!/usr/bin/env python3
"""Audit the tree-selection recurrence of Theorem 5 on small trees.

Signature tables composed bottom-up, directly and through the cutoff
identity, are compared with tables found by exhaustive search.
"""

import argparse
from fractions import Fraction
from itertools import combinations, product
from math import ceil, floor
from random import Random


BOT = -1
ACTIONS = (-1, 1)


def neighborhoods(n: int, edges: tuple[tuple[int, int], ...]):
    rows = [[] for _ in range(n)]
    for u, v in edges:
        rows[u].append(v)
        rows[v].append(u)
    return tuple(tuple(row) for row in rows)


def rooted_tree(n: int, edges: tuple[tuple[int, int], ...], root: int = 0):
    nbrs = neighborhoods(n, edges)
    parent = [-2] * n
    parent[root] = -1
    order = [root]
    for v in order:
        for u in nbrs[v]:
            if u == parent[v]:
                continue
            assert parent[u] == -2
            parent[u] = v
            order.append(u)
    children = [tuple(u for u in nbrs[v] if parent[u] == v) for v in range(n)]
    subnodes = [set([v]) for v in range(n)]
    for v in reversed(order):
        for c in children[v]:
            subnodes[v].update(subnodes[c])
    return parent, children, tuple(tuple(sorted(s)) for s in subnodes), order


def masks(nodes: tuple[int, ...]):
    for bits in range(1 << len(nodes)):
        yield frozenset(nodes[j] for j in range(len(nodes)) if bits >> j & 1)


def exhaustive_signature(
    v: int,
    nodes: tuple[int, ...],
    parent: list[int],
    children: list[tuple[int, ...]],
    p: tuple[int, ...],
    pins: frozenset[int],
    fields: tuple[Fraction, ...],
) -> tuple[int, int, int, int]:
    """Exact maxima ordered as (q=-,z=-),(q=-,z=+),(q=+,z=-),(q=+,z=+)."""
    index = {u: j for j, u in enumerate(nodes)}
    result = []
    for q, z in product(ACTIONS, repeat=2):
        best = BOT
        for values in product(ACTIONS, repeat=len(nodes)):
            x = dict(zip(nodes, values))
            if x[v] != z:
                continue
            if any(x[u] != p[u] for u in pins):
                continue
            stable = True
            for u in nodes:
                if u in pins:
                    continue
                neighbor_sum = sum(x[c] for c in children[u])
                if u != v:
                    neighbor_sum += x[parent[u]]
                else:
                    neighbor_sum += q
                if x[u] * (fields[u] + neighbor_sum) < 0:
                    stable = False
                    break
            if stable:
                score = sum(x[u] != p[u] for u in nodes)
                best = max(best, score)
        result.append(best)
    return tuple(result)


def sig_get(sig: tuple[int, int, int, int], q: int, z: int) -> int:
    return sig[(q == 1) * 2 + (z == 1)]


def max_by_count(child_sigs, own_action: int):
    values = [0]
    for sig in child_sigs:
        nxt = [BOT] * (len(values) + 1)
        for count, base in enumerate(values):
            if base == BOT:
                continue
            for child_action in ACTIONS:
                gain = sig_get(sig, own_action, child_action)
                if gain == BOT:
                    continue
                nc = count + (child_action == 1)
                nxt[nc] = max(nxt[nc], base + gain)
        values = nxt
    return values


def compose_direct(
    v: int,
    child_sigs: tuple[tuple[int, int, int, int], ...],
    pin_v: bool,
    p_v: int,
    b_v: Fraction,
) -> tuple[int, int, int, int]:
    d = len(child_sigs)
    result = []
    for q, z in product(ACTIONS, repeat=2):
        if pin_v and z != p_v:
            result.append(BOT)
            continue
        values = max_by_count(child_sigs, z)
        best = BOT
        for ell, gain in enumerate(values):
            if gain == BOT:
                continue
            if pin_v or z * (b_v + q + 2 * ell - d) >= 0:
                best = max(best, gain + (z != p_v))
        result.append(best)
    return tuple(result)


def constrained_dual(
    pairs: tuple[tuple[int, int], ...],
    kind: str,
    threshold: int,
    max_lambda: int,
) -> int:
    """Exact max over binary choices using the cutoff/Lagrange identity."""
    # First establish non-emptiness and the attainable count interval.
    if any(a == BOT and b == BOT for a, b in pairs):
        return BOT
    min_plus = sum(a == BOT for a, b in pairs)
    max_plus = sum(b != BOT for a, b in pairs)
    if kind == "lower" and max_plus < threshold:
        return BOT
    if kind == "upper" and min_plus > threshold:
        return BOT

    candidates = []
    for lam in range(max_lambda + 1):
        if kind == "lower":
            terms = [
                max(
                    (() if a == BOT else (a,))
                    + (() if b == BOT else (b + lam,))
                )
                for a, b in pairs
            ]
            candidates.append(sum(terms) - lam * threshold)
        else:
            terms = [
                max(
                    (() if a == BOT else (a,))
                    + (() if b == BOT else (b - lam,))
                )
                for a, b in pairs
            ]
            candidates.append(sum(terms) + lam * threshold)
    return min(candidates)


def compose_dual(
    v: int,
    child_sigs: tuple[tuple[int, int, int, int], ...],
    pin_v: bool,
    p_v: int,
    b_v: Fraction,
    subtree_size: int,
) -> tuple[int, int, int, int]:
    d = len(child_sigs)
    result = []
    for q, z in product(ACTIONS, repeat=2):
        if pin_v and z != p_v:
            result.append(BOT)
            continue
        pairs = tuple(
            (sig_get(sig, z, -1), sig_get(sig, z, 1)) for sig in child_sigs
        )
        if pin_v:
            if any(a == BOT and b == BOT for a, b in pairs):
                value = BOT
            else:
                value = sum(max(x for x in (a, b) if x != BOT) for a, b in pairs)
        elif z == 1:
            rhs = Fraction(d) - b_v - q
            threshold = ceil(rhs / 2)
            value = constrained_dual(pairs, "lower", threshold, subtree_size)
        else:
            rhs = Fraction(d) - b_v - q
            threshold = floor(rhs / 2)
            value = constrained_dual(pairs, "upper", threshold, subtree_size)
        result.append(BOT if value == BOT else value + (z != p_v))
    return tuple(result)


def exhaustive_root_signature(
    nodes: tuple[int, ...],
    root: int,
    parent: list[int],
    children: list[tuple[int, ...]],
    p: tuple[int, ...],
    pins: frozenset[int],
    fields: tuple[Fraction, ...],
) -> tuple[int, int]:
    result = []
    for z in ACTIONS:
        best = BOT
        for values in product(ACTIONS, repeat=len(nodes)):
            x = dict(zip(nodes, values))
            if x[root] != z or any(x[u] != p[u] for u in pins):
                continue
            stable = True
            for u in nodes:
                if u in pins:
                    continue
                neighbor_sum = sum(x[c] for c in children[u])
                if u != root:
                    neighbor_sum += x[parent[u]]
                if x[u] * (fields[u] + neighbor_sum) < 0:
                    stable = False
                    break
            if stable:
                best = max(best, sum(x[u] != p[u] for u in nodes))
        result.append(best)
    return tuple(result)


def compose_root_direct(
    child_sigs: tuple[tuple[int, int, int, int], ...],
    pin_root: bool,
    p_root: int,
    b_root: Fraction,
) -> tuple[int, int]:
    d = len(child_sigs)
    answer = []
    for z in ACTIONS:
        if pin_root and z != p_root:
            answer.append(BOT)
            continue
        best = BOT
        for ell, gain in enumerate(max_by_count(child_sigs, z)):
            if gain == BOT:
                continue
            if pin_root or z * (b_root + 2 * ell - d) >= 0:
                best = max(best, gain + (z != p_root))
        answer.append(best)
    return tuple(answer)


def compose_root_dual(
    child_sigs: tuple[tuple[int, int, int, int], ...],
    pin_root: bool,
    p_root: int,
    b_root: Fraction,
    n: int,
) -> tuple[int, int]:
    d = len(child_sigs)
    answer = []
    for z in ACTIONS:
        if pin_root and z != p_root:
            answer.append(BOT)
            continue
        pairs = tuple(
            (sig_get(sig, z, -1), sig_get(sig, z, 1)) for sig in child_sigs
        )
        if pin_root:
            value = (
                BOT
                if any(a == BOT and b == BOT for a, b in pairs)
                else sum(max(x for x in (a, b) if x != BOT) for a, b in pairs)
            )
        elif z == 1:
            value = constrained_dual(
                pairs, "lower", ceil((Fraction(d) - b_root) / 2), n
            )
        else:
            value = constrained_dual(
                pairs, "upper", floor((Fraction(d) - b_root) / 2), n
            )
        answer.append(BOT if value == BOT else value + (z != p_root))
    return tuple(answer)


def root_table_from_children(n, p, fields, children, tables):
    result = {}
    options = [tuple(tables[c].items()) for c in children[0]]
    for choice in product(*options):
        child_sigs = tuple(item[0] for item in choice)
        child_cost = sum(item[1] for item in choice)
        for pin_root in (False, True):
            direct = compose_root_direct(
                child_sigs, pin_root, p[0], fields[0]
            )
            dual = compose_root_dual(
                child_sigs, pin_root, p[0], fields[0], n
            )
            if direct != dual:
                raise AssertionError(
                    ("root dual mismatch", child_sigs, pin_root, direct, dual)
                )
            cost = child_cost + pin_root
            result[direct] = min(result.get(direct, n + 1), cost)
    return result


def exhaustive_root_table(n, p, fields, parent, children, subnodes):
    result = {}
    for pins in masks(subnodes[0]):
        sig = exhaustive_root_signature(
            subnodes[0], 0, parent, children, p, pins, fields
        )
        result[sig] = min(result.get(sig, n + 1), len(pins))
    return result


def brute_tables(n, edges, p, fields):
    parent, children, subnodes, order = rooted_tree(n, edges)
    tables = []
    for v in range(n):
        table = {}
        for pins in masks(subnodes[v]):
            sig = exhaustive_signature(
                v, subnodes[v], parent, children, p, pins, fields
            )
            table[sig] = min(table.get(sig, n + 1), len(pins))
        tables.append(table)
    return parent, children, subnodes, order, tables


def composed_tables(n, p, fields, children, subnodes, order):
    tables: list[dict[tuple[int, int, int, int], int]] = [dict() for _ in range(n)]
    for v in reversed(order):
        options = [tuple(tables[c].items()) for c in children[v]]
        for choice in product(*options):
            child_sigs = tuple(item[0] for item in choice)
            child_cost = sum(item[1] for item in choice)
            for pin_v in (False, True):
                direct = compose_direct(v, child_sigs, pin_v, p[v], fields[v])
                dual = compose_dual(
                    v,
                    child_sigs,
                    pin_v,
                    p[v],
                    fields[v],
                    len(subnodes[v]),
                )
                if direct != dual:
                    raise AssertionError(
                        ("dual mismatch", v, child_sigs, pin_v, fields[v], direct, dual)
                    )
                cost = child_cost + pin_v
                tables[v][direct] = min(tables[v].get(direct, n + 1), cost)
    return tables


def audit(samples: int, seed: int, max_n: int):
    rng = Random(seed)
    denominators = (1, 2, 3, 4)
    for sample in range(1, samples + 1):
        n = rng.randint(1, max_n)
        edges = tuple((v, rng.randrange(v)) for v in range(1, n))
        p = tuple(rng.choice(ACTIONS) for _ in range(n))
        fields = tuple(
            Fraction(rng.randint(-2 * n, 2 * n), rng.choice(denominators))
            for _ in range(n)
        )
        parent, children, subnodes, order, oracle = brute_tables(
            n, edges, p, fields
        )
        composed = composed_tables(n, p, fields, children, subnodes, order)
        for v in range(n):
            if composed[v] != oracle[v]:
                raise AssertionError(
                    (
                        "signature-table mismatch",
                        sample,
                        n,
                        edges,
                        p,
                        fields,
                        v,
                        oracle[v],
                        composed[v],
                    )
                )
        root_oracle = exhaustive_root_table(
            n, p, fields, parent, children, subnodes
        )
        root_composed = root_table_from_children(
            n, p, fields, children, composed
        )
        if root_composed != root_oracle:
            raise AssertionError(
                (
                    "optimal-root-selection mismatch",
                    sample,
                    n,
                    edges,
                    p,
                    fields,
                    root_oracle,
                    root_composed,
                )
            )
    print(
        f"random trees (n <= {max_n}, rational fields): PASS "
        f"({samples} samples)"
    )


def audit_exhaustive(max_n: int):
    """Enumerate recursive rooted trees, signs, and fields in {-1,0,+1}."""
    instances = 0
    for n in range(1, max_n + 1):
        parent_choices = product(*(range(v) for v in range(1, n)))
        for parents in parent_choices:
            edges = tuple((v, parents[v - 1]) for v in range(1, n))
            for p in product(ACTIONS, repeat=n):
                for fields_raw in product((-1, 0, 1), repeat=n):
                    fields = tuple(Fraction(value) for value in fields_raw)
                    parent, children, subnodes, order, oracle = brute_tables(
                        n, edges, p, fields
                    )
                    composed = composed_tables(
                        n, p, fields, children, subnodes, order
                    )
                    if composed != oracle:
                        raise AssertionError(
                            (
                                "exhaustive signature-table mismatch",
                                n,
                                edges,
                                p,
                                fields,
                                oracle,
                                composed,
                            )
                        )
                    root_oracle = exhaustive_root_table(
                        n, p, fields, parent, children, subnodes
                    )
                    root_composed = root_table_from_children(
                        n, p, fields, children, composed
                    )
                    if root_composed != root_oracle:
                        raise AssertionError(
                            (
                                "exhaustive optimal-root-selection mismatch",
                                n,
                                edges,
                                p,
                                fields,
                                root_oracle,
                                root_composed,
                            )
                        )
                    instances += 1
    print(
        f"all trees (n <= {max_n}, fields in {{-1,0,+1}}): PASS "
        f"({instances} instances)"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=6000)
    parser.add_argument("--seed", type=int, default=20260729)
    parser.add_argument("--max-n", type=int, default=7)
    parser.add_argument("--exhaustive-max-n", type=int, default=4)
    args = parser.parse_args()
    if args.exhaustive_max_n:
        audit_exhaustive(args.exhaustive_max_n)
    audit(args.samples, args.seed, args.max_n)


if __name__ == "__main__":
    main()
