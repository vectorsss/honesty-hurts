#!/usr/bin/env python3
"""Audit the hardness gadget of Theorem 6 over all public profiles, for k = 1."""

from itertools import combinations, product


def build_instance(
    existential: tuple[str, ...],
    universal: tuple[str, ...],
    # A term is (sign, variables), sign +1 for all-positive and -1 for all-negative.
    terms: tuple[tuple[int, tuple[str, ...]], ...],
):
    variables = existential + universal
    k = len(existential)
    assert k >= 1
    rep = k + 1
    block_size = 2 * k + 4
    half = block_size // 2
    detector_load = len(terms) * rep
    clique_weight = detector_load + 1
    controller_weight = clique_weight * (block_size - 1) + detector_load + 1
    controller_field = block_size * controller_weight + 1

    names: list[str] = []
    private: list[int] = []
    field: list[int] = []
    blocks: dict[str, list[int]] = {}
    controllers: dict[str, tuple[int, int]] = {}
    detectors: list[tuple[int, int, tuple[str, ...]]] = []
    edges: dict[tuple[int, int], int] = {}

    def add_vertex(name: str, p: int, b: int) -> int:
        idx = len(names)
        names.append(name)
        private.append(p)
        field.append(b)
        return idx

    def add_edge(u: int, v: int, w: int) -> None:
        if u > v:
            u, v = v, u
        edges[u, v] = edges.get((u, v), 0) + w

    for var in variables:
        block = []
        for r in range(half):
            block.append(add_vertex(f"{var}:p:{r}", +1, 0))
        for r in range(half):
            block.append(add_vertex(f"{var}:n:{r}", -1, 0))
        blocks[var] = block
        for u, v in combinations(block, 2):
            add_edge(u, v, clique_weight)

    for var in existential:
        true_controller = add_vertex(f"{var}:T", +1, -controller_field)
        false_controller = add_vertex(f"{var}:F", -1, +controller_field)
        controllers[var] = (true_controller, false_controller)
        for u in blocks[var]:
            add_edge(true_controller, u, controller_weight)
            add_edge(false_controller, u, controller_weight)

    for term_idx, (sign, term_vars) in enumerate(terms):
        arity = len(term_vars)
        assert sign in (-1, +1)
        for copy in range(rep):
            bias = (
                -(arity - 1) * block_size if sign == +1 else +(arity - 1) * block_size
            )
            detector = add_vertex(f"term:{term_idx}:{copy}", sign, bias)
            detectors.append((detector, sign, term_vars))
            for var in term_vars:
                for u in blocks[var]:
                    add_edge(detector, u, 1)

    nbrs: list[list[tuple[int, int]]] = [[] for _ in names]
    for (u, v), w in edges.items():
        nbrs[u].append((v, w))
        nbrs[v].append((u, w))

    return {
        "names": tuple(names),
        "p": tuple(private),
        "b": tuple(field),
        "nbrs": tuple(tuple(row) for row in nbrs),
        "blocks": blocks,
        "controllers": controllers,
        "detectors": tuple(detectors),
        "k": k,
        "rep": rep,
        "block_size": block_size,
        "half": half,
        "baseline": len(variables) * half + 2 * len(existential),
        "B": len(variables) * half + 2 * len(existential) + (len(terms) - 1) * rep,
    }


def equilibria(instance, pins: frozenset[int]):
    n = len(instance["p"])
    p = instance["p"]
    b = instance["b"]
    nbrs = instance["nbrs"]
    for x in product((-1, +1), repeat=n):
        if any(x[i] != p[i] for i in pins):
            continue
        if any(
            i not in pins
            and x[i] * (b[i] + sum(w * x[j] for j, w in nbrs[i])) < 0
            for i in range(n)
        ):
            continue
        yield x


def profile_records(instance):
    """Precompute pin feasibility, strict deviations, and mismatch once."""
    n = len(instance["p"])
    p = instance["p"]
    b = instance["b"]
    nbrs = instance["nbrs"]
    records = []
    for x in product((-1, +1), repeat=n):
        honest = 0
        deviations = 0
        for i in range(n):
            if x[i] == p[i]:
                honest |= 1 << i
            if x[i] * (b[i] + sum(w * x[j] for j, w in nbrs[i])) < 0:
                deviations |= 1 << i
        records.append(
            (
                x,
                honest,
                deviations,
                sum(x[i] != p[i] for i in range(n)),
            )
        )
    return records


def worst_from_records(records, pin_mask):
    values = [
        mismatch
        for _x, honest, deviations, mismatch in records
        if pin_mask & ~honest == 0 and deviations & ~pin_mask == 0
    ]
    assert values
    return max(values)


def qbf_truth(existential, universal, terms):
    for x_values in product((-1, +1), repeat=len(existential)):
        x_assignment = dict(zip(existential, x_values))
        works = True
        for y_values in product((-1, +1), repeat=len(universal)):
            assignment = x_assignment | dict(zip(universal, y_values))
            formula = any(
                all(assignment[var] == sign for var in term_vars)
                for sign, term_vars in terms
            )
            if not formula:
                works = False
                break
        if works:
            return True
    return False


def logical_assignments(instance, pins: frozenset[int]):
    result = []
    for x in equilibria(instance, pins):
        logical = {}
        for var, block in instance["blocks"].items():
            free_actions = {x[u] for u in block if u not in pins}
            assert len(free_actions) == 1, (var, free_actions)
            logical[var] = next(iter(free_actions))

        false_terms = 0
        for detector, sign, term_vars in instance["detectors"]:
            truth = all(logical[v] == sign for v in term_vars)
            if detector not in pins:
                assert x[detector] == (sign if truth else -sign)
            false_terms += not truth

        mismatch = sum(a != q for a, q in zip(x, instance["p"]))
        result.append((tuple(sorted(logical.items())), mismatch, false_terms))
    return result


def audit():
    examples = (
        # exists e forall u: e OR (not e AND not u)
        (
            ("e",),
            ("u",),
            ((+1, ("e",)), (-1, ("e", "u"))),
            True,
        ),
        # exists e forall u: (e AND u) OR (not e AND not u), false
        (
            ("e",),
            ("u",),
            ((+1, ("e", "u")), (-1, ("e", "u"))),
            False,
        ),
    )

    for index, (existential, universal, terms, qbf_value) in enumerate(examples, 1):
        inst = build_instance(existential, universal, terms)
        n = len(inst["p"])
        robust_yes = False
        for size in range(inst["k"] + 1):
            for pin_tuple in combinations(range(n), size):
                pins = frozenset(pin_tuple)
                rows = logical_assignments(inst, pins)
                assert rows
                worst = max(row[1] for row in rows)
                if worst <= inst["B"]:
                    robust_yes = True
        assert robust_yes == qbf_value, (terms, robust_yes, qbf_value)
        print(
            f"example {index} (n = {n}, formula {str(qbf_value).lower()}), "
            "every intervention of size <= 1: PASS"
        )


def audit_formula_family():
    """Audit every one- and two-term monotone DNF over one E and one U bit."""
    existential = ("e",)
    universal = ("u",)
    possible_terms = (
        (+1, ("e",)),
        (+1, ("u",)),
        (+1, ("e", "u")),
        (-1, ("e",)),
        (-1, ("u",)),
        (-1, ("e", "u")),
    )
    checked = 0
    for term_count in (1, 2):
        for terms in combinations(possible_terms, term_count):
            inst = build_instance(existential, universal, terms)
            records = profile_records(inst)
            robust_yes = False
            n = len(inst["p"])
            # k=1: enumerate the empty intervention and every single-vertex
            # intervention, including blocks, controllers, and detectors.
            for pin in (None, *range(n)):
                pin_mask = 0 if pin is None else 1 << pin
                if worst_from_records(records, pin_mask) <= inst["B"]:
                    robust_yes = True
                    break
            expected = qbf_truth(existential, universal, terms)
            if robust_yes != expected:
                raise AssertionError((terms, robust_yes, expected))
            checked += 1
    print(
        f"all {checked} one- and two-term formulas, "
        "every intervention of size <= 1: PASS"
    )


if __name__ == "__main__":
    audit()
    audit_formula_family()
