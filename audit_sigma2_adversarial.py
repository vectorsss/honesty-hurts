#!/usr/bin/env python3
"""Audit the hardness gadget of Theorem 6 under arbitrary pin sets.

The proof of Theorem 6 shows that every equilibrium is determined by one
action per variable block. The script therefore enumerates these block states
instead of all profiles, which reaches budgets up to k = 4.
"""

from itertools import combinations, product
from random import Random

from audit_sigma2_small import build_instance, qbf_truth


def canonical_profile(instance, pins: frozenset[int], logical: dict[str, int]):
    """Build the unique profile induced by one logical block assignment."""
    p = instance["p"]
    x = [0] * len(p)

    for var, block in instance["blocks"].items():
        for u in block:
            x[u] = p[u] if u in pins else logical[var]

    for _var, (true_controller, false_controller) in instance[
        "controllers"
    ].items():
        x[true_controller] = (
            p[true_controller] if true_controller in pins else -1
        )
        x[false_controller] = (
            p[false_controller] if false_controller in pins else +1
        )

    for detector, sign, term_vars in instance["detectors"]:
        if detector in pins:
            x[detector] = p[detector]
        else:
            truth = all(logical[var] == sign for var in term_vars)
            x[detector] = sign if truth else -sign

    return tuple(x)


def allowed_logical_assignments(instance, pins: frozenset[int]):
    variables = tuple(instance["blocks"])
    forced = {}
    for var, (true_controller, false_controller) in instance[
        "controllers"
    ].items():
        true_pinned = true_controller in pins
        false_pinned = false_controller in pins
        if true_pinned ^ false_pinned:
            forced[var] = +1 if true_pinned else -1

    for values in product((-1, +1), repeat=len(variables)):
        logical = dict(zip(variables, values))
        if all(logical[var] == value for var, value in forced.items()):
            yield logical


def is_equilibrium(instance, pins: frozenset[int], x: tuple[int, ...]):
    p = instance["p"]
    b = instance["b"]
    nbrs = instance["nbrs"]
    if any(x[i] != p[i] for i in pins):
        return False
    return all(
        i in pins
        or x[i] * (b[i] + sum(w * x[j] for j, w in nbrs[i])) >= 0
        for i in range(len(x))
    )


def false_term_count(terms, logical):
    return sum(
        not all(logical[var] == sign for var in term_vars)
        for sign, term_vars in terms
    )


def audit_pin_set(instance, terms, pins):
    worst = -1
    seen = 0
    for logical in allowed_logical_assignments(instance, pins):
        x = canonical_profile(instance, pins, logical)
        assert is_equilibrium(instance, pins, x), (
            pins,
            logical,
            tuple(
                instance["names"][i]
                for i in range(len(x))
                if i not in pins
                and x[i]
                * (
                    instance["b"][i]
                    + sum(
                        w * x[j] for j, w in instance["nbrs"][i]
                    )
                )
                < 0
            ),
        )

        mismatch = sum(a != target for a, target in zip(x, instance["p"]))
        false_terms = false_term_count(terms, logical)
        lower = instance["baseline"] + false_terms * instance["rep"] - len(pins)
        upper = instance["baseline"] + false_terms * instance["rep"]
        assert lower <= mismatch <= upper, (
            pins,
            logical,
            lower,
            mismatch,
            upper,
        )
        worst = max(worst, mismatch)
        seen += 1
    assert seen
    return worst


def random_terms(rng, variables, count):
    terms = []
    for _ in range(count):
        arity = rng.randint(1, min(3, len(variables)))
        term_vars = tuple(rng.sample(variables, arity))
        terms.append((rng.choice((-1, +1)), term_vars))
    return tuple(terms)


def exhaustive_k2(rounds=30, seed=211):
    """Every pin set of size <=2 for random two-by-two QBFs."""
    rng = Random(seed)
    existential = ("e0", "e1")
    universal = ("u0", "u1")
    variables = existential + universal
    profiles_checked = 0
    interventions_checked = 0

    for _ in range(rounds):
        terms = random_terms(rng, variables, rng.randint(1, 4))
        instance = build_instance(existential, universal, terms)
        n = len(instance["p"])
        robust = False
        for size in range(instance["k"] + 1):
            for pin_tuple in combinations(range(n), size):
                pins = frozenset(pin_tuple)
                worst = audit_pin_set(instance, terms, pins)
                profiles_checked += sum(
                    1 for _ in allowed_logical_assignments(instance, pins)
                )
                interventions_checked += 1
                robust |= worst <= instance["B"]
        expected = qbf_truth(existential, universal, terms)
        assert robust == expected, (terms, robust, expected)

    print(
        f"exhaustive k = 2: PASS ({rounds} formulas, "
        f"{interventions_checked} interventions, "
        f"{profiles_checked} equilibrium profiles)"
    )


def random_larger(rounds=30, pins_per_formula=50, seed=223):
    """Random arbitrary pins for k in {2,3,4}, checked in the weighted game."""
    rng = Random(seed)
    profiles_checked = 0
    interventions_checked = 0

    for _ in range(rounds):
        k = rng.randint(2, 4)
        existential = tuple(f"e{i}" for i in range(k))
        universal = tuple(f"u{i}" for i in range(rng.randint(1, 3)))
        variables = existential + universal
        terms = random_terms(rng, variables, rng.randint(1, 6))
        instance = build_instance(existential, universal, terms)
        n = len(instance["p"])

        for _ in range(pins_per_formula):
            size = rng.randint(0, k)
            pins = frozenset(rng.sample(range(n), size))
            audit_pin_set(instance, terms, pins)
            profiles_checked += sum(
                1 for _ in allowed_logical_assignments(instance, pins)
            )
            interventions_checked += 1

    print(
        f"random k in {{2,3,4}}: PASS ({rounds} formulas, "
        f"{interventions_checked} interventions, "
        f"{profiles_checked} equilibrium profiles)"
    )


if __name__ == "__main__":
    exhaustive_k2()
    random_larger()
