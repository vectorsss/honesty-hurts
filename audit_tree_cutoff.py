#!/usr/bin/env python3
"""Audit the cutoff identity used in the proof of Theorem 5."""

from itertools import product
from random import Random


NEG = None


def brute_prefix(pairs, t):
    best = NEG
    for actions in product((0, 1), repeat=len(pairs)):
        if sum(actions) > t:
            continue
        values = []
        for pair, action in zip(pairs, actions):
            value = pair[action]
            if value is NEG:
                break
            values.append(value)
        else:
            score = sum(values)
            best = score if best is NEG else max(best, score)
    return best


def dual_prefix(pairs, t, n_bound):
    forced_plus = sum(a0 is NEG and a1 is not NEG for a0, a1 in pairs)
    if forced_plus > t or any(a0 is NEG and a1 is NEG for a0, a1 in pairs):
        return NEG
    answer = None
    for lam in range(n_bound + 1):
        value = t * lam
        for a0, a1 in pairs:
            if a0 is NEG:
                value += a1 - lam
            elif a1 is NEG:
                value += a0
            else:
                value += max(a0, a1 - lam)
        answer = value if answer is None else min(answer, value)
    return answer


def brute_suffix(pairs, t):
    best = NEG
    for actions in product((0, 1), repeat=len(pairs)):
        if sum(actions) < t:
            continue
        values = []
        for pair, action in zip(pairs, actions):
            value = pair[action]
            if value is NEG:
                break
            values.append(value)
        else:
            score = sum(values)
            best = score if best is NEG else max(best, score)
    return best


def dual_suffix(pairs, t, n_bound):
    minus_budget = len(pairs) - t
    forced_minus = sum(a0 is not NEG and a1 is NEG for a0, a1 in pairs)
    if forced_minus > minus_budget or any(
        a0 is NEG and a1 is NEG for a0, a1 in pairs
    ):
        return NEG
    answer = None
    for lam in range(n_bound + 1):
        value = minus_budget * lam
        for a0, a1 in pairs:
            if a0 is NEG:
                value += a1
            elif a1 is NEG:
                value += a0 - lam
            else:
                value += max(a1, a0 - lam)
        answer = value if answer is None else min(answer, value)
    return answer


def audit(samples=100_000, seed=20260728):
    rng = Random(seed)
    for sample in range(samples):
        d = rng.randrange(0, 9)
        n_bound = 10
        pairs = []
        for _ in range(d):
            kind = rng.randrange(3)
            if kind == 0:
                pairs.append((rng.randrange(n_bound + 1), NEG))
            elif kind == 1:
                pairs.append((NEG, rng.randrange(n_bound + 1)))
            else:
                pairs.append(
                    (rng.randrange(n_bound + 1), rng.randrange(n_bound + 1))
                )
        t = rng.randrange(d + 1)
        bp = brute_prefix(pairs, t)
        dp = dual_prefix(pairs, t, n_bound)
        bs = brute_suffix(pairs, t)
        ds = dual_suffix(pairs, t, n_bound)
        if (bp, bs) != (dp, ds):
            raise AssertionError((sample, pairs, t, bp, dp, bs, ds))
    print(f"cutoff identity, at-most and at-least forms: PASS ({samples} samples)")


if __name__ == "__main__":
    audit()
