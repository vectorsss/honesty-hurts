# When More Honesty Hurts: Computational Audits

Audit scripts for the paper

> Chi Zhao and Anastasiia Chelnokova. *When More Honesty Hurts: Robust
> Interventions in Public–Private Opinion Networks.* AAAI-27.

The scripts test the paper's characterizations, dynamic programs and hardness
gadgets on small instances, by exhaustive enumeration and random sampling.
Theorem and proposition numbers are the same in the AAAI version and in the
extended version.

## Requirements

Python 3.10 or later. The scripts use only the standard library, so there is
nothing to install.

## Running

Called without arguments, each script runs at the scale reported in the paper
and prints one `PASS` line per check. A failed check raises `AssertionError`
together with the instance that failed.

```bash
python3 audit.py
python3 audit_tree_selection.py
python3 audit_tree_cutoff.py
python3 audit_sigma2_small.py
python3 audit_sigma2_adversarial.py
```

| Script | Result | Time |
|---|---|---|
| `audit.py` | Theorems 1–4, Propositions 4 and 5 | about 1 min |
| `audit_tree_selection.py` | Theorem 5 | about 2 min |
| `audit_tree_cutoff.py` | Cutoff identity in the proof of Theorem 5 | a few seconds |
| `audit_sigma2_small.py` | Hardness gadget of Theorem 6, all profiles | about 1 min |
| `audit_sigma2_adversarial.py` | Hardness gadget of Theorem 6, arbitrary pins | under 30 s |

Times were measured on an Apple M1 Max with Python 3.12; all five take about
five minutes. `AUDIT_RESULTS.txt` records the output. `audit.py` and
`audit_tree_selection.py` take options for sample sizes and seeds (see
`--help`); the defaults are the values used in the paper.

## What each audit samples

Except for the Theorem 6 gadget, all public weights are 1. An equilibrium is a
public profile that respects the pins and in which every unpinned agent plays
a best response; ties are allowed.

- **Theorem 1** (`audit.py`, 50,000 instances, seed 19). The number of agents
  $n$ is uniform on $\{2,\dots,9\}$. An edge probability is drawn uniformly
  from $[0.1, 0.9]$, and each public edge is present independently with that
  probability. Private opinions are uniform on $\{-1,+1\}$, each agent is
  pinned independently with probability 0.35, and effective fields are uniform
  on the multiples of $1/2$ in $[-n, n]$. All $2^n$ public profiles are
  enumerated. The private profile must be the unique equilibrium exactly when
  both strict same-sign closures are complete.
- **Theorem 2** (`audit.py`, 20,000 instances, seed 23). Same distribution.
  The script checks $L \le W \le U \le 2L$. It then adds pins until every
  cross-sign edge is covered and checks $W = n - |\mathrm{cl}_+| -
  |\mathrm{cl}_-|$. Finally it pins each remaining agent with probability
  0.35, checks the identity again, and checks that $W$ did not increase.
- **Theorem 3** (`audit.py`, 20,000 instances, seed 29). Random simple cubic
  bipartite graphs with 3, 4 or 5 vertices per side, built from three random
  perfect matchings and rejected unless the matchings are disjoint. One side
  has private opinion $+1$ and the other $-1$; each field is $-2$ times the
  private opinion, and nothing is pinned. The script checks the bijection
  between equilibria and independent dominating sets, that no profile has a
  best-response tie, and that $W(\varnothing) = n - \iota(G)$.
- **Theorem 4** (`audit.py`, 20,000 instances, seed 31). $n$ is uniform on
  $\{1,\dots,11\}$, and the tree is a random recursive tree: vertex $v$ joins
  a uniformly chosen earlier vertex. Opinions, pins and fields are drawn as
  for Theorem 1. The dynamic program must equal the largest mismatch over all
  equilibria.
- **Propositions 4 and 5** (`audit.py`). The complete lists of equilibria and
  their mismatch values for both counterexamples.
- **Theorem 5** (`audit_tree_selection.py`). First, all 8,250 instances with
  $n \le 4$: every recursive tree, every private profile and every field
  vector in $\{-1,0,1\}^n$. Then 6,000 random instances (seed 20260729) with
  $n$ uniform on $\{1,\dots,7\}$, random recursive trees, and fields $a/b$
  with $a$ uniform on $[-2n, 2n]$ and $b$ uniform on $\{1,2,3,4\}$. For every
  vertex, the table of minimum pin counts per subtree signature is composed
  bottom-up from the children's tables and compared with the table found by
  exhaustive search over pins and profiles. Each composition is computed
  directly and through the cutoff identity, and the two must agree. The root
  table of optimal selections is compared in the same way.
- **Cutoff identity** (`audit_tree_cutoff.py`, 100,000 instances, seed
  20260728). Up to 8 children with values in $\{0,\dots,10\}$, where one of a
  child's two actions may be infeasible. Brute force is compared with the
  identity, for both the at-most and the at-least cardinality constraint.
- **Theorem 6, all profiles** (`audit_sigma2_small.py`). The gadget is built
  for $k = 1$, and all public profiles are enumerated. This covers two example
  formulas and all 21 one- and two-term monotone formulas over one existential
  and one universal variable, each with every intervention of size at most 1.
  The robust-intervention answer must equal the truth value of the formula.
  For the two examples, the script also checks that unpinned agents in a block
  act alike and that every unpinned detector acts as its term says.
- **Theorem 6, arbitrary pins** (`audit_sigma2_adversarial.py`). The proof
  shows that every equilibrium is determined by one action per variable
  block, so the script enumerates these block states instead of all profiles.
  It covers 30 random formulas with two existential and two universal
  variables (seed 211), each with every intervention of size at most 2, for
  29,376 interventions and 429,600 profiles. It then covers 30 random formulas
  with $k \in \{2,3,4\}$ (seed 223), each with 50 random pin sets, for 1,500
  interventions and 56,780 profiles. Every profile must be an equilibrium,
  every unpinned detector must act as its term says, and the mismatch-gap
  bounds must hold. In the exhaustive part, the robust-intervention answer must
  also equal the truth value of the formula.

## License

MIT. See `LICENSE`.
