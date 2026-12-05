# Covering Triangular Grids with Multiplicity (`arXiv:2307.13257v1`)

Lean 4 formalization of Abdul Basit, Alexander Clifton, and Paul Horn,
*"Covering triangular grids with multiplicity"*, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
megatheorem axioms.

## Formalization Notes

### Source Notes and Formalization notes (`arXiv:2307.13257v1`)

All line numbers and labels below refer to `main.tex`
(`arXiv:2307.13257v1`, submitted 2023-07-25).

### 1. Non-bounding hyperplanes intersecting all $d + 1$ faces in dimension $d \ge 3$

**Locations (`arXiv:2307.13257v1`)**:
- Proof of Theorem `prop:1ce2ce`(b), line 622
- Proof of Theorem `prop:1ce2ce`(c), line 654
- Proof of Theorem `3below`(a), lines 785 and 793
- Proof of Theorem `3below`(b), line 821

**Statement in source**:
In each of these five proofs, the argument asserts that a hyperplane $H$ which is not one of the
$d + 1$ bounding hyperplanes $H_0 = \{x_1 + \dots + x_d = n - 1\}$ and $H_i = \{x_i = 0\}$
($1 \le i \le d$) cannot intersect every face of $T_d(n)$ (and therefore intersects at most $d$ of
the $d + 1$ face interiors $T_{d-1}(n - d)$). In line 622, this is further used to conclude that
covering all $d + 1$ face interiors once with non-bounding hyperplanes requires at least
$\lceil (d + 1)(n - d) / d \rceil$ hyperplanes.

**Discrepancy and formal counterexamples (`Papers/arxiv_2307_13257/Errata.lean`)**:
While the assertion holds in dimension $d = 2$ (where a non-bounding line intersects at most two
of the three open edges of a triangle) and holds in all dimensions for *standard* hyperplanes
(every non-bounding standard hyperplane is parallel to and disjoint from one bounding hyperplane),
it does not hold for general affine hyperplanes when $d \ge 3$:

1. **Single hyperplane hitting all $d + 1$ strict face interiors** (`nonBounding_intersects_all_face_interiors`):
   For every $d \ge 3$ and $n \ge d + 3$, the non-bounding hyperplane $H = \{x_1 + x_2 = 2\}$
   contains a strict face-interior point (lying on exactly one bounding hyperplane) in every one of
   the $d + 1$ faces of $T_d(n)$:
   - on $x_1 = 0$: $(0, 2, 1, \dots, 1)$ (coordinate sum $d < n - 1$);
   - on $x_2 = 0$: $(2, 0, 1, \dots, 1)$ (coordinate sum $d < n - 1$);
   - on $x_i = 0$ ($i \ge 3$): $(1, 1, \dots, 0_i, \dots, 1)$ (coordinate sum $d - 1 < n - 1$);
   - on $\sum_{j=1}^d x_j = n - 1$: $(1, 1, n - d, 1, \dots, 1)$ (all coordinates $\ge 1$, sum $n - 1$).

2. **Refutation of the aggregate face-interior 1-cover bound in line 622**
   (`face_interior_one_cover_counterexample_3_9`, `face_interior_one_cover_counterexample_general`):
   For every $d \ge 3$ and every $n$ with $d^2 < n + d$, any strict face-interior point
   $(x_1, \dots, x_d) \in T_d(n)$ satisfies $1 \le x_1 + x_2 \le n - 2$ (having $x_1 + x_2 = 0$
   puts the point on both $x_1 = 0$ and $x_2 = 0$; having $x_1 + x_2 = n - 1$ forces $x_3 = 0$ and
   $\sum x_j = n - 1$). Thus the $n - 2$ non-bounding hyperplanes $\{x_1 + x_2 = c \mid 1 \le c \le n - 2\}$
   cover every strict face-interior point of all $d + 1$ faces, yet
   $$n - 2 < \frac{(d + 1)(n - d)}{d}.$$
   In particular, for $d = 3$ and $n = 9$, $7$ non-bounding planes suffice whereas the line 622
   double-counting formula yields $\lceil 4 \cdot 6 / 3 \rceil = 8$.

**Impact and resolution in the formalization**:
- **Theorem `prop:1ce2ce`(b)** ($f(n, d, 2) = n + \lceil n / d \rceil$): **repaired unconditionally**
  for general hyperplane covers in `HigherDimSmallK.lean` (`thm_prop_1ce2ce_b`). Instead of
  face-interior double counting, after reducing to the case where $x_1 = 0$ has multiplicity $1$,
  let $s$ be the least nonnegative integer with $x_1 = s$ absent from $\mathcal{C}$. Slicing at
  $x_1 = 0$ and $x_1 = s$ gives $|\mathcal{C}| \ge s + n$ and
  $(d - 1) |\mathcal{C}| \ge d n - s$, whose sum yields $d |\mathcal{C}| \ge (d + 1) n$ directly.
- **Theorem `prop:1ce2ce`(c) and Theorem `3below`(a)–(b)**:
  - For **standard hyperplane covers** (`stdCoverNum`), every non-bounding standard hyperplane
    avoids its parallel face, so the face-interior double-counting inequality
    (`std_face_interior_double_count`) holds unconditionally and yields complete unconditional
    proofs of Theorem `prop:1ce2ce`(c) (`thm_prop_1ce2ce_c_std`), Theorem `3below`(a)
    (`thm_3below_a_std`), Theorem `3below`(b) (`thm_3below_b_std`), and the line 841 Remark
    (`stdCoverNum_ge_three_of_lt`).
  - For **general hyperplane covers** (`coverNum`), the intermediate range
    $k - 1 \le d \le 2k - 4$ of Theorem `3below`(b) is proved unconditionally via a unified
    $(s, t)$-slice induction (`thm_3below_b_st_step`), which in particular establishes
    $f(n, 3, 4) = \frac{12}{5} n + O(1)$ unconditionally (`thm_3below_b_3_4`), while slicing
    gives the unconditional lower bound $f(n, 3, 3) \ge \frac{11}{6} n$
    (`coverNum_3_3_lower_11_6`). The remaining inductive steps in Theorem `prop:1ce2ce`(c) and
    Theorem `3below`(a)–(b) are formalized unconditionally (`thm_prop_1ce2ce_c_of_base`,
    `thm_3below_a_of_base`, `thm_3below_b_of_base`) modulo the base diagonals $d = 2j - 3$
    ($j \ge 3$) and $d = j - 2$ ($j \ge 5$), where the source proofs rely on the face-intersection
    step.

### 2. Minor typographical notes (`arXiv:2307.13257v1`)

1. **Line 212 (proof of Theorem `20mod3`(a))**: The vertices of the central triangle $Y$ for
   $T_2(3j + 2)$ are printed as $(j, j), (j + 1, j), (j + 1, j)$ instead of
   $(j, j), (j + 1, j), (j, j + 1)$ (Figure 2, line 225, draws $(3, 3), (4, 3), (3, 4)$).
   `Fractional2D.lean` uses the intended point $(j, j + 1)$.
2. **Line 570 (proof of Theorem `partialpr`)**: "the number of vertical and diagonal lines is
   $\sum_{i=1}^{k-1} \beta_i$ and $\sum_{i=1}^{k-1} \gamma_i$" repeats "vertical" where
   "horizontal" is intended.
3. **Lines 752 and 761 (proof of Proposition `upboundall`, even $d$)**: The diagonal hyperplanes
   in block $B_j$ are printed as $x_1 + \dots + x_d = n - 1 - j$ for
   $c \in \{(j - 1)\lceil n/M \rceil, \dots, j\lceil n/M \rceil - 1\}$ instead of
   $x_1 + \dots + x_d = n - 1 - c$ (as in the odd-$d$ case at line 726). `HigherDimUpper.lean`
   uses the intended $x_1 + \dots + x_d = n - 1 - c$.
4. **Line 837 (proof of Theorem `3below`(b))**: For odd $d$ with $k - 2 < d \le 2k - 3$, the
   parameter $r$ is printed as $r = k - (d + 1/2)$ instead of $r = k - (d + 1)/2$.
   `HigherDimUpper.lean` uses the intended $r = k - (d + 1)/2$.

## Source & Attribution

- **Title**: Covering triangular grids with multiplicity
- **Authors**: Abdul Basit, Alexander Clifton, Paul Horn
- **Version formalized**: `arXiv:2307.13257v1` (2023-07-25), https://arxiv.org/abs/2307.13257
- **Original copyright & license**: Copyright (c) 2023 the author(s), licensed under
  [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
  ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), provided without warranties.
- **Modifications**: Mathematical statements, definitions, and proofs translated and formalized in
  Lean 4 (AI-generated adapted work); no endorsement by the original authors is implied.
- **Source TeX**: `main.tex` (with license metadata in
  `SOURCE_LICENSE.txt`).

## Scope & Upfront Disclosure

All definitions and theorems are stated on the canonical affine hyperplane carrier
`HyperplaneArrangement.AffineHyperplane ℝ (Fin d → ℝ)` (imported from
`PaperLib.Geometry.HyperplaneArrangement.AffineArrangement`) inside
`namespace Papers.arxiv_2307_13257`.

- **Unconditionally formalized for general hyperplane covers (`coverNum`, `fractionalCoverNum`)**:
  - Section 2: Theorems `1mod3`, `20mod3`(a), `20mod3`(b), `2int` ($k \in \{1, 2, 3, 4\}$),
    Observation `boundary`, Proposition `upper`, Theorem `partialpr`.
  - Section 3: Observation `d-2`, Theorem `prop:1ce2ce`(a), Theorem `prop:1ce2ce`(b) (repaired
    unconditionally via a minimal-missing-slice argument), Propositions `prop:f2d`, `conjfails`,
    and `upboundall`, upper bounds for Theorem `prop:1ce2ce`(c) and Theorem `3below`(a)–(b), the
    dimension-antitonicity Remark (line 841), plus the unconditional general-cover bounds
    $f(n, 3, 3) \ge \frac{11}{6} n$ and $f(n, 3, 4) = \frac{12}{5} n + O(1)$.
  - Section 4: Formal `Prop` statements of Conjectures `duality`, `c:d=3`, `c:constantexists`,
    `megaconjecture` and Questions `q:cdkfractionalnew`, `q:1modhalf`, `q:conditional1`,
    `q:conditional2`, together with complete proofs of all implications stated in Section 4.
- **Affected by a face-intersection discrepancy in `arXiv:2307.13257v1` (see [Formalization Notes](#formalization-notes))**:
  - The proofs of Theorem `prop:1ce2ce`(b)–(c) and Theorem `3below`(a)–(b) in the source invoke the
    claim that a non-bounding hyperplane in $\mathbb{R}^d$ can intersect at most $d$ faces of
    $T_d(n)$ (lines 622, 654, 785, 793, 821). For $d \ge 3$ and $n \ge d + 3$, the non-bounding
    hyperplane $x_1 + x_2 = 2$ intersects the strict interiors of all $d + 1$ faces, and the
    aggregate face-interior 1-cover double-counting bound at line 622 also fails for $d \ge 3$ and
    $d^2 < n + d$ (e.g. $d = 3, n = 9$: $7$ planes cover all face interiors vs. the claimed $\ge 8$).
    Both counterexamples are formally proved in `Errata.lean`.
  - For **standard hyperplane covers** (`stdCoverNum`), every non-bounding standard hyperplane
    misses its parallel face, so Theorem `prop:1ce2ce`(c), Theorem `3below`(a), Theorem `3below`(b),
    and the Remark at line 841 are all proved unconditionally (`thm_prop_1ce2ce_c_std`,
    `thm_3below_a_std`, `thm_3below_b_std`, `stdCoverNum_ge_three_of_lt`).
  - For **general hyperplane covers** (`coverNum`), Theorem `prop:1ce2ce`(b) is proved
    unconditionally (`thm_prop_1ce2ce_b`), $(d, k) = (3, 4)$ in Theorem `3below`(b) is proved
    unconditionally (`thm_3below_b_3_4`), and Theorems `prop:1ce2ce`(c) and `3below`(a)–(b) are
    unconditionally reduced (`thm_prop_1ce2ce_c_of_base`, `thm_3below_a_of_base`,
    `thm_3below_b_of_base`) to the exact boundary base diagonals $d = 2j - 3$ ($j \ge 3$) and
    $d = j - 2$ ($j \ge 5$).

## Module Layout

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2307_13257.lean` | Public umbrella re-exporting all submodules |
| `Papers/arxiv_2307_13257/Defs.lean` | Triangular grids $T_d(n)$, standard/bounding hyperplanes, $k$-covers, $f(n, d, k)$, $f_{\mathrm{std}}(n, d, k)$, $f^*(n, d)$, weak LP duality |
| `Papers/arxiv_2307_13257/Symmetry.lean` | Coordinate-swap and barycentric-flip symmetries, Observation `boundary`, dimension antitonicity (`coverNum_antitone_dim`) |
| `Papers/arxiv_2307_13257/Geometry.lean` | Coordinate slicing (`obs_slice_coord`), Observation `d-2`, standard face-interior double counting (`std_face_interior_double_count`) |
| `Papers/arxiv_2307_13257/Fractional2D1.lean` | 2D fractional-cover builders, $S_3$-symmetric mass duality, hyperplane classification, triangle-boundary and slope-$+1$ symmetry lemmas |
| `Papers/arxiv_2307_13257/Fractional2D.lean` | Theorems `1mod3`, `20mod3`(a), `20mod3`(b), and $f^*(n, 2)$ linear/upper bounds |
| `Papers/arxiv_2307_13257/Integer2D1.lean` | Theorem `2int` ($f(n, 2, k)$ for $k \in \{1, 2, 3, 4\}$) |
| `Papers/arxiv_2307_13257/Integer2D.lean` | Proposition `upper` and Theorem `partialpr` (monotone standard covers) |
| `Papers/arxiv_2307_13257/HigherDimUpper.lean` | Propositions `prop:f2d`, `conjfails`, `upboundall`, `upboundSlope`, and higher-dimensional upper bounds |
| `Papers/arxiv_2307_13257/HigherDimSmallK.lean` | Theorem `prop:1ce2ce`(a), amended Theorem `prop:1ce2ce`(b), general $d$-inductive and $(s, t)$-inductive steps, standard double-count step |
| `Papers/arxiv_2307_13257/HigherDimLower.lean` | Theorem `prop:1ce2ce`(c) and Theorem `3below`(a)–(b) (unconditional for `stdCoverNum`, conditional base-case reductions + $(3, 3)$ and $(3, 4)$ general-cover bounds) |
| `Papers/arxiv_2307_13257/Conjectures.lean` | Section 4 conjectures/questions and proofs of all Section 4 implications |
| `Papers/arxiv_2307_13257/Errata.lean` | Formal counterexamples to the face-intersection claim and line 622 double-counting inequality |

## Source-to-Lean Correspondence

| Source label (`main.tex`:line) | Lean declaration(s) | Status |
|:--- |:--- |:--- |
| Theorem `1mod3` (112) | `thm_1mod3` | Exact |
| Theorem `20mod3`(a) (194) | `thm_20mod3_a` | Exact (typo at line 212 fixed) |
| Theorem `20mod3`(b) (195) | `thm_20mod3_b` | Exact |
| Eq. `eq:fractionaltointegerbound` (368) | `mul_fractionalCoverNum_le_coverNum`, `fractionalCoverNum_two_bounds` | Exact |
| Theorem `2int` (375) | `thm_2int_k1`, `thm_2int_k2`, `thm_2int_k3`, `thm_2int_k4`, `thm_2int` | Exact |
| Observation `boundary` (386) | `obs_boundary_cover`, `obs_boundary_std`, `obs_boundary`, `obs_boundary_std_bound` | Exact |
| Conjecture `duality` (476) | `ConjectureDuality`, `questionFractionalLower_implies_duality` | Exact |
| Proposition `upper` (481) | `prop_upper`, `prop_upper_cover` | Exact |
| Theorem `partialpr` (537) | `IsMonotoneStdCover`, `thm_partialpr` | Exact (zero additive error) |
| Theorem `prop:1ce2ce`(a) (597) | `thm_prop_1ce2ce_a`, `thm_prop_1ce2ce_a_std` | Exact |
| Theorem `prop:1ce2ce`(b) (598) | `thm_prop_1ce2ce_b`, `thm_prop_1ce2ce_b_std` | Repaired unconditionally (see `## Formalization Notes`) |
| Theorem `prop:1ce2ce`(c) (599) | `thm_prop_1ce2ce_c_std`, `thm_prop_1ce2ce_c_of_base`, `coverNum_3_3_lower_11_6`, `stdCoverNum_three_upper` | Standard covers unconditional; general covers reduced to $d = 3$ base case (see `## Formalization Notes`) |
| Observation `d-2` (603) | `obs_d_sub_two`, `obs_d_sub_two_std`, `obs_slice_coord` | Exact |
| Proposition `prop:f2d` (688) | `prop_f2d` | Exact |
| Proposition `conjfails` (701) | `prop_conjfails`, `stdCoverNum_3_3_strictly_beats_fractional` | Exact |
| Proposition `upboundall` (714) | `upboundSlope`, `prop_upboundall_odd`, `prop_upboundall_even` | Exact (typos at lines 752, 761 fixed) |
| Theorem `3below`(a) (770) | `thm_3below_a_std`, `thm_3below_a_upper`, `thm_3below_a_of_base` | Standard covers unconditional; general covers reduced to $d = 2j - 3$ ($j \ge 3$) base cases (see `## Formalization Notes`) |
| Theorem `3below`(b) (771) | `thm_3below_b_std`, `thm_3below_b_upper`, `thm_3below_b_3_4`, `thm_3below_b_of_base` | Standard covers and $(3, 4)$ general covers unconditional; general covers reduced to $d = 2j - 3$ ($j \ge 3$) and $d = j - 2$ ($j \ge 5$) (see `## Formalization Notes`) |
| Remark (841) | `coverNum_antitone_dim`, `stdCoverNum_ge_three_of_lt`, `coverNum_ge_three_of_base` | Exact |
| Section 4 Questions & Conjectures (849–899) | `QuestionFractionalLower`, `ConjectureDimThree`, `QuestionOddDimIntegral`, `ConjectureLinearExists`, `QuestionSlopeAsymptotic`, `QuestionSlopeShift`, `MegaConjecture`, `megaConjecture_implies_*`, `upboundSlope_asymptotic`, `upboundSlope_shift` | Exact |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2307_13257'
lake exe axioms --module 'Papers.arxiv_2307_13257'
```
