module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talat Nazir and Sergei Silvestrov,
   "Generalized Iterated Function System and Common Attractors of Generalized Hutchinson Operators
   in Dislocated Metric Spaces", arXiv:2306.00729 (v1), https://arxiv.org/abs/2306.00729.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md. -/
public import PaperLib.Topology.MetricSpace.DislocatedMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.DislocatedMetricSpace.Hutchinson
public import PaperLib.Topology.MetricSpace.DislocatedMetricSpace.Hyperspace
public import PaperLib.Topology.MetricSpace.DislocatedMetricSpace.Topology

import Mathlib.Tactic

/-!
# Generalized Iterated Function Systems and Generalized Hutchinson Operators

This module formalizes Section 2 of Talat Nazir and Sergei Silvestrov, *Generalized Iterated
Function System and Common Attractors of Generalized Hutchinson Operators in Dislocated Metric
Spaces* (`arXiv:2306.00729v1`, `main.tex`, lines 522–623).

1. **Generalized Hutchinson pair operators**: `Papers.arxiv_2306_00729.hutchinsonOp`,
   `Papers.arxiv_2306_00729.hutchinsonLeft`, `Papers.arxiv_2306_00729.hutchinsonRight`, and
   the complete inductive proof for all $N \ge 1$ that `(hutchinsonLeft hd hfg, hutchinsonRight hd
   hfg)` is a generalized contraction pair on $(\mathcal{C}(X), H_\delta)$ with contraction
   constant `DislocatedMetric.maxFactor α`
   (`Papers.arxiv_2306_00729.prop21_hutchinson_contraction`,
   `Papers.arxiv_2306_00729.prop21_hausdorffDist_le`).
2. **Generalized rational contractions**: `Papers.arxiv_2306_00729.rationalMax`
   ($M_{T, S}(U, V)$), `Papers.arxiv_2306_00729.IsGenRationalContraction`, termwise and
   boundedness APIs, the general implication from `DislocatedMetric.IsGenContractionPair`
   (`Papers.arxiv_2306_00729.isGenRationalContraction_of_isGenContractionPair`), and its
   instantiation to finite Hutchinson pairs
   (`Papers.arxiv_2306_00729.prop21_isGenRationalContraction`).
3. **Generalized iterated function systems (GIFS)**: `Papers.arxiv_2306_00729.IsGIFS` and
   `Papers.arxiv_2306_00729.IsGIFS.isGenRationalContraction`.
4. **Common attractors and basins of attraction**: `Papers.arxiv_2306_00729.IsCommonAttractor`,
   `Papers.arxiv_2306_00729.basinOfAttraction`, global-basin sufficient criterion
   (`Papers.arxiv_2306_00729.IsCommonAttractor.of_global`,
   `Papers.arxiv_2306_00729.basinOfAttraction_eq_univ_of_global`), uniqueness under a generalized
   contraction pair (`Papers.arxiv_2306_00729.IsCommonAttractor.isGenContractionPair_unique`),
   the literal closed-bounded hyperspace formulation
   `Papers.arxiv_2306_00729.IsClosedBoundedCommonAttractor` and
   `Papers.arxiv_2306_00729.closedBoundedBasinOfAttraction` at set-iterate level alongside a
   complete-metric counterexample showing Hutchinson operators need not preserve
   `ClosedBoundedSubsets δ` (`Papers.arxiv_2306_00729.erratum_def24_hutchinson_not_closed`), and a
   concrete non-metric, non-partial-metric witness on $(\mathbb{R}, \delta_{3/2})$.

## Main declarations

- `Papers.arxiv_2306_00729.hutchinsonOp`, `Papers.arxiv_2306_00729.hutchinsonLeft`,
  `Papers.arxiv_2306_00729.hutchinsonRight`,
  `Papers.arxiv_2306_00729.prop21_hutchinson_contraction`,
  `Papers.arxiv_2306_00729.prop21_hausdorffDist_le`.
- `Papers.arxiv_2306_00729.rationalMax`, `Papers.arxiv_2306_00729.rationalMax_nonneg`,
  `Papers.arxiv_2306_00729.rationalMax_le_iff`,
  `Papers.arxiv_2306_00729.IsGenRationalContraction`,
  `Papers.arxiv_2306_00729.isGenRationalContraction_of_isGenContractionPair`,
  `Papers.arxiv_2306_00729.prop21_isGenRationalContraction`.
- `Papers.arxiv_2306_00729.IsGIFS`,
  `Papers.arxiv_2306_00729.IsGIFS.isGenRationalContraction`.
- `Papers.arxiv_2306_00729.IsCommonAttractor`,
  `Papers.arxiv_2306_00729.IsCommonAttractor.of_global`,
  `Papers.arxiv_2306_00729.IsCommonAttractor.isGenContractionPair_unique`,
  `Papers.arxiv_2306_00729.basinOfAttraction`,
  `Papers.arxiv_2306_00729.isOpen_basinOfAttraction`,
  `Papers.arxiv_2306_00729.subset_basinOfAttraction`,
  `Papers.arxiv_2306_00729.basinOfAttraction_eq_univ_of_global`,
  `Papers.arxiv_2306_00729.IsClosedBoundedCommonAttractor`,
  `Papers.arxiv_2306_00729.closedBoundedBasinOfAttraction`,
  `Papers.arxiv_2306_00729.erratum_def24_hutchinson_not_closed`,
  `Papers.arxiv_2306_00729.exists_isGIFS_isCommonAttractor_skewThreeHalvesDist`.

## Source correspondence

- `main.tex`, Section 2 (`lines 522–623`):
  - Proposition 2.1 (`lines 530–574`): `Papers.arxiv_2306_00729.hutchinsonOp`,
    `Papers.arxiv_2306_00729.hutchinsonLeft`, `Papers.arxiv_2306_00729.hutchinsonRight`,
    `Papers.arxiv_2306_00729.prop21_hutchinson_contraction`,
    `Papers.arxiv_2306_00729.prop21_hausdorffDist_le`.
  - Definition 2.2 and Remark (`lines 576–602`): `Papers.arxiv_2306_00729.rationalMax`,
    `Papers.arxiv_2306_00729.rationalMax_def`,
    `Papers.arxiv_2306_00729.le_rationalMax_1`–`le_rationalMax_8`,
    `Papers.arxiv_2306_00729.rationalMax_nonneg`,
    `Papers.arxiv_2306_00729.rationalMax_le_iff`,
    `Papers.arxiv_2306_00729.IsGenRationalContraction`,
    `Papers.arxiv_2306_00729.isGenRationalContraction_of_isGenContractionPair`,
    `Papers.arxiv_2306_00729.prop21_isGenRationalContraction`.
  - Definition 2.3 (`lines 604–607`): `Papers.arxiv_2306_00729.IsGIFS`,
    `Papers.arxiv_2306_00729.isGIFS_def`, `Papers.arxiv_2306_00729.isGIFS_iff`,
    `Papers.arxiv_2306_00729.IsGIFS.isGenRationalContraction`.
  - Definition 2.4 (`lines 609–622`): `Papers.arxiv_2306_00729.IsCommonAttractor`,
    `Papers.arxiv_2306_00729.isCommonAttractor_def`,
    `Papers.arxiv_2306_00729.isCommonAttractor_iff`,
    `Papers.arxiv_2306_00729.IsCommonAttractor.fixed_left`,
    `Papers.arxiv_2306_00729.IsCommonAttractor.fixed_right`,
    `Papers.arxiv_2306_00729.IsCommonAttractor.of_global`,
    `Papers.arxiv_2306_00729.IsCommonAttractor.isGenContractionPair_unique`,
    `Papers.arxiv_2306_00729.basinOfAttraction`,
    `Papers.arxiv_2306_00729.isOpen_basinOfAttraction`,
    `Papers.arxiv_2306_00729.subset_basinOfAttraction`,
    `Papers.arxiv_2306_00729.subset_basinOfAttraction_of_isOpen`,
    `Papers.arxiv_2306_00729.basinOfAttraction_eq_univ_of_global` (on `CompactSubsets δ`,
    matching $T, S : \mathcal{C}(X) \to \mathcal{C}(X)$), together with the literal
    $\mathcal{B}(X)$ (`ClosedBoundedSubsets δ`) formulation
    `Papers.arxiv_2306_00729.IsClosedBoundedCommonAttractor`,
    `Papers.arxiv_2306_00729.closedBoundedBasinOfAttraction`, and the counterexample
    `Papers.arxiv_2306_00729.erratum_def24_hutchinson_not_closed`.

## Formalization notes

In Definition 2.4 (`main.tex`, lines 609–622), the manuscript writes "closed and bounded subset"
($\mathcal{B}(X)$) whereas Proposition 2.1, Definition 2.2, and Sections 3–4 define $T, S$ on
$\mathcal{C}(X)$ (`DislocatedMetric.CompactSubsets δ`). Indeed,
`Papers.arxiv_2306_00729.erratum_def24_hutchinson_not_closed` shows on a complete metric space
that a $1/2$-contraction can map a closed bounded set to a non-closed set, so Hutchinson operators
do not preserve $\mathcal{B}(X)$ in general. We therefore preserve
`Papers.arxiv_2306_00729.IsCommonAttractor` and `Papers.arxiv_2306_00729.basinOfAttraction` on
`CompactSubsets δ` for Sections 2–4, and also formalize the literal $\mathcal{B}(X)$ definition at
set-iterate level (`Papers.arxiv_2306_00729.IsClosedBoundedCommonAttractor`,
`Papers.arxiv_2306_00729.closedBoundedBasinOfAttraction`). In Proposition 2.1 (`lines 557–574`),
the compiled proof sketch works out $N = 2$ with a typo $f_2(A_2)$ for $g_2(A_2)$;
`Papers.arxiv_2306_00729.prop21_hutchinson_contraction` establishes the full statement for all
$N \ge 1$.
-/

public section

namespace Papers.arxiv_2306_00729

open PaperLib.DislocatedMetric

/-! ### Finite Hutchinson Pair Operators -/

section HutchinsonPair

/-- Finite Hutchinson operator $T(U) = \bigcup_{i : \mathrm{Fin}\,N} f_i(U)$ on
`DislocatedMetric.CompactSubsets δ` for a nonempty finite family of
$\tau_\delta^{\mathrm{HS}}$-continuous self-maps. -/
def hutchinsonOp {X : Type*} {δ : X → X → ℝ} {N : ℕ} [NeZero N] (f : Fin N → X → X)
    (hf : ∀ i, @Continuous X X (hsTopology δ) (hsTopology δ) (f i))
    (U : CompactSubsets δ) : CompactSubsets δ :=
  compactHutchinsonOp f hf U

/-- Definitional unfolding of `Papers.arxiv_2306_00729.hutchinsonOp`. -/
lemma hutchinsonOp_def {X : Type*} {δ : X → X → ℝ} {N : ℕ} [NeZero N] (f : Fin N → X → X)
    (hf : ∀ i, @Continuous X X (hsTopology δ) (hsTopology δ) (f i))
    (U : CompactSubsets δ) :
    hutchinsonOp f hf U = compactHutchinsonOp f hf U := by
  unfold hutchinsonOp; rfl

/-- Underlying set carrier of `Papers.arxiv_2306_00729.hutchinsonOp f hf U`. -/
@[simp, grind =]
lemma coe_hutchinsonOp {X : Type*} {δ : X → X → ℝ} {N : ℕ} [NeZero N] (f : Fin N → X → X)
    (hf : ∀ i, @Continuous X X (hsTopology δ) (hsTopology δ) (f i))
    (U : CompactSubsets δ) :
    ((hutchinsonOp f hf U : CompactSubsets δ) : Set X) = setHutchinsonOp f (U : Set X) :=
  coe_compactHutchinsonOp f hf U

/-- Left finite Hutchinson operator $T(U) = \bigcup_{i : \mathrm{Fin}\,N} f_i(U)$ associated with
a nonempty finite family of generalized contraction pairs $(f_i, g_i)$, using automatic
$\tau_\delta^{\mathrm{HS}}$-continuity of each $f_i$. -/
def hutchinsonLeft {X : Type*} {δ : X → X → ℝ} {N : ℕ} [NeZero N]
    (hd : IsDislocatedMetric δ) {f g : Fin N → X → X} {α : Fin N → ℝ}
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) :
    CompactSubsets δ → CompactSubsets δ :=
  hutchinsonOp f fun i ↦ hd.continuous_hsTopology_left_of_isGenContractionPair (hfg i)

/-- Definitional unfolding of `Papers.arxiv_2306_00729.hutchinsonLeft`. -/
lemma hutchinsonLeft_def {X : Type*} {δ : X → X → ℝ} {N : ℕ} [NeZero N]
    (hd : IsDislocatedMetric δ) {f g : Fin N → X → X} {α : Fin N → ℝ}
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) (U : CompactSubsets δ) :
    hutchinsonLeft hd hfg U =
      hutchinsonOp f
        (fun i ↦ hd.continuous_hsTopology_left_of_isGenContractionPair (hfg i)) U := by
  unfold hutchinsonLeft; rfl

/-- Underlying set carrier of `Papers.arxiv_2306_00729.hutchinsonLeft hd hfg U`. -/
@[simp, grind =]
lemma coe_hutchinsonLeft {X : Type*} {δ : X → X → ℝ} {N : ℕ} [NeZero N]
    (hd : IsDislocatedMetric δ) {f g : Fin N → X → X} {α : Fin N → ℝ}
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) (U : CompactSubsets δ) :
    ((hutchinsonLeft hd hfg U : CompactSubsets δ) : Set X) = setHutchinsonOp f (U : Set X) := by
  rw [hutchinsonLeft_def, coe_hutchinsonOp]

/-- Right finite Hutchinson operator $S(U) = \bigcup_{i : \mathrm{Fin}\,N} g_i(U)$ associated with
a nonempty finite family of generalized contraction pairs $(f_i, g_i)$, using automatic
$\tau_\delta^{\mathrm{HS}}$-continuity of each $g_i$. -/
def hutchinsonRight {X : Type*} {δ : X → X → ℝ} {N : ℕ} [NeZero N]
    (hd : IsDislocatedMetric δ) {f g : Fin N → X → X} {α : Fin N → ℝ}
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) :
    CompactSubsets δ → CompactSubsets δ :=
  hutchinsonOp g fun i ↦ hd.continuous_hsTopology_right_of_isGenContractionPair (hfg i)

/-- Definitional unfolding of `Papers.arxiv_2306_00729.hutchinsonRight`. -/
lemma hutchinsonRight_def {X : Type*} {δ : X → X → ℝ} {N : ℕ} [NeZero N]
    (hd : IsDislocatedMetric δ) {f g : Fin N → X → X} {α : Fin N → ℝ}
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) (U : CompactSubsets δ) :
    hutchinsonRight hd hfg U =
      hutchinsonOp g
        (fun i ↦ hd.continuous_hsTopology_right_of_isGenContractionPair (hfg i)) U := by
  unfold hutchinsonRight; rfl

/-- Underlying set carrier of `Papers.arxiv_2306_00729.hutchinsonRight hd hfg U`. -/
@[simp, grind =]
lemma coe_hutchinsonRight {X : Type*} {δ : X → X → ℝ} {N : ℕ} [NeZero N]
    (hd : IsDislocatedMetric δ) {f g : Fin N → X → X} {α : Fin N → ℝ}
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) (U : CompactSubsets δ) :
    ((hutchinsonRight hd hfg U : CompactSubsets δ) : Set X) = setHutchinsonOp g (U : Set X) := by
  rw [hutchinsonRight_def, coe_hutchinsonOp]

/-- For any $N \ge 1$ and any family of generalized contraction pairs $(f_i, g_i)$ with constants
$\alpha_i \in [0, 1)$, the pair of finite Hutchinson operators
(`Papers.arxiv_2306_00729.hutchinsonLeft`, `Papers.arxiv_2306_00729.hutchinsonRight`) forms a
generalized contraction pair on $(\mathcal{C}(X), H_\delta)$ with factor
`DislocatedMetric.maxFactor α`. -/
theorem prop21_hutchinson_contraction {X : Type*} {δ : X → X → ℝ}
    {N : ℕ} [NeZero N] (hd : IsDislocatedMetric δ)
    {f g : Fin N → X → X} {α : Fin N → ℝ}
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) :
    IsGenContractionPair (fun A B : CompactSubsets δ ↦ hausdorffDist δ A B)
      (maxFactor α) (hutchinsonLeft hd hfg) (hutchinsonRight hd hfg) :=
  hd.isGenContractionPair_compactHutchinsonOp hfg

/-- Explicit dislocated Hausdorff contraction inequality
$H_\delta(T(U), S(V)) \le \alpha_*\,H_\delta(U, V)$ for finite Hutchinson operators associated
with generalized contraction pairs for all $N \ge 1$. -/
theorem prop21_hausdorffDist_le {X : Type*} {δ : X → X → ℝ}
    {N : ℕ} [NeZero N] (hd : IsDislocatedMetric δ)
    {f g : Fin N → X → X} {α : Fin N → ℝ}
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i))
    (U V : CompactSubsets δ) :
    hausdorffDist δ (hutchinsonLeft hd hfg U) (hutchinsonRight hd hfg V) ≤
      maxFactor α * hausdorffDist δ U V :=
  (prop21_hutchinson_contraction hd hfg).le_mul U V

end HutchinsonPair

/-! ### Generalized Rational Contractions -/

section RationalContraction

/-- Eight-term rational maximum $M_{T, S}(U, V)$ controlling generalized rational contractive pairs
with respect to a real-valued distance $\rho$. -/
noncomputable def rationalMax {Y : Type*} (ρ : Y → Y → ℝ) (T S : Y → Y) (U V : Y) : ℝ :=
  max (ρ U V)
    (max (ρ U (T U))
      (max (ρ V (S V))
        (max ((ρ U (S V) + ρ V (T U)) / 2)
          (max (ρ V (S V) * (1 + ρ V (T U)) / (1 + ρ U V))
            (max (ρ V (S V) * (1 + ρ U (T U)) / (1 + ρ U V))
              (max (ρ V (T U) * (1 + ρ V (T U)) / (1 + ρ U V))
                (ρ V (T U) * (1 + ρ U (T U)) / (1 + ρ U V))))))))

/-- Definitional unfolding of `Papers.arxiv_2306_00729.rationalMax`. -/
lemma rationalMax_def {Y : Type*} (ρ : Y → Y → ℝ) (T S : Y → Y) (U V : Y) :
    rationalMax ρ T S U V =
      max (ρ U V)
        (max (ρ U (T U))
          (max (ρ V (S V))
            (max ((ρ U (S V) + ρ V (T U)) / 2)
              (max (ρ V (S V) * (1 + ρ V (T U)) / (1 + ρ U V))
                (max (ρ V (S V) * (1 + ρ U (T U)) / (1 + ρ U V))
                  (max (ρ V (T U) * (1 + ρ V (T U)) / (1 + ρ U V))
                    (ρ V (T U) * (1 + ρ U (T U)) / (1 + ρ U V)))))))) := by
  unfold rationalMax; rfl

/-- First term bound: $\rho(U, V) \le M_{T, S}(U, V)$. -/
lemma le_rationalMax_1 {Y : Type*} (ρ : Y → Y → ℝ) (T S : Y → Y) (U V : Y) :
    ρ U V ≤ rationalMax ρ T S U V :=
  le_max_left _ _

/-- Second term bound: $\rho(U, T(U)) \le M_{T, S}(U, V)$. -/
lemma le_rationalMax_2 {Y : Type*} (ρ : Y → Y → ℝ) (T S : Y → Y) (U V : Y) :
    ρ U (T U) ≤ rationalMax ρ T S U V :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- Third term bound: $\rho(V, S(V)) \le M_{T, S}(U, V)$. -/
lemma le_rationalMax_3 {Y : Type*} (ρ : Y → Y → ℝ) (T S : Y → Y) (U V : Y) :
    ρ V (S V) ≤ rationalMax ρ T S U V :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Fourth term bound: $\frac{1}{2}(\rho(U, S(V)) + \rho(V, T(U))) \le M_{T, S}(U, V)$. -/
lemma le_rationalMax_4 {Y : Type*} (ρ : Y → Y → ℝ) (T S : Y → Y) (U V : Y) :
    (ρ U (S V) + ρ V (T U)) / 2 ≤ rationalMax ρ T S U V :=
  (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- Fifth term bound:
$\rho(V, S(V))\bigl(1 + \rho(V, T(U))\bigr) / \bigl(1 + \rho(U, V)\bigr) \le M_{T, S}(U, V)$. -/
lemma le_rationalMax_5 {Y : Type*} (ρ : Y → Y → ℝ) (T S : Y → Y) (U V : Y) :
    ρ V (S V) * (1 + ρ V (T U)) / (1 + ρ U V) ≤ rationalMax ρ T S U V :=
  (le_max_left _ _).trans
    ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

/-- Sixth term bound:
$\rho(V, S(V))\bigl(1 + \rho(U, T(U))\bigr) / \bigl(1 + \rho(U, V)\bigr) \le M_{T, S}(U, V)$. -/
lemma le_rationalMax_6 {Y : Type*} (ρ : Y → Y → ℝ) (T S : Y → Y) (U V : Y) :
    ρ V (S V) * (1 + ρ U (T U)) / (1 + ρ U V) ≤ rationalMax ρ T S U V :=
  (le_max_left _ _).trans
    ((le_max_right _ _).trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))

/-- Seventh term bound:
$\rho(V, T(U))\bigl(1 + \rho(V, T(U))\bigr) / \bigl(1 + \rho(U, V)\bigr) \le M_{T, S}(U, V)$. -/
lemma le_rationalMax_7 {Y : Type*} (ρ : Y → Y → ℝ) (T S : Y → Y) (U V : Y) :
    ρ V (T U) * (1 + ρ V (T U)) / (1 + ρ U V) ≤ rationalMax ρ T S U V :=
  (le_max_left _ _).trans
    ((le_max_right _ _).trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))

/-- Eighth term bound:
$\rho(V, T(U))\bigl(1 + \rho(U, T(U))\bigr) / \bigl(1 + \rho(U, V)\bigr) \le M_{T, S}(U, V)$. -/
lemma le_rationalMax_8 {Y : Type*} (ρ : Y → Y → ℝ) (T S : Y → Y) (U V : Y) :
    ρ V (T U) * (1 + ρ U (T U)) / (1 + ρ U V) ≤ rationalMax ρ T S U V :=
  (le_max_right _ _).trans
    ((le_max_right _ _).trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))

/-- Nonnegativity of `Papers.arxiv_2306_00729.rationalMax` whenever $\rho$ is pointwise
nonnegative. -/
theorem rationalMax_nonneg {Y : Type*} {ρ : Y → Y → ℝ} (hρ : ∀ x y, 0 ≤ ρ x y)
    (T S : Y → Y) (U V : Y) : 0 ≤ rationalMax ρ T S U V :=
  (hρ U V).trans (le_rationalMax_1 ρ T S U V)

/-- Upper-bound characterization of `Papers.arxiv_2306_00729.rationalMax` in terms of its eight
terms. -/
theorem rationalMax_le_iff {Y : Type*} {ρ : Y → Y → ℝ} {T S : Y → Y} {U V : Y} {r : ℝ} :
    rationalMax ρ T S U V ≤ r ↔
      ρ U V ≤ r ∧ ρ U (T U) ≤ r ∧ ρ V (S V) ≤ r ∧
      (ρ U (S V) + ρ V (T U)) / 2 ≤ r ∧
      ρ V (S V) * (1 + ρ V (T U)) / (1 + ρ U V) ≤ r ∧
      ρ V (S V) * (1 + ρ U (T U)) / (1 + ρ U V) ≤ r ∧
      ρ V (T U) * (1 + ρ V (T U)) / (1 + ρ U V) ≤ r ∧
      ρ V (T U) * (1 + ρ U (T U)) / (1 + ρ U V) ≤ r := by
  rw [rationalMax_def]
  simp only [max_le_iff]

/-- A pair of self-maps $(T, S)$ on $(Y, \rho)$ is a *generalized rational contraction* with
constant $\alpha \in [0, 1)$ if $\rho(T(U), S(V)) \le \alpha\,M_{T, S}(U, V)$ for all
$U, V \in Y$. -/
def IsGenRationalContraction {Y : Type*} (ρ : Y → Y → ℝ) (α : ℝ) (T S : Y → Y) : Prop :=
  0 ≤ α ∧ α < 1 ∧ ∀ U V, ρ (T U) (S V) ≤ α * rationalMax ρ T S U V

/-- Definitional unfolding of `Papers.arxiv_2306_00729.IsGenRationalContraction`. -/
lemma isGenRationalContraction_def {Y : Type*} (ρ : Y → Y → ℝ) (α : ℝ) (T S : Y → Y) :
    IsGenRationalContraction ρ α T S =
      (0 ≤ α ∧ α < 1 ∧ ∀ U V, ρ (T U) (S V) ≤ α * rationalMax ρ T S U V) := by
  unfold IsGenRationalContraction; rfl

/-- Unfolding characterization of `Papers.arxiv_2306_00729.IsGenRationalContraction`. -/
@[grind =]
lemma isGenRationalContraction_iff {Y : Type*} {ρ : Y → Y → ℝ} {α : ℝ} {T S : Y → Y} :
    IsGenRationalContraction ρ α T S ↔
      0 ≤ α ∧ α < 1 ∧ ∀ U V, ρ (T U) (S V) ≤ α * rationalMax ρ T S U V := Iff.rfl

/-- Nonnegativity of the contraction constant in a generalized rational contraction pair. -/
lemma IsGenRationalContraction.nonneg {Y : Type*} {ρ : Y → Y → ℝ} {α : ℝ} {T S : Y → Y}
    (h : IsGenRationalContraction ρ α T S) : 0 ≤ α := h.1

/-- Strict bound $\alpha < 1$ in a generalized rational contraction pair. -/
lemma IsGenRationalContraction.lt_one {Y : Type*} {ρ : Y → Y → ℝ} {α : ℝ} {T S : Y → Y}
    (h : IsGenRationalContraction ρ α T S) : α < 1 := h.2.1

/-- Pointwise rational contraction inequality for a generalized rational contraction pair. -/
lemma IsGenRationalContraction.le_mul {Y : Type*} {ρ : Y → Y → ℝ} {α : ℝ} {T S : Y → Y}
    (h : IsGenRationalContraction ρ α T S) (U V : Y) :
    ρ (T U) (S V) ≤ α * rationalMax ρ T S U V := h.2.2 U V

/-- Every generalized contraction pair $(T, S)$ with respect to $\rho$ is a generalized rational
contraction pair with the same constant $\alpha$. -/
theorem isGenRationalContraction_of_isGenContractionPair
    {Y : Type*} {ρ : Y → Y → ℝ} {α : ℝ} {T S : Y → Y}
    (hTS : IsGenContractionPair ρ α T S) :
    IsGenRationalContraction ρ α T S :=
  isGenRationalContraction_iff.mpr ⟨hTS.nonneg, hTS.lt_one, fun U V ↦
    (hTS.le_mul U V).trans (mul_le_mul_of_nonneg_left (le_rationalMax_1 ρ T S U V) hTS.nonneg)⟩

/-- Finite Hutchinson operators associated with a family of generalized contraction pairs form a
generalized rational contraction pair on $(\mathcal{C}(X), H_\delta)$ with contraction constant
`DislocatedMetric.maxFactor α`. -/
theorem prop21_isGenRationalContraction {X : Type*} {δ : X → X → ℝ}
    {N : ℕ} [NeZero N] (hd : IsDislocatedMetric δ)
    {f g : Fin N → X → X} {α : Fin N → ℝ}
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i)) :
    IsGenRationalContraction (fun A B : CompactSubsets δ ↦ hausdorffDist δ A B)
      (maxFactor α) (hutchinsonLeft hd hfg) (hutchinsonRight hd hfg) :=
  isGenRationalContraction_of_isGenContractionPair (prop21_hutchinson_contraction hd hfg)

end RationalContraction

/-! ### Generalized Iterated Function Systems (GIFS) -/

section GIFS

/-- Predicate expressing that two $N$-tuples of self-maps $f, g : \mathrm{Fin}\,N \to X \to X$
with factor tuple $\alpha : \mathrm{Fin}\,N \to \mathbb{R}$ form a *generalized iterated
function system (GIFS)* on $(X, \delta)$, i.e. each $(f_i, g_i)$ is a generalized contraction pair
with constant $\alpha_i$. -/
@[expose]
def IsGIFS {X : Type*} (δ : X → X → ℝ) {N : ℕ} (f g : Fin N → X → X)
    (α : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, IsGenContractionPair δ (α i) (f i) (g i)

/-- Definitional unfolding of `Papers.arxiv_2306_00729.IsGIFS`. -/
lemma isGIFS_def {X : Type*} (δ : X → X → ℝ) {N : ℕ} (f g : Fin N → X → X)
    (α : Fin N → ℝ) :
    IsGIFS δ f g α = (∀ i : Fin N, IsGenContractionPair δ (α i) (f i) (g i)) := rfl

/-- Unfolding characterization of `Papers.arxiv_2306_00729.IsGIFS`. -/
@[grind =]
lemma isGIFS_iff {X : Type*} {δ : X → X → ℝ} {N : ℕ} {f g : Fin N → X → X}
    {α : Fin N → ℝ} :
    IsGIFS δ f g α ↔ ∀ i : Fin N, IsGenContractionPair δ (α i) (f i) (g i) := Iff.rfl

/-- Componentwise extraction of the $i$-th generalized contraction pair from a GIFS. -/
lemma IsGIFS.isGenContractionPair {X : Type*} {δ : X → X → ℝ} {N : ℕ}
    {f g : Fin N → X → X} {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α) (i : Fin N) :
    IsGenContractionPair δ (α i) (f i) (g i) :=
  hgifs i

/-- Nonnegativity of `DislocatedMetric.maxFactor α` for a nonempty GIFS. -/
theorem IsGIFS.maxFactor_nonneg {X : Type*} {δ : X → X → ℝ} {N : ℕ} [NeZero N]
    {f g : Fin N → X → X} {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α) :
    0 ≤ maxFactor α :=
  PaperLib.DislocatedMetric.maxFactor_nonneg fun i ↦ (hgifs.isGenContractionPair i).nonneg

/-- Strict bound `DislocatedMetric.maxFactor α < 1` for a nonempty GIFS. -/
theorem IsGIFS.maxFactor_lt_one {X : Type*} {δ : X → X → ℝ} {N : ℕ} [NeZero N]
    {f g : Fin N → X → X} {α : Fin N → ℝ} (hgifs : IsGIFS δ f g α) :
    maxFactor α < 1 :=
  PaperLib.DislocatedMetric.maxFactor_lt_one fun i ↦ (hgifs.isGenContractionPair i).lt_one

/-- The finite Hutchinson pair (`Papers.arxiv_2306_00729.hutchinsonLeft`,
`Papers.arxiv_2306_00729.hutchinsonRight`) generated by any nonempty GIFS on a dislocated
metric space $(X, \delta)$ is a generalized rational contraction pair on
$(\mathcal{C}(X), H_\delta)$ with constant `DislocatedMetric.maxFactor α`. -/
theorem IsGIFS.isGenRationalContraction {X : Type*} {δ : X → X → ℝ} {N : ℕ} [NeZero N]
    (hd : IsDislocatedMetric δ) {f g : Fin N → X → X} {α : Fin N → ℝ}
    (hgifs : IsGIFS δ f g α) :
    IsGenRationalContraction (fun A B : CompactSubsets δ ↦ hausdorffDist δ A B)
      (maxFactor α) (hutchinsonLeft hd hgifs) (hutchinsonRight hd hgifs) :=
  prop21_isGenRationalContraction hd hgifs

end GIFS

/-! ### Common Attractors and Basins of Attraction -/

section CommonAttractor

/-- A compact subset $U \in \mathcal{C}(X)$ is a *common attractor* of $T, S : \mathcal{C}(X)
\to \mathcal{C}(X)$ if $T(U) = U$, $S(U) = U$, and there exists an open basin
$V \supseteq U$ in $\tau_\delta^{\mathrm{HS}}$ such that for every $B \in \mathcal{C}(X)$ with
$B \subseteq V$, both $H_\delta(T^k(B), U) \to 0$ and $H_\delta(S^k(B), U) \to 0$. -/
def IsCommonAttractor {X : Type*} (δ : X → X → ℝ)
    (T S : CompactSubsets δ → CompactSubsets δ) (U : CompactSubsets δ) : Prop :=
  T U = U ∧ S U = U ∧
    ∃ V : Set X, @IsOpen X (hsTopology δ) V ∧ (U : Set X) ⊆ V ∧
      ∀ B : CompactSubsets δ, (B : Set X) ⊆ V →
        Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) B) U) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k ↦ hausdorffDist δ ((S^[k]) B) U) Filter.atTop (nhds 0)

/-- Definitional unfolding of `Papers.arxiv_2306_00729.IsCommonAttractor`. -/
lemma isCommonAttractor_def {X : Type*} (δ : X → X → ℝ)
    (T S : CompactSubsets δ → CompactSubsets δ) (U : CompactSubsets δ) :
    IsCommonAttractor δ T S U =
      (T U = U ∧ S U = U ∧
        ∃ V : Set X, @IsOpen X (hsTopology δ) V ∧ (U : Set X) ⊆ V ∧
          ∀ B : CompactSubsets δ, (B : Set X) ⊆ V →
            Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) B) U) Filter.atTop (nhds 0) ∧
            Filter.Tendsto (fun k ↦ hausdorffDist δ ((S^[k]) B) U) Filter.atTop (nhds 0)) := by
  unfold IsCommonAttractor; rfl

/-- Unfolding characterization of `Papers.arxiv_2306_00729.IsCommonAttractor`. -/
@[grind =]
lemma isCommonAttractor_iff {X : Type*} {δ : X → X → ℝ}
    {T S : CompactSubsets δ → CompactSubsets δ} {U : CompactSubsets δ} :
    IsCommonAttractor δ T S U ↔
      T U = U ∧ S U = U ∧
        ∃ V : Set X, @IsOpen X (hsTopology δ) V ∧ (U : Set X) ⊆ V ∧
          ∀ B : CompactSubsets δ, (B : Set X) ⊆ V →
            Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) B) U) Filter.atTop (nhds 0) ∧
            Filter.Tendsto (fun k ↦ hausdorffDist δ ((S^[k]) B) U) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Left fixed-point invariance $T(U) = U$ of a common attractor. -/
lemma IsCommonAttractor.fixed_left {X : Type*} {δ : X → X → ℝ}
    {T S : CompactSubsets δ → CompactSubsets δ} {U : CompactSubsets δ}
    (h : IsCommonAttractor δ T S U) : T U = U := h.1

/-- Right fixed-point invariance $S(U) = U$ of a common attractor. -/
lemma IsCommonAttractor.fixed_right {X : Type*} {δ : X → X → ℝ}
    {T S : CompactSubsets δ → CompactSubsets δ} {U : CompactSubsets δ}
    (h : IsCommonAttractor δ T S U) : S U = U := h.2.1

/-- Sufficient global-attraction criterion for `Papers.arxiv_2306_00729.IsCommonAttractor`,
taking the open basin to be `Set.univ`. -/
theorem IsCommonAttractor.of_global {X : Type*} {δ : X → X → ℝ}
    {T S : CompactSubsets δ → CompactSubsets δ} {U : CompactSubsets δ}
    (hT : T U = U) (hS : S U = U)
    (hTconv : ∀ B : CompactSubsets δ,
      Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) B) U) Filter.atTop (nhds 0))
    (hSconv : ∀ B : CompactSubsets δ,
      Filter.Tendsto (fun k ↦ hausdorffDist δ ((S^[k]) B) U) Filter.atTop (nhds 0)) :
    IsCommonAttractor δ T S U :=
  ⟨hT, hS, Set.univ, @isOpen_univ X (hsTopology δ), Set.subset_univ _,
    fun B _ ↦ ⟨hTconv B, hSconv B⟩⟩

/-- The *basin of attraction* of $U \in \mathcal{C}(X)$ under $T, S : \mathcal{C}(X) \to
\mathcal{C}(X)$: the union of all $\tau_\delta^{\mathrm{HS}}$-open subsets $V \supseteq U$ such
that $H_\delta(T^k(B), U) \to 0$ and $H_\delta(S^k(B), U) \to 0$ for every $B \in \mathcal{C}(X)$
with $B \subseteq V$. -/
def basinOfAttraction {X : Type*} (δ : X → X → ℝ)
    (T S : CompactSubsets δ → CompactSubsets δ) (U : CompactSubsets δ) : Set X :=
  ⋃₀ {V : Set X | @IsOpen X (hsTopology δ) V ∧ (U : Set X) ⊆ V ∧
    ∀ B : CompactSubsets δ, (B : Set X) ⊆ V →
      Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) B) U) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ hausdorffDist δ ((S^[k]) B) U) Filter.atTop (nhds 0)}

/-- Definitional unfolding of `Papers.arxiv_2306_00729.basinOfAttraction`. -/
lemma basinOfAttraction_def {X : Type*} (δ : X → X → ℝ)
    (T S : CompactSubsets δ → CompactSubsets δ) (U : CompactSubsets δ) :
    basinOfAttraction δ T S U =
      ⋃₀ {V : Set X | @IsOpen X (hsTopology δ) V ∧ (U : Set X) ⊆ V ∧
        ∀ B : CompactSubsets δ, (B : Set X) ⊆ V →
          Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) B) U) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun k ↦ hausdorffDist δ ((S^[k]) B) U) Filter.atTop (nhds 0)} := by
  unfold basinOfAttraction; rfl

/-- The basin of attraction is open in `hsTopology δ`. -/
theorem isOpen_basinOfAttraction {X : Type*} (δ : X → X → ℝ)
    (T S : CompactSubsets δ → CompactSubsets δ) (U : CompactSubsets δ) :
    @IsOpen X (hsTopology δ) (basinOfAttraction δ T S U) :=
  @isOpen_sUnion X (hsTopology δ) _ fun _ hV ↦ hV.1

/-- Every $\tau_\delta^{\mathrm{HS}}$-open attracting neighborhood of $U$ is contained in
`Papers.arxiv_2306_00729.basinOfAttraction`. -/
theorem subset_basinOfAttraction_of_isOpen {X : Type*} {δ : X → X → ℝ}
    {T S : CompactSubsets δ → CompactSubsets δ} {U : CompactSubsets δ} {V : Set X}
    (hV : @IsOpen X (hsTopology δ) V) (hUV : (U : Set X) ⊆ V)
    (hconv : ∀ B : CompactSubsets δ, (B : Set X) ⊆ V →
      Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) B) U) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ hausdorffDist δ ((S^[k]) B) U) Filter.atTop (nhds 0)) :
    V ⊆ basinOfAttraction δ T S U :=
  Set.subset_sUnion_of_mem ⟨hV, hUV, hconv⟩

/-- Every common attractor is contained in its basin of attraction. -/
theorem subset_basinOfAttraction {X : Type*} {δ : X → X → ℝ}
    {T S : CompactSubsets δ → CompactSubsets δ} {U : CompactSubsets δ}
    (hU : IsCommonAttractor δ T S U) :
    (U : Set X) ⊆ basinOfAttraction δ T S U := by
  rcases hU.2.2 with ⟨V, hV, hUV, hconv⟩
  exact hUV.trans (subset_basinOfAttraction_of_isOpen hV hUV hconv)

/-- When $T^k(B) \to U$ and $S^k(B) \to U$ for all $B \in \mathcal{C}(X)$, the basin of attraction
is the whole space `Set.univ`. -/
theorem basinOfAttraction_eq_univ_of_global {X : Type*} {δ : X → X → ℝ}
    {T S : CompactSubsets δ → CompactSubsets δ} {U : CompactSubsets δ}
    (hTconv : ∀ B : CompactSubsets δ,
      Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) B) U) Filter.atTop (nhds 0))
    (hSconv : ∀ B : CompactSubsets δ,
      Filter.Tendsto (fun k ↦ hausdorffDist δ ((S^[k]) B) U) Filter.atTop (nhds 0)) :
    basinOfAttraction δ T S U = Set.univ :=
  Set.univ_subset_iff.mp
    (subset_basinOfAttraction_of_isOpen (@isOpen_univ X (hsTopology δ)) (Set.subset_univ _)
      fun B _ ↦ ⟨hTconv B, hSconv B⟩)

/-- Uniqueness of common attractors for any generalized contraction pair $(T, S)$ on
$(\mathcal{C}(X), H_\delta)$. -/
theorem IsCommonAttractor.isGenContractionPair_unique {X : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {α : ℝ} {T S : CompactSubsets δ → CompactSubsets δ}
    (hTS : IsGenContractionPair (fun A B : CompactSubsets δ ↦ hausdorffDist δ A B) α T S)
    {U₁ U₂ : CompactSubsets δ}
    (hU₁ : IsCommonAttractor δ T S U₁) (hU₂ : IsCommonAttractor δ T S U₂) :
    U₁ = U₂ := by
  have hH := hd.isDislocatedMetric_hausdorffDist_compactSubsets
  have hle : hausdorffDist δ U₁ U₂ ≤ α * hausdorffDist δ U₁ U₂ := by
    calc
      hausdorffDist δ U₁ U₂ = hausdorffDist δ (T U₁) (S U₂) := by
        rw [hU₁.fixed_left, hU₂.fixed_right]
      _ ≤ α * hausdorffDist δ U₁ U₂ := hTS.le_mul U₁ U₂
  exact hH.eq_of_zero (le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith : (1 - α) * hausdorffDist δ U₁ U₂ ≤ 0)
      (sub_pos.mpr hTS.lt_one))
    (hH.nonneg U₁ U₂))

end CommonAttractor

/-! ### Closed-Bounded Hyperspace Formulation (Literal Definition 2.4) and Non-Closedness -/

section ClosedBoundedCommonAttractor

/-- Literal $\mathcal{B}(X)$ formulation of Definition 2.4 (`main.tex`, lines 609–622) at
set-iterate level: a nonempty closed $\delta$-bounded subset $U \in \mathcal{B}(X)$ is a
*closed-bounded common attractor* of set-level operators $T, S : \mathrm{Set}\,X \to
\mathrm{Set}\,X$ if $T(U) = U$, $S(U) = U$, and there exists a $\tau_\delta^{\mathrm{HS}}$-open
subset $V \supseteq U$ such that for every $B \in \mathcal{B}(X)$ with $B \subseteq V$, all
iterates $T^k(B)$ and $S^k(B)$ remain nonempty and $\delta$-bounded and satisfy
$H_\delta(T^k(B), U) \to 0$ and $H_\delta(S^k(B), U) \to 0$. -/
def IsClosedBoundedCommonAttractor {X : Type*} (δ : X → X → ℝ)
    (T S : Set X → Set X) (U : ClosedBoundedSubsets δ) : Prop :=
  T (U : Set X) = U ∧ S (U : Set X) = U ∧
    ∃ V : Set X, @IsOpen X (hsTopology δ) V ∧ (U : Set X) ⊆ V ∧
      ∀ B : ClosedBoundedSubsets δ, (B : Set X) ⊆ V →
        (∀ k, ((T^[k]) (B : Set X)).Nonempty ∧ IsBoundedSet δ ((T^[k]) (B : Set X))) ∧
        (∀ k, ((S^[k]) (B : Set X)).Nonempty ∧ IsBoundedSet δ ((S^[k]) (B : Set X))) ∧
        Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) (B : Set X)) U) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun k ↦ hausdorffDist δ ((S^[k]) (B : Set X)) U) Filter.atTop (nhds 0)

/-- Definitional unfolding of `Papers.arxiv_2306_00729.IsClosedBoundedCommonAttractor`. -/
lemma isClosedBoundedCommonAttractor_def {X : Type*} (δ : X → X → ℝ)
    (T S : Set X → Set X) (U : ClosedBoundedSubsets δ) :
    IsClosedBoundedCommonAttractor δ T S U =
      (T (U : Set X) = U ∧ S (U : Set X) = U ∧
        ∃ V : Set X, @IsOpen X (hsTopology δ) V ∧ (U : Set X) ⊆ V ∧
          ∀ B : ClosedBoundedSubsets δ, (B : Set X) ⊆ V →
            (∀ k, ((T^[k]) (B : Set X)).Nonempty ∧ IsBoundedSet δ ((T^[k]) (B : Set X))) ∧
            (∀ k, ((S^[k]) (B : Set X)).Nonempty ∧ IsBoundedSet δ ((S^[k]) (B : Set X))) ∧
            Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) (B : Set X)) U)
              Filter.atTop (nhds 0) ∧
            Filter.Tendsto (fun k ↦ hausdorffDist δ ((S^[k]) (B : Set X)) U)
              Filter.atTop (nhds 0)) := by
  unfold IsClosedBoundedCommonAttractor; rfl

/-- Unfolding characterization of `Papers.arxiv_2306_00729.IsClosedBoundedCommonAttractor`. -/
@[grind =]
lemma isClosedBoundedCommonAttractor_iff {X : Type*} {δ : X → X → ℝ}
    {T S : Set X → Set X} {U : ClosedBoundedSubsets δ} :
    IsClosedBoundedCommonAttractor δ T S U ↔
      T (U : Set X) = U ∧ S (U : Set X) = U ∧
        ∃ V : Set X, @IsOpen X (hsTopology δ) V ∧ (U : Set X) ⊆ V ∧
          ∀ B : ClosedBoundedSubsets δ, (B : Set X) ⊆ V →
            (∀ k, ((T^[k]) (B : Set X)).Nonempty ∧ IsBoundedSet δ ((T^[k]) (B : Set X))) ∧
            (∀ k, ((S^[k]) (B : Set X)).Nonempty ∧ IsBoundedSet δ ((S^[k]) (B : Set X))) ∧
            Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) (B : Set X)) U)
              Filter.atTop (nhds 0) ∧
            Filter.Tendsto (fun k ↦ hausdorffDist δ ((S^[k]) (B : Set X)) U)
              Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Left fixed-point invariance $T(U) = U$ of a closed-bounded common attractor. -/
lemma IsClosedBoundedCommonAttractor.fixed_left {X : Type*} {δ : X → X → ℝ}
    {T S : Set X → Set X} {U : ClosedBoundedSubsets δ}
    (h : IsClosedBoundedCommonAttractor δ T S U) : T (U : Set X) = U := h.1

/-- Right fixed-point invariance $S(U) = U$ of a closed-bounded common attractor. -/
lemma IsClosedBoundedCommonAttractor.fixed_right {X : Type*} {δ : X → X → ℝ}
    {T S : Set X → Set X} {U : ClosedBoundedSubsets δ}
    (h : IsClosedBoundedCommonAttractor δ T S U) : S (U : Set X) = U := h.2.1

/-- Sufficient global-attraction criterion for
`Papers.arxiv_2306_00729.IsClosedBoundedCommonAttractor`, taking the open basin to be `Set.univ`. -/
theorem IsClosedBoundedCommonAttractor.of_global {X : Type*} {δ : X → X → ℝ}
    {T S : Set X → Set X} {U : ClosedBoundedSubsets δ}
    (hT : T (U : Set X) = U) (hS : S (U : Set X) = U)
    (hTwell : ∀ (B : ClosedBoundedSubsets δ) (k : ℕ),
      ((T^[k]) (B : Set X)).Nonempty ∧ IsBoundedSet δ ((T^[k]) (B : Set X)))
    (hSwell : ∀ (B : ClosedBoundedSubsets δ) (k : ℕ),
      ((S^[k]) (B : Set X)).Nonempty ∧ IsBoundedSet δ ((S^[k]) (B : Set X)))
    (hTconv : ∀ B : ClosedBoundedSubsets δ,
      Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) (B : Set X)) U) Filter.atTop (nhds 0))
    (hSconv : ∀ B : ClosedBoundedSubsets δ,
      Filter.Tendsto (fun k ↦ hausdorffDist δ ((S^[k]) (B : Set X)) U) Filter.atTop (nhds 0)) :
    IsClosedBoundedCommonAttractor δ T S U :=
  ⟨hT, hS, Set.univ, @isOpen_univ X (hsTopology δ), Set.subset_univ _,
    fun B _ ↦ ⟨hTwell B, hSwell B, hTconv B, hSconv B⟩⟩

/-- Restriction from $\mathcal{B}(X)$ to $\mathcal{C}(X)$: any compact subset $U \in \mathcal{C}(X)$
that is a closed-bounded common attractor of set-level operators extending $T, S : \mathcal{C}(X)
\to \mathcal{C}(X)$ is a common attractor in `Papers.arxiv_2306_00729.IsCommonAttractor`. -/
theorem IsClosedBoundedCommonAttractor.toCompact {X : Type*} {δ : X → X → ℝ}
    (hd : IsDislocatedMetric δ) {T₀ S₀ : CompactSubsets δ → CompactSubsets δ}
    {T S : Set X → Set X}
    (hT_ext : ∀ A : CompactSubsets δ, ((T₀ A : CompactSubsets δ) : Set X) = T (A : Set X))
    (hS_ext : ∀ A : CompactSubsets δ, ((S₀ A : CompactSubsets δ) : Set X) = S (A : Set X))
    {U : CompactSubsets δ}
    (hU : IsClosedBoundedCommonAttractor δ T S (U.toClosedBoundedSubsets hd)) :
    IsCommonAttractor δ T₀ S₀ U := by
  have hT_iter : ∀ (A : CompactSubsets δ) (k : ℕ),
      (((T₀^[k]) A : CompactSubsets δ) : Set X) = (T^[k]) (A : Set X) := fun A k ↦ by
    induction k generalizing A with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hT_ext]
  have hS_iter : ∀ (A : CompactSubsets δ) (k : ℕ),
      (((S₀^[k]) A : CompactSubsets δ) : Set X) = (S^[k]) (A : Set X) := fun A k ↦ by
    induction k generalizing A with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hS_ext]
  refine ⟨SetLike.coe_injective ((hT_ext U).trans hU.1),
    SetLike.coe_injective ((hS_ext U).trans hU.2.1), ?_⟩
  rcases hU.2.2 with ⟨V, hV, hUV, hconv⟩
  refine ⟨V, hV, hUV, fun B hBV ↦ ?_⟩
  have hBcb := (hconv (B.toClosedBoundedSubsets hd) hBV).2.2
  simpa only [hT_iter, hS_iter, CompactSubsets.coe_toClosedBoundedSubsets] using hBcb

/-- The *closed-bounded basin of attraction* of $U \in \mathcal{B}(X)$ under set-level operators
$T, S : \mathrm{Set}\,X \to \mathrm{Set}\,X$ (`main.tex`, lines 615–622): the union of all
$\tau_\delta^{\mathrm{HS}}$-open sets $V \supseteq U$ such that for every $B \in \mathcal{B}(X)$
with $B \subseteq V$, all iterates $T^k(B)$ and $S^k(B)$ remain nonempty and $\delta$-bounded and
satisfy $H_\delta(T^k(B), U) \to 0$ and $H_\delta(S^k(B), U) \to 0$. -/
def closedBoundedBasinOfAttraction {X : Type*} (δ : X → X → ℝ)
    (T S : Set X → Set X) (U : ClosedBoundedSubsets δ) : Set X :=
  ⋃₀ {V : Set X | @IsOpen X (hsTopology δ) V ∧ (U : Set X) ⊆ V ∧
    ∀ B : ClosedBoundedSubsets δ, (B : Set X) ⊆ V →
      (∀ k, ((T^[k]) (B : Set X)).Nonempty ∧ IsBoundedSet δ ((T^[k]) (B : Set X))) ∧
      (∀ k, ((S^[k]) (B : Set X)).Nonempty ∧ IsBoundedSet δ ((S^[k]) (B : Set X))) ∧
      Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) (B : Set X)) U) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ hausdorffDist δ ((S^[k]) (B : Set X)) U) Filter.atTop (nhds 0)}

/-- Definitional unfolding of `Papers.arxiv_2306_00729.closedBoundedBasinOfAttraction`. -/
lemma closedBoundedBasinOfAttraction_def {X : Type*} (δ : X → X → ℝ)
    (T S : Set X → Set X) (U : ClosedBoundedSubsets δ) :
    closedBoundedBasinOfAttraction δ T S U =
      ⋃₀ {V : Set X | @IsOpen X (hsTopology δ) V ∧ (U : Set X) ⊆ V ∧
        ∀ B : ClosedBoundedSubsets δ, (B : Set X) ⊆ V →
          (∀ k, ((T^[k]) (B : Set X)).Nonempty ∧ IsBoundedSet δ ((T^[k]) (B : Set X))) ∧
          (∀ k, ((S^[k]) (B : Set X)).Nonempty ∧ IsBoundedSet δ ((S^[k]) (B : Set X))) ∧
          Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) (B : Set X)) U)
            Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun k ↦ hausdorffDist δ ((S^[k]) (B : Set X)) U)
            Filter.atTop (nhds 0)} := by
  unfold closedBoundedBasinOfAttraction; rfl

/-- The closed-bounded basin of attraction is open in `hsTopology δ`. -/
theorem isOpen_closedBoundedBasinOfAttraction {X : Type*} (δ : X → X → ℝ)
    (T S : Set X → Set X) (U : ClosedBoundedSubsets δ) :
    @IsOpen X (hsTopology δ) (closedBoundedBasinOfAttraction δ T S U) :=
  @isOpen_sUnion X (hsTopology δ) _ fun _ hV ↦ hV.1

/-- Every $\tau_\delta^{\mathrm{HS}}$-open attracting neighborhood of $U$ is contained in
`Papers.arxiv_2306_00729.closedBoundedBasinOfAttraction`. -/
theorem subset_closedBoundedBasinOfAttraction_of_isOpen {X : Type*} {δ : X → X → ℝ}
    {T S : Set X → Set X} {U : ClosedBoundedSubsets δ} {V : Set X}
    (hV : @IsOpen X (hsTopology δ) V) (hUV : (U : Set X) ⊆ V)
    (hconv : ∀ B : ClosedBoundedSubsets δ, (B : Set X) ⊆ V →
      (∀ k, ((T^[k]) (B : Set X)).Nonempty ∧ IsBoundedSet δ ((T^[k]) (B : Set X))) ∧
      (∀ k, ((S^[k]) (B : Set X)).Nonempty ∧ IsBoundedSet δ ((S^[k]) (B : Set X))) ∧
      Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) (B : Set X)) U) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ hausdorffDist δ ((S^[k]) (B : Set X)) U) Filter.atTop (nhds 0)) :
    V ⊆ closedBoundedBasinOfAttraction δ T S U :=
  Set.subset_sUnion_of_mem ⟨hV, hUV, hconv⟩

/-- Every closed-bounded common attractor is contained in its basin of attraction. -/
theorem subset_closedBoundedBasinOfAttraction {X : Type*} {δ : X → X → ℝ}
    {T S : Set X → Set X} {U : ClosedBoundedSubsets δ}
    (hU : IsClosedBoundedCommonAttractor δ T S U) :
    (U : Set X) ⊆ closedBoundedBasinOfAttraction δ T S U := by
  rcases hU.2.2 with ⟨V, hV, hUV, hconv⟩
  exact hUV.trans (subset_closedBoundedBasinOfAttraction_of_isOpen hV hUV hconv)

/-- When $T^k(B)$ and $S^k(B)$ remain nonempty and $\delta$-bounded with $T^k(B) \to U$ and
$S^k(B) \to U$ for all $B \in \mathcal{B}(X)$, the closed-bounded basin of attraction is the whole
space `Set.univ`. -/
theorem closedBoundedBasinOfAttraction_eq_univ_of_global {X : Type*} {δ : X → X → ℝ}
    {T S : Set X → Set X} {U : ClosedBoundedSubsets δ}
    (hTwell : ∀ (B : ClosedBoundedSubsets δ) (k : ℕ),
      ((T^[k]) (B : Set X)).Nonempty ∧ IsBoundedSet δ ((T^[k]) (B : Set X)))
    (hSwell : ∀ (B : ClosedBoundedSubsets δ) (k : ℕ),
      ((S^[k]) (B : Set X)).Nonempty ∧ IsBoundedSet δ ((S^[k]) (B : Set X)))
    (hTconv : ∀ B : ClosedBoundedSubsets δ,
      Filter.Tendsto (fun k ↦ hausdorffDist δ ((T^[k]) (B : Set X)) U) Filter.atTop (nhds 0))
    (hSconv : ∀ B : ClosedBoundedSubsets δ,
      Filter.Tendsto (fun k ↦ hausdorffDist δ ((S^[k]) (B : Set X)) U) Filter.atTop (nhds 0)) :
    closedBoundedBasinOfAttraction δ T S U = Set.univ :=
  Set.univ_subset_iff.mp
    (subset_closedBoundedBasinOfAttraction_of_isOpen (@isOpen_univ X (hsTopology δ))
      (Set.subset_univ _) fun B _ ↦ ⟨hTwell B, hSwell B, hTconv B, hSconv B⟩)

/-- Boundedness preservation for `PaperLib.DislocatedMetric.setHutchinsonOp` on nonempty
$\delta$-bounded sets under a finite family of generalized contraction pairs. -/
theorem setHutchinsonOp_isBoundedSet {X ι : Type*} [Finite ι] [Nonempty ι]
    {δ : X → X → ℝ} (hd : IsDislocatedMetric δ) {α : ι → ℝ} {f g : ι → X → X}
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i))
    {B : Set X} (hBne : B.Nonempty) (hBbdd : IsBoundedSet δ B) :
    IsBoundedSet δ (setHutchinsonOp f B) := by
  let := Fintype.ofFinite ι
  rcases hBne with ⟨b₀, hb₀⟩
  rcases hBbdd with ⟨M, hM0, hM⟩
  let K : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : ι × ι ↦ δ (g p.1 b₀) (g p.2 b₀))
  have hK0 : 0 ≤ K :=
    (hd.nonneg _ _).trans (Finset.le_sup' (fun p : ι × ι ↦ δ (g p.1 b₀) (g p.2 b₀))
      (Finset.mem_univ (Classical.arbitrary (ι × ι))))
  refine ⟨2 * M + K, by linarith, fun u hu v hv ↦ ?_⟩
  rcases mem_setHutchinsonOp_iff.mp hu with ⟨i, x, hxB, rfl⟩
  rcases mem_setHutchinsonOp_iff.mp hv with ⟨j, y, hyB, rfl⟩
  have h1 : δ (f i x) (g i b₀) ≤ M :=
    ((hfg i).le_mul x b₀).trans
      ((mul_le_mul (hfg i).lt_one.le (hM x hxB b₀ hb₀) (hd.nonneg x b₀) zero_le_one).trans_eq
        (one_mul M))
  have h2 : δ (g j b₀) (f j y) ≤ M := by
    rw [hd.symm]
    exact ((hfg j).le_mul y b₀).trans
      ((mul_le_mul (hfg j).lt_one.le (hM y hyB b₀ hb₀) (hd.nonneg y b₀) zero_le_one).trans_eq
        (one_mul M))
  have h3 : δ (g i b₀) (g j b₀) ≤ K :=
    Finset.le_sup' (fun p : ι × ι ↦ δ (g p.1 b₀) (g p.2 b₀)) (Finset.mem_univ (i, j))
  linarith [hd.triangle (f i x) (g i b₀) (f j y), hd.triangle (g i b₀) (g j b₀) (f j y)]

/-- Nonemptiness preservation for iterates of `PaperLib.DislocatedMetric.setHutchinsonOp`. -/
theorem iterate_setHutchinsonOp_nonempty {X ι : Type*} [Nonempty ι] (f : ι → X → X)
    {B : Set X} (hBne : B.Nonempty) (k : ℕ) :
    ((setHutchinsonOp f)^[k] B).Nonempty := by
  induction k with
  | zero => exact hBne
  | succ k ih => rw [Function.iterate_succ_apply']; exact setHutchinsonOp_nonempty f ih

/-- Boundedness preservation for iterates of `PaperLib.DislocatedMetric.setHutchinsonOp` on
nonempty $\delta$-bounded sets. -/
theorem iterate_setHutchinsonOp_isBoundedSet {X ι : Type*} [Finite ι] [Nonempty ι]
    {δ : X → X → ℝ} (hd : IsDislocatedMetric δ) {α : ι → ℝ} {f g : ι → X → X}
    (hfg : ∀ i, IsGenContractionPair δ (α i) (f i) (g i))
    {B : Set X} (hBne : B.Nonempty) (hBbdd : IsBoundedSet δ B) (k : ℕ) :
    IsBoundedSet δ ((setHutchinsonOp f)^[k] B) := by
  induction k with
  | zero => exact hBbdd
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact setHutchinsonOp_isBoundedSet hd hfg (iterate_setHutchinsonOp_nonempty f hBne k) ih

/-- Geometric decay $H_\delta(T^k(B), U) \le \alpha_*^k H_\delta(B, U)$ for set-level Hutchinson
iterates and any nonempty $\delta$-bounded $B, U \subseteq X$ with $S(U) = U$. -/
theorem hausdorffDist_iterate_setHutchinsonOp_left_le {X : Type*} {δ : X → X → ℝ} {N : ℕ}
    [NeZero N] (hd : IsDislocatedMetric δ) {f g : Fin N → X → X} {α : Fin N → ℝ}
    (hgifs : IsGIFS δ f g α) {U : Set X} (hUne : U.Nonempty) (hUbdd : IsBoundedSet δ U)
    (hSU : setHutchinsonOp g U = U) {B : Set X} (hBne : B.Nonempty) (hBbdd : IsBoundedSet δ B)
    (k : ℕ) :
    hausdorffDist δ ((setHutchinsonOp f)^[k] B) U ≤ (maxFactor α) ^ k * hausdorffDist δ B U := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc
      hausdorffDist δ (setHutchinsonOp f ((setHutchinsonOp f)^[k] B)) U
          = hausdorffDist δ (setHutchinsonOp f ((setHutchinsonOp f)^[k] B))
              (setHutchinsonOp g U) := by rw [hSU]
      _ ≤ maxFactor α * hausdorffDist δ ((setHutchinsonOp f)^[k] B) U :=
          hd.hausdorffDist_setHutchinsonOp_le hgifs (iterate_setHutchinsonOp_nonempty f hBne k)
            (iterate_setHutchinsonOp_isBoundedSet hd hgifs hBne hBbdd k) hUne hUbdd
      _ ≤ maxFactor α * ((maxFactor α) ^ k * hausdorffDist δ B U) :=
          mul_le_mul_of_nonneg_left ih hgifs.maxFactor_nonneg
      _ = (maxFactor α) ^ (k + 1) * hausdorffDist δ B U := by ring

/-- Geometric decay $H_\delta(S^k(B), U) \le \alpha_*^k H_\delta(B, U)$ for set-level Hutchinson
iterates and any nonempty $\delta$-bounded $B, U \subseteq X$ with $T(U) = U$. -/
theorem hausdorffDist_iterate_setHutchinsonOp_right_le {X : Type*} {δ : X → X → ℝ} {N : ℕ}
    [NeZero N] (hd : IsDislocatedMetric δ) {f g : Fin N → X → X} {α : Fin N → ℝ}
    (hgifs : IsGIFS δ f g α) {U : Set X} (hUne : U.Nonempty) (hUbdd : IsBoundedSet δ U)
    (hTU : setHutchinsonOp f U = U) {B : Set X} (hBne : B.Nonempty) (hBbdd : IsBoundedSet δ B)
    (k : ℕ) :
    hausdorffDist δ ((setHutchinsonOp g)^[k] B) U ≤ (maxFactor α) ^ k * hausdorffDist δ B U :=
  hausdorffDist_iterate_setHutchinsonOp_left_le hd (fun i ↦ (hgifs i).symm hd)
    hUne hUbdd hTU hBne hBbdd k

/-- Uniqueness of closed-bounded common attractors for any nonempty GIFS. -/
theorem IsClosedBoundedCommonAttractor.isGIFS_unique {X : Type*} {δ : X → X → ℝ} {N : ℕ}
    [NeZero N] (hd : IsDislocatedMetric δ) {f g : Fin N → X → X} {α : Fin N → ℝ}
    (hgifs : IsGIFS δ f g α) {U₁ U₂ : ClosedBoundedSubsets δ}
    (hU₁ : IsClosedBoundedCommonAttractor δ (setHutchinsonOp f) (setHutchinsonOp g) U₁)
    (hU₂ : IsClosedBoundedCommonAttractor δ (setHutchinsonOp f) (setHutchinsonOp g) U₂) :
    U₁ = U₂ := by
  have hle : hausdorffDist δ U₁ U₂ ≤ maxFactor α * hausdorffDist δ U₁ U₂ := by
    calc
      hausdorffDist δ U₁ U₂
          = hausdorffDist δ (setHutchinsonOp f (U₁ : Set X))
              (setHutchinsonOp g (U₂ : Set X)) := by rw [hU₁.fixed_left, hU₂.fixed_right]
      _ ≤ maxFactor α * hausdorffDist δ U₁ U₂ :=
          hd.hausdorffDist_setHutchinsonOp_le hgifs U₁.nonempty U₁.isBoundedSet
            U₂.nonempty U₂.isBoundedSet
  have h0 : hausdorffDist δ U₁ U₂ = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right (by linarith : (1 - maxFactor α) * hausdorffDist δ U₁ U₂ ≤ 0)
      (sub_pos.mpr hgifs.maxFactor_lt_one))
    (hd.hausdorffDist_nonneg U₁.nonempty U₁.isBoundedSet U₂.nonempty)
  exact SetLike.coe_injective (hd.eq_of_hausdorffDist_eq_zero U₁.isClosedBoundedSet
    U₂.isClosedBoundedSet h0)

/-- Real coordinate embedding of `Option ℕ` sending `none ↦ 0` and `some n ↦ 1 / (n + 1)`. -/
noncomputable def optSeqVal : Option ℕ → ℝ
  | none => 0
  | some n => 1 / ((n : ℝ) + 1)

private lemma optSeqVal_nonneg (a : Option ℕ) : 0 ≤ optSeqVal a := by
  cases a with
  | none => norm_num [optSeqVal]
  | some n => dsimp [optSeqVal]; positivity

private lemma optSeqVal_le_one (a : Option ℕ) : optSeqVal a ≤ 1 := by
  cases a with
  | none => norm_num [optSeqVal]
  | some n =>
    dsimp [optSeqVal]
    exact div_le_one_of_le₀ (by linarith) (by positivity)

private lemma optSeqVal_injective : Function.Injective optSeqVal := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some n =>
      exfalso; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [optSeqVal] at hab; linarith
  | some m =>
    cases b with
    | none =>
      exfalso; have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      simp only [optSeqVal] at hab; linarith
    | some n =>
      simp only [optSeqVal, one_div, inv_inj] at hab
      congr 1; exact Nat.cast_injective (by linarith : (m : ℝ) = n)

/-- Complete metric on `ℕ ⊕ Option ℕ` used to show that a $1/2$-contraction (and hence a
Hutchinson operator) need not preserve `ClosedBoundedSubsets`. -/
noncomputable def sumSeqDist (x y : ℕ ⊕ Option ℕ) : ℝ :=
  match x, y with
  | Sum.inl m, Sum.inl n => if m = n then 0 else 2
  | Sum.inr a, Sum.inr b => |optSeqVal a - optSeqVal b|
  | Sum.inl _, Sum.inr _ => 2
  | Sum.inr _, Sum.inl _ => 2

/-- Definitional unfolding of `Papers.arxiv_2306_00729.sumSeqDist`. -/
lemma sumSeqDist_def (x y : ℕ ⊕ Option ℕ) :
    sumSeqDist x y = match x, y with
      | Sum.inl m, Sum.inl n => if m = n then 0 else 2
      | Sum.inr a, Sum.inr b => |optSeqVal a - optSeqVal b|
      | Sum.inl _, Sum.inr _ => 2
      | Sum.inr _, Sum.inl _ => 2 := by
  unfold sumSeqDist; rfl

private lemma sumSeqDist_self (x : ℕ ⊕ Option ℕ) : sumSeqDist x x = 0 := by
  cases x <;> simp [sumSeqDist_def]

private lemma sumSeqDist_le_two (x y : ℕ ⊕ Option ℕ) : sumSeqDist x y ≤ 2 := by
  rcases x with m | a <;> rcases y with n | b <;> simp only [sumSeqDist_def]
  · split_ifs <;> norm_num
  · norm_num
  · norm_num
  · have ha := optSeqVal_nonneg a; have ha1 := optSeqVal_le_one a
    have hb := optSeqVal_nonneg b; have hb1 := optSeqVal_le_one b
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- `Papers.arxiv_2306_00729.sumSeqDist` is a dislocated metric (in fact a metric) on
`ℕ ⊕ Option ℕ`. -/
theorem isDislocatedMetric_sumSeqDist : IsDislocatedMetric sumSeqDist := by
  rw [isDislocatedMetric_iff]
  refine ⟨fun x y ↦ ?_, fun x y h ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rcases x with m | a <;> rcases y with n | b <;> simp only [sumSeqDist_def]
    · split_ifs <;> norm_num
    · norm_num
    · norm_num
    · exact abs_nonneg _
  · rcases x with m | a <;> rcases y with n | b <;> simp only [sumSeqDist_def] at h
    · split_ifs at h with hm
      · exact congrArg Sum.inl hm
      · norm_num at h
    · norm_num at h
    · norm_num at h
    · exact congrArg Sum.inr (optSeqVal_injective (sub_eq_zero.mp (abs_eq_zero.mp h)))
  · rcases x with m | a <;> rcases y with n | b <;> simp only [sumSeqDist_def]
    · by_cases h : m = n <;> simp [h, Ne.symm]
    · exact abs_sub_comm _ _
  · rcases x with m | a <;> rcases y with k | c <;> rcases z with n | b
    · simp only [sumSeqDist_def]
      by_cases hmk : m = k <;> by_cases hkn : k = n <;> by_cases hmn : m = n <;> simp_all
    · simp only [sumSeqDist_def]; split_ifs <;> norm_num
    · have h0 : 0 ≤ sumSeqDist (Sum.inr c) (Sum.inl n) := by simp [sumSeqDist_def]
      simp only [sumSeqDist_def]; split_ifs <;> norm_num
    · simp only [sumSeqDist_def]; linarith [abs_nonneg (optSeqVal c - optSeqVal b)]
    · have h0 : 0 ≤ sumSeqDist (Sum.inl k) (Sum.inl n) := by
        simp only [sumSeqDist_def]; split_ifs <;> norm_num
      simp only [sumSeqDist_def] at h0 ⊢; linarith
    · have hle : sumSeqDist (Sum.inr a) (Sum.inr b) ≤ 2 := sumSeqDist_le_two _ _
      simp only [sumSeqDist_def] at hle ⊢; linarith
    · simp only [sumSeqDist_def]; linarith [abs_nonneg (optSeqVal a - optSeqVal c)]
    · simp only [sumSeqDist_def]; exact abs_sub_le _ _ _

/-- `(ℕ ⊕ Option ℕ, sumSeqDist)` is $0$-complete. -/
theorem isZeroComplete_sumSeqDist : IsZeroComplete sumSeqDist := by
  intro u hu
  rcases hu (1 / 2) (by norm_num) with ⟨N, hN⟩
  cases huN : u N with
  | inl k =>
    have hev : ∀ n ≥ N, u n = Sum.inl k := fun n hn ↦ by
      have hlt := hN N le_rfl n hn
      rw [huN] at hlt
      cases hun : u n with
      | inl m =>
        rw [hun, sumSeqDist_def] at hlt
        dsimp only at hlt
        split_ifs at hlt with hkm
        · exact congrArg Sum.inl hkm.symm
        · norm_num at hlt
      | inr b => rw [hun, sumSeqDist_def] at hlt; norm_num at hlt
    refine ⟨Sum.inl k, ?_⟩
    rw [convergesToZero_iff, Metric.tendsto_atTop]
    exact fun ε hε ↦ ⟨N, fun n hn ↦ by
      simpa [hev n hn, sumSeqDist_self] using hε⟩
  | inr a₀ =>
    have hinr : ∀ n ≥ N, ∃ a, u n = Sum.inr a := fun n hn ↦ by
      have hlt := hN N le_rfl n hn
      rw [huN] at hlt
      cases hun : u n with
      | inl m => rw [hun, sumSeqDist_def] at hlt; norm_num at hlt
      | inr a => exact ⟨a, rfl⟩
    by_cases hfreq : ∃ k : ℕ, ∀ M : ℕ, ∃ n ≥ M, u n = Sum.inr (some k)
    · rcases hfreq with ⟨k, hk⟩
      let δ₀ : ℝ := 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)
      have hδ₀ : 0 < δ₀ := by
        dsimp [δ₀]; rw [sub_pos]; exact div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
      rcases hu δ₀ hδ₀ with ⟨N₁, hN₁⟩
      rcases hk N₁ with ⟨m, hm, hm_eq⟩
      have hev : ∀ n ≥ max N N₁, u n = Sum.inr (some k) := fun n hn ↦ by
        rcases hinr n ((le_max_left N N₁).trans hn) with ⟨a, ha⟩
        have hlt := hN₁ m hm n ((le_max_right N N₁).trans hn)
        rw [hm_eq, ha, sumSeqDist_def] at hlt
        dsimp only at hlt
        cases a with
        | none =>
          dsimp [optSeqVal] at hlt
          rw [sub_zero, abs_of_pos (by positivity)] at hlt
          have : (1 : ℝ) / ((k : ℝ) + 2) > 0 := by positivity
          dsimp [δ₀] at hlt; linarith
        | some j =>
          by_cases hjk : j = k
          · rw [ha, hjk]
          · exfalso
            rcases Nat.lt_or_gt_of_ne hjk with hlt_jk | hgt_jk
            · have hle : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt_jk
              have hdiv : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
              have hk1 : (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((j : ℝ) + 1) ≤ 0 := by linarith
              rw [show optSeqVal (some k) - optSeqVal (some j) =
                1 / ((k : ℝ) + 1) - 1 / ((j : ℝ) + 1) from rfl, abs_of_nonpos hk1] at hlt
              have hjle : (1 : ℝ) / ((k : ℝ)) ≤ 1 / ((j : ℝ) + 1) := by
                rcases k with _ | k'
                · omega
                · exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by
                    have : (j : ℝ) + 1 ≤ (k' : ℝ) + 1 := by exact_mod_cast hlt_jk
                    linarith)
              have hkpos : (0 : ℝ) < (k : ℝ) := by
                rcases k with _ | k'
                · omega
                · positivity
              have h1 : (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) ≤
                  1 / ((j : ℝ) + 1) - 1 / ((k : ℝ) + 1) := by
                have : (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) <
                    1 / ((k : ℝ)) - 1 / ((k : ℝ) + 1) := by
                  rw [lt_sub_iff_add_lt]
                  have hdiv1 : (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
                      1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
                    field_simp; ring
                  have hdiv2 : (1 : ℝ) / ((k : ℝ)) - 1 / ((k : ℝ) + 1) =
                      1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
                    field_simp; ring
                  have hlt_prod : (k : ℝ) * ((k : ℝ) + 1) < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
                    nlinarith
                  have := div_lt_div_of_pos_left one_pos (by positivity) hlt_prod
                  linarith
                linarith
              dsimp [δ₀] at hlt; linarith
            · have hle : (k : ℝ) + 2 ≤ (j : ℝ) + 1 := by
                exact_mod_cast Nat.succ_le_succ hgt_jk
              have hdiv : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((k : ℝ) + 2) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity) hle
              have hdiv2 : (1 : ℝ) / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
                div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
              rw [show optSeqVal (some k) - optSeqVal (some j) =
                1 / ((k : ℝ) + 1) - 1 / ((j : ℝ) + 1) from rfl,
                abs_of_pos (by linarith)] at hlt
              dsimp [δ₀] at hlt; linarith
      refine ⟨Sum.inr (some k), ?_⟩
      rw [convergesToZero_iff, Metric.tendsto_atTop]
      exact fun ε hε ↦ ⟨max N N₁, fun n hn ↦ by
        simpa [hev n hn, sumSeqDist_self] using hε⟩
    · push Not at hfreq
      have havoid : ∀ k : ℕ, ∃ M : ℕ, ∀ n ≥ M, ∀ j ≤ k, u n ≠ Sum.inr (some j) := fun k ↦ by
        induction k with
        | zero =>
          rcases hfreq 0 with ⟨M, hM⟩
          exact ⟨M, fun n hn j hj ↦ by rw [Nat.le_zero.mp hj]; exact hM n hn⟩
        | succ k ih =>
          rcases ih with ⟨M₁, hM₁⟩; rcases hfreq (k + 1) with ⟨M₂, hM₂⟩
          refine ⟨max M₁ M₂, fun n hn j hj ↦ ?_⟩
          rcases Nat.lt_or_eq_of_le hj with hlt | rfl
          · exact hM₁ n ((le_max_left _ _).trans hn) j (Nat.lt_succ_iff.mp hlt)
          · exact hM₂ n ((le_max_right _ _).trans hn)
      refine ⟨Sum.inr none, ?_⟩
      rw [convergesToZero_iff, Metric.tendsto_atTop]
      intro ε hε
      rcases exists_nat_gt (1 / ε) with ⟨k, hk⟩
      rcases havoid k with ⟨M, hM⟩
      refine ⟨max N M, fun n hn ↦ ?_⟩
      rcases hinr n ((le_max_left N M).trans hn) with ⟨a, ha⟩
      rw [ha, sumSeqDist_def, Real.dist_eq, sub_zero, abs_abs]
      cases a with
      | none => simpa [optSeqVal] using hε
      | some j =>
        have hjk : k < j := by
          by_contra hle
          exact hM n ((le_max_right N M).trans hn) j (Nat.le_of_not_gt hle) ha
        have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        rw [show optSeqVal (some j) - optSeqVal none = 1 / ((j : ℝ) + 1) by simp [optSeqVal],
          abs_of_pos (by positivity)]
        have hklt : (1 : ℝ) / ((j : ℝ) + 1) < 1 / (k : ℝ) := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk
          exact div_lt_div_of_pos_left one_pos hk_pos (by
            have : (k : ℝ) < j := by exact_mod_cast hjk
            linarith)
        have hkε : 1 / (k : ℝ) < ε := (div_lt_iff₀ (lt_trans (by positivity) hk)).mpr
          (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hk)
        exact hklt.trans hkε

/-- `(ℕ ⊕ Option ℕ, sumSeqDist)` is self-complete. -/
theorem isSelfComplete_sumSeqDist : IsSelfComplete sumSeqDist := by
  rw [isSelfComplete_iff]
  intro u L hlim
  have hL : L = 0 := eq_of_forall_dist_le fun ε hε ↦ by
    rcases hlim ε hε with ⟨N, hN⟩
    have hNN := hN N le_rfl N le_rfl
    rw [sumSeqDist_self, zero_sub, abs_neg] at hNN
    simpa [Real.dist_eq] using hNN.le
  subst hL
  have hzc : IsZeroCauchySeq sumSeqDist u := fun ε hε ↦ by
    rcases hlim ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := hN m hm n hn
    rw [sub_zero, abs_of_nonneg (isDislocatedMetric_sumSeqDist.nonneg (u m) (u n))] at hlt
    exact hlt
  rcases isZeroComplete_sumSeqDist u hzc with ⟨l, hl⟩
  refine ⟨l, ?_, sumSeqDist_self l⟩
  rw [convergesToSelf_iff, sumSeqDist_self l]
  exact convergesToZero_iff.mp hl

/-- Counterexample showing why Hutchinson operators generated by a GIFS cannot in general be typed
as maps $\mathcal{B}(X) \to \mathcal{B}(X)$ (`ClosedBoundedSubsets δ`): on the complete metric
space `(ℕ ⊕ Option ℕ, sumSeqDist)`, the $1/2$-contraction $f(\mathrm{inl}\,n) =
\mathrm{inr}\,(\mathrm{some}\,n)$, $f(\mathrm{inr}\,a) = \mathrm{inr}\,\mathrm{none}$ maps the
nonempty closed bounded set $B = \mathrm{range}(\mathrm{inl}) \in \mathcal{B}(X)$ to a
non-closed set $f(B) \notin \mathcal{B}(X)$. -/
theorem erratum_def24_hutchinson_not_closed :
    let f : ℕ ⊕ Option ℕ → ℕ ⊕ Option ℕ := fun x ↦ match x with
      | Sum.inl n => Sum.inr (some n)
      | Sum.inr _ => Sum.inr none
    IsDislocatedMetric sumSeqDist ∧
      IsZeroComplete sumSeqDist ∧
      IsSelfComplete sumSeqDist ∧
      IsGenContractionPair sumSeqDist (1 / 2) f f ∧
      ∃ B : ClosedBoundedSubsets sumSeqDist,
        ¬ IsClosedSet sumSeqDist (setHutchinsonOp (fun _ : Fin 1 ↦ f) (B : Set _)) := by
  intro f
  have hd := isDislocatedMetric_sumSeqDist
  have hf : IsGenContractionPair sumSeqDist (1 / 2) f f := by
    refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
    rcases x with m | a <;> rcases y with n | b
    · by_cases hmn : m = n
      · subst hmn; simp [f, sumSeqDist_def]
      · have hle : sumSeqDist (f (Sum.inl m)) (f (Sum.inl n)) ≤ 1 := by
          dsimp only [f]; rw [sumSeqDist_def]
          have hm0 := optSeqVal_nonneg (some m); have hm1 := optSeqVal_le_one (some m)
          have hn0 := optSeqVal_nonneg (some n); have hn1 := optSeqVal_le_one (some n)
          exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        have hr : sumSeqDist (Sum.inl m) (Sum.inl n) = 2 := by
          rw [sumSeqDist_def]; simp [hmn]
        linarith
    · have hle : sumSeqDist (f (Sum.inl m)) (f (Sum.inr b)) ≤ 1 := by
        dsimp only [f]; rw [sumSeqDist_def]
        have hm0 := optSeqVal_nonneg (some m); have hm1 := optSeqVal_le_one (some m)
        dsimp only [optSeqVal] at hm0 hm1 ⊢
        rw [sub_zero, abs_of_nonneg hm0]
        exact hm1
      have hr : sumSeqDist (Sum.inl m) (Sum.inr b) = 2 := by rw [sumSeqDist_def]
      linarith
    · have hle : sumSeqDist (f (Sum.inr a)) (f (Sum.inl n)) ≤ 1 := by
        dsimp only [f]; rw [sumSeqDist_def]
        have hn0 := optSeqVal_nonneg (some n); have hn1 := optSeqVal_le_one (some n)
        dsimp only [optSeqVal] at hn0 hn1 ⊢
        rw [zero_sub, abs_neg, abs_of_nonneg hn0]
        exact hn1
      have hr : sumSeqDist (Sum.inr a) (Sum.inl n) = 2 := by rw [sumSeqDist_def]
      linarith
    · dsimp only [f]; rw [sumSeqDist_def]; dsimp only; rw [sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (hd.nonneg _ _)
  let Bset : Set (ℕ ⊕ Option ℕ) := Set.range Sum.inl
  have hBne : Bset.Nonempty := ⟨Sum.inl 0, 0, rfl⟩
  have hBbdd : IsBoundedSet sumSeqDist Bset := ⟨2, by norm_num, fun x _ y _ ↦ sumSeqDist_le_two x y⟩
  have hBclosed : IsClosedSet sumSeqDist Bset := by
    rw [isClosedSet_iff, ← @isOpen_compl_iff _ _ (hsTopology sumSeqDist), isOpen_hsTopology_iff]
    intro x hx
    cases x with
    | inl m => exact False.elim (hx ⟨m, rfl⟩)
    | inr a =>
      refine ⟨1, one_pos, fun y hy ⟨m, hm⟩ ↦ ?_⟩
      subst hm
      rcases hy with hEq | hlt
      · exact absurd hEq (by simp)
      · rw [sumSeqDist_def] at hlt; linarith
  refine ⟨hd, isZeroComplete_sumSeqDist, isSelfComplete_sumSeqDist, hf,
    ⟨Bset, hBne, hBclosed, hBbdd⟩, fun hclosed ↦ ?_⟩
  have hseq : ∀ n : ℕ, f (Sum.inl n) ∈ setHutchinsonOp (fun _ : Fin 1 ↦ f) Bset := fun n ↦
    mem_setHutchinsonOp_iff.mpr ⟨0, Sum.inl n, ⟨n, rfl⟩, rfl⟩
  have htend : Filter.Tendsto (fun n : ℕ ↦ f (Sum.inl n)) Filter.atTop
      (@nhds (ℕ ⊕ Option ℕ) (hsTopology sumSeqDist) (Sum.inr none)) := by
    rw [hd.tendsto_hsTopology_iff_convergesToZero_of_self_eq_zero (sumSeqDist_self (Sum.inr none)),
      convergesToZero_iff]
    have hEq : (fun n : ℕ ↦ sumSeqDist (f (Sum.inl n)) (Sum.inr none)) =
        fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
      funext n
      dsimp only [f]
      rw [sumSeqDist_def]
      dsimp only [optSeqVal]
      rw [sub_zero, abs_of_pos (by positivity)]
    rw [hEq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hmem : Sum.inr none ∈ setHutchinsonOp (fun _ : Fin 1 ↦ f) Bset :=
    hd.isClosedSet_iff_seq.mp hclosed (fun n ↦ f (Sum.inl n)) (Sum.inr none) hseq htend
  rcases mem_setHutchinsonOp_iff.mp hmem with ⟨_, x, ⟨n, rfl⟩, hx⟩
  simp [f] at hx

end ClosedBoundedCommonAttractor

/-! ### Concrete Non-Vacuity Witness on $(\mathbb{R}, \delta_{3/2})$ -/

section ConcreteWitness

/-- Joint satisfiability witness on the non-metric, non-partial-metric dislocated metric space
$(\mathbb{R}, \delta_{3/2})$: there exists a two-pair GIFS satisfying
`Papers.arxiv_2306_00729.IsGIFS`, `Papers.arxiv_2306_00729.IsGenRationalContraction` with
factor $1/2$, and admitting $\{0\}$ as a common attractor via
`Papers.arxiv_2306_00729.IsCommonAttractor`. -/
theorem exists_isGIFS_isCommonAttractor_skewThreeHalvesDist :
    ∃ (f g : Fin 2 → ℝ → ℝ) (α : Fin 2 → ℝ) (hgifs : IsGIFS skewThreeHalvesDist f g α),
      maxFactor α = (1 / 2 : ℝ) ∧
        IsGenRationalContraction
          (fun A B : CompactSubsets skewThreeHalvesDist ↦
            hausdorffDist skewThreeHalvesDist A B)
          (maxFactor α)
          (hutchinsonLeft isDislocatedMetric_skewThreeHalvesDist hgifs)
          (hutchinsonRight isDislocatedMetric_skewThreeHalvesDist hgifs) ∧
        IsCommonAttractor skewThreeHalvesDist
          (hutchinsonLeft isDislocatedMetric_skewThreeHalvesDist hgifs)
          (hutchinsonRight isDislocatedMetric_skewThreeHalvesDist hgifs)
          (CompactSubsets.singleton 0) := by
  rcases hutchinsonAttractor_skewThreeHalvesDist_eq_singleton_zero with ⟨hfg, hmax, hattr⟩
  have hd := isDislocatedMetric_skewThreeHalvesDist
  have hcomp := isZeroComplete_skewThreeHalvesDist
  refine ⟨_, _, _, hfg, hmax, IsGIFS.isGenRationalContraction hd hfg, ?_⟩
  refine IsCommonAttractor.of_global ?_ ?_ (fun B ↦ ?_) (fun B ↦ ?_)
  · rw [← hattr]
    exact hutchinsonAttractor_left hd hcomp hfg
  · rw [← hattr]
    exact hutchinsonAttractor_right hd hcomp hfg
  · rw [← hattr]
    exact convergesToZero_iff.mp (tendsto_hutchinson_iterate_left hd hcomp hfg B)
  · rw [← hattr]
    exact convergesToZero_iff.mp (tendsto_hutchinson_iterate_right hd hcomp hfg B)

end ConcreteWitness

end Papers.arxiv_2306_00729
