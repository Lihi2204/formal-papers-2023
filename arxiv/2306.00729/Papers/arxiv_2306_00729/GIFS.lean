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
   and a concrete non-metric, non-partial-metric witness on $(\mathbb{R}, \delta_{3/2})$.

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
    `Papers.arxiv_2306_00729.basinOfAttraction_eq_univ_of_global` (modeled on compact subsets
    `DislocatedMetric.CompactSubsets δ` matching the domain and codomain of $T, S$ in
    Section 2).

## Formalization notes

None in the statements of Section 2 (in the compiled proof sketch of Proposition 2.1,
`lines 557–574` write out only the $N = 2$ case with a typo $f_2(A_2)$ for $g_2(A_2)$;
`Papers.arxiv_2306_00729.prop21_hutchinson_contraction` establishes the full statement for all
$N \ge 1$).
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
