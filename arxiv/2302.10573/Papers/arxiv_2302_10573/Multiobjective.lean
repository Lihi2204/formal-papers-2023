module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andries Steenkamp, "Convex scalarizations
   of the mean-variance-skewness-kurtosis problem in portfolio selection", arXiv:2302.10573
   (v1), https://arxiv.org/abs/2302.10573. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Optimization.Multiobjective.KuhnTucker
public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.Multiobjective.Simplicial
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Multi-Objective Optimization Foundations for MVSK Scalarization

Formalization of Section 1.4 of Andries Steenkamp,
*Convex scalarizations of the mean-variance-skewness-kurtosis problem in portfolio selection*,
`arXiv:2302.10573v1` (`MVSK.tex:210-338`).

## Main declarations

- `Papers.arxiv_2302_10573.IsNeatScalarization`: neatness of weighted-sum scalarization
  (`MVSK.tex:274-275`).
- `Papers.arxiv_2302_10573.localPareto_implies_globalPareto_of_convex`: Lemma 1
  (`MVSK.tex:237-240`), local Pareto optimality implies global Pareto optimality under convexity.
- `Papers.arxiv_2302_10573.linearScalarization_isNeat_of_pos`: Lemma 2 (`MVSK.tex:277-279`),
  positive weighted-sum scalarization is neat, together with local neatness
  (`linearScalarization_isLocallyEfficient_of_pos`) and scaling invariance
  (`linearScalarization_isMinOn_smul_iff`).
- `Papers.arxiv_2302_10573.NoImprovingKTDirLe`,
  `Papers.arxiv_2302_10573.NoImprovingKTDirGe`,
  `Papers.arxiv_2302_10573.ehrgott_kkt_le`,
  `Papers.arxiv_2302_10573.ehrgott_kkt_ge`: Theorem 3 (`MVSK.tex:294-318`,
  Ehrgott Theorem 3.25) in both consistent constraint conventions (`g ≤ 0` and `g ≥ 0`).
- `Papers.arxiv_2302_10573.globalMin_of_isKuhnTuckerTriple_of_convex`,
  `Papers.arxiv_2302_10573.globalMin_of_isPositiveKKTGe_of_convex`: Proposition 4
  (`MVSK.tex:324-327`), convex KKT global optimality.
- `Papers.arxiv_2302_10573.theo_KKT_mixed_sign_counterexample`,
  `Papers.arxiv_2302_10573.prop_KKT_convex_mixed_sign_counterexample`: counterexamples to the
  sign mismatch in `MVSK.tex:290,302,308`.

## Source correspondence

- `MVSK.tex:213-235`:
  `Multiobjective.StronglyDominates`, `Multiobjective.IsEfficient`,
  `Multiobjective.IsLocallyEfficient`, `Multiobjective.paretoSet`, `Multiobjective.paretoFront`.
- `MVSK.tex:237-240`: `localPareto_implies_globalPareto_of_convex`.
- `MVSK.tex:266-279`:
  `Multiobjective.weightedObj`, `IsNeatScalarization`, `linearScalarization_isNeat_of_pos`.
- `MVSK.tex:289-318`:
  `NoImprovingKTDirLe`, `NoImprovingKTDirGe`, `ehrgott_kkt_le`, `ehrgott_kkt_ge`.
- `MVSK.tex:324-327`:
  `globalMin_of_isKuhnTuckerTriple_of_convex`, `globalMin_of_isPositiveKKTGe_of_convex`.

## Formalization Notes

In `MVSK.tex:290,302,308`, the source
defines `X := {x | g_j(x) ≥ 0}` (Eq. (9), `MVSK.tex:290`), writes `\nabla f_j` instead of
`\nabla g_j` in Eq. (10) (`MVSK.tex:302`), and keeps the `g_j(x) ≤ 0` sign conventions (`≤ 0` in
Eq. (10) and `+ ∑ η_j ∇ g_j(x^*) = 0` in `MVSK.tex:308`). We provide counterexamples to
the mixed `g_j ≥ 0` with `+ ∑ η_j ∇ g_j = 0` convention and prove both consistent versions (`g ≤ 0`
as in Ehrgott 2005 Theorem 3.25 and `g ≥ 0` with `0 ≤ ⟨∇ g_j(x^*), v⟩` and `- ∑ η_j ∇ g_j = 0`).
-/

public section

namespace Papers.arxiv_2302_10573

open Filter Set Topology
open scoped BigOperators Gradient RealInnerProductSpace

/-! ### 1. Neat Scalarizations and Convex Local-to-Global Pareto Efficiency -/

section ParetoAndScalarization

/-- A weighted-sum scalarization with weights `lam : ι → ℝ` is *neat* for minimizing `f` on `S`
if every global minimizer of `Multiobjective.weightedObj lam f` over `S` is globally Pareto
efficient on `S` (`MVSK.tex:274-275`). -/
@[expose] def IsNeatScalarization {U ι : Type*} [Fintype ι] (S : Set U) (f : U → ι → ℝ)
    (lam : ι → ℝ) : Prop :=
  ∀ u ∈ S, IsMinOn (Multiobjective.weightedObj lam f) S u → Multiobjective.IsEfficient S f u

/-- Definitional equality for `IsNeatScalarization`. -/
theorem isNeatScalarization_def {U ι : Type*} [Fintype ι] (S : Set U) (f : U → ι → ℝ)
    (lam : ι → ℝ) :
    IsNeatScalarization S f lam =
      (∀ u ∈ S, IsMinOn (Multiobjective.weightedObj lam f) S u →
        Multiobjective.IsEfficient S f u) := rfl

/-- Characterization of `IsNeatScalarization`. -/
@[simp]
theorem isNeatScalarization_iff {U ι : Type*} [Fintype ι] {S : Set U} {f : U → ι → ℝ}
    {lam : ι → ℝ} :
    IsNeatScalarization S f lam ↔
      ∀ u ∈ S, IsMinOn (Multiobjective.weightedObj lam f) S u →
        Multiobjective.IsEfficient S f u := Iff.rfl

/-- **Lemma 1 (`MVSK.tex:237-240`)**: if all objective functions `f · i` are convex on a convex
feasible set `X`, then every locally Pareto optimal point of `f` on `X` is globally Pareto optimal.
-/
theorem localPareto_implies_globalPareto_of_convex {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {X : Set E} {f : E → ι → ℝ}
    {xStar : E} (hX : Convex ℝ X) (hf : ∀ i, ConvexOn ℝ X (fun x ↦ f x i))
    (hloc : Multiobjective.IsLocallyEfficient X f xStar) :
    Multiobjective.IsEfficient X f xStar :=
  hloc.isEfficient_of_convex hX hf

/-- **Lemma 2 (`MVSK.tex:277-279`, Proposition 3.9 of Ehrgott 2005)**:
if `∀ i, 0 < lam i`, then the linear scalarization `Multiobjective.weightedObj lam f` is neat, i.e.,
every global optimizer on `S` is globally Pareto optimal for `f` on `S`. -/
theorem linearScalarization_isNeat_of_pos {U ι : Type*} [Fintype ι] (S : Set U) (f : U → ι → ℝ)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) : IsNeatScalarization S f lam :=
  fun _ hu hmin ↦ Multiobjective.isEfficient_of_isMinOn_weightedObj hu hlam hmin

/-- Local neatness (`MVSK.tex:350`): if `∀ i, 0 < lam i`, then every local minimizer of the
linear scalarization `Multiobjective.weightedObj lam f` on `S` is locally Pareto optimal. -/
theorem linearScalarization_isLocallyEfficient_of_pos {U ι : Type*} [TopologicalSpace U]
    [Fintype ι] {S : Set U} {f : U → ι → ℝ} {lam : ι → ℝ} {uStar : U} (huStar : uStar ∈ S)
    (hlam : ∀ i, 0 < lam i) (hloc : IsLocalMinOn (Multiobjective.weightedObj lam f) S uStar) :
    Multiobjective.IsLocallyEfficient S f uStar :=
  Multiobjective.isLocallyEfficient_of_isLocalMinOn_weightedObj huStar hlam hloc

/-- Positive scalar rescaling invariance of linear scalarization minimizers (`MVSK.tex:481`). -/
theorem linearScalarization_isMinOn_smul_iff {U ι : Type*} [Fintype ι] {S : Set U}
    {f : U → ι → ℝ} {lam : ι → ℝ} {uStar : U} {c : ℝ} (hc : 0 < c) :
    IsMinOn (Multiobjective.weightedObj (fun i ↦ c * lam i) f) S uStar ↔
      IsMinOn (Multiobjective.weightedObj lam f) S uStar :=
  Multiobjective.isMinOn_weightedObj_smul_iff hc

end ParetoAndScalarization

/-! ### 2. Kuhn-Tucker Conditions (Ehrgott Theorem 3.25) and Convex KKT Sufficiency -/

section KuhnTuckerAndConvexity

/-- Feasible set `{x | ∀ j, 0 ≤ g x j}` (Eq. (9), `MVSK.tex:290`). -/
@[expose] def geFeasibleSet {U κ : Type*} (g : U → κ → ℝ) : Set U := {x | ∀ j, 0 ≤ g x j}

/-- Definitional equality for `geFeasibleSet`. -/
theorem geFeasibleSet_def {U κ : Type*} (g : U → κ → ℝ) :
    geFeasibleSet g = {x | ∀ j, 0 ≤ g x j} := rfl

/-- Membership characterization for `geFeasibleSet`. -/
@[simp]
theorem mem_geFeasibleSet_iff {U κ : Type*} {g : U → κ → ℝ} {x : U} :
    x ∈ geFeasibleSet g ↔ ∀ j, 0 ≤ g x j := Iff.rfl

/-- Bridge between `geFeasibleSet g` and `Multiobjective.ineqFeasibleSet Set.univ (-g)`. -/
theorem geFeasibleSet_eq_ineqFeasibleSet_neg {U κ : Type*} (g : U → κ → ℝ) :
    geFeasibleSet g = Multiobjective.ineqFeasibleSet Set.univ (fun x j ↦ -g x j) := by
  ext x; simp only [mem_geFeasibleSet_iff, Multiobjective.mem_ineqFeasibleSet_iff,
    Set.mem_univ, true_and, neg_nonpos]

/-- The Kuhn-Tucker non-existence of an improving feasible linearized direction
in the `g x j ≤ 0` constraint convention (Ehrgott 2005, Theorem 3.25), together with
differentiability of `f · i` and `g · j` at `x`. -/
@[expose] def NoImprovingKTDirLe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (f : E → Fin p → ℝ) (g : E → Fin q → ℝ) (x : E) : Prop :=
  (∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x) ∧
  (∀ j, DifferentiableAt ℝ (fun y ↦ g y j) x) ∧
  ¬ ∃ v : E,
    (∀ i, fderiv ℝ (fun y ↦ f y i) x v ≤ 0) ∧
    (∃ k, fderiv ℝ (fun y ↦ f y k) x v < 0) ∧
    (∀ j ∈ Multiobjective.activeIneqSet g x, fderiv ℝ (fun y ↦ g y j) x v ≤ 0)

/-- Definitional equality for `NoImprovingKTDirLe`. -/
theorem noImprovingKTDirLe_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (f : E → Fin p → ℝ) (g : E → Fin q → ℝ) (x : E) :
    NoImprovingKTDirLe f g x =
      ((∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x) ∧
        (∀ j, DifferentiableAt ℝ (fun y ↦ g y j) x) ∧
        ¬ ∃ v : E,
          (∀ i, fderiv ℝ (fun y ↦ f y i) x v ≤ 0) ∧
          (∃ k, fderiv ℝ (fun y ↦ f y k) x v < 0) ∧
          (∀ j ∈ Multiobjective.activeIneqSet g x, fderiv ℝ (fun y ↦ g y j) x v ≤ 0)) := rfl

/-- Hilbert-space gradient characterization of `NoImprovingKTDirLe`. -/
theorem noImprovingKTDirLe_iff_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {p q : ℕ} (f : E → Fin p → ℝ) (g : E → Fin q → ℝ) (x : E) :
    NoImprovingKTDirLe f g x ↔
      (∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x) ∧
      (∀ j, DifferentiableAt ℝ (fun y ↦ g y j) x) ∧
      ¬ ∃ v : E,
        (∀ i, ⟪∇ (fun y ↦ f y i) x, v⟫ ≤ 0) ∧
        (∃ k, ⟪∇ (fun y ↦ f y k) x, v⟫ < 0) ∧
        (∀ j ∈ Multiobjective.activeIneqSet g x, ⟪∇ (fun y ↦ g y j) x, v⟫ ≤ 0) := by
  simp only [NoImprovingKTDirLe, gradient, InnerProductSpace.toDual_symm_apply]

/-- The Kuhn-Tucker non-existence of an improving feasible linearized direction
in the `0 ≤ g x j` constraint convention (`MVSK.tex:290`), together with
differentiability of `f · i` and `g · j` at `x`. -/
@[expose] def NoImprovingKTDirGe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (f : E → Fin p → ℝ) (g : E → Fin q → ℝ) (x : E) : Prop :=
  (∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x) ∧
  (∀ j, DifferentiableAt ℝ (fun y ↦ g y j) x) ∧
  ¬ ∃ v : E,
    (∀ i, fderiv ℝ (fun y ↦ f y i) x v ≤ 0) ∧
    (∃ k, fderiv ℝ (fun y ↦ f y k) x v < 0) ∧
    (∀ j ∈ Multiobjective.activeIneqSet g x, 0 ≤ fderiv ℝ (fun y ↦ g y j) x v)

/-- Definitional equality for `NoImprovingKTDirGe`. -/
theorem noImprovingKTDirGe_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (f : E → Fin p → ℝ) (g : E → Fin q → ℝ) (x : E) :
    NoImprovingKTDirGe f g x =
      ((∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x) ∧
        (∀ j, DifferentiableAt ℝ (fun y ↦ g y j) x) ∧
        ¬ ∃ v : E,
          (∀ i, fderiv ℝ (fun y ↦ f y i) x v ≤ 0) ∧
          (∃ k, fderiv ℝ (fun y ↦ f y k) x v < 0) ∧
          (∀ j ∈ Multiobjective.activeIneqSet g x, 0 ≤ fderiv ℝ (fun y ↦ g y j) x v)) := rfl

/-- Hilbert-space gradient characterization of `NoImprovingKTDirGe`. -/
theorem noImprovingKTDirGe_iff_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {p q : ℕ} (f : E → Fin p → ℝ) (g : E → Fin q → ℝ) (x : E) :
    NoImprovingKTDirGe f g x ↔
      (∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x) ∧
      (∀ j, DifferentiableAt ℝ (fun y ↦ g y j) x) ∧
      ¬ ∃ v : E,
        (∀ i, ⟪∇ (fun y ↦ f y i) x, v⟫ ≤ 0) ∧
        (∃ k, ⟪∇ (fun y ↦ f y k) x, v⟫ < 0) ∧
        (∀ j ∈ Multiobjective.activeIneqSet g x, 0 ≤ ⟪∇ (fun y ↦ g y j) x, v⟫) := by
  simp only [NoImprovingKTDirGe, gradient, InnerProductSpace.toDual_symm_apply]

/-- Equivalence between `NoImprovingKTDirGe f g x` and `NoImprovingKTDirLe f (-g) x`. -/
theorem noImprovingKTDirGe_iff_noImprovingKTDirLe_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p q : ℕ} (f : E → Fin p → ℝ) (g : E → Fin q → ℝ) (x : E) :
    NoImprovingKTDirGe f g x ↔ NoImprovingKTDirLe f (fun y j ↦ -g y j) x := by
  have hact : Multiobjective.activeIneqSet (fun y j ↦ -g y j) x =
      Multiobjective.activeIneqSet g x := by
    ext j; simp [Multiobjective.mem_activeIneqSet_iff]
  have hgdiff : (∀ j, DifferentiableAt ℝ (fun y ↦ g y j) x) ↔
      (∀ j, DifferentiableAt ℝ (fun y ↦ -g y j) x) :=
    forall_congr' fun j ↦ differentiableAt_neg_iff.symm
  have hfderiv : ∀ j, fderiv ℝ (fun y ↦ -g y j) x = -fderiv ℝ (fun y ↦ g y j) x := fun j ↦
    fderiv_neg
  simp only [NoImprovingKTDirGe, NoImprovingKTDirLe, hact, hgdiff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    not_congr (exists_congr fun v ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_)
  refine forall₂_congr fun j _ ↦ ?_
  rw [hfderiv j, neg_apply, neg_nonpos]

/-- Strictly positive KKT triple in the `0 ≤ g x j` convention: `x ∈ geFeasibleSet g`,
differentiability of `f · i` and `g · j` at `x`, `lam ∈ Multiobjective.stdSimplexSet p` with
`∀ i, 0 < lam i`, `∀ j, 0 ≤ eta j`, complementary slackness `∀ j, eta j * g x j = 0`, and
stationarity
`(∑ i, lam i • fderiv ℝ (fun y ↦ f y i) x) - (∑ j, eta j • fderiv ℝ (fun y ↦ g y j) x) = 0`. -/
@[expose] def IsPositiveKKTGe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (f : E → Fin p → ℝ) (g : E → Fin q → ℝ) (x : E) (lam : Fin p → ℝ) (eta : Fin q → ℝ) :
    Prop :=
  x ∈ geFeasibleSet g ∧
    (∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x) ∧
    (∀ j, DifferentiableAt ℝ (fun y ↦ g y j) x) ∧
    lam ∈ Multiobjective.stdSimplexSet p ∧
    (∀ i, 0 < lam i) ∧
    (∀ j, 0 ≤ eta j) ∧
    (∀ j, eta j * g x j = 0) ∧
    (∑ i, lam i • fderiv ℝ (fun y ↦ f y i) x) -
      (∑ j, eta j • fderiv ℝ (fun y ↦ g y j) x) = 0

/-- Definitional equality for `IsPositiveKKTGe`. -/
theorem isPositiveKKTGe_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    (f : E → Fin p → ℝ) (g : E → Fin q → ℝ) (x : E) (lam : Fin p → ℝ) (eta : Fin q → ℝ) :
    IsPositiveKKTGe f g x lam eta =
      (x ∈ geFeasibleSet g ∧
        (∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x) ∧
        (∀ j, DifferentiableAt ℝ (fun y ↦ g y j) x) ∧
        lam ∈ Multiobjective.stdSimplexSet p ∧
        (∀ i, 0 < lam i) ∧
        (∀ j, 0 ≤ eta j) ∧
        (∀ j, eta j * g x j = 0) ∧
        (∑ i, lam i • fderiv ℝ (fun y ↦ f y i) x) -
          (∑ j, eta j • fderiv ℝ (fun y ↦ g y j) x) = 0) := rfl

/-- Hilbert-space gradient characterization of `IsPositiveKKTGe`. -/
theorem isPositiveKKTGe_iff_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {p q : ℕ} (f : E → Fin p → ℝ) (g : E → Fin q → ℝ) (x : E)
    (lam : Fin p → ℝ) (eta : Fin q → ℝ) :
    IsPositiveKKTGe f g x lam eta ↔
      x ∈ geFeasibleSet g ∧
      (∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x) ∧
      (∀ j, DifferentiableAt ℝ (fun y ↦ g y j) x) ∧
      lam ∈ Multiobjective.stdSimplexSet p ∧
      (∀ i, 0 < lam i) ∧
      (∀ j, 0 ≤ eta j) ∧
      (∀ j, eta j * g x j = 0) ∧
      (∑ i, lam i • ∇ (fun y ↦ f y i) x) - (∑ j, eta j • ∇ (fun y ↦ g y j) x) = 0 := by
  simp only [isPositiveKKTGe_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  have hmap : InnerProductSpace.toDual ℝ E
      ((∑ i, lam i • ∇ (fun y ↦ f y i) x) - (∑ j, eta j • ∇ (fun y ↦ g y j) x)) =
      (∑ i, lam i • fderiv ℝ (fun y ↦ f y i) x) -
        (∑ j, eta j • fderiv ℝ (fun y ↦ g y j) x) := by
    simp [map_sub, map_sum, map_smul]
  rw [← hmap, map_eq_zero_iff _ (InnerProductSpace.toDual ℝ E).injective]

/-- **Theorem 3 (`MVSK.tex:294-318`, Ehrgott 2005 Theorem 3.25) in the `g x j ≤ 0` convention**:
if `f · i` and `g · j` are differentiable at `xStar`, `xStar` is Pareto optimal for `f` on
`ineqFeasibleSet Set.univ g`, and `xStar` satisfies `NoImprovingKTDirLe f g xStar`, then there
exist `lam ∈ stdSimplexSet p` with `∀ i, 0 < lam i` and `eta : Fin q → ℝ` forming a Kuhn-Tucker
triple `Multiobjective.IsKuhnTuckerTriple Set.univ f g xStar lam eta`. -/
theorem ehrgott_kkt_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    [NeZero p] {f : E → Fin p → ℝ} {g : E → Fin q → ℝ} {xStar : E}
    (_hf_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) xStar)
    (_hg_diff : ∀ j, DifferentiableAt ℝ (fun y ↦ g y j) xStar)
    (hpareto : Multiobjective.IsEfficient (Multiobjective.ineqFeasibleSet Set.univ g) f xStar)
    (hkt : NoImprovingKTDirLe f g xStar) :
    ∃ (lam : Fin p → ℝ) (eta : Fin q → ℝ),
      lam ∈ Multiobjective.stdSimplexSet p ∧
      (∀ i, 0 < lam i) ∧
      Multiobjective.IsKuhnTuckerTriple Set.univ f g xStar lam eta := by
  classical
  let A := {j : Fin q // g xStar j = 0}
  let φ : Fin p ⊕ A → StrongDual ℝ E :=
    Sum.elim (fun i ↦ -fderiv ℝ (fun y ↦ f y i) xStar)
      (fun j ↦ -fderiv ℝ (fun y ↦ g y j.1) xStar)
  have hper_k : ∀ k : Fin p, ∃ (α : Fin p → ℝ) (β : Fin q → ℝ),
      (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) ∧ (∀ j, β j * g xStar j = 0) ∧
      fderiv ℝ (fun y ↦ f y k) xStar +
        (∑ i, α i • fderiv ℝ (fun y ↦ f y i) xStar) +
        (∑ j, β j • fderiv ℝ (fun y ↦ g y j) xStar) = 0 := by
    intro k
    have hfarkas : ∀ v : E, (∀ idx : Fin p ⊕ A, 0 ≤ φ idx v) →
        0 ≤ fderiv ℝ (fun y ↦ f y k) xStar v := by
      intro v hv
      by_contra hlt
      push Not at hlt
      refine hkt.2.2 ⟨v, fun i ↦ ?_, ⟨k, hlt⟩, fun j hj ↦ ?_⟩
      · have h1 := hv (Sum.inl i)
        simp only [φ, Sum.elim_inl, neg_apply] at h1
        linarith
      · have h1 := hv (Sum.inr ⟨j, hj⟩)
        simp only [φ, Sum.elim_inr, neg_apply] at h1
        linarith
    obtain ⟨c, hc_nn, hc_eq⟩ :=
      Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg φ
        (fderiv ℝ (fun y ↦ f y k) xStar) hfarkas
    let α : Fin p → ℝ := fun i ↦ c (Sum.inl i)
    let β : Fin q → ℝ := fun j ↦ if h : g xStar j = 0 then c (Sum.inr ⟨j, h⟩) else 0
    refine ⟨α, β, fun i ↦ hc_nn (Sum.inl i), fun j ↦ by
      dsimp [β]; split_ifs with hj
      · exact hc_nn (Sum.inr ⟨j, hj⟩)
      · exact le_rfl,
      fun j ↦ by dsimp [β]; split_ifs with hj <;> simp [hj], ?_⟩
    have hsplit : ∑ idx : Fin p ⊕ A, c idx • φ idx =
        -((∑ i : Fin p, α i • fderiv ℝ (fun y ↦ f y i) xStar) +
          ∑ j : A, c (Sum.inr j) • fderiv ℝ (fun y ↦ g y j.1) xStar) := by
      rw [Fintype.sum_sum_type]
      simp only [φ, α, Sum.elim_inl, Sum.elim_inr, smul_neg, Finset.sum_neg_distrib]
      abel
    have hact_sum : ∑ j : Fin q, β j • fderiv ℝ (fun y ↦ g y j) xStar =
        ∑ j : A, c (Sum.inr j) • fderiv ℝ (fun y ↦ g y j.1) xStar := by
      let S := Finset.univ.filter (fun j : Fin q ↦ g xStar j = 0)
      have h1 : ∑ j : Fin q, β j • fderiv ℝ (fun y ↦ g y j) xStar =
          ∑ j ∈ S, β j • fderiv ℝ (fun y ↦ g y j) xStar := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin q ↦ g xStar j = 0)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ ¬ g xStar j = 0),
            β j • fderiv ℝ (fun y ↦ g y j) xStar = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            simp only [Finset.mem_filter] at hj
            simp [β, hj.2]
        rw [hzero, add_zero]
      rw [h1]
      have hsub : (∑ j ∈ S, β j • fderiv ℝ (fun y ↦ g y j) xStar) =
          ∑ j : A, β j.1 • fderiv ℝ (fun y ↦ g y j.1) xStar :=
        Finset.sum_subtype S (p := fun j : Fin q ↦ g xStar j = 0)
          (fun j ↦ by simp [S]) (fun j ↦ β j • fderiv ℝ (fun y ↦ g y j) xStar)
      rw [hsub]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [β, j.2]
    rw [hact_sum]
    have hc_eq' := hc_eq
    rw [hsplit] at hc_eq'
    rw [← hc_eq']
    abel
  choose α β hα_nn hβ_nn hβ_cs hstat_k using hper_k
  let lamRaw : Fin p → ℝ := fun i ↦ 1 + ∑ k : Fin p, α k i
  let etaRaw : Fin q → ℝ := fun j ↦ ∑ k : Fin p, β k j
  have hlamRaw_pos : ∀ i, 0 < lamRaw i := fun i ↦ by
    have hsum_nn : 0 ≤ ∑ k : Fin p, α k i := Finset.sum_nonneg fun k _ ↦ hα_nn k i
    linarith
  have hsum_pos : 0 < ∑ i : Fin p, lamRaw i :=
    Finset.sum_pos (fun i _ ↦ hlamRaw_pos i) Finset.univ_nonempty
  let Z : ℝ := ∑ i : Fin p, lamRaw i
  let lam : Fin p → ℝ := fun i ↦ Z⁻¹ * lamRaw i
  let eta : Fin q → ℝ := fun j ↦ Z⁻¹ * etaRaw j
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ mul_pos (inv_pos.mpr hsum_pos) (hlamRaw_pos i)
  have hlam_sum : ∑ i : Fin p, lam i = 1 := by
    simp only [lam, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hsum_pos.ne'
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have h := congr_fun h0 0
    simp only [Pi.zero_apply] at h
    linarith [hlam_pos 0]
  have heta_nn : ∀ j, 0 ≤ eta j := fun j ↦
    mul_nonneg (inv_pos.mpr hsum_pos).le (Finset.sum_nonneg fun k _ ↦ hβ_nn k j)
  have heta_cs : ∀ j, eta j * g xStar j = 0 := fun j ↦ by
    simp only [eta, etaRaw, mul_assoc, Finset.sum_mul]
    rw [Finset.sum_eq_zero fun k _ ↦ hβ_cs k j, mul_zero]
  have hstat_raw : (∑ i : Fin p, lamRaw i • fderiv ℝ (fun y ↦ f y i) xStar) +
      (∑ j : Fin q, etaRaw j • fderiv ℝ (fun y ↦ g y j) xStar) = 0 := by
    have hsum_k : ∑ k : Fin p, (fderiv ℝ (fun y ↦ f y k) xStar +
        (∑ i : Fin p, α k i • fderiv ℝ (fun y ↦ f y i) xStar) +
        (∑ j : Fin q, β k j • fderiv ℝ (fun y ↦ g y j) xStar)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hstat_k k
    simp only [Finset.sum_add_distrib] at hsum_k
    have hswap1 : ∑ k : Fin p, ∑ i : Fin p, α k i • fderiv ℝ (fun y ↦ f y i) xStar =
        ∑ i : Fin p, (∑ k : Fin p, α k i) • fderiv ℝ (fun y ↦ f y i) xStar := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_smul]
    have hswap2 : ∑ k : Fin p, ∑ j : Fin q, β k j • fderiv ℝ (fun y ↦ g y j) xStar =
        ∑ j : Fin q, etaRaw j • fderiv ℝ (fun y ↦ g y j) xStar := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul]
    rw [hswap1, hswap2] at hsum_k
    have hcombine : (∑ k : Fin p, fderiv ℝ (fun y ↦ f y k) xStar) +
        ∑ i : Fin p, (∑ k : Fin p, α k i) • fderiv ℝ (fun y ↦ f y i) xStar =
        ∑ i : Fin p, lamRaw i • fderiv ℝ (fun y ↦ f y i) xStar := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [lamRaw, add_smul, one_smul]
    rw [← hcombine]
    exact hsum_k
  have hstat : (∑ i : Fin p, lam i • fderiv ℝ (fun y ↦ f y i) xStar) +
      (∑ j : Fin q, eta j • fderiv ℝ (fun y ↦ g y j) xStar) = 0 := by
    have h1 : Z⁻¹ • ((∑ i : Fin p, lamRaw i • fderiv ℝ (fun y ↦ f y i) xStar) +
        (∑ j : Fin q, etaRaw j • fderiv ℝ (fun y ↦ g y j) xStar)) = 0 := by
      rw [hstat_raw, smul_zero]
    simpa only [smul_add, Finset.smul_sum, smul_smul, lam, eta] using h1
  exact ⟨lam, eta, ⟨fun i ↦ (hlam_pos i).le, hlam_sum⟩, hlam_pos,
    hpareto.mem, fun i ↦ (hlam_pos i).le, hlam_ne, heta_nn, heta_cs, hstat⟩

/-- **Theorem 3 (`MVSK.tex:294-318`) in the `0 ≤ g x j` convention**
(`geFeasibleSet g`): if `f · i` and `g · j` are differentiable at `xStar`, `xStar` is Pareto
optimal for `f` on `geFeasibleSet g`, and `xStar` satisfies `NoImprovingKTDirGe f g xStar`, then
there exist `lam ∈ stdSimplexSet p` with `∀ i, 0 < lam i` and `eta ≥ 0` satisfying
`IsPositiveKKTGe f g xStar lam eta`. -/
theorem ehrgott_kkt_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    [NeZero p] {f : E → Fin p → ℝ} {g : E → Fin q → ℝ} {xStar : E}
    (hf_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) xStar)
    (hg_diff : ∀ j, DifferentiableAt ℝ (fun y ↦ g y j) xStar)
    (hpareto : Multiobjective.IsEfficient (geFeasibleSet g) f xStar)
    (hkt : NoImprovingKTDirGe f g xStar) :
    ∃ (lam : Fin p → ℝ) (eta : Fin q → ℝ), IsPositiveKKTGe f g xStar lam eta := by
  have hpareto' : Multiobjective.IsEfficient
      (Multiobjective.ineqFeasibleSet Set.univ (fun x j ↦ -g x j)) f xStar := by
    rwa [← geFeasibleSet_eq_ineqFeasibleSet_neg]
  have hkt' : NoImprovingKTDirLe f (fun x j ↦ -g x j) xStar :=
    (noImprovingKTDirGe_iff_noImprovingKTDirLe_neg f g xStar).mp hkt
  obtain ⟨lam, eta, hlam_simp, hlam_pos, htriple⟩ :=
    ehrgott_kkt_le (g := fun x j ↦ -g x j) hf_diff (fun j ↦ (hg_diff j).neg) hpareto' hkt'
  refine ⟨lam, eta, ?_, hf_diff, hg_diff, hlam_simp, hlam_pos, htriple.mu_nonneg, fun j ↦ ?_, ?_⟩
  · simpa only [geFeasibleSet_eq_ineqFeasibleSet_neg] using htriple.mem_ineqFeasibleSet
  · have hcs := htriple.compl_slackness j
    simp only [mul_neg, neg_eq_zero] at hcs
    exact hcs
  · have hstat := htriple.stationarity
    have hgneg : ∀ j : Fin q, fderiv ℝ (fun y ↦ -g y j) xStar = -fderiv ℝ (fun y ↦ g y j) xStar :=
      fun j ↦ fderiv_neg
    simp only [hgneg, smul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg] at hstat
    exact hstat

/-- Helper: if `F` is convex on a convex set `X`, differentiable at `xStar ∈ X`, and
`0 ≤ fderiv ℝ F xStar (x - xStar)` for `x ∈ X`, then `F xStar ≤ F x`. -/
private lemma le_of_convexOn_of_fderiv_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} {F : E → ℝ} {xStar x : E}
    (hF : ConvexOn ℝ X F) (hxStar : xStar ∈ X) (hx : x ∈ X)
    (hdiff : DifferentiableAt ℝ F xStar) (hgrad : 0 ≤ fderiv ℝ F xStar (x - xStar)) :
    F xStar ≤ F x := by
  let φ : ℝ → ℝ := fun t ↦ F (xStar + t • (x - xStar))
  have hγ_deriv : HasDerivAt (fun t : ℝ ↦ xStar + t • (x - xStar)) (x - xStar) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - xStar)).const_add xStar
  have hφ_deriv : HasDerivAt φ (fderiv ℝ F xStar (x - xStar)) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ_deriv (by simp)
  have hslope := hφ_deriv.tendsto_slope_zero_right
  have hle_slope : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      t⁻¹ * (φ (0 + t) - φ 0) ≤ F x - F xStar := by
    intro t ⟨ht0, ht1⟩
    have hcomb : xStar + t • (x - xStar) = (1 - t) • xStar + t • x := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have hconv : φ t ≤ (1 - t) * F xStar + t * F x := by
      simpa only [φ, hcomb, smul_eq_mul] using
        hF.2 hxStar hx (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hphi0 : φ 0 = F xStar := by simp [φ]
    rw [zero_add, hphi0, inv_mul_le_iff₀ ht0]
    linarith
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (φ (0 + t) - φ 0) ≤ F x - F xStar := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hIoo] with t ht
    simpa [smul_eq_mul] using hle_slope t ht
  have hlim_le : fderiv ℝ F xStar (x - xStar) ≤ F x - F xStar :=
    le_of_tendsto hslope hev
  linarith

/-- **Proposition 4 (`MVSK.tex:324-327`) in the `g x j ≤ 0` convention**:
if `ineqFeasibleSet Set.univ g` is convex, `F_lam := weightedObj lam f` is convex
on it, and `(xStar, lam, eta)` is a KKT triple (with `f · i` and `g · j` differentiable at
`xStar`), then `xStar` is a global minimizer of `F_lam` on `ineqFeasibleSet Set.univ g`. -/
theorem globalMin_of_isKuhnTuckerTriple_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p q : ℕ} {f : E → Fin p → ℝ} {g : E → Fin q → ℝ} {xStar : E}
    {lam : Fin p → ℝ} {eta : Fin q → ℝ}
    (hX_conv : Convex ℝ (Multiobjective.ineqFeasibleSet Set.univ g))
    (hF_conv : ConvexOn ℝ (Multiobjective.ineqFeasibleSet Set.univ g)
      (Multiobjective.weightedObj lam f))
    (hf_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) xStar)
    (hg_diff : ∀ j, DifferentiableAt ℝ (fun y ↦ g y j) xStar)
    (hkkt : Multiobjective.IsKuhnTuckerTriple Set.univ f g xStar lam eta) :
    IsMinOn (Multiobjective.weightedObj lam f)
      (Multiobjective.ineqFeasibleSet Set.univ g) xStar := by
  intro x hx
  have hF_diff : DifferentiableAt ℝ (Multiobjective.weightedObj lam f) xStar := by
    have hfun : Multiobjective.weightedObj lam f = fun y ↦ ∑ i, lam i * f y i := by
      ext y; exact Multiobjective.weightedObj_apply lam f y
    rw [hfun]
    exact DifferentiableAt.fun_sum fun i _ ↦ (hf_diff i).const_mul (lam i)
  have hfderiv_F : fderiv ℝ (Multiobjective.weightedObj lam f) xStar =
      ∑ i, lam i • fderiv ℝ (fun y ↦ f y i) xStar :=
    Multiobjective.fderiv_weightedObj hf_diff
  have hdg_nonpos : ∀ j, eta j * fderiv ℝ (fun y ↦ g y j) xStar (x - xStar) ≤ 0 := by
    intro j
    by_cases hj : g xStar j = 0
    · let ψ : ℝ → ℝ := fun t ↦ g (xStar + t • (x - xStar)) j
      have hγ_deriv : HasDerivAt (fun t : ℝ ↦ xStar + t • (x - xStar)) (x - xStar) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - xStar)).const_add xStar
      have hψ_deriv : HasDerivAt ψ (fderiv ℝ (fun y ↦ g y j) xStar (x - xStar)) 0 :=
        (hg_diff j).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ_deriv (by simp)
      have hslope := hψ_deriv.tendsto_slope_zero_right
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (ψ (0 + t) - ψ 0) ≤ 0 := by
        have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
        filter_upwards [hIoo] with t ⟨ht0, ht1⟩
        have hcomb : xStar + t • (x - xStar) = (1 - t) • xStar + t • x := by
          rw [smul_sub, sub_smul, one_smul]; abel
        have hmem : xStar + t • (x - xStar) ∈ Multiobjective.ineqFeasibleSet Set.univ g := by
          rw [hcomb]
          exact hX_conv hkkt.mem_ineqFeasibleSet hx (sub_nonneg.mpr ht1.le) ht0.le
            (sub_add_cancel 1 t)
        have hle : ψ t ≤ 0 := (Multiobjective.mem_ineqFeasibleSet_iff.mp hmem).2 j
        have hψ0 : ψ 0 = 0 := by simp [ψ, hj]
        rw [zero_add, hψ0, sub_zero, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht0).le hle
      have hdgj : fderiv ℝ (fun y ↦ g y j) xStar (x - xStar) ≤ 0 := le_of_tendsto hslope hev
      exact mul_nonpos_of_nonneg_of_nonpos (hkkt.mu_nonneg j) hdgj
    · have heta0 : eta j = 0 := hkkt.mu_eq_zero_of_not_mem_activeIneqSet hj
      simp [heta0]
  have hgrad_nonneg : 0 ≤ fderiv ℝ (Multiobjective.weightedObj lam f) xStar (x - xStar) := by
    rw [hfderiv_F]
    have hstat := hkkt.stationarity
    have happ := congr_arg (fun φ : StrongDual ℝ E ↦ φ (x - xStar)) hstat
    simp only [add_apply, sum_apply, smul_apply, zero_apply, smul_eq_mul] at happ
    have hsum_nonpos : ∑ j : Fin q, eta j * fderiv ℝ (fun y ↦ g y j) xStar (x - xStar) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ hdg_nonpos j
    have hsum_simp : (∑ i : Fin p, lam i • fderiv ℝ (fun y ↦ f y i) xStar) (x - xStar) =
        ∑ i : Fin p, lam i * fderiv ℝ (fun y ↦ f y i) xStar (x - xStar) := by
      simp only [sum_apply, smul_apply, smul_eq_mul]
    rw [hsum_simp]
    linarith
  exact le_of_convexOn_of_fderiv_nonneg hF_conv hkkt.mem_ineqFeasibleSet hx hF_diff
    hgrad_nonneg

/-- **Proposition 4 (`MVSK.tex:324-327`) in the `0 ≤ g x j` convention** (`geFeasibleSet g`). -/
theorem globalMin_of_isPositiveKKTGe_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p q : ℕ} [NeZero p] {f : E → Fin p → ℝ} {g : E → Fin q → ℝ} {xStar : E}
    {lam : Fin p → ℝ} {eta : Fin q → ℝ}
    (hX_conv : Convex ℝ (geFeasibleSet g))
    (hF_conv : ConvexOn ℝ (geFeasibleSet g) (Multiobjective.weightedObj lam f))
    (hf_diff : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) xStar)
    (hg_diff : ∀ j, DifferentiableAt ℝ (fun y ↦ g y j) xStar)
    (hkkt : IsPositiveKKTGe f g xStar lam eta) :
    IsMinOn (Multiobjective.weightedObj lam f) (geFeasibleSet g) xStar := by
  rcases hkkt with ⟨hx_feas, -, -, hlam_simp, hlam_pos, heta_nn, hcs, hstat⟩
  have hX_conv' : Convex ℝ (Multiobjective.ineqFeasibleSet Set.univ (fun y j ↦ -g y j)) := by
    rwa [← geFeasibleSet_eq_ineqFeasibleSet_neg]
  have hF_conv' : ConvexOn ℝ (Multiobjective.ineqFeasibleSet Set.univ (fun y j ↦ -g y j))
      (Multiobjective.weightedObj lam f) := by
    rwa [← geFeasibleSet_eq_ineqFeasibleSet_neg]
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have h := congr_fun h0 0
    simp only [Pi.zero_apply] at h
    linarith [hlam_pos 0]
  have hkkt' : Multiobjective.IsKuhnTuckerTriple Set.univ f (fun y j ↦ -g y j) xStar lam eta := by
    refine ⟨?_, hlam_simp.1, hlam_ne, heta_nn, fun j ↦ ?_, ?_⟩
    · simpa only [← geFeasibleSet_eq_ineqFeasibleSet_neg] using hx_feas
    · simp only [mul_neg, neg_eq_zero]
      exact hcs j
    · have hgneg : ∀ j : Fin q,
          fderiv ℝ (fun y ↦ -g y j) xStar = -fderiv ℝ (fun y ↦ g y j) xStar :=
        fun j ↦ fderiv_neg
      simp only [hgneg, smul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg]
      exact hstat
  have hmin := globalMin_of_isKuhnTuckerTriple_of_convex hX_conv' hF_conv' hf_diff
    (fun j ↦ (hg_diff j).neg) hkkt'
  simpa only [← geFeasibleSet_eq_ineqFeasibleSet_neg] using hmin

end KuhnTuckerAndConvexity

/-! ### 3. Counterexamples to the Mixed Sign Convention in `MVSK.tex:290,302,308` -/

section SignMismatchCounterexamples

private noncomputable def cexE1Coord (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x 0

private lemma hasFDerivAt_cexE1Coord (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt cexE1Coord (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt

private lemma fderiv_cexE1Coord (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ cexE1Coord x = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :=
  (hasFDerivAt_cexE1Coord x).fderiv

/-- Counterexample showing Theorem 3 (`MVSK.tex:294-318`) fails under the literal combination of
`X = {x | g_j(x) ≥ 0}` (`MVSK.tex:290`) and `+ ∑ η_j ∇ g_j(x^*) = 0` (`MVSK.tex:308`): for
`n = p = q = 1`, `f_1(x) = x_0`, `g_1(x) = x_0`, `x^* = 0` is Pareto optimal on `[0, ∞)` and
satisfies `NoImprovingKTDirGe f g 0`, yet no `λ > 0, η ≥ 0` satisfies
`λ_1 ∇ f_1(0) + η_1 ∇ g_1(0) = 0`. -/
theorem theo_KKT_mixed_sign_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun x _ ↦ x 0
    let g : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun x _ ↦ x 0
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    Multiobjective.IsEfficient (geFeasibleSet g) f xStar ∧
      NoImprovingKTDirGe f g xStar ∧
      ¬ ∃ (lam : Fin 1 → ℝ) (eta : Fin 1 → ℝ),
        lam ∈ Multiobjective.stdSimplexSet 1 ∧ (∀ i, 0 < lam i) ∧ (∀ j, 0 ≤ eta j) ∧
        (∑ i, lam i • ∇ (fun y ↦ f y i) xStar) + (∑ j, eta j • ∇ (fun y ↦ g y j) xStar) = 0 := by
  intro f g xStar
  refine ⟨⟨fun j ↦ by simp [xStar, g], fun x hx hlt ↦ ?_⟩,
    ⟨fun _ ↦ (hasFDerivAt_cexE1Coord xStar).differentiableAt,
      fun _ ↦ (hasFDerivAt_cexE1Coord xStar).differentiableAt, ?_⟩, ?_⟩
  · have hle := (Pi.lt_def.mp hlt).1 0
    have hx0 : 0 ≤ x 0 := hx 0
    obtain ⟨i, hi⟩ := (Pi.lt_def.mp hlt).2
    fin_cases i
    simp only [f, xStar, PiLp.zero_apply] at hi
    linarith
  · rintro ⟨v, hv_le, ⟨k, hk⟩, hv_ge⟩
    have hf0 : fderiv ℝ (fun y ↦ f y 0) xStar = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :=
      fderiv_cexE1Coord xStar
    have hg0 : fderiv ℝ (fun y ↦ g y 0) xStar = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :=
      fderiv_cexE1Coord xStar
    have h1 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) v ≤ 0 := by
      simpa only [hf0] using hv_le 0
    have h2 : 0 ≤ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) v := by
      simpa only [hg0] using hv_ge 0 (by simp [Multiobjective.mem_activeIneqSet_iff, g, xStar])
    fin_cases k
    have h3 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) v < 0 := by
      change fderiv ℝ (fun y ↦ f y 0) xStar v < 0 at hk
      simpa only [hf0] using hk
    linarith
  · rintro ⟨lam, eta, _, hlam_pos, heta_nn, hstat⟩
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)))
        ((∑ i, lam i • ∇ (fun y ↦ f y i) xStar) +
          (∑ j, eta j • ∇ (fun y ↦ g y j) xStar)) = 0 := by
      rw [hstat, map_zero]
    simp only [map_add, map_sum, map_smul, toDual_gradient] at hdual
    have hf0 : fderiv ℝ (fun y ↦ f y 0) xStar = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :=
      fderiv_cexE1Coord xStar
    have hg0 : fderiv ℝ (fun y ↦ g y 0) xStar = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :=
      fderiv_cexE1Coord xStar
    let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have hev := congr_arg (fun φ : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) ↦ φ e0) hdual
    simp only [add_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      smul_apply, smul_eq_mul, zero_apply] at hev
    change lam 0 * fderiv ℝ (fun y ↦ f y 0) xStar e0 +
        eta 0 * fderiv ℝ (fun y ↦ g y 0) xStar e0 = 0 at hev
    rw [hf0] at hev
    have hproj : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) e0 = 1 := rfl
    rw [hproj, mul_one, mul_one] at hev
    linarith [hlam_pos 0, heta_nn 0]

/-- Counterexample showing Proposition 4 (`MVSK.tex:324-327`) fails under the mismatched sign
`+ ∑ η_j ∇ g_j(x^*) = 0` on `X = {x | g_j(x) ≥ 0}`: for `n = 1, p = 2, q = 1`, `f(x) = (-x_0, x_0)`,
`g_1(x) = x_0`, `x^* = 0`, `λ = (2/3, 1/3)`, `η = (1/3)` satisfies
`λ_1 ∇ f_1 + λ_2 ∇ f_2 + η ∇ g_1 = 0`, `X` and `F_λ` are convex, yet `0` is not a global
minimizer of `F_λ(x) = -(1/3) x_0` on `[0, ∞)`. -/
theorem prop_KKT_convex_mixed_sign_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun x ↦ ![-(x 0), x 0]
    let g : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun x _ ↦ x 0
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let lam : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let eta : Fin 1 → ℝ := ![1 / 3]
    xStar ∈ geFeasibleSet g ∧
      Convex ℝ (geFeasibleSet g) ∧
      ConvexOn ℝ (geFeasibleSet g) (Multiobjective.weightedObj lam f) ∧
      lam ∈ Multiobjective.stdSimplexSet 2 ∧ (∀ i, 0 < lam i) ∧
      (∀ j, 0 ≤ eta j) ∧ (∀ j, eta j * g xStar j = 0) ∧
      (∑ i, lam i • ∇ (fun y ↦ f y i) xStar) + (∑ j, eta j • ∇ (fun y ↦ g y j) xStar) = 0 ∧
      ¬ IsMinOn (Multiobjective.weightedObj lam f) (geFeasibleSet g) xStar := by
  intro f g xStar lam eta
  have hX_conv : Convex ℝ (geFeasibleSet g) := by
    intro x hx y hy a b ha hb _ j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, g]
    exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))
  have hF_eq : ∀ x, Multiobjective.weightedObj lam f x = -(1 / 3 : ℝ) * x 0 := fun x ↦ by
    simp only [Multiobjective.weightedObj_apply, Fin.sum_univ_two, lam, f,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hF_conv : ConvexOn ℝ (geFeasibleSet g) (Multiobjective.weightedObj lam f) := by
    refine ⟨hX_conv, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [hF_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  refine ⟨fun _ ↦ le_rfl, hX_conv, hF_conv,
    ⟨fun i ↦ by fin_cases i <;> norm_num [lam], by simp [lam, Fin.sum_univ_two]; norm_num⟩,
    fun i ↦ by fin_cases i <;> norm_num [lam], fun j ↦ by fin_cases j; norm_num [eta],
    fun j ↦ by simp [g, xStar], ?_, ?_⟩
  · apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
    simp only [map_add, map_sum, map_smul, toDual_gradient, map_zero]
    have hf0 : fderiv ℝ (fun y ↦ f y 0) xStar = -EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
      have hfun : (fun y ↦ f y 0) = -cexE1Coord := by ext y; simp [f, cexE1Coord]
      rw [hfun, fderiv_neg, fderiv_cexE1Coord]
    have hf1 : fderiv ℝ (fun y ↦ f y 1) xStar = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :=
      fderiv_cexE1Coord xStar
    have hg0 : fderiv ℝ (fun y ↦ g y 0) xStar = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :=
      fderiv_cexE1Coord xStar
    rw [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero]
    simp only [Finset.sum_singleton]
    rw [hf0, hf1, hg0]
    ext v
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, zero_apply, lam, eta,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · intro hmin
    let x1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have hx1 : x1 ∈ geFeasibleSet g := fun j ↦ by
      fin_cases j; norm_num [x1, g]
    have hle := hmin hx1
    simp only [hF_eq, x1, xStar, PiLp.zero_apply] at hle
    norm_num at hle

end SignMismatchCounterexamples

end Papers.arxiv_2302_10573

end
