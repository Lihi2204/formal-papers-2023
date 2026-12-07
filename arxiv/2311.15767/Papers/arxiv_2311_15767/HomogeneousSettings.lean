module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krieg, Peter Kritzer, "Homogeneous
   algorithms and solvable problems on cones", arXiv:2311.15767,
   https://arxiv.org/abs/2311.15767, DOI: https://doi.org/10.1016/j.jco.2024.101840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15767.HomogeneousSpline
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Order.OrderClosed
import TauCeti.Analysis.SpecialFunctions.Pow.Holder

/-!
# Homogeneous Algorithms in Other Settings, Open Problems, and Example 1

Formalization of the first part of Section 3 (`(1')–(3')`, Open Problem 1, the convex-balanced
corollary, Example 1 on the Korneichuk monotone `α`-Hölder class with both non-adaptive lower bound
and adaptive level-crossing binary search upper bound, and Open Problem 2 in the randomized setting)
from David Krieg and Peter Kritzer, *Homogeneous algorithms and solvable problems on cones*
(`arXiv:2311.15767`).

## Main declarations

* `Papers.arxiv_2311_15767.IsStarShapedAtZero`,
  `Papers.arxiv_2311_15767.IsPosHomProblem`,
  `Papers.arxiv_2311_15767.IsLinearProblem.isPosHomProblem`: weakened conditions `(1')–(3')` and
  positively homogeneous problems.
* `Papers.arxiv_2311_15767.minPosHomErr`,
  `Papers.arxiv_2311_15767.OpenProblemPosHom`,
  `Papers.arxiv_2311_15767.posHom_optimal_of_posHom_info`,
  `Papers.arxiv_2311_15767.posHom_optimal_of_nonAdaptive_info`: Open Problem 1 and the
  convex-balanced optimality corollary from `prop_main_posHom`.
* `Papers.arxiv_2311_15767.monotoneHolderSet`,
  `Papers.arxiv_2311_15767.evalInfoIcc`,
  `Papers.arxiv_2311_15767.isPosHomProblem_monotoneHolder`,
  `Papers.arxiv_2311_15767.monotoneHolder_nonAdaptive_lower_bound`,
  `Papers.arxiv_2311_15767.monotoneHolderAdaptiveAlg`,
  `Papers.arxiv_2311_15767.monotoneHolder_adaptive_upper_bound`,
  `Papers.arxiv_2311_15767.monotoneHolder_adaptive_minErr_log_rate`,
  `Papers.arxiv_2311_15767.monotoneHolder_adaptive_minErr_poly_rate`: Example 1 (Korneichuk
  monotone `α`-Hölder class).
* `Papers.arxiv_2311_15767.ranErr`, `Papers.arxiv_2311_15767.isAlmostEverywhereHom`,
  `Papers.arxiv_2311_15767.IsMeasurableRanAlg`, `Papers.arxiv_2311_15767.minRanErr`,
  `Papers.arxiv_2311_15767.minRanHomErr`, `Papers.arxiv_2311_15767.OpenProblemRanHom`:
  randomized error and Open Problem 2.

## Source correspondence

* `Krieg_Kritzer_Accepted_Manuscript_2024.tex` (`arXiv:2311.15767`), Section 3:
  - `(1')–(3')` (`L798–806`): `IsStarShapedAtZero`, `IsPosHomProblem`,
    `IsLinearProblem.isPosHomProblem`.
  - Open Problem 1 (`L810–820`): `minPosHomErr`, `OpenProblemPosHom`.
  - Convex-balanced corollary (`L825–831`): `posHom_optimal_of_posHom_info`,
    `posHom_optimal_of_nonAdaptive_info`.
  - Example 1 (`L839–849`): `monotoneHolderSet`, `evalInfoIcc`,
    `monotoneHolder_nonAdaptive_lower_bound`, `monotoneHolder_adaptive_upper_bound`,
    `monotoneHolder_adaptive_minErr_log_rate`, `monotoneHolder_adaptive_minErr_poly_rate`.
  - Open Problem 2 (`L931–949`): `ranErr`, `isAlmostEverywhereHom`, `IsMeasurableRanAlg`,
    `minRanErr`, `minRanHomErr`, `OpenProblemRanHom`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2311_15767

/-! ### 1. Weakened Conditions `(1')–(3')` and Positively Homogeneous Problems -/

section PosHomProblems

/-- A subset `F` is star-shaped at `0` over `𝕂` if `(r : 𝕂) • f ∈ F` for all `f ∈ F` and
`r ∈ [0, 1]`. -/
def IsStarShapedAtZero (𝕂 : Type*) [RCLike 𝕂] {ℱ : Type*} [SMul 𝕂 ℱ] (F : Set ℱ) : Prop :=
  ∀ f ∈ F, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (r : 𝕂) • f ∈ F

theorem isStarShapedAtZero_iff (𝕂 : Type*) [RCLike 𝕂] {ℱ : Type*} [SMul 𝕂 ℱ] (F : Set ℱ) :
    IsStarShapedAtZero 𝕂 F ↔ ∀ f ∈ F, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (r : 𝕂) • f ∈ F :=
  Iff.rfl

theorem IsStarShapedAtZero.smul_mem {𝕂 ℱ : Type*} [RCLike 𝕂] [SMul 𝕂 ℱ] {F : Set ℱ}
    (hF : IsStarShapedAtZero 𝕂 F) {f : ℱ} (hf : f ∈ F) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (r : 𝕂) • f ∈ F :=
  hF f hf r hr0 hr1

theorem IsStarShapedAtZero.zero_mem {𝕂 ℱ : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    {F : Set ℱ} (hF_ne : F.Nonempty) (hF : IsStarShapedAtZero 𝕂 F) : (0 : ℱ) ∈ F := by
  obtain ⟨f, hf⟩ := hF_ne
  simpa using hF f hf 0 le_rfl zero_le_one

theorem balanced_isStarShapedAtZero {𝕂 ℱ : Type*} [RCLike 𝕂] [SMul 𝕂 ℱ] {F : Set ℱ}
    (hF : Balanced 𝕂 F) : IsStarShapedAtZero 𝕂 F := by
  intro f hf r hr0 hr1
  have hrK : ‖(r : 𝕂)‖ ≤ 1 := by
    rw [RCLike.norm_ofReal, abs_of_nonneg hr0]
    exact hr1
  exact hF.smul_mem hrK hf

/-- A *positively homogeneous problem* `(S : ℱ → 𝒢, F, Λ)` over `𝕂`: `F` is nonempty and
star-shaped at `0`, `S` is positively homogeneous, and every functional in `Λ` is positively
homogeneous. -/
def IsPosHomProblem (𝕂 : Type*) [RCLike 𝕂] {ℱ 𝒢 : Type*} [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [AddCommGroup 𝒢] [Module 𝕂 𝒢] (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) : Prop :=
  F.Nonempty ∧ IsStarShapedAtZero 𝕂 F ∧ IsPosHomogeneous 𝕂 S ∧ ∀ L ∈ Λ, IsPosHomogeneous 𝕂 L

theorem isPosHomProblem_iff (𝕂 : Type*) [RCLike 𝕂] {ℱ 𝒢 : Type*} [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [AddCommGroup 𝒢] [Module 𝕂 𝒢] (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) :
    IsPosHomProblem 𝕂 S F Λ ↔
      F.Nonempty ∧ IsStarShapedAtZero 𝕂 F ∧ IsPosHomogeneous 𝕂 S ∧ ∀ L ∈ Λ, IsPosHomogeneous 𝕂 L :=
  Iff.rfl

theorem IsPosHomProblem.nonempty {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [AddCommGroup 𝒢] [Module 𝕂 𝒢] {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)}
    (hP : IsPosHomProblem 𝕂 S F Λ) : F.Nonempty :=
  hP.1

theorem IsPosHomProblem.starShaped {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [AddCommGroup 𝒢] [Module 𝕂 𝒢] {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)}
    (hP : IsPosHomProblem 𝕂 S F Λ) : IsStarShapedAtZero 𝕂 F :=
  hP.2.1

theorem IsPosHomProblem.posHom_sol {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [AddCommGroup 𝒢] [Module 𝕂 𝒢] {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)}
    (hP : IsPosHomProblem 𝕂 S F Λ) : IsPosHomogeneous 𝕂 S :=
  hP.2.2.1

theorem IsPosHomProblem.posHom_meas {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [AddCommGroup 𝒢] [Module 𝕂 𝒢] {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)}
    (hP : IsPosHomProblem 𝕂 S F Λ) : ∀ L ∈ Λ, IsPosHomogeneous 𝕂 L :=
  hP.2.2.2

theorem IsPosHomProblem.zero_mem {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [AddCommGroup 𝒢] [Module 𝕂 𝒢] {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)}
    (hP : IsPosHomProblem 𝕂 S F Λ) : (0 : ℱ) ∈ F :=
  hP.starShaped.zero_mem hP.nonempty

/-- Every linear problem is a positively homogeneous problem. -/
theorem IsLinearProblem.isPosHomProblem {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [AddCommGroup 𝒢] [Module 𝕂 𝒢] {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)}
    (hP : IsLinearProblem 𝕂 S F Λ) : IsPosHomProblem 𝕂 S F Λ :=
  ⟨hP.nonempty, balanced_isStarShapedAtZero hP.balanced,
    fun r _ f ↦ hP.linear_sol.map_smul (r : 𝕂) f,
    fun L hL r _ f ↦ (hP.linear_meas L hL).map_smul (r : 𝕂) f⟩

end PosHomProblems

/-! ### 2. Open Problem 1 and Convex-Balanced Optimality Corollary -/

section OpenProblemOne

/-- The `n`-th minimal worst-case error over positively homogeneous `n`-measurement algorithms. -/
def minPosHomErr {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [SMul 𝕂 ℱ] [NormedAddCommGroup 𝒢] [SMul 𝕂 𝒢]
    (n : ℕ) (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) : ℝ≥0∞ :=
  ⨅ (A : Alg n 𝕂 ℱ 𝒢 Λ) (_ : IsPosHomogeneous 𝕂 A.eval), worstCaseErr A.eval S F

theorem minPosHomErr_def {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [SMul 𝕂 ℱ] [NormedAddCommGroup 𝒢] [SMul 𝕂 𝒢]
    (n : ℕ) (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) :
    minPosHomErr n S F Λ =
      ⨅ (A : Alg n 𝕂 ℱ 𝒢 Λ) (_ : IsPosHomogeneous 𝕂 A.eval), worstCaseErr A.eval S F := by
  calc minPosHomErr n S F Λ
      = ⨅ (A : Alg n 𝕂 ℱ 𝒢 Λ) (_ : IsPosHomogeneous 𝕂 A.eval), worstCaseErr A.eval S F := by
        rw [minPosHomErr]

theorem minErr_le_minPosHomErr {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [SMul 𝕂 ℱ] [NormedAddCommGroup 𝒢]
    [SMul 𝕂 𝒢] (n : ℕ) (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) :
    minErr n S F Λ ≤ minPosHomErr n S F Λ := by
  rw [minErr_def, minPosHomErr_def]
  exact le_iInf₂ fun A _ ↦ iInf_le (fun B : Alg n 𝕂 ℱ 𝒢 Λ ↦ worstCaseErr B.eval S F) A

theorem minPosHomErr_le_minHomNonAdapErr {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [SMul 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [SMul 𝕂 𝒢] (n : ℕ) (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) :
    minPosHomErr n S F Λ ≤ minHomNonAdapErr n S F Λ := by
  rw [minPosHomErr_def, minHomNonAdapErr_def]
  exact le_iInf₂ fun A hA ↦ iInf₂_le A hA.2.isPosHomogeneous

/-- Are positively homogeneous algorithms optimal (up to fixed multiplicative constants `C > 0`
and measurement blow-up `b : ℕ`, `0 < b`) for all positively homogeneous problems with complete
target space `𝒢` in universe `u`? Because Lean `Prop` definitions cannot quantify internally over
arbitrary universes, `OpenProblemPosHom.{u}` is parameterized by the ambient universe `u` of `ℱ`
and `𝒢` while keeping `𝕂 : Type` (`ℝ` or `ℂ`). -/
def OpenProblemPosHom.{u} : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ b : ℕ, 0 < b ∧
    ∀ {𝕂 : Type} {ℱ 𝒢 : Type u} [RCLike 𝕂] [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
      [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
      {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)},
      IsPosHomProblem 𝕂 S F Λ → ∀ n : ℕ,
        minPosHomErr (b * n) S F Λ ≤ ENNReal.ofReal C * minErr n S F Λ

theorem openProblemPosHom_def.{u} :
    OpenProblemPosHom.{u} ↔
      ∃ C : ℝ, 0 < C ∧ ∃ b : ℕ, 0 < b ∧
        ∀ {𝕂 : Type} {ℱ 𝒢 : Type u} [RCLike 𝕂] [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
          [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
          {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)},
          IsPosHomProblem 𝕂 S F Λ → ∀ n : ℕ,
            minPosHomErr (b * n) S F Λ ≤ ENNReal.ofReal C * minErr n S F Λ := by
  rw [OpenProblemPosHom]

/-- Convex-balanced optimality corollary: when `F` is nonempty, real-convex, and `𝕂`-balanced,
`S` is positively homogeneous, `𝒢` is complete, and a positively homogeneous information mapping `N`
has `diamInfo N.eval S F ≤ C * minErr n S F Λ`, `prop_main_posHom` produces a positively homogeneous
algorithm on `N` with error at most `(1 + δ) * C * minErr n S F Λ`. -/
theorem posHom_optimal_of_posHom_info {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    {F : Set ℱ} (hF_ne : F.Nonempty) (hF_conv : IsRealConvex 𝕂 F) (hF_bal : Balanced 𝕂 F)
    {S : ℱ → 𝒢} (hS : IsPosHomogeneous 𝕂 S) {n : ℕ} {Λ : Set (ℱ → 𝕂)}
    (N : InfoMapping n 𝕂 ℱ Λ) (hN : IsPosHomogeneous 𝕂 N.eval) {C : ℝ≥0∞}
    (hDiam : diamInfo N.eval S F ≤ C * minErr n S F Λ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : Alg n 𝕂 ℱ 𝒢 Λ,
      IsPosHomogeneous 𝕂 A.eval ∧
        worstCaseErr A.eval S F ≤ ENNReal.ofReal (1 + δ) * C * minErr n S F Λ := by
  obtain ⟨φ, hφ_hom, hφ_diam, _⟩ := prop_main_posHom hF_ne hF_conv hF_bal hS hN hδ
  refine ⟨Alg.mk N φ, hφ_hom.comp hN, ?_⟩
  calc
    worstCaseErr (Alg.mk N φ).eval S F = worstCaseErr (φ ∘ N.eval) S F := rfl
    _ ≤ ENNReal.ofReal (1 + δ) * diamInfo N.eval S F := hφ_diam
    _ ≤ ENNReal.ofReal (1 + δ) * (C * minErr n S F Λ) :=
        mul_le_mul_of_nonneg_left hDiam zero_le
    _ = ENNReal.ofReal (1 + δ) * C * minErr n S F Λ := (mul_assoc _ _ _).symm

/-- Non-adaptive specialization: if additionally `N` is non-adaptive and all functionals in `Λ` are
positively homogeneous, the resulting optimal algorithm is non-adaptive and positively homogeneous.
-/
theorem posHom_optimal_of_nonAdaptive_info {𝕂 ℱ 𝒢 : Type*} [RCLike 𝕂] [AddCommGroup ℱ] [Module 𝕂 ℱ]
    [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
    {F : Set ℱ} (hF_ne : F.Nonempty) (hF_conv : IsRealConvex 𝕂 F) (hF_bal : Balanced 𝕂 F)
    {S : ℱ → 𝒢} (hS : IsPosHomogeneous 𝕂 S) {Λ : Set (ℱ → 𝕂)} (hΛ : ∀ L ∈ Λ, IsPosHomogeneous 𝕂 L)
    {n : ℕ} (N : InfoMapping n 𝕂 ℱ Λ) (hN : N.IsNonAdaptive) {C : ℝ≥0∞}
    (hDiam : diamInfo N.eval S F ≤ C * minErr n S F Λ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : Alg n 𝕂 ℱ 𝒢 Λ,
      A.IsNonAdaptivePosHom ∧
        worstCaseErr A.eval S F ≤ ENNReal.ofReal (1 + δ) * C * minErr n S F Λ := by
  have hN_hom : IsPosHomogeneous 𝕂 N.eval := N.isPosHomogeneous_of_nonAdaptive hN hΛ
  obtain ⟨φ, hφ_hom, hφ_diam, _⟩ := prop_main_posHom hF_ne hF_conv hF_bal hS hN_hom hδ
  refine ⟨Alg.mk N φ, ⟨hN, hφ_hom.comp hN_hom⟩, ?_⟩
  calc
    worstCaseErr (Alg.mk N φ).eval S F = worstCaseErr (φ ∘ N.eval) S F := rfl
    _ ≤ ENNReal.ofReal (1 + δ) * diamInfo N.eval S F := hφ_diam
    _ ≤ ENNReal.ofReal (1 + δ) * (C * minErr n S F Λ) :=
        mul_le_mul_of_nonneg_left hDiam zero_le
    _ = ENNReal.ofReal (1 + δ) * C * minErr n S F Λ := (mul_assoc _ _ _).symm

end OpenProblemOne

/-! ### 3. Example 1: Korneichuk Monotone `α`-Hölder Class (`L839–849`) -/

section ExampleOne

private abbrev pt0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
private abbrev pt1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩

/-- Class of monotonically increasing `α`-Hölder continuous functions on `[0, 1]` with Hölder
constant at most `1`. -/
def monotoneHolderSet (α : ℝ) : Set C(Set.Icc (0 : ℝ) 1, ℝ) :=
  { f | Monotone f ∧ ∀ x y : Set.Icc (0 : ℝ) 1, |f x - f y| ≤ |x.1 - y.1| ^ α }

theorem monotoneHolderSet_def (α : ℝ) :
    monotoneHolderSet α =
      { f : C(Set.Icc (0 : ℝ) 1, ℝ) |
        Monotone f ∧ ∀ x y : Set.Icc (0 : ℝ) 1, |f x - f y| ≤ |x.1 - y.1| ^ α } := by
  rw [monotoneHolderSet]

theorem mem_monotoneHolderSet_iff {α : ℝ} {f : C(Set.Icc (0 : ℝ) 1, ℝ)} :
    f ∈ monotoneHolderSet α ↔
      Monotone f ∧ ∀ x y : Set.Icc (0 : ℝ) 1, |f x - f y| ≤ |x.1 - y.1| ^ α := by
  rw [monotoneHolderSet_def]; rfl

/-- Standard information `Λ^std` on `C([0, 1], ℝ)`: all point evaluations `f ↦ f x`. -/
def evalInfoIcc : Set (C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ) :=
  { L | ∃ x : Set.Icc (0 : ℝ) 1, L = fun f ↦ f x }

theorem evalInfoIcc_def :
    evalInfoIcc =
      { L : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ | ∃ x : Set.Icc (0 : ℝ) 1, L = fun f ↦ f x } := by
  rw [evalInfoIcc]

@[simp]
theorem mem_evalInfoIcc_iff {L : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ} :
    L ∈ evalInfoIcc ↔ ∃ x : Set.Icc (0 : ℝ) 1, L = fun f ↦ f x := by
  rw [evalInfoIcc_def]; rfl

theorem zero_mem_monotoneHolderSet (α : ℝ) :
    (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) ∈ monotoneHolderSet α := by
  rw [mem_monotoneHolderSet_iff]
  refine ⟨fun _ _ _ ↦ le_rfl, fun x y ↦ ?_⟩
  simpa using Real.rpow_nonneg (abs_nonneg (x.1 - y.1)) α

theorem monotoneHolderSet_isStarShapedAtZero (α : ℝ) :
    IsStarShapedAtZero ℝ (monotoneHolderSet α) := by
  intro f hf r hr0 hr1
  rw [mem_monotoneHolderSet_iff] at hf ⊢
  refine ⟨fun x y hxy ↦ mul_le_mul_of_nonneg_left (hf.1 hxy) hr0, fun x y ↦ ?_⟩
  change |r * f x - r * f y| ≤ |x.1 - y.1| ^ α
  rw [← mul_sub, abs_mul, abs_of_nonneg hr0]
  calc
    r * |f x - f y| ≤ 1 * |x.1 - y.1| ^ α :=
      mul_le_mul hr1 (hf.2 x y) (abs_nonneg _) zero_le_one
    _ = |x.1 - y.1| ^ α := one_mul _

/-- The monotone `α`-Hölder class with `L_∞` embedding and point-evaluation measurements forms a
positively homogeneous problem for all `α : ℝ`. -/
theorem isPosHomProblem_monotoneHolder (α : ℝ) :
    IsPosHomProblem ℝ (id : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ))
      (monotoneHolderSet α) evalInfoIcc := by
  refine ⟨⟨0, zero_mem_monotoneHolderSet α⟩, monotoneHolderSet_isStarShapedAtZero α, ?_, ?_⟩
  · exact fun r _ f ↦ rfl
  · rintro L hL r _ f
    obtain ⟨x, rfl⟩ := mem_evalInfoIcc_iff.mp hL
    rfl

theorem not_balanced_monotoneHolderSet {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ¬ Balanced ℝ (monotoneHolderSet α) := by
  intro hbal
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ x.1 ^ α, (continuous_subtype_val.rpow_const fun _ ↦ Or.inr hα0.le)⟩
  have hf : f ∈ monotoneHolderSet α := by
    rw [mem_monotoneHolderSet_iff]
    exact ⟨fun x _ hxy ↦ Real.rpow_le_rpow x.2.1 hxy hα0.le,
      fun x y ↦ Real.abs_rpow_sub_rpow_le x.2.1 y.2.1 hα0.le hα1⟩
  have hneg : (-1 : ℝ) • f ∈ monotoneHolderSet α := hbal.smul_mem (by norm_num) hf
  rw [mem_monotoneHolderSet_iff] at hneg
  have hmono := hneg.1 (show pt0 ≤ pt1 from Subtype.coe_le_coe.mpr zero_le_one)
  simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, f, ContinuousMap.coe_mk,
    Real.zero_rpow hα0.ne', Real.one_rpow] at hmono
  linarith

/-! #### 3.1 Non-Adaptive Lower Bound `Ω(n^{-α})` -/

private lemma abs_max_sub_max_le (u v c : ℝ) : |max u c - max v c| ≤ |u - v| := by
  have h : ∀ a b : ℝ, max a c - max b c ≤ |a - b| := fun a b ↦
    sub_le_iff_le_add'.mpr (max_le (by linarith [le_max_left b c, le_abs_self (a - b)])
      (le_add_of_le_of_nonneg (le_max_right b c) (abs_nonneg _)))
  exact abs_sub_le_iff.mpr ⟨h u v, by rw [abs_sub_comm]; exact h v u⟩

private lemma abs_min_sub_min_le (u v c : ℝ) : |min u c - min v c| ≤ |u - v| := by
  have h : ∀ a b : ℝ, min a c - min b c ≤ |a - b| := fun a b ↦ by
    have hle : min a c - |a - b| ≤ min b c :=
      le_min (by linarith [min_le_left a c, le_abs_self (a - b)])
        (by linarith [min_le_right a c, abs_nonneg (a - b)])
    linarith
  exact abs_sub_le_iff.mpr ⟨h u v, by rw [abs_sub_comm]; exact h v u⟩

private lemma abs_clamp_sub_clamp_le (u v c : ℝ) :
    |max (min u c) 0 - max (min v c) 0| ≤ |u - v| :=
  (abs_max_sub_max_le _ _ 0).trans (abs_min_sub_min_le u v c)

private noncomputable def bumpLeft (a m α : ℝ) (hα : 0 ≤ α) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ (max (min (x.1 - a) (m - a)) 0) ^ α,
    (((continuous_subtype_val.sub continuous_const).min continuous_const).max
      continuous_const).rpow_const fun _ ↦ Or.inr hα⟩

private noncomputable def bumpRight (m b α : ℝ) (hα : 0 ≤ α) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ (b - m) ^ α - (max (min (b - x.1) (b - m)) 0) ^ α,
    continuous_const.sub ((((continuous_const.sub continuous_subtype_val).min
      continuous_const).max continuous_const).rpow_const fun _ ↦ Or.inr hα)⟩

private lemma bumpLeft_mem {a m α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    bumpLeft a m α hα0.le ∈ monotoneHolderSet α := by
  rw [mem_monotoneHolderSet_iff]
  refine ⟨fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
  · refine Real.rpow_le_rpow (le_max_right _ _) ?_ hα0.le
    exact max_le_max_right 0
      (min_le_min_right (m - a) (sub_le_sub_right (show x.1 ≤ y.1 from hxy) a))
  · calc
      |bumpLeft a m α hα0.le x - bumpLeft a m α hα0.le y|
          ≤ |max (min (x.1 - a) (m - a)) 0 - max (min (y.1 - a) (m - a)) 0| ^ α :=
            Real.abs_rpow_sub_rpow_le (le_max_right _ _) (le_max_right _ _) hα0.le hα1
      _ ≤ |(x.1 - a) - (y.1 - a)| ^ α :=
            Real.rpow_le_rpow (abs_nonneg _) (abs_clamp_sub_clamp_le _ _ _) hα0.le
      _ = |x.1 - y.1| ^ α := by ring_nf

private lemma bumpRight_mem {m b α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    bumpRight m b α hα0.le ∈ monotoneHolderSet α := by
  rw [mem_monotoneHolderSet_iff]
  refine ⟨fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
  · change (b - m) ^ α - max (min (b - x.1) (b - m)) 0 ^ α ≤
        (b - m) ^ α - max (min (b - y.1) (b - m)) 0 ^ α
    refine sub_le_sub_left (Real.rpow_le_rpow (le_max_right _ _) ?_ hα0.le) _
    exact max_le_max_right 0
      (min_le_min_right (b - m) (sub_le_sub_left (show x.1 ≤ y.1 from hxy) b))
  · calc
      |bumpRight m b α hα0.le x - bumpRight m b α hα0.le y|
          = |max (min (b - y.1) (b - m)) 0 ^ α - max (min (b - x.1) (b - m)) 0 ^ α| := by
            rw [show bumpRight m b α hα0.le x - bumpRight m b α hα0.le y =
              max (min (b - y.1) (b - m)) 0 ^ α - max (min (b - x.1) (b - m)) 0 ^ α by
                dsimp [bumpRight]; ring]
      _ ≤ |max (min (b - y.1) (b - m)) 0 - max (min (b - x.1) (b - m)) 0| ^ α :=
            Real.abs_rpow_sub_rpow_le (le_max_right _ _) (le_max_right _ _) hα0.le hα1
      _ ≤ |(b - y.1) - (b - x.1)| ^ α :=
            Real.rpow_le_rpow (abs_nonneg _) (abs_clamp_sub_clamp_le _ _ _) hα0.le
      _ = |x.1 - y.1| ^ α := by rw [show (b - y.1) - (b - x.1) = x.1 - y.1 by ring]

private lemma bumpLeft_eq_bumpRight_of_not_Ioo {a b α : ℝ} (hab : a ≤ b) (hα0 : 0 < α)
    {x : Set.Icc (0 : ℝ) 1} (hx : ¬ (a < x.1 ∧ x.1 < b)) :
    bumpLeft a ((a + b) / 2) α hα0.le x = bumpRight ((a + b) / 2) b α hα0.le x := by
  set m := (a + b) / 2
  have hm_eq : m - a = b - m := by dsimp [m]; ring
  have hbm0 : 0 ≤ b - m := by dsimp [m]; linarith
  dsimp only [bumpLeft, bumpRight, ContinuousMap.coe_mk]
  rcases not_and_or.mp hx with hxa | hbx
  · have hxa' : x.1 ≤ a := not_lt.mp hxa
    have hxm : x.1 ≤ m := by dsimp [m]; linarith
    have hL : max (min (x.1 - a) (m - a)) 0 = 0 :=
      max_eq_right ((min_le_left _ _).trans (by linarith))
    have hR : max (min (b - x.1) (b - m)) 0 = b - m := by
      rw [min_eq_right (by linarith), max_eq_left hbm0]
    rw [hL, hR, Real.zero_rpow hα0.ne', sub_self]
  · have hbx' : b ≤ x.1 := not_lt.mp hbx
    have hxm : m ≤ x.1 := by dsimp [m]; linarith
    have hL : max (min (x.1 - a) (m - a)) 0 = m - a := by
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    have hR : max (min (b - x.1) (b - m)) 0 = 0 :=
      max_eq_right ((min_le_left _ _).trans (by linarith))
    rw [hL, hR, hm_eq, Real.zero_rpow hα0.ne', sub_zero]

/-- Non-adaptive lower bound on the monotone `α`-Hölder class: every non-adaptive `n`-measurement
algorithm has worst-case `L_∞` error at least `(1 / 2) * (2 * (n + 1)) ^ (-α)` on
`monotoneHolderSet α`. -/
theorem monotoneHolder_nonAdaptive_lower_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (n : ℕ)
    (A : Alg n ℝ C(Set.Icc (0 : ℝ) 1, ℝ) C(Set.Icc (0 : ℝ) 1, ℝ) evalInfoIcc)
    (hA : A.info.IsNonAdaptive) :
    (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((2 * ((n : ℝ) + 1)) ^ (-α)) ≤
      worstCaseErr A.eval id (monotoneHolderSet α) := by
  classical
  let pts : Fin n → Set.Icc (0 : ℝ) 1 :=
    fun i ↦ Classical.choose (mem_evalInfoIcc_iff.mp (A.info.mem_pool i (fun _ ↦ 0)))
  have hpts : ∀ i : Fin n, A.info.selector i (fun _ ↦ 0) = fun f ↦ f (pts i) :=
    fun i ↦ Classical.choose_spec (mem_evalInfoIcc_iff.mp (A.info.mem_pool i (fun _ ↦ 0)))
  have heval_pts : ∀ f : C(Set.Icc (0 : ℝ) 1, ℝ), ∀ i : Fin n, A.info.eval f i = f (pts i) := by
    intro f i; rw [A.info.eval_apply, hA i _ (fun _ ↦ 0), hpts i]
  have hpig : ∃ j : Fin (n + 1), ∀ i : Fin n,
      ¬ ((j : ℝ) / ((n : ℝ) + 1) < (pts i).1 ∧ (pts i).1 < ((j : ℝ) + 1) / ((n : ℝ) + 1)) := by
    by_contra hcon
    push Not at hcon
    choose g hg using hcon
    have hginj : Function.Injective g := by
      intro j₁ j₂ hge
      have h1 := hg j₁; have h2 := hg j₂; rw [hge] at h1
      have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1n : j₁.1 < j₂.1 + 1 := by
        exact_mod_cast (div_lt_div_iff_of_pos_right hden).mp (h1.1.trans h2.2)
      have h2n : j₂.1 < j₁.1 + 1 := by
        exact_mod_cast (div_lt_div_iff_of_pos_right hden).mp (h2.1.trans h1.2)
      ext; omega
    have hcard := Fintype.card_le_of_injective g hginj
    simp at hcard
  obtain ⟨j, hj⟩ := hpig
  set a : ℝ := (j : ℝ) / ((n : ℝ) + 1)
  set b : ℝ := ((j : ℝ) + 1) / ((n : ℝ) + 1)
  set m : ℝ := (a + b) / 2
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hden.le
  have hb1 : b ≤ 1 := (div_le_one hden).mpr (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) hden.le
  let xm : Set.Icc (0 : ℝ) 1 := ⟨m, by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  let f₁ := bumpLeft a m α hα0.le
  let f₂ := bumpRight m b α hα0.le
  have hf₁ : f₁ ∈ monotoneHolderSet α := bumpLeft_mem hα0 hα1
  have hf₂ : f₂ ∈ monotoneHolderSet α := bumpRight_mem hα0 hα1
  have hNf : A.info.eval f₁ = A.info.eval f₂ := by
    ext i; rw [heval_pts f₁ i, heval_pts f₂ i]
    exact bumpLeft_eq_bumpRight_of_not_Ioo hab hα0 (hj i)
  have hAf : A.eval f₁ = A.eval f₂ := by simp only [Alg.eval_apply, hNf]
  have hdiff : m - a = (2 * ((n : ℝ) + 1))⁻¹ := by dsimp [m, a, b]; field_simp [hden.ne']; ring
  have hbm_eq : b - m = m - a := by dsimp [m]; ring
  have h2n_pos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hf₁_m : f₁ xm = (2 * ((n : ℝ) + 1)) ^ (-α) := by
    dsimp only [f₁, xm, bumpLeft, ContinuousMap.coe_mk]
    rw [min_self, hdiff, max_eq_left (by positivity), Real.inv_rpow h2n_pos.le,
      Real.rpow_neg h2n_pos.le]
  have hf₂_m : f₂ xm = 0 := by
    dsimp only [f₂, xm, bumpRight, ContinuousMap.coe_mk]
    rw [min_self, max_eq_left (by rw [hbm_eq, hdiff]; positivity), sub_self]
  have htri : (2 * ((n : ℝ) + 1)) ^ (-α) ≤ ‖f₁ - A.eval f₁‖ + ‖f₂ - A.eval f₂‖ := by
    have hsub : |f₁ xm - f₂ xm| ≤ |f₁ xm - (A.eval f₁) xm| + |f₂ xm - (A.eval f₂) xm| := by
      rw [← hAf, show f₁ xm - f₂ xm = (f₁ xm - (A.eval f₁) xm) - (f₂ xm - (A.eval f₁) xm) by ring]
      exact abs_sub _ _
    calc
      (2 * ((n : ℝ) + 1)) ^ (-α) = |f₁ xm - f₂ xm| := by
        rw [hf₁_m, hf₂_m, sub_zero, abs_of_nonneg (by positivity)]
      _ ≤ |f₁ xm - (A.eval f₁) xm| + |f₂ xm - (A.eval f₂) xm| := hsub
      _ ≤ ‖f₁ - A.eval f₁‖ + ‖f₂ - A.eval f₂‖ :=
        add_le_add ((f₁ - A.eval f₁).norm_coe_le_norm xm) ((f₂ - A.eval f₂).norm_coe_le_norm xm)
  have herr_sum : ENNReal.ofReal ((2 * ((n : ℝ) + 1)) ^ (-α)) ≤
      2 * worstCaseErr A.eval id (monotoneHolderSet α) := by
    rw [worstCaseErr_def]
    calc
      ENNReal.ofReal ((2 * ((n : ℝ) + 1)) ^ (-α))
          ≤ ENNReal.ofReal (‖f₁ - A.eval f₁‖ + ‖f₂ - A.eval f₂‖) := ENNReal.ofReal_le_ofReal htri
      _ = (‖id f₁ - A.eval f₁‖₊ : ℝ≥0∞) + (‖id f₂ - A.eval f₂‖₊ : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm,
          eNorm_eq_nnNorm, eNorm_eq_nnNorm]; rfl
      _ ≤ (⨆ f ∈ monotoneHolderSet α, (‖id f - A.eval f‖₊ : ℝ≥0∞)) +
            (⨆ f ∈ monotoneHolderSet α, (‖id f - A.eval f‖₊ : ℝ≥0∞)) :=
        add_le_add (le_iSup₂_of_le f₁ hf₁ le_rfl) (le_iSup₂_of_le f₂ hf₂ le_rfl)
      _ = 2 * ⨆ f ∈ monotoneHolderSet α, (‖id f - A.eval f‖₊ : ℝ≥0∞) := (two_mul _).symm
  calc
    (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((2 * ((n : ℝ) + 1)) ^ (-α))
        ≤ (1 / 2 : ℝ≥0∞) * (2 * worstCaseErr A.eval id (monotoneHolderSet α)) :=
          mul_le_mul_of_nonneg_left herr_sum zero_le
    _ = worstCaseErr A.eval id (monotoneHolderSet α) := by
          rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-! #### 3.2 Adaptive Level-Crossing Binary Search and Piecewise-Linear Recovery -/

private def levelTarget (k j : ℕ) (v0 v1 : ℝ) : ℝ :=
  v0 + (((j : ℝ) + 1) / (k : ℝ)) * (v1 - v0)

private def bisectStep (target : ℝ) (iv : ℝ × ℝ) (v : ℝ) : ℝ × ℝ :=
  let mid := (iv.1 + iv.2) / 2
  if v ≤ target then (mid, iv.2) else (iv.1, mid)

private def bisectIntervalAt (target : ℝ) (fvals : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | s + 1 => bisectStep target (bisectIntervalAt target fvals s) (fvals s)

private lemma bisectIntervalAt_congr (target : ℝ) {f₁ f₂ : ℕ → ℝ} {u : ℕ}
    (h : ∀ s < u, f₁ s = f₂ s) :
    bisectIntervalAt target f₁ u = bisectIntervalAt target f₂ u := by
  induction u with
  | zero => rfl
  | succ u ih =>
      rw [bisectIntervalAt, bisectIntervalAt, ih fun s hs ↦ h s (Nat.lt_succ_of_lt hs),
        h u (Nat.lt_succ_self u)]

private lemma bisectIntervalAt_inv (target : ℝ) (fvals : ℕ → ℝ) (s : ℕ) :
    0 ≤ (bisectIntervalAt target fvals s).1 ∧
      (bisectIntervalAt target fvals s).1 ≤ (bisectIntervalAt target fvals s).2 ∧
      (bisectIntervalAt target fvals s).2 ≤ 1 ∧
      (bisectIntervalAt target fvals s).2 - (bisectIntervalAt target fvals s).1 =
        (1 / 2 : ℝ) ^ s := by
  induction s with
  | zero => simp [bisectIntervalAt]
  | succ s ih =>
      rcases ih with ⟨h0, h12, h21, hlen⟩
      simp only [bisectIntervalAt, bisectStep]
      split_ifs
      · exact ⟨by linarith, by linarith, h21, by rw [pow_succ]; linarith⟩
      · exact ⟨h0, by linarith, by linarith, by rw [pow_succ]; linarith⟩

private def bisectMid (target : ℝ) (fvals : ℕ → ℝ) (b : ℕ) : ℝ :=
  let iv := bisectIntervalAt target fvals b
  (iv.1 + iv.2) / 2

private lemma bisectMid_mem_Icc (target : ℝ) (fvals : ℕ → ℝ) (b : ℕ) :
    bisectMid target fvals b ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h12, h21, _⟩ := bisectIntervalAt_inv target fvals b
  exact ⟨by dsimp [bisectMid]; linarith, by dsimp [bisectMid]; linarith⟩

private def queryPointReal (k B m : ℕ) (prev : Fin m → ℝ) : ℝ :=
  if hm0 : m = 0 then 0
  else if hm1 : m = 1 then 1
  else if hB : B = 0 then 0
  else
    let t := m - 2
    let j := t / B
    let b := t % B
    let target := levelTarget k j (prev ⟨0, by omega⟩) (prev ⟨1, by omega⟩)
    let fvals : ℕ → ℝ := fun s ↦
      if hs : 2 + j * B + s < m then prev ⟨2 + j * B + s, hs⟩ else 0
    bisectMid target fvals b

private lemma queryPointReal_mem_Icc (k B m : ℕ) (prev : Fin m → ℝ) :
    queryPointReal k B m prev ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [queryPointReal]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact bisectMid_mem_Icc _ _ _

private def queryPoint (k B m : ℕ) (prev : Fin m → ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨queryPointReal k B m prev, queryPointReal_mem_Icc k B m prev⟩

private def adaptBisectInfo (k B : ℕ) :
    InfoMapping (2 + (k - 1) * B) ℝ C(Set.Icc (0 : ℝ) 1, ℝ) evalInfoIcc where
  selector m prev f := f (queryPoint k B m.1 prev)
  mem_pool m prev := ⟨queryPoint k B m.1 prev, rfl⟩

private def nodesOfVec (k B : ℕ) (y : Fin (2 + (k - 1) * B) → ℝ)
    (m : Fin (2 + (k - 1) * B)) : Set.Icc (0 : ℝ) 1 :=
  queryPoint k B m.1 (fun i : Fin m.1 ↦ y ⟨i.1, i.2.trans m.2⟩)

private def insertNode (p : ℝ × ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [p]
  | q :: rest =>
    if p.1 < q.1 then p :: q :: rest
    else if p.1 = q.1 then q :: rest
    else q :: insertNode p rest

private lemma insertNode_ne_nil (p : ℝ × ℝ) (l : List (ℝ × ℝ)) : insertNode p l ≠ [] := by
  cases l with
  | nil => simp [insertNode]
  | cons q rest => dsimp only [insertNode]; split_ifs <;> simp

private lemma insertNode_subset (p : ℝ × ℝ) (l : List (ℝ × ℝ)) : insertNode p l ⊆ p :: l := by
  induction l with
  | nil => simp [insertNode]
  | cons q rest ih =>
      intro r hr
      dsimp only [insertNode] at hr
      split_ifs at hr
      · exact hr
      · exact List.mem_cons_of_mem p hr
      · rcases List.mem_cons.mp hr with rfl | hr'
        · exact List.mem_cons_of_mem p List.mem_cons_self
        · rcases List.mem_cons.mp (ih hr') with rfl | hr''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem p (List.mem_cons_of_mem q hr'')

private lemma insertNode_pairwise {p : ℝ × ℝ} {l : List (ℝ × ℝ)}
    (hl : l.Pairwise (·.1 < ·.1)) : (insertNode p l).Pairwise (·.1 < ·.1) := by
  induction l with
  | nil => simp [insertNode]
  | cons q rest ih =>
      dsimp only [insertNode]
      split_ifs with hlt heq
      · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, hl⟩
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact hlt
        · exact hlt.trans ((List.pairwise_cons.mp hl).1 r hr')
      · exact hl
      · have hqp : q.1 < p.1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, ih (List.pairwise_cons.mp hl).2⟩
        rcases List.mem_cons.mp (insertNode_subset p rest hr) with rfl | hr'
        · exact hqp
        · exact (List.pairwise_cons.mp hl).1 r hr'

private lemma mem_fst_insertNode (p : ℝ × ℝ) (l : List (ℝ × ℝ)) :
    (∃ q ∈ insertNode p l, q.1 = p.1) ∧ ∀ r ∈ l, ∃ q ∈ insertNode p l, q.1 = r.1 := by
  induction l with
  | nil => simp [insertNode]
  | cons q rest ih =>
      dsimp only [insertNode]
      split_ifs with hlt heq
      · exact ⟨⟨p, List.mem_cons_self, rfl⟩, fun r hr ↦ ⟨r, List.mem_cons_of_mem p hr, rfl⟩⟩
      · exact ⟨⟨q, List.mem_cons_self, heq.symm⟩, fun r hr ↦ ⟨r, hr, rfl⟩⟩
      · refine ⟨?_, fun r hr ↦ ?_⟩
        · obtain ⟨q', hq', hq'1⟩ := ih.1
          exact ⟨q', List.mem_cons_of_mem q hq', hq'1⟩
        · rcases List.mem_cons.mp hr with hreq | hr'
          · exact ⟨q, List.mem_cons_self, hreq.symm ▸ rfl⟩
          · obtain ⟨q', hq', hq'1⟩ := ih.2 r hr'
            exact ⟨q', List.mem_cons_of_mem q hq', hq'1⟩

private def pwlFrom (x0 v0 : ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => v0
  | (x1, v1) :: rest, x =>
    if x ≤ x0 then v0
    else if x ≤ x1 then v0 + ((x - x0) / (x1 - x0)) * (v1 - v0)
    else pwlFrom x1 v1 rest x

private lemma pwlFrom_of_le (x0 v0 : ℝ) :
    ∀ (rest : List (ℝ × ℝ)) {x : ℝ}, x ≤ x0 → pwlFrom x0 v0 rest x = v0
  | [], _, _ => rfl
  | (_, _) :: _, _, hx => ite_eq_left_iff.mpr fun hnot ↦ (hnot hx).elim

private lemma continuous_pwlFrom :
    ∀ {rest : List (ℝ × ℝ)} {x0 v0 : ℝ},
      ((x0, v0) :: rest).Pairwise (·.1 < ·.1) → Continuous (pwlFrom x0 v0 rest)
  | [], _, _, _ => continuous_const
  | (x1, v1) :: rest', x0, v0, h => by
      have hx01 : x0 < x1 := (List.pairwise_cons.mp h).1 (x1, v1) List.mem_cons_self
      have ih : Continuous (pwlFrom x1 v1 rest') := continuous_pwlFrom (List.pairwise_cons.mp h).2
      let seg : ℝ → ℝ := fun x ↦ v0 + ((x - x0) / (x1 - x0)) * (v1 - v0)
      have hseg : Continuous seg := by fun_prop
      let tail : ℝ → ℝ := fun x ↦ if x ≤ x1 then seg x else pwlFrom x1 v1 rest' x
      have htail : Continuous tail := by
        refine Continuous.if_le hseg ih continuous_id continuous_const fun x hx ↦ ?_
        rw [show x = x1 from hx]
        simp [seg, div_self (sub_ne_zero.mpr hx01.ne'), pwlFrom_of_le x1 v1 rest' le_rfl]
      rw [show pwlFrom x0 v0 ((x1, v1) :: rest') = fun x ↦ if x ≤ x0 then v0 else tail x by
        ext x; rfl]
      refine Continuous.if_le continuous_const htail continuous_id continuous_const fun x hx ↦ ?_
      rw [show x = x0 from hx]
      simp [tail, hx01.le, seg]

private lemma pwlFrom_between :
    ∀ {rest : List (ℝ × ℝ)} {x0 v0 x : ℝ},
      ((x0, v0) :: rest).Pairwise (·.1 < ·.1) → x0 ≤ x → (∃ r ∈ (x0, v0) :: rest, x ≤ r.1) →
      ∃ p ∈ (x0, v0) :: rest, ∃ q ∈ (x0, v0) :: rest, p.1 ≤ x ∧ x ≤ q.1 ∧
        (∀ r ∈ (x0, v0) :: rest, ¬ (p.1 < r.1 ∧ r.1 < q.1)) ∧
        min p.2 q.2 ≤ pwlFrom x0 v0 rest x ∧ pwlFrom x0 v0 rest x ≤ max p.2 q.2
  | [], x0, v0, _, _, h0, ⟨r, hr, hxr⟩ => by
      rw [List.mem_singleton] at hr; subst hr
      refine ⟨(x0, v0), List.mem_cons_self, (x0, v0), List.mem_cons_self, h0, hxr,
        fun _ _ ⟨h1, h2⟩ ↦ lt_asymm h1 h2, by simp [pwlFrom], by simp [pwlFrom]⟩
  | (x1, v1) :: rest', x0, v0, x, h, h0, ⟨r, hr, hxr⟩ => by
      have hx01 : x0 < x1 := (List.pairwise_cons.mp h).1 (x1, v1) List.mem_cons_self
      have htail_pw : ((x1, v1) :: rest').Pairwise (·.1 < ·.1) := (List.pairwise_cons.mp h).2
      rcases le_or_gt x x1 with hx1 | hx1
      · refine ⟨(x0, v0), List.mem_cons_self, (x1, v1),
          List.mem_cons_of_mem _ List.mem_cons_self, h0, hx1, ?_, ?_⟩
        · intro w hw ⟨hw1, hw2⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact lt_irrefl _ hw1
          · rcases List.mem_cons.mp hw' with rfl | hw''
            · exact lt_irrefl _ hw2
            · exact lt_asymm hw2 ((List.pairwise_cons.mp htail_pw).1 w hw'')
        · rcases eq_or_lt_of_le h0 with rfl | h0lt
          · simp only [pwlFrom, le_rfl, ↓reduceIte]
            exact ⟨min_le_left _ _, le_max_left _ _⟩
          · have hnot : ¬ x ≤ x0 := not_le.mpr h0lt
            simp only [pwlFrom, hnot, ↓reduceIte, hx1]
            let t : ℝ := (x - x0) / (x1 - x0)
            have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h0) (sub_pos.mpr hx01).le
            have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hx01)).mpr (sub_le_sub_right hx1 x0)
            rw [show v0 + t * (v1 - v0) = (1 - t) * v0 + t * v1 by ring]
            exact ⟨by nlinarith [min_le_left v0 v1, min_le_right v0 v1],
              by nlinarith [le_max_left v0 v1, le_max_right v0 v1]⟩
      · have hr_mem : r ∈ (x1, v1) :: rest' := by
          rcases List.mem_cons.mp hr with rfl | hr'
          · exfalso; linarith
          · exact hr'
        obtain ⟨p, hp, q, hq, hpx, hxq, hno, hmin, hmax⟩ :=
          pwlFrom_between htail_pw hx1.le ⟨r, hr_mem, hxr⟩
        have hxp0 : x0 < p.1 := by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hx01
          · exact hx01.trans ((List.pairwise_cons.mp htail_pw).1 p hp')
        refine ⟨p, List.mem_cons_of_mem _ hp, q, List.mem_cons_of_mem _ hq, hpx, hxq, ?_, ?_⟩
        · intro w hw ⟨hw1, hw2⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact lt_asymm hxp0 hw1
          · exact hno w hw' ⟨hw1, hw2⟩
        · have hnot0 : ¬ x ≤ x0 := not_le.mpr (hx01.trans hx1)
          have hnot1 : ¬ x ≤ x1 := not_le.mpr hx1
          simp only [pwlFrom, hnot0, ↓reduceIte, hnot1]
          exact ⟨hmin, hmax⟩

private def sortedNodes (k B : ℕ) (y : Fin (2 + (k - 1) * B) → ℝ) : List (ℝ × ℝ) :=
  (List.ofFn fun m : Fin (2 + (k - 1) * B) ↦ ((nodesOfVec k B y m).1, y m)).foldr insertNode []

private lemma foldr_insertNode_ne_nil : ∀ l : List (ℝ × ℝ), l ≠ [] → l.foldr insertNode [] ≠ []
  | [], h => absurd rfl h
  | p :: rest, _ => insertNode_ne_nil p (rest.foldr insertNode [])

private lemma foldr_insertNode_subset : ∀ l : List (ℝ × ℝ), l.foldr insertNode [] ⊆ l
  | [] => by simp
  | p :: rest => fun r hr ↦ by
      rcases List.mem_cons.mp (insertNode_subset p _ hr) with rfl | hr'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem p (foldr_insertNode_subset rest hr')

private lemma foldr_insertNode_pairwise :
    ∀ l : List (ℝ × ℝ), (l.foldr insertNode []).Pairwise (·.1 < ·.1)
  | [] => List.Pairwise.nil
  | _ :: rest => insertNode_pairwise (foldr_insertNode_pairwise rest)

private lemma mem_fst_foldr_insertNode :
    ∀ l : List (ℝ × ℝ), ∀ a ∈ l, ∃ q ∈ l.foldr insertNode [], q.1 = a.1
  | [], _, ha => (List.not_mem_nil ha).elim
  | p :: rest, a, ha => by
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact (mem_fst_insertNode a _).1
      · obtain ⟨q, hq, hq1⟩ := mem_fst_foldr_insertNode rest a ha'
        obtain ⟨q', hq', hq'1⟩ := (mem_fst_insertNode p _).2 q hq
        exact ⟨q', hq', hq'1.trans hq1⟩

private lemma sortedNodes_ne_nil (k B : ℕ) (y : Fin (2 + (k - 1) * B) → ℝ) :
    sortedNodes k B y ≠ [] := by
  refine foldr_insertNode_ne_nil _ fun h ↦ ?_
  have hlen := congr_arg List.length h
  rw [List.length_ofFn, List.length_nil] at hlen
  omega

private lemma sortedNodes_pairwise (k B : ℕ) (y : Fin (2 + (k - 1) * B) → ℝ) :
    (sortedNodes k B y).Pairwise (·.1 < ·.1) :=
  foldr_insertNode_pairwise _

private def adaptPwlRecovery (k B : ℕ) (y : Fin (2 + (k - 1) * B) → ℝ) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  match hs : sortedNodes k B y with
  | [] => 0
  | p :: rest =>
    ⟨fun x ↦ pwlFrom p.1 p.2 rest x.1, by
      have hp : (p :: rest).Pairwise (·.1 < ·.1) := hs ▸ sortedNodes_pairwise k B y
      exact (continuous_pwlFrom hp).comp continuous_subtype_val⟩

/-- Explicit adaptive binary-search and piecewise-linear interpolation algorithm on `[0, 1]` using
`2 + (k - 1) * B` point evaluations. -/
def monotoneHolderAdaptiveAlg (k B : ℕ) :
    Alg (2 + (k - 1) * B) ℝ C(Set.Icc (0 : ℝ) 1, ℝ) C(Set.Icc (0 : ℝ) 1, ℝ) evalInfoIcc :=
  ⟨adaptBisectInfo k B, adaptPwlRecovery k B⟩

private lemma adaptBisectInfo_eval_eq (k B : ℕ) (f : C(Set.Icc (0 : ℝ) 1, ℝ))
    (m : Fin (2 + (k - 1) * B)) :
    (adaptBisectInfo k B).eval f m = f (nodesOfVec k B ((adaptBisectInfo k B).eval f) m) := by
  rw [(adaptBisectInfo k B).eval_apply]; rfl

private lemma nodesOfVec_zero (k B : ℕ) (y : Fin (2 + (k - 1) * B) → ℝ) :
    (nodesOfVec k B y ⟨0, by omega⟩).1 = 0 := by
  simp [nodesOfVec, queryPoint, queryPointReal]

private lemma nodesOfVec_one (k B : ℕ) (y : Fin (2 + (k - 1) * B) → ℝ) :
    (nodesOfVec k B y ⟨1, by omega⟩).1 = 1 := by
  simp [nodesOfVec, queryPoint, queryPointReal]

private lemma bisectIntervalAt_spec (k B j : ℕ) (hj : j < k - 1) (hk : 1 ≤ k) (hB : 0 < B)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (hf_mono : Monotone f) :
    let y := (adaptBisectInfo k B).eval f
    let target := levelTarget k j (f pt0) (f pt1)
    let fvals : ℕ → ℝ := fun t ↦
      if ht : 2 + j * B + t < 2 + (k - 1) * B then y ⟨2 + j * B + t, ht⟩ else 0
    ∀ s ≤ B,
      let iv := bisectIntervalAt target fvals s
      (∃ mlo : Fin (2 + (k - 1) * B), (nodesOfVec k B y mlo).1 = iv.1) ∧
      (∃ mhi : Fin (2 + (k - 1) * B), (nodesOfVec k B y mhi).1 = iv.2) ∧
      (∀ xlo : Set.Icc (0 : ℝ) 1, xlo.1 = iv.1 → f xlo ≤ target) ∧
      (∀ xhi : Set.Icc (0 : ℝ) 1, xhi.1 = iv.2 → target ≤ f xhi) := by
  intro y target fvals s hs
  have h01 : f pt0 ≤ f pt1 := hf_mono (Subtype.coe_le_coe.mpr zero_le_one)
  have ht0 : f pt0 ≤ target := by
    dsimp [target, levelTarget]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr h01))
  have ht1 : target ≤ f pt1 := by
    dsimp [target, levelTarget]
    have hcoeff : ((j : ℝ) + 1) / (k : ℝ) ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < k)).mpr (by exact_mod_cast (by omega : j + 1 ≤ k))
    calc f pt0 + ((j : ℝ) + 1) / (k : ℝ) * (f pt1 - f pt0)
        ≤ f pt0 + 1 * (f pt1 - f pt0) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoeff (sub_nonneg.mpr h01))
      _ = f pt1 := by ring
  induction s with
  | zero =>
      refine ⟨⟨⟨0, by omega⟩, nodesOfVec_zero k B y⟩, ⟨⟨1, by omega⟩, nodesOfVec_one k B y⟩,
        fun xlo h ↦ by
          have hxeq : xlo = pt0 := Subtype.ext (by simpa [bisectIntervalAt] using h)
          simpa [hxeq] using ht0,
        fun xhi h ↦ by
          have hxeq : xhi = pt1 := Subtype.ext (by simpa [bisectIntervalAt] using h)
          simpa [hxeq] using ht1⟩
  | succ s ih =>
      obtain ⟨⟨mlo, hmlo⟩, ⟨mhi, hmhi⟩, hf_lo, hf_hi⟩ := ih (Nat.le_of_succ_le hs)
      have hjb_lt : 2 + j * B + s < 2 + (k - 1) * B := by
        have h1 : (j + 1) * B ≤ (k - 1) * B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hj)
        rw [Nat.add_mul, one_mul] at h1
        omega
      let ms : Fin (2 + (k - 1) * B) := ⟨2 + j * B + s, hjb_lt⟩
      have hdiv : (ms.1 - 2) / B = j := by
        dsimp [ms]
        rw [show 2 + j * B + s - 2 = s + j * B by omega,
          Nat.add_mul_div_right s j hB, Nat.div_eq_of_lt (by omega : s < B), zero_add]
      have hmod : (ms.1 - 2) % B = s := by
        dsimp [ms]
        rw [show 2 + j * B + s - 2 = s + j * B by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : s < B)]
      have hnode_ms : (nodesOfVec k B y ms).1 =
          ((bisectIntervalAt target fvals s).1 + (bisectIntervalAt target fvals s).2) / 2 := by
        have hm0 : ms.1 ≠ 0 := by dsimp [ms]; omega
        have hm1 : ms.1 ≠ 1 := by dsimp [ms]; omega
        have hB0 : B ≠ 0 := hB.ne'
        have h0eq : y ⟨0, by omega⟩ = f pt0 := by
          dsimp only [y]; rw [adaptBisectInfo_eval_eq]; congr 1
        have h1eq : y ⟨1, by omega⟩ = f pt1 := by
          dsimp only [y]; rw [adaptBisectInfo_eval_eq]; congr 1
        simp only [nodesOfVec, queryPoint, queryPointReal, hm0, ↓reduceDIte, hm1, hB0, bisectMid]
        rw [hdiv, hmod, h0eq, h1eq]
        rw [bisectIntervalAt_congr target fun u hu ↦ ?_]
        have hu1 : 2 + j * B + u < ms.1 := by dsimp [ms]; omega
        have hu2 : 2 + j * B + u < 2 + (k - 1) * B := hu1.trans ms.2
        simp [fvals, hu1, hu2]
      have hy_ms : y ms = f (nodesOfVec k B y ms) := adaptBisectInfo_eval_eq k B f ms
      have hfvals_s : fvals s = y ms := by simp [fvals, hjb_lt, ms]
      dsimp only [bisectIntervalAt, bisectStep]
      rw [hfvals_s]
      split_ifs with hcond
      · refine ⟨⟨ms, hnode_ms⟩, ⟨mhi, hmhi⟩, fun xlo hxlo ↦ ?_, hf_hi⟩
        rw [Subtype.ext (hxlo.trans hnode_ms.symm), ← hy_ms]; exact hcond
      · refine ⟨⟨mlo, hmlo⟩, ⟨ms, hnode_ms⟩, hf_lo, fun xhi hxhi ↦ ?_⟩
        rw [Subtype.ext (hxhi.trans hnode_ms.symm), ← hy_ms]; exact (not_le.mp hcond).le

/-- Adaptive upper bound on the monotone `α`-Hölder class: using `2 + (k - 1) * B` adaptive
function evaluations (when `(1 / 2 : ℝ) ^ (B * α) ≤ 1 / k`), `monotoneHolderAdaptiveAlg k B`
achieves worst-case `L_∞` error at most `1 / k` on `monotoneHolderSet α`. -/
theorem monotoneHolder_adaptive_upper_bound {α : ℝ} {k B : ℕ} (hk : 1 ≤ k)
    (hB : (1 / 2 : ℝ) ^ ((B : ℝ) * α) ≤ 1 / (k : ℝ)) :
    worstCaseErr (monotoneHolderAdaptiveAlg k B).eval id (monotoneHolderSet α) ≤
      ENNReal.ofReal (1 / (k : ℝ)) := by
  rw [worstCaseErr_def]
  refine iSup₂_le fun f hf ↦ ?_
  rw [mem_monotoneHolderSet_iff] at hf
  rcases hf with ⟨hf_mono, hf_hold⟩
  set y := (adaptBisectInfo k B).eval f
  have hmem_fst : ∀ m : Fin (2 + (k - 1) * B),
      ∃ q ∈ sortedNodes k B y, q.1 = (nodesOfVec k B y m).1 := fun m ↦
    mem_fst_foldr_insertNode _ _ (List.mem_ofFn.mpr ⟨m, rfl⟩)
  have hmem_fun : ∀ r ∈ sortedNodes k B y, ∃ x : Set.Icc (0 : ℝ) 1, x.1 = r.1 ∧ f x = r.2 := by
    intro r hr
    obtain ⟨m, rfl⟩ := List.mem_ofFn.mp (foldr_insertNode_subset _ hr)
    exact ⟨nodesOfVec k B y m, rfl, (adaptBisectInfo_eval_eq k B f m).symm⟩
  have h01_diff : f pt1 - f pt0 ≤ 1 := by
    have := hf_hold pt1 pt0
    simp only [sub_zero, abs_one, Real.one_rpow] at this
    exact (le_abs_self _).trans this
  have hnorm_le : ‖f - (monotoneHolderAdaptiveAlg k B).eval f‖ ≤ 1 / (k : ℝ) := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro x
    change |f x - adaptPwlRecovery k B y x| ≤ 1 / (k : ℝ)
    dsimp only [adaptPwlRecovery]
    split
    · rename_i hnil; exact absurd hnil (sortedNodes_ne_nil k B y)
    · rename_i p rest hs
      have hpw : (p :: rest).Pairwise (·.1 < ·.1) := hs ▸ sortedNodes_pairwise k B y
      obtain ⟨q0, hq0, hq01⟩ := hmem_fst ⟨0, by omega⟩
      obtain ⟨q1, hq1, hq11⟩ := hmem_fst ⟨1, by omega⟩
      have hp_le0 : p.1 ≤ 0 := by
        rw [nodesOfVec_zero] at hq01
        rcases List.mem_cons.mp (hs ▸ hq0) with h | h
        · rw [← h, hq01]
        · exact ((List.pairwise_cons.mp hpw).1 q0 h).le.trans hq01.le
      have h_ex_ge : ∃ r ∈ p :: rest, x.1 ≤ r.1 :=
        ⟨q1, hs ▸ hq1, by rw [hq11, nodesOfVec_one]; exact x.2.2⟩
      obtain ⟨q₁, hq₁, q₂, hq₂, hq₁x, hxq₂, hno, hmin, hmax⟩ :=
        pwlFrom_between hpw (hp_le0.trans x.2.1) h_ex_ge
      obtain ⟨t₁, ht₁1, ht₁2⟩ := hmem_fun q₁ (hs.symm ▸ hq₁)
      obtain ⟨t₂, ht₂1, ht₂2⟩ := hmem_fun q₂ (hs.symm ▸ hq₂)
      have ht₁x : t₁ ≤ x := Subtype.coe_le_coe.mp (ht₁1.symm ▸ hq₁x)
      have hxt₂ : x ≤ t₂ := Subtype.coe_le_coe.mp (ht₂1.symm ▸ hxq₂)
      have hft12 : f t₁ ≤ f t₂ := hf_mono (ht₁x.trans hxt₂)
      have hfx : f t₁ ≤ f x ∧ f x ≤ f t₂ := ⟨hf_mono ht₁x, hf_mono hxt₂⟩
      have hgx : f t₁ ≤ pwlFrom p.1 p.2 rest x.1 ∧ pwlFrom p.1 p.2 rest x.1 ≤ f t₂ := by
        rw [← ht₁2, ← ht₂2, min_eq_left hft12] at hmin
        rw [← ht₁2, ← ht₂2, max_eq_right hft12] at hmax
        exact ⟨hmin, hmax⟩
      have hgap : |f x - pwlFrom p.1 p.2 rest x.1| ≤ f t₂ - f t₁ :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      change |f x - pwlFrom p.1 p.2 rest x.1| ≤ 1 / (k : ℝ)
      refine hgap.trans ?_
      rcases eq_or_lt_of_le hk with rfl | hk2
      · simp only [Nat.cast_one, div_one]
        linarith [hf_mono (show pt0 ≤ t₁ from t₁.2.1),
          hf_mono (show t₂ ≤ pt1 from t₂.2.2)]
      · have hBpos : 0 < B := Nat.pos_of_ne_zero fun hB0 ↦ by
          rw [hB0, Nat.cast_zero, zero_mul, Real.rpow_zero] at hB
          have : 1 / (k : ℝ) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk2)
          linarith
        let L : ℕ → ℝ := fun j ↦ f pt0 + ((j : ℝ) / (k : ℝ)) * (f pt1 - f pt0)
        by_cases hex : ∃ j : ℕ, j < k - 1 ∧ f t₁ < L (j + 1) ∧ L (j + 1) < f t₂
        · obtain ⟨j, hj, hlt1, hlt2⟩ := hex
          obtain ⟨⟨mlo, hmlo⟩, ⟨mhi, hmhi⟩, hflo, hfhi⟩ :=
            bisectIntervalAt_spec k B j hj hk hBpos f hf_mono B le_rfl
          let fvals : ℕ → ℝ := fun t ↦
            if ht : 2 + j * B + t < 2 + (k - 1) * B then y ⟨2 + j * B + t, ht⟩ else 0
          have hinv := bisectIntervalAt_inv (levelTarget k j (f pt0) (f pt1)) fvals B
          have hL_eq : L (j + 1) = levelTarget k j (f pt0) (f pt1) := by
            simp [L, levelTarget]
          have ht1_hi : t₁.1 < (nodesOfVec k B y mhi).1 := by
            by_contra hle
            have := hf_mono (Subtype.coe_le_coe.mp (not_lt.mp hle))
            linarith [hfhi (nodesOfVec k B y mhi) hmhi]
          have hlo_t2 : (nodesOfVec k B y mlo).1 < t₂.1 := by
            by_contra hle
            have := hf_mono (Subtype.coe_le_coe.mp (not_lt.mp hle))
            linarith [hflo (nodesOfVec k B y mlo) hmlo]
          obtain ⟨qlo, hqlo, hqlo1⟩ := hmem_fst mlo
          obtain ⟨qhi, hqhi, hqhi1⟩ := hmem_fst mhi
          have hlo_le_t1 : (nodesOfVec k B y mlo).1 ≤ t₁.1 := by
            by_contra hgt
            exact hno qlo (hs ▸ hqlo)
              ⟨ht₁1.symm ▸ hqlo1.symm ▸ not_le.mp hgt, ht₂1.symm ▸ hqlo1.symm ▸ hlo_t2⟩
          have ht2_le_hi : t₂.1 ≤ (nodesOfVec k B y mhi).1 := by
            by_contra hgt
            exact hno qhi (hs ▸ hqhi)
              ⟨ht₁1.symm ▸ hqhi1.symm ▸ ht1_hi, ht₂1.symm ▸ hqhi1.symm ▸ not_le.mp hgt⟩
          have hsub_len : |(nodesOfVec k B y mhi).1 - (nodesOfVec k B y mlo).1| =
              (1 / 2 : ℝ) ^ B := by
            rw [hmhi, hmlo, abs_of_nonneg (sub_nonneg.mpr hinv.2.1)]
            exact hinv.2.2.2
          calc
            f t₂ - f t₁ ≤ f (nodesOfVec k B y mhi) - f (nodesOfVec k B y mlo) := by
              linarith [hf_mono (Subtype.coe_le_coe.mp hlo_le_t1),
                hf_mono (Subtype.coe_le_coe.mp ht2_le_hi)]
            _ ≤ |f (nodesOfVec k B y mhi) - f (nodesOfVec k B y mlo)| := le_abs_self _
            _ ≤ |(nodesOfVec k B y mhi).1 - (nodesOfVec k B y mlo).1| ^ α :=
              hf_hold (nodesOfVec k B y mhi) (nodesOfVec k B y mlo)
            _ = (1 / 2 : ℝ) ^ ((B : ℝ) * α) := by
              rw [hsub_len, ← Real.rpow_natCast (1 / 2 : ℝ) B, ← Real.rpow_mul (by norm_num)]
            _ ≤ 1 / (k : ℝ) := hB
        · push Not at hex
          rcases eq_or_lt_of_le hft12 with heq | hft12_lt
          · rw [heq, sub_self]; positivity
          have hL0 : L 0 ≤ f t₁ := by simpa [L] using hf_mono t₁.2.1
          have hLk : f t₂ ≤ L k := by
            have hk0 : (k : ℝ) ≠ 0 := by positivity
            rw [show L k = f pt1 by simp [L, div_self hk0]]
            exact hf_mono t₂.2.2
          let S_idx : Finset ℕ := (Finset.range k).filter fun j ↦ L j ≤ f t₁
          have h0_mem : 0 ∈ S_idx :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hL0⟩
          let j := S_idx.max' ⟨0, h0_mem⟩
          have hj_mem := Finset.max'_mem S_idx ⟨0, h0_mem⟩
          have hj_lt : j < k := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
          have hj_le : L j ≤ f t₁ := (Finset.mem_filter.mp hj_mem).2
          have hft1_lt_Lj1 : f t₁ < L (j + 1) := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj_lt) with hjk | hjk
            · rw [show j + 1 = k from hjk]; exact hft12_lt.trans_le hLk
            · by_contra hle
              have hj1_mem : j + 1 ∈ S_idx :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk, not_lt.mp hle⟩
              have := Finset.le_max' S_idx (j + 1) hj1_mem
              omega
          have hft2_le_Lj1 : f t₂ ≤ L (j + 1) := by
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj_lt) with hjk | hjk
            · rw [show j + 1 = k from hjk]; exact hLk
            · exact hex j (by omega) hft1_lt_Lj1
          have hLj_diff : L (j + 1) - L j = (f pt1 - f pt0) / (k : ℝ) := by
            dsimp [L]; push_cast; ring
          calc
            f t₂ - f t₁ ≤ L (j + 1) - L j := by linarith
            _ = (f pt1 - f pt0) / (k : ℝ) := hLj_diff
            _ ≤ 1 / (k : ℝ) := div_le_div_of_nonneg_right h01_diff (by positivity)
  have hcoe : (‖id f - (monotoneHolderAdaptiveAlg k B).eval f‖₊ : ℝ≥0∞) ≤
      ENNReal.ofReal (1 / (k : ℝ)) := by
    rw [← eNorm_eq_nnNorm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  exact hcoe

private lemma minErr_anti {𝕂 ℱ 𝒢 : Type*} [NormedAddCommGroup 𝒢]
    {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)} (hΛ : Λ.Nonempty)
    {m n : ℕ} (hmn : m ≤ n) :
    minErr n S F Λ ≤ minErr m S F Λ := by
  obtain ⟨L₀, hL₀⟩ := hΛ
  rw [minErr_def, minErr_def]
  refine le_iInf fun A ↦ ?_
  let N' : InfoMapping n 𝕂 ℱ Λ :=
    { selector := fun j prev ↦
        if hj : j.1 < m then A.info.selector ⟨j.1, hj⟩ (fun i ↦ prev ⟨i.1, i.2⟩) else L₀
      mem_pool := fun j prev ↦ by dsimp only; split_ifs <;> [exact A.info.mem_pool _ _; exact hL₀] }
  let A' : Alg n 𝕂 ℱ 𝒢 Λ :=
    ⟨N', fun y ↦ A.recovery (fun i : Fin m ↦ y ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩)⟩
  have hprefix : ∀ (f : ℱ) (t : ℕ) (ht : t ≤ m),
      N'.evalPrefix f t (ht.trans hmn) = A.info.evalPrefix f t ht := by
    intro f t ht
    induction t with
    | zero => ext i; exact Fin.elim0 i
    | succ t ih =>
        ext i
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp i.2) with hit | hit
        · have hi_last : i = Fin.last t := Fin.ext hit
          subst hi_last
          rw [N'.evalPrefix_succ_last f (ht.trans hmn), A.info.evalPrefix_succ_last f ht]
          dsimp only [N']
          split_ifs with hlt
          · rw [ih (Nat.le_of_succ_le ht)]
          · exact absurd ht hlt
        · rw [N'.evalPrefix_succ_lt f (ht.trans hmn) i hit, A.info.evalPrefix_succ_lt f ht i hit]
          exact congrFun (ih (Nat.le_of_succ_le ht)) ⟨i.1, hit⟩
  have hNeval : ∀ f : ℱ,
      (fun i : Fin m ↦ N'.eval f ⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩) = A.info.eval f := by
    intro f; ext i
    have hi : (⟨i.1, Nat.lt_of_lt_of_le i.2 hmn⟩ : Fin n) = Fin.castLE hmn i := rfl
    rw [InfoMapping.eval_def, hi, N'.evalPrefix_castLE f hmn le_rfl i,
      hprefix f m le_rfl, A.info.eval_def]
  have heval : A'.eval = A.eval := by ext f; simp only [A', Alg.eval_apply, hNeval f]
  refine (iInf_le (fun B : Alg n 𝕂 ℱ 𝒢 Λ ↦ worstCaseErr B.eval S F) A').trans ?_
  rw [heval]

/-- Logarithmic-factor adaptive rate `O((log n) / n)` on the monotone `α`-Hölder class: for
`0 < α`, there exists `C > 0` such that `minErr n id (monotoneHolderSet α) ≤ C * log n / n` for
all `n ≥ 2`. -/
theorem monotoneHolder_adaptive_minErr_log_rate {α : ℝ} (hα0 : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      minErr n (id : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ))
        (monotoneHolderSet α) evalInfoIcc ≤ ENNReal.ofReal (C * Real.log n / n) := by
  let C₀ : ℝ := max (3 / Real.log 2) (4 * (1 / (α * Real.log 2) + 1 / Real.log 2))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC₀_pos : 0 < C₀ := lt_max_of_lt_left (div_pos (by norm_num) hlog2)
  refine ⟨C₀, hC₀_pos, fun n hn ↦ ?_⟩
  have hΛ : evalInfoIcc.Nonempty := ⟨_, ⟨pt0, rfl⟩⟩
  rcases le_or_gt n 3 with hn3 | hn4
  · have h2_err : minErr 2 (id : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ))
        (monotoneHolderSet α) evalInfoIcc ≤ 1 := by
      have hA := monotoneHolder_adaptive_upper_bound (α := α)
        (k := 1) (B := 0) le_rfl (by norm_num)
      rw [minErr_def]
      exact (iInf_le (fun B : Alg 2 ℝ C(Set.Icc (0 : ℝ) 1, ℝ) C(Set.Icc (0 : ℝ) 1, ℝ)
        evalInfoIcc ↦ worstCaseErr B.eval id (monotoneHolderSet α))
        (monotoneHolderAdaptiveAlg 1 0)).trans (by simpa using hA)
    refine ((minErr_anti hΛ hn).trans h2_err).trans ?_
    have hlog_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h3 : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
    have h1_le : 1 ≤ C₀ * Real.log n / n := by
      calc
        1 = (3 / Real.log 2) * Real.log 2 / 3 := by field_simp [hlog2.ne']
        _ ≤ C₀ * Real.log n / n := by gcongr; exact le_max_left _ _
    simpa using ENNReal.ofReal_le_ofReal h1_le
  · let D : ℝ := Real.log n / (α * Real.log 2) + 1
    have hlog_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hD_ge1 : 1 ≤ D := by
      have : 0 ≤ Real.log n / (α * Real.log 2) :=
        div_nonneg (hlog2.le.trans hlog_ge) (mul_pos hα0 hlog2).le
      dsimp [D]; linarith
    let k : ℕ := max 1 (Nat.floor (((n : ℝ) - 2) / D))
    have hk1 : 1 ≤ k := le_max_left _ _
    let B : ℕ := Nat.ceil (Real.log (k : ℝ) / (α * Real.log 2))
    have hB_cond : (1 / 2 : ℝ) ^ ((B : ℝ) * α) ≤ 1 / (k : ℝ) := by
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
      have hmul : Real.log (k : ℝ) ≤ ((B : ℝ) * α) * Real.log 2 := by
        have hceil : Real.log (k : ℝ) / (α * Real.log 2) ≤ B := Nat.le_ceil _
        have := mul_le_mul_of_nonneg_right hceil (mul_pos hα0 hlog2).le
        rw [div_mul_cancel₀ _ (mul_pos hα0 hlog2).ne'] at this
        linarith
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
      calc
        Real.exp (-Real.log 2 * ((B : ℝ) * α)) ≤ Real.exp (-Real.log (k : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
        _ = 1 / (k : ℝ) := by rw [Real.exp_neg, Real.exp_log hkpos, one_div]
    have hcost : 2 + (k - 1) * B ≤ n := by
      rcases eq_or_lt_of_le hk1 with hkeq | hk2
      · rw [← hkeq]; omega
      · have hk_floor : k = Nat.floor (((n : ℝ) - 2) / D) := by
          dsimp only [k] at hk2 ⊢
          rcases le_total 1 ⌊((n : ℝ) - 2) / D⌋₊ with h | h
          · exact max_eq_right h
          · exfalso; rw [max_eq_left h] at hk2; exact lt_irrefl 1 hk2
        have hn2_nn : (0 : ℝ) ≤ (n : ℝ) - 2 := by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have hk_le_real : (k : ℝ) ≤ ((n : ℝ) - 2) / D := by
          rw [hk_floor]
          exact Nat.floor_le (div_nonneg hn2_nn (by linarith))
        have hk_le_n : k ≤ n := by
          have hkr : (k : ℝ) ≤ n :=
            hk_le_real.trans ((div_le_self hn2_nn hD_ge1).trans (by linarith))
          exact_mod_cast hkr
        have hB_le_D : (B : ℝ) ≤ D := by
          have hlogk_nn : 0 ≤ Real.log (k : ℝ) / (α * Real.log 2) :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast hk1)) (mul_pos hα0 hlog2).le
          have hlogkn : Real.log (k : ℝ) ≤ Real.log n :=
            Real.log_le_log (by exact_mod_cast hk1) (by exact_mod_cast hk_le_n)
          calc
            (B : ℝ) ≤ Real.log (k : ℝ) / (α * Real.log 2) + 1 := (Nat.ceil_lt_add_one hlogk_nn).le
            _ ≤ D := by dsimp [D]; gcongr
        have hprod_le : ((k - 1 : ℕ) * B : ℝ) ≤ (n : ℝ) - 2 := by
          calc
            ((k - 1 : ℕ) * B : ℝ) ≤ (k : ℝ) * D :=
              mul_le_mul (by exact_mod_cast Nat.sub_le k 1) hB_le_D (Nat.cast_nonneg B)
                (Nat.cast_nonneg k)
            _ ≤ (((n : ℝ) - 2) / D) * D := mul_le_mul_of_nonneg_right hk_le_real (by linarith)
            _ = (n : ℝ) - 2 := div_mul_cancel₀ _ (by linarith)
        have hprod_nat : (k - 1) * B ≤ n - 2 := by
          exact_mod_cast (show (((k - 1) * B : ℕ) : ℝ) ≤ (n - 2 : ℕ) by
            push_cast; rw [Nat.cast_sub (by omega : 2 ≤ n)]; exact hprod_le)
        omega
    have hAlg := monotoneHolder_adaptive_upper_bound hk1 hB_cond
    have hmin_le : minErr n (id : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ))
        (monotoneHolderSet α) evalInfoIcc ≤ ENNReal.ofReal (1 / (k : ℝ)) :=
      (minErr_anti hΛ hcost).trans ((iInf_le (fun A : Alg (2 + (k - 1) * B) ℝ
        C(Set.Icc (0 : ℝ) 1, ℝ) C(Set.Icc (0 : ℝ) 1, ℝ) evalInfoIcc ↦
        worstCaseErr A.eval id (monotoneHolderSet α)) (monotoneHolderAdaptiveAlg k B)).trans hAlg)
    refine hmin_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hk_lt_add : ((n : ℝ) - 2) / D < (k : ℝ) + 1 := by
      have hk_ge : (Nat.floor (((n : ℝ) - 2) / D) : ℝ) ≤ (k : ℝ) :=
        Nat.cast_le.mpr (le_max_right 1 _)
      linarith [Nat.lt_floor_add_one (((n : ℝ) - 2) / D)]
    have h2k : ((n : ℝ) - 2) / D ≤ 2 * (k : ℝ) := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    have h1k : 1 / (k : ℝ) ≤ 2 * D / ((n : ℝ) - 2) := by
      have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
        have : (2 : ℝ) < n := by exact_mod_cast (by omega : 2 < n)
        linarith
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
      rw [div_le_div_iff₀ hkpos hn2]
      have := mul_le_mul_of_nonneg_right h2k (by linarith : 0 ≤ D)
      rw [div_mul_cancel₀ _ (by linarith)] at this
      linarith
    have hD_le : D ≤ (1 / (α * Real.log 2) + 1 / Real.log 2) * Real.log n := by
      have h1_le_log : 1 ≤ (1 / Real.log 2) * Real.log n := by
        calc
          1 = (1 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
          _ ≤ (1 / Real.log 2) * Real.log n := mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      dsimp [D]
      nlinarith [h1_le_log,
        show Real.log n / (α * Real.log 2) = 1 / (α * Real.log 2) * Real.log n by ring]
    have hn_half : (n : ℝ) / 2 ≤ (n : ℝ) - 2 := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      linarith
    calc
      1 / (k : ℝ) ≤ 2 * D / ((n : ℝ) - 2) := h1k
      _ ≤ 2 * ((1 / (α * Real.log 2) + 1 / Real.log 2) * Real.log n) / ((n : ℝ) / 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hD_le (by norm_num))
          (by positivity) hn_half
      _ = (4 * (1 / (α * Real.log 2) + 1 / Real.log 2)) * Real.log n / n := by ring
      _ ≤ C₀ * Real.log n / n := by gcongr; exact le_max_right _ _

/-- Polynomial-rate corollary on the monotone `α`-Hölder class: for any `0 < α` and any `p < 1`,
the adaptive `n`-th minimal error decays as `O(n ^ (-p))` for `n ≥ 1`. -/
theorem monotoneHolder_adaptive_minErr_poly_rate {α p : ℝ} (hα0 : 0 < α) (hp : p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      minErr n (id : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ))
        (monotoneHolderSet α) evalInfoIcc ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-p)) := by
  obtain ⟨C₀, hC₀, hlog⟩ := monotoneHolder_adaptive_minErr_log_rate hα0
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_atTop (sub_pos.mpr hp)).bound (by positivity : (0 : ℝ) < 1 / C₀))
  let N₀ : ℕ := max 2 (Nat.ceil R)
  let C : ℝ := max 1 ((N₀ : ℝ) ^ max p 0)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n hn ↦ ?_⟩
  have hΛ : evalInfoIcc.Nonempty := ⟨_, ⟨pt0, rfl⟩⟩
  by_cases hn_big : N₀ ≤ n
  · have hn2 : 2 ≤ n := (le_max_left _ _).trans hn_big
    have hnR : R ≤ (n : ℝ) :=
      (Nat.le_ceil R).trans (by exact_mod_cast (le_max_right 2 _ |>.trans hn_big))
    have hbd := hR (n : ℝ) hnR
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn)),
      abs_of_nonneg (by positivity)] at hbd
    have hC₀log : C₀ * Real.log n ≤ (n : ℝ) ^ (1 - p) := by
      have := mul_le_mul_of_nonneg_left hbd hC₀.le
      rwa [← mul_assoc, mul_one_div_cancel hC₀.ne', one_mul] at this
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hrate : C₀ * Real.log n / n ≤ C * (n : ℝ) ^ (-p) := by
      calc
        C₀ * Real.log n / n ≤ (n : ℝ) ^ (1 - p) / n := div_le_div_of_nonneg_right hC₀log hnpos.le
        _ = (n : ℝ) ^ (-p) := by
          calc
            (n : ℝ) ^ (1 - p) / n = (n : ℝ) ^ (1 - p) * (n : ℝ) ^ (-1 : ℝ) := by
              rw [div_eq_mul_inv, Real.rpow_neg_one]
            _ = (n : ℝ) ^ (-p) := by
              rw [← Real.rpow_add hnpos]; ring_nf
        _ ≤ C * (n : ℝ) ^ (-p) := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
    exact (hlog n hn2).trans (ENNReal.ofReal_le_ofReal hrate)
  · have hn_lt : n < N₀ := not_le.mp hn_big
    have h1_err : minErr 1 (id : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ))
        (monotoneHolderSet α) evalInfoIcc ≤ 1 := by
      let A : Alg 1 ℝ C(Set.Icc (0 : ℝ) 1, ℝ) C(Set.Icc (0 : ℝ) 1, ℝ) evalInfoIcc :=
        ⟨InfoMapping.nonAdaptive (fun _ f ↦ f pt0) (fun _ ↦ ⟨pt0, rfl⟩),
          fun y ↦ ContinuousMap.const _ (y 0)⟩
      rw [minErr_def]
      refine (iInf_le (fun B : Alg 1 ℝ C(Set.Icc (0 : ℝ) 1, ℝ) C(Set.Icc (0 : ℝ) 1, ℝ)
        evalInfoIcc ↦ worstCaseErr B.eval id (monotoneHolderSet α)) A).trans ?_
      rw [worstCaseErr_def]
      refine iSup₂_le fun f hf ↦ ?_
      rw [mem_monotoneHolderSet_iff] at hf
      have hnorm : ‖f - A.eval f‖ ≤ 1 := by
        rw [ContinuousMap.norm_le _ zero_le_one]
        intro x
        change |f x - f pt0| ≤ 1
        calc
          |f x - f pt0| ≤ |x.1 - 0| ^ α := hf.2 x pt0
          _ ≤ 1 ^ α := by
            rw [sub_zero, abs_of_nonneg x.2.1]; exact Real.rpow_le_rpow x.2.1 x.2.2 hα0.le
          _ = 1 := Real.one_rpow α
      have h1e : (‖id f - A.eval f‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal 1 := by
        rw [← eNorm_eq_nnNorm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hnorm
      simpa using h1e
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have h1_le : 1 ≤ C * (n : ℝ) ^ (-p) := by
      have hn_p_le_C : (n : ℝ) ^ p ≤ C := by
        calc
          (n : ℝ) ^ p ≤ (n : ℝ) ^ max p 0 :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (le_max_left _ _)
          _ ≤ (N₀ : ℝ) ^ max p 0 :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn_lt.le) (le_max_right _ _)
          _ ≤ C := le_max_right _ _
      calc
        1 = (n : ℝ) ^ p * (n : ℝ) ^ (-p) := by
          rw [← Real.rpow_add hnpos, add_neg_cancel, Real.rpow_zero]
        _ ≤ C * (n : ℝ) ^ (-p) := mul_le_mul_of_nonneg_right hn_p_le_C (by positivity)
    exact ((minErr_anti hΛ hn).trans h1_err).trans (by simpa using ENNReal.ofReal_le_ofReal h1_le)

end ExampleOne

/-! ### 4. Open Problem 2: Randomized Setting (`L931–949`) -/

section OpenProblemTwo

/-- Randomized worst-case error `e^ran(A) = sup_{f ∈ F} E[‖S f - (A ω) f‖]` in `ℝ≥0∞`. -/
def ranErr {Ω 𝕂 ℱ 𝒢 : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    {Λ : Set (ℱ → 𝕂)} [NormedAddCommGroup 𝒢]
    (A : Ω → Alg n 𝕂 ℱ 𝒢 Λ) (S : ℱ → 𝒢) (F : Set ℱ) : ℝ≥0∞ :=
  ⨆ f ∈ F, ∫⁻ ω, ‖S f - (A ω).eval f‖ₑ ∂P

theorem ranErr_def {Ω 𝕂 ℱ 𝒢 : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    {Λ : Set (ℱ → 𝕂)} [NormedAddCommGroup 𝒢]
    (A : Ω → Alg n 𝕂 ℱ 𝒢 Λ) (S : ℱ → 𝒢) (F : Set ℱ) :
    ranErr P A S F = ⨆ f ∈ F, ∫⁻ ω, ‖S f - (A ω).eval f‖ₑ ∂P := by
  rw [ranErr]

/-- A randomized algorithm `A` is homogeneous if `P`-almost every realization `(A ω).eval` is
`𝕂`-homogeneous. -/
def isAlmostEverywhereHom {Ω 𝕂 ℱ 𝒢 : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    {Λ : Set (ℱ → 𝕂)} [SMul 𝕂 ℱ] [SMul 𝕂 𝒢] (A : Ω → Alg n 𝕂 ℱ 𝒢 Λ) : Prop :=
  ∀ᵐ ω ∂P, IsHomogeneous 𝕂 (A ω).eval

theorem isAlmostEverywhereHom_iff {Ω 𝕂 ℱ 𝒢 : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    {Λ : Set (ℱ → 𝕂)} [SMul 𝕂 ℱ] [SMul 𝕂 𝒢] (A : Ω → Alg n 𝕂 ℱ 𝒢 Λ) :
    isAlmostEverywhereHom P A ↔ ∀ᵐ ω ∂P, IsHomogeneous 𝕂 (A ω).eval := by
  rw [isAlmostEverywhereHom]

/-- Measurability condition on a randomized algorithm `A`: for every `f ∈ F`, the nonnegative
extended-real error `ω ↦ ‖S f - (A ω).eval f‖ₑ` is `P`-a.e. measurable. -/
def IsMeasurableRanAlg {Ω 𝕂 ℱ 𝒢 : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    {Λ : Set (ℱ → 𝕂)} [NormedAddCommGroup 𝒢]
    (A : Ω → Alg n 𝕂 ℱ 𝒢 Λ) (S : ℱ → 𝒢) (F : Set ℱ) : Prop :=
  ∀ f ∈ F, AEMeasurable (fun ω ↦ ‖S f - (A ω).eval f‖ₑ) P

theorem isMeasurableRanAlg_iff {Ω 𝕂 ℱ 𝒢 : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    {Λ : Set (ℱ → 𝕂)} [NormedAddCommGroup 𝒢]
    (A : Ω → Alg n 𝕂 ℱ 𝒢 Λ) (S : ℱ → 𝒢) (F : Set ℱ) :
    IsMeasurableRanAlg P A S F ↔ ∀ f ∈ F, AEMeasurable (fun ω ↦ ‖S f - (A ω).eval f‖ₑ) P := by
  rw [IsMeasurableRanAlg]

/-- The `n`-th minimal randomized worst-case error over all probability spaces `(Ω, P)` in
universe `v` and measurable `n`-measurement randomized algorithms. -/
def minRanErr.{v, u₁, u₂, u₃} {𝕂 : Type u₁} {ℱ : Type u₂} {𝒢 : Type u₃}
    [NormedAddCommGroup 𝒢] (n : ℕ) (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) : ℝ≥0∞ :=
  ⨅ (Ω : Type v) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (A : Ω → Alg n 𝕂 ℱ 𝒢 Λ) (_ : IsMeasurableRanAlg P A S F), ranErr P A S F

theorem minRanErr_def.{v, u₁, u₂, u₃} {𝕂 : Type u₁} {ℱ : Type u₂} {𝒢 : Type u₃}
    [NormedAddCommGroup 𝒢] (n : ℕ) (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) :
    minRanErr.{v} n S F Λ =
      ⨅ (Ω : Type v) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (A : Ω → Alg n 𝕂 ℱ 𝒢 Λ) (_ : IsMeasurableRanAlg P A S F), ranErr P A S F := by
  rw [minRanErr]

/-- The `n`-th minimal randomized worst-case error over almost-everywhere `𝕂`-homogeneous
measurable randomized algorithms on probability spaces in universe `v`. -/
def minRanHomErr.{v, u₁, u₂, u₃} {𝕂 : Type u₁} {ℱ : Type u₂} {𝒢 : Type u₃}
    [SMul 𝕂 ℱ] [NormedAddCommGroup 𝒢] [SMul 𝕂 𝒢]
    (n : ℕ) (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) : ℝ≥0∞ :=
  ⨅ (Ω : Type v) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (A : Ω → Alg n 𝕂 ℱ 𝒢 Λ) (_ : IsMeasurableRanAlg P A S F)
    (_ : isAlmostEverywhereHom P A), ranErr P A S F

theorem minRanHomErr_def.{v, u₁, u₂, u₃} {𝕂 : Type u₁} {ℱ : Type u₂} {𝒢 : Type u₃}
    [SMul 𝕂 ℱ] [NormedAddCommGroup 𝒢] [SMul 𝕂 𝒢]
    (n : ℕ) (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) :
    minRanHomErr.{v} n S F Λ =
      ⨅ (Ω : Type v) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (A : Ω → Alg n 𝕂 ℱ 𝒢 Λ) (_ : IsMeasurableRanAlg P A S F)
        (_ : isAlmostEverywhereHom P A), ranErr P A S F := by
  rw [minRanHomErr]

theorem minRanErr_le_minRanHomErr.{v, u₁, u₂, u₃} {𝕂 : Type u₁} {ℱ : Type u₂} {𝒢 : Type u₃}
    [SMul 𝕂 ℱ] [NormedAddCommGroup 𝒢] [SMul 𝕂 𝒢]
    (n : ℕ) (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) :
    minRanErr.{v} n S F Λ ≤ minRanHomErr.{v} n S F Λ := by
  rw [minRanErr_def, minRanHomErr_def]
  refine le_iInf fun Ω ↦ le_iInf fun mΩ ↦ le_iInf fun P ↦ le_iInf fun hP ↦
    le_iInf fun A ↦ le_iInf fun hmeas ↦ le_iInf fun _ ↦ ?_
  exact iInf_le_of_le Ω (iInf_le_of_le mΩ (iInf_le_of_le P (iInf_le_of_le hP
    (iInf_le_of_le A (iInf_le_of_le hmeas le_rfl)))))

theorem minRanErr_le_minErr.{v, u₁, u₂, u₃} {𝕂 : Type u₁} {ℱ : Type u₂} {𝒢 : Type u₃}
    [NormedAddCommGroup 𝒢] (n : ℕ) (S : ℱ → 𝒢) (F : Set ℱ) (Λ : Set (ℱ → 𝕂)) :
    minRanErr.{v} n S F Λ ≤ minErr n S F Λ := by
  rw [minRanErr_def, minErr_def]
  refine le_iInf fun A₀ ↦ ?_
  let P : Measure PUnit.{v + 1} := Measure.dirac PUnit.unit
  let A : PUnit.{v + 1} → Alg n 𝕂 ℱ 𝒢 Λ := fun _ ↦ A₀
  have hmeas : IsMeasurableRanAlg P A S F := fun f _ ↦ by
    dsimp only [A]; exact aemeasurable_const
  have herr : ranErr P A S F = worstCaseErr A₀.eval S F := by
    rw [ranErr_def, worstCaseErr_def]
    refine iSup_congr fun f ↦ iSup_congr fun _ ↦ ?_
    simp [A, lintegral_const, measure_univ, eNorm_eq_nnNorm]
  rw [← herr]
  exact iInf_le_of_le PUnit.{v + 1} (iInf_le_of_le inferInstance (iInf_le_of_le P
    (iInf_le_of_le inferInstance (iInf_le_of_le A (iInf_le_of_le hmeas le_rfl)))))

/-- Are almost-everywhere homogeneous randomized algorithms optimal (up to constants `C, c : ℕ`,
`0 < C`, `0 < c`) for all linear problems with complete target space `𝒢`? Because Lean `Prop`
definitions cannot quantify internally over universes, `OpenProblemRanHom` is parameterized by
the universe `u` of `ℱ, 𝒢` and the universe `v` of probability spaces `Ω` (while keeping `𝕂 : Type`
for `ℝ` or `ℂ`). -/
def OpenProblemRanHom.{u, v} : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∃ c : ℕ, 0 < c ∧
    ∀ {𝕂 : Type} {ℱ 𝒢 : Type u} [RCLike 𝕂] [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
      [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
      {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)},
      IsLinearProblem 𝕂 S F Λ → ∀ n : ℕ,
        minRanHomErr.{v} (c * n) S F Λ ≤ (C : ℝ≥0∞) * minRanErr.{v} n S F Λ

theorem openProblemRanHom_def.{u, v} :
    OpenProblemRanHom.{u, v} ↔
      ∃ C : ℕ, 0 < C ∧ ∃ c : ℕ, 0 < c ∧
        ∀ {𝕂 : Type} {ℱ 𝒢 : Type u} [RCLike 𝕂] [NormedAddCommGroup ℱ] [NormedSpace 𝕂 ℱ]
          [NormedAddCommGroup 𝒢] [NormedSpace 𝕂 𝒢] [CompleteSpace 𝒢]
          {S : ℱ → 𝒢} {F : Set ℱ} {Λ : Set (ℱ → 𝕂)},
          IsLinearProblem 𝕂 S F Λ → ∀ n : ℕ,
            minRanHomErr.{v} (c * n) S F Λ ≤ (C : ℝ≥0∞) * minRanErr.{v} n S F Λ := by
  rw [OpenProblemRanHom]

end OpenProblemTwo

end Papers.arxiv_2311_15767
