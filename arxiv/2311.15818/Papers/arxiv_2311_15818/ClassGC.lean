module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Syamantak Das, Tanmoy Paul, "A study on various generalizations of Generalized centers $(GC)$ in
   Banach spaces", arXiv:2311.15818 (v2), https://arxiv.org/abs/2311.15818, DOI:
   https://doi.org/10.1080/02331934.2024.2410253#d1e328. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_15818.Defs

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import TauCeti.Analysis.Normed.Module.Dual.Submodule

/-!
# Class $(GC)$ and Problem 1.1

This module formalizes Subsection 1.1 (Problem 1.1, `\label{Q1}`) and Subsection 1.2 (Theorem 1.4,
`\label{6}`, and Class $(GC)$) of Das and Paul (`arXiv:2311.15818v2`).

## Main declarations

* Problem 1.1 (`\label{Q1}`): `HasEqualRestrictedChebyshevRadius`,
  `restrictedChebyshevRadius_univ_le`.
* Theorem 1.4 (`\label{6}`) and Class $(GC)$: `hahnBanachPiBallSeparation`,
  `HasTupleDoubleDualBallIntersection`, `tupleWeightedSup`, `HasTupleWeightedChebyshevCenter`,
  `HasTupleFCenter`, `theorem_1_4`, `HasClassGC`, `hasClassGC_iff_weightedChebyshev`,
  `hasClassGC_iff_fCenter`, `LinearIsometryEquiv.hasClassGC_iff`.

## Source correspondence

* `main.tex` (`arXiv:2311.15818v2`), Subsection 1.1–1.2:
  - Problem 1.1 (`\label{Q1}`, lines 108–110): `HasEqualRestrictedChebyshevRadius`.
  - Theorem 1.4 (`\label{6}`, lines 141–148) & line 150: `HasTupleDoubleDualBallIntersection`,
    `HasTupleWeightedChebyshevCenter`, `HasTupleFCenter`, `theorem_1_4`, `HasClassGC`,
    `hasClassGC_iff_weightedChebyshev`, `hasClassGC_iff_fCenter`.
-/

public section

open Filter Function Metric Set Topology WeakDual
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2311_15818

/-! ### Problem 1.1: Equality of Restricted Chebyshev Radii -/

section Problem11

/-- Problem 1.1 (`\label{Q1}`): A closed linear subspace `Y` of `X` preserves Chebyshev radii of
all nonempty finite subsets of `Y` when `rad_Y(F) = rad_X(F)` for every `F ∈ ℱ(X)` with
`F ⊆ Y`. -/
@[expose] def HasEqualRestrictedChebyshevRadius (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) : Prop :=
  ∀ F ∈ nonemptyFiniteSubsets X, F ⊆ (Y : Set X) →
    restrictedChebyshevRadius (Y : Set X) F = restrictedChebyshevRadius (Set.univ : Set X) F

/-- Definitional unfolding of `HasEqualRestrictedChebyshevRadius`. -/
theorem hasEqualRestrictedChebyshevRadius_def {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (Y : Submodule ℝ X) :
    HasEqualRestrictedChebyshevRadius X Y ↔
      ∀ F ∈ nonemptyFiniteSubsets X, F ⊆ (Y : Set X) →
        restrictedChebyshevRadius (Y : Set X) F = restrictedChebyshevRadius (Set.univ : Set X) F :=
  Iff.rfl

/-- For any nonempty subspace `Y` of `X`, `rad_X(F) ≤ rad_Y(F)` for every subset `F`. -/
theorem restrictedChebyshevRadius_univ_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) (F : Set X) :
    restrictedChebyshevRadius (Set.univ : Set X) F ≤ restrictedChebyshevRadius (Y : Set X) F := by
  rw [restrictedChebyshevRadius_def, restrictedChebyshevRadius_def]
  exact restrictedRadius_anti (Set.subset_univ _) (weightedSupFun F (unitWeight F))
    (bddBelow_radiusFun_image_of_isMonotoneRadiusFun _
      (isMonotoneRadiusFun_weightedSupFun fun _ ↦ zero_le_one))
    ⟨0, Y.zero_mem⟩

end Problem11

/-! ### Theorem 1.4 and Class $(GC)$ -/

section ClassGC

/-- Condition (a) of Theorem 1.4 (`\label{6}`): any `n` closed balls in `X**` with centers
`j(a_1), ..., j(a_n)` and positive radii `r_1, ..., r_n > 0` that intersect in `X**` also
intersect in `X`. -/
@[expose] def HasTupleDoubleDualBallIntersection (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} (a : Fin n → X) : Prop :=
  ∀ r : Fin n → ℝ, (∀ i, 0 < r i) →
    (⋂ i, Metric.closedBall (NormedSpace.inclusionInDoubleDual ℝ X (a i)) (r i)).Nonempty →
    (⋂ i, Metric.closedBall (a i) (r i)).Nonempty

/-- Definitional unfolding of `HasTupleDoubleDualBallIntersection`. -/
theorem hasTupleDoubleDualBallIntersection_def {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {n : ℕ} (a : Fin n → X) :
    HasTupleDoubleDualBallIntersection X a ↔
      ∀ r : Fin n → ℝ, (∀ i, 0 < r i) →
        (⋂ i, Metric.closedBall (NormedSpace.inclusionInDoubleDual ℝ X (a i)) (r i)).Nonempty →
        (⋂ i, Metric.closedBall (a i) (r i)).Nonempty :=
  Iff.rfl

/-- Weighted supremum `sup_{i : Fin n} ρ i * v i` on finite tuples. -/
@[expose] noncomputable def tupleWeightedSup {n : ℕ} (ρ v : Fin n → ℝ) : ℝ :=
  sSup (Set.range fun i : Fin n ↦ ρ i * v i)

/-- Definitional unfolding of `tupleWeightedSup`. -/
theorem tupleWeightedSup_def {n : ℕ} (ρ v : Fin n → ℝ) :
    tupleWeightedSup ρ v = sSup (Set.range fun i : Fin n ↦ ρ i * v i) := rfl

/-- Pointwise upper bound `ρ i * v i ≤ tupleWeightedSup ρ v`. -/
theorem mul_le_tupleWeightedSup {n : ℕ} (ρ v : Fin n → ℝ) (i : Fin n) :
    ρ i * v i ≤ tupleWeightedSup ρ v :=
  le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

/-- Upper-bound characterization of `tupleWeightedSup ρ v ≤ c` for `NeZero n`. -/
theorem tupleWeightedSup_le_iff {n : ℕ} [NeZero n] (ρ v : Fin n → ℝ) {c : ℝ} :
    tupleWeightedSup ρ v ≤ c ↔ ∀ i, ρ i * v i ≤ c :=
  ⟨fun h i ↦ (mul_le_tupleWeightedSup ρ v i).trans h,
    fun h ↦ csSup_le (Set.range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact h i)⟩

/-- Condition (b) of Theorem 1.4 (`\label{6}`): `X` admits weighted Chebyshev centers for the
ordered tuple `(a_1, ..., a_n)` for every tuple of positive weights `ρ_1, ..., ρ_n > 0`. -/
@[expose] def HasTupleWeightedChebyshevCenter (X : Type*) [NormedAddCommGroup X]
    {n : ℕ} (a : Fin n → X) : Prop :=
  ∀ ρ : Fin n → ℝ, (∀ i, 0 < ρ i) →
    ∃ x₀ : X, ∀ x : X,
      tupleWeightedSup ρ (fun i ↦ ‖x₀ - a i‖) ≤ tupleWeightedSup ρ (fun i ↦ ‖x - a i‖)

/-- Definitional unfolding of `HasTupleWeightedChebyshevCenter`. -/
theorem hasTupleWeightedChebyshevCenter_def {X : Type*} [NormedAddCommGroup X]
    {n : ℕ} (a : Fin n → X) :
    HasTupleWeightedChebyshevCenter X a ↔
      ∀ ρ : Fin n → ℝ, (∀ i, 0 < ρ i) →
        ∃ x₀ : X, ∀ x : X,
          tupleWeightedSup ρ (fun i ↦ ‖x₀ - a i‖) ≤ tupleWeightedSup ρ (fun i ↦ ‖x - a i‖) :=
  Iff.rfl

/-- Condition (c) of Theorem 1.4 (`\label{6}`): `X` admits `f`-centers for the ordered tuple
`(a_1, ..., a_n)` for every continuous, monotone, coercive function `f : ℝ^n_{≥ 0} → ℝ`. -/
@[expose] def HasTupleFCenter (X : Type*) [NormedAddCommGroup X]
    {n : ℕ} (a : Fin n → X) : Prop :=
  ∀ f : (Fin n → ℝ) → ℝ,
    Continuous f →
    (∀ u v : Fin n → ℝ, (∀ i, 0 ≤ u i) → (∀ i, u i ≤ v i) → f u ≤ f v) →
    (∀ R : ℝ, ∃ M : ℝ, ∀ u : Fin n → ℝ, (∀ i, 0 ≤ u i) → (∃ i, M ≤ u i) → R ≤ f u) →
    ∃ x₀ : X, ∀ x : X, f (fun i ↦ ‖x₀ - a i‖) ≤ f (fun i ↦ ‖x - a i‖)

/-- Definitional unfolding of `HasTupleFCenter`. -/
theorem hasTupleFCenter_def {X : Type*} [NormedAddCommGroup X]
    {n : ℕ} (a : Fin n → X) :
    HasTupleFCenter X a ↔
      ∀ f : (Fin n → ℝ) → ℝ,
        Continuous f →
        (∀ u v : Fin n → ℝ, (∀ i, 0 ≤ u i) → (∀ i, u i ≤ v i) → f u ≤ f v) →
        (∀ R : ℝ, ∃ M : ℝ, ∀ u : Fin n → ℝ, (∀ i, 0 ≤ u i) → (∃ i, M ≤ u i) → R ≤ f u) →
        ∃ x₀ : X, ∀ x : X, f (fun i ↦ ‖x₀ - a i‖) ≤ f (fun i ↦ ‖x - a i‖) :=
  Iff.rfl

private lemma continuous_tupleWeightedSup {n : ℕ} [NeZero n] (ρ : Fin n → ℝ) :
    Continuous (tupleWeightedSup ρ) := by
  let C : ℝ := ∑ i : Fin n, |ρ i|
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  refine (LipschitzWith.of_dist_le_mul (K := NNReal.mk C hC) fun u v ↦ ?_).continuous
  have hhalf (u₁ v₁ : Fin n → ℝ) :
      tupleWeightedSup ρ u₁ - tupleWeightedSup ρ v₁ ≤ C * dist u₁ v₁ := by
    rw [sub_le_iff_le_add', tupleWeightedSup_le_iff]
    intro i
    have hterm : ρ i * u₁ i - ρ i * v₁ i ≤ C * dist u₁ v₁ := by
      calc ρ i * u₁ i - ρ i * v₁ i
          = ρ i * (u₁ i - v₁ i) := by ring
        _ ≤ |ρ i * (u₁ i - v₁ i)| := le_abs_self _
        _ = |ρ i| * dist (u₁ i) (v₁ i) := by rw [abs_mul, Real.dist_eq]
        _ ≤ C * dist u₁ v₁ :=
            mul_le_mul (Finset.single_le_sum (f := fun j ↦ |ρ j|)
              (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i))
              (dist_le_pi_dist u₁ v₁ i) dist_nonneg hC
    linarith [mul_le_tupleWeightedSup ρ v₁ i]
  rw [Real.dist_eq, abs_sub_le_iff, NNReal.coe_mk]
  exact ⟨hhalf u v, (hhalf v u).trans_eq (by rw [dist_comm])⟩

private lemma exists_unit_norm_ge_sub {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : StrongDual ℝ Y) {η : ℝ} (hη : 0 < η) :
    ∃ u : Y, ‖u‖ ≤ 1 ∧ ‖g‖ - η ≤ g u := by
  by_cases hg : ‖g‖ ≤ η
  · refine ⟨0, by simp, ?_⟩
    rw [map_zero]
    linarith
  · push Not at hg
    have hex : ∃ x : Y, ¬ (‖g x‖ ≤ (‖g‖ - η) * ‖x‖) := by
      by_contra hall
      push Not at hall
      have hle := ContinuousLinearMap.opNorm_le_bound g (by linarith) hall
      linarith
    obtain ⟨x, hx⟩ := hex
    push Not at hx
    have hx_ne : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    let sgn : ℝ := if 0 ≤ g x then 1 else -1
    let u : Y := (sgn * ‖x‖⁻¹) • x
    have hu_norm : ‖u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hx_pos)]
      have hsgn_abs : |sgn| = 1 := by
        dsimp only [sgn]
        split_ifs <;> norm_num
      rw [hsgn_abs, one_mul, inv_mul_cancel₀ hx_pos.ne']
    have hgu : g u = |g x| * ‖x‖⁻¹ := by
      rw [map_smul, smul_eq_mul]
      dsimp only [sgn]
      split_ifs with hgx
      · rw [abs_of_nonneg hgx]; ring
      · push Not at hgx
        rw [abs_of_neg hgx]; ring
    refine ⟨u, hu_norm, ?_⟩
    rw [hgu, le_mul_inv_iff₀ hx_pos]
    exact hx.le

/-- Hahn–Banach separation lemma for disjoint open balls in the product space `Fin n → Y`. -/
theorem hahnBanachPiBallSeparation {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (a : Fin n → Y) (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (hempty : ¬ (⋂ i, Metric.ball (a i) (s i)).Nonempty) :
    ∃ (ψ : Fin n → StrongDual ℝ Y) (c : ℝ),
      0 < c ∧ (∑ i, ψ i) = 0 ∧
      (∑ i, s i * ‖ψ i‖) ≤ c ∧ c ≤ -∑ i, ψ i (a i) := by
  let E := Fin n → Y
  let U : Set E := {w : E | ∀ i, ‖w i‖ < s i}
  let K : Set E := Set.range fun y : Y ↦ fun i ↦ y - a i
  have hU_open : IsOpen U := by
    have hU_eq : U = ⋂ i : Fin n, {w : E | ‖w i‖ < s i} := by
      ext w
      simp only [U, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_norm.comp (continuous_apply i))
      continuous_const
  have hU_conv : Convex ℝ U := by
    intro w₁ hw₁ w₂ hw₂ α β hα hβ hαβ i
    change ‖(α • w₁ + β • w₂) i‖ < s i
    calc ‖α • w₁ i + β • w₂ i‖
        ≤ ‖α • w₁ i‖ + ‖β • w₂ i‖ := norm_add_le _ _
      _ = α * ‖w₁ i‖ + β * ‖w₂ i‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
      _ < α * s i + β * s i := by
          rcases hα.eq_or_lt with rfl | hα'
          · simp only [zero_mul, zero_add] at hαβ ⊢
            rw [hαβ, one_mul, one_mul]
            exact hw₂ i
          · rcases hβ.eq_or_lt with rfl | hβ'
            · simp only [zero_mul, add_zero] at hαβ ⊢
              rw [hαβ, one_mul, one_mul]
              exact hw₁ i
            · exact add_lt_add (mul_lt_mul_of_pos_left (hw₁ i) hα')
                (mul_lt_mul_of_pos_left (hw₂ i) hβ')
      _ = s i := by linear_combination s i * hαβ
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ α β hα hβ hαβ
    refine ⟨α • y₁ + β • y₂, funext fun i ↦ ?_⟩
    change (α • y₁ + β • y₂) - a i = α • (y₁ - a i) + β • (y₂ - a i)
    calc (α • y₁ + β • y₂) - a i
        = (α • y₁ + β • y₂) - (α + β) • a i := by rw [hαβ, one_smul]
      _ = α • (y₁ - a i) + β • (y₂ - a i) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hdisj : Disjoint U K := by
    rw [Set.disjoint_left]
    rintro _ hw ⟨y, rfl⟩
    apply hempty
    refine ⟨y, Set.mem_iInter.mpr fun i ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    exact hw i
  obtain ⟨φ, c, hφU, hφK⟩ := geometric_hahn_banach_open hU_conv hU_open hK_conv hdisj
  let ψ : Fin n → StrongDual ℝ Y :=
    fun i ↦ φ.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ Y) i)
  have hφ_decomp (w : E) : φ w = ∑ i, ψ i (w i) := by
    have hw : w = ∑ i : Fin n, ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ Y) i (w i) := by
      ext j
      simp [Finset.sum_apply, ContinuousLinearMap.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum]
    rfl
  have hsum_zero : (∑ i, ψ i) = 0 := by
    ext y
    simp only [sum_apply, zero_apply]
    by_contra hne
    let t : ℝ := (c - (-∑ i, ψ i (a i)) - 1) / (∑ i, ψ i y)
    have hK_mem : (fun i ↦ (t • y) - a i) ∈ K := ⟨t • y, rfl⟩
    have hle := hφK _ hK_mem
    rw [hφ_decomp] at hle
    have heval : (∑ i, ψ i (t • y - a i)) = t * (∑ i, ψ i y) + ∑ i, ψ i (-a i) := by
      simp_rw [map_sub, map_smul, smul_eq_mul, sub_eq_add_neg, Finset.sum_add_distrib,
        ← Finset.mul_sum, map_neg]
    rw [heval] at hle
    have hcancel : t * (∑ i, ψ i y) = c - (-∑ i, ψ i (a i)) - 1 :=
      div_mul_cancel₀ _ hne
    have hneg_sum : (∑ i, ψ i (-a i)) = -∑ i, ψ i (a i) := by
      simp_rw [map_neg, Finset.sum_neg_distrib]
    linarith
  have hc_pos : 0 < c := by
    have h0U : (0 : E) ∈ U := fun i ↦ by rw [Pi.zero_apply, norm_zero]; exact hs i
    simpa using hφU 0 h0U
  have hc_upper : c ≤ -∑ i, ψ i (a i) := by
    have hle := hφK _ ⟨0, rfl⟩
    rw [hφ_decomp] at hle
    simpa [map_neg, Finset.sum_neg_distrib] using hle
  have hc_lower : (∑ i, s i * ‖ψ i‖) ≤ c := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hS_nonneg : 0 ≤ ∑ i, s i * ‖ψ i‖ :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hs i).le (norm_nonneg _)
    let δ : ℝ := min (1 / 2) (ε / (2 * ((∑ i, s i * ‖ψ i‖) + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
    have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let η : ℝ := ε / (2 * (∑ i, s i) + 1)
    have hsum_s_nonneg : 0 ≤ ∑ i, s i := Finset.sum_nonneg fun i _ ↦ (hs i).le
    have hden_pos : 0 < 2 * (∑ i, s i) + 1 := by linarith
    have hη_pos : 0 < η := div_pos hε hden_pos
    choose u hu_norm hu_val using fun i ↦ exists_unit_norm_ge_sub (ψ i) hη_pos
    let w : E := fun i ↦ ((1 - δ) * s i) • u i
    have hwU : w ∈ U := fun i ↦ by
      have h1 : 0 < 1 - δ := by linarith
      calc ‖w i‖ = |(1 - δ) * s i| * ‖u i‖ := norm_smul _ _
        _ = (1 - δ) * s i * ‖u i‖ := by rw [abs_of_pos (mul_pos h1 (hs i))]
        _ ≤ (1 - δ) * s i * 1 :=
            mul_le_mul_of_nonneg_left (hu_norm i) (mul_nonneg h1.le (hs i).le)
        _ < s i := by nlinarith [hs i]
    have hφw_lt : φ w < c := hφU w hwU
    rw [hφ_decomp] at hφw_lt
    have hsum1 : (∑ i, s i * ‖ψ i‖) ≤ (∑ i, s i * ψ i (u i)) + η * ∑ i, s i := by
      calc (∑ i, s i * ‖ψ i‖)
          ≤ ∑ i, s i * (ψ i (u i) + η) := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (by linarith [hu_val i]) (hs i).le
        _ = (∑ i, s i * ψ i (u i)) + η * ∑ i, s i := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
            ring
    have hη_bound : η * ∑ i, s i ≤ ε / 2 := by
      have hmul_div : η * ∑ i, s i = (ε * ∑ i, s i) / (2 * (∑ i, s i) + 1) := by
        dsimp only [η]; ring
      rw [hmul_div, div_le_div_iff₀ hden_pos (by norm_num)]
      nlinarith
    have hδ_bound : δ * ∑ i, s i * ‖ψ i‖ ≤ ε / 2 := by
      have hS_nonneg : 0 ≤ ∑ i, s i * ‖ψ i‖ :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hs i).le (norm_nonneg _)
      calc δ * ∑ i, s i * ‖ψ i‖
          ≤ (ε / (2 * ((∑ i, s i * ‖ψ i‖) + 1))) * ∑ i, s i * ‖ψ i‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hS_nonneg
        _ ≤ ε / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have hφw_eq : (∑ i, ψ i (w i)) = (1 - δ) * ∑ i, s i * ψ i (u i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [w, map_smul, smul_eq_mul]
      ring
    rw [hφw_eq] at hφw_lt
    nlinarith
  exact ⟨ψ, c, hc_pos, hsum_zero, hc_lower, hc_upper⟩

/-- Theorem 1.4 (`\label{6}`, Veselý 1997 Theorem 2.6): For a Banach space `X` and any nonempty
ordered `n`-tuple `(a_1, ..., a_n)` in `X`, double-dual ball intersection, existence of
weighted Chebyshev centers for positive weights, and existence of `f`-centers for continuous
monotone coercive functionals `f` are equivalent. -/
theorem theorem_1_4 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} [NeZero n] (a : Fin n → X) :
    [HasTupleDoubleDualBallIntersection X a,
     HasTupleWeightedChebyshevCenter X a,
     HasTupleFCenter X a].TFAE := by
  let j := NormedSpace.inclusionInDoubleDual ℝ X
  tfae_have 3 → 2 := by
    intro h3 ρ hρ
    refine h3 (tupleWeightedSup ρ) (continuous_tupleWeightedSup ρ) ?_ ?_
    · intro u v _ huv
      rw [tupleWeightedSup_le_iff]
      intro i
      exact (mul_le_mul_of_nonneg_left (huv i) (hρ i).le).trans (mul_le_tupleWeightedSup ρ v i)
    · intro R
      have hρ_min_pos : 0 < Finset.univ.inf' Finset.univ_nonempty ρ :=
        (Finset.lt_inf'_iff _).mpr fun i _ ↦ hρ i
      set ρ_min := Finset.univ.inf' Finset.univ_nonempty ρ
      refine ⟨max 0 (R / ρ_min), fun u _ ⟨i, hi⟩ ↦ ?_⟩
      calc R = ρ_min * (R / ρ_min) := (mul_div_cancel₀ R hρ_min_pos.ne').symm
        _ ≤ ρ_min * max 0 (R / ρ_min) := mul_le_mul_of_nonneg_left (le_max_right _ _) hρ_min_pos.le
        _ ≤ ρ i * u i :=
            mul_le_mul (Finset.inf'_le ρ (Finset.mem_univ i)) hi
              (le_max_left 0 (R / ρ_min)) (hρ i).le
        _ ≤ tupleWeightedSup ρ u := mul_le_tupleWeightedSup ρ u i
  tfae_have 2 → 1 := by
    intro h2 r hr ⟨z, hz⟩
    rw [Set.mem_iInter] at hz
    let ρ : Fin n → ℝ := fun i ↦ (r i)⁻¹
    have hρ : ∀ i, 0 < ρ i := fun i ↦ inv_pos.mpr (hr i)
    obtain ⟨x₀, hx₀⟩ := h2 ρ hρ
    set R₀ := tupleWeightedSup ρ (fun i ↦ ‖x₀ - a i‖)
    by_cases hR₀ : R₀ ≤ 1
    · refine ⟨x₀, Set.mem_iInter.mpr fun i ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hmul : (r i)⁻¹ * ‖x₀ - a i‖ ≤ 1 :=
        (mul_le_tupleWeightedSup ρ (fun i ↦ ‖x₀ - a i‖) i).trans hR₀
      calc ‖x₀ - a i‖ = r i * ((r i)⁻¹ * ‖x₀ - a i‖) := by
            rw [← mul_assoc, mul_inv_cancel₀ (hr i).ne', one_mul]
        _ ≤ r i * 1 := mul_le_mul_of_nonneg_left hmul (hr i).le
        _ = r i := mul_one _
    · push Not at hR₀
      exfalso
      have hs : ∀ i, 0 < R₀ * r i := fun i ↦ mul_pos (zero_lt_one.trans hR₀) (hr i)
      have hempty : ¬ (⋂ i, Metric.ball (a i) (R₀ * r i)).Nonempty := by
        rintro ⟨x, hx⟩
        rw [Set.mem_iInter] at hx
        have hlt_all : tupleWeightedSup ρ (fun i ↦ ‖x - a i‖) < R₀ := by
          obtain ⟨i₀, _, hi₀_max⟩ :=
            Finset.exists_max_image Finset.univ (fun i : Fin n ↦ ρ i * ‖x - a i‖)
              Finset.univ_nonempty
          have hsup_eq : tupleWeightedSup ρ (fun i ↦ ‖x - a i‖) = ρ i₀ * ‖x - a i₀‖ :=
            le_antisymm
              (csSup_le (Set.range_nonempty _)
                (by rintro _ ⟨i, rfl⟩; exact hi₀_max i (Finset.mem_univ i)))
              (mul_le_tupleWeightedSup ρ (fun i ↦ ‖x - a i‖) i₀)
          rw [hsup_eq]
          have hxi₀ : ‖x - a i₀‖ < R₀ * r i₀ := by
            simpa [Metric.mem_ball, dist_eq_norm] using hx i₀
          calc (r i₀)⁻¹ * ‖x - a i₀‖ < (r i₀)⁻¹ * (R₀ * r i₀) :=
                mul_lt_mul_of_pos_left hxi₀ (hρ i₀)
            _ = R₀ := by rw [mul_comm R₀ (r i₀), ← mul_assoc, inv_mul_cancel₀ (hr i₀).ne', one_mul]
        exact (hx₀ x).not_gt hlt_all
      obtain ⟨ψ, c, hc_pos, hsum_zero, hc_lower, hc_upper⟩ :=
        hahnBanachPiBallSeparation a (fun i ↦ R₀ * r i) hs hempty
      have hz_sum : -∑ i, ψ i (a i) ≤ ∑ i, r i * ‖ψ i‖ := by
        have hz0 : z (∑ i, ψ i) = 0 := by rw [hsum_zero, map_zero]
        have hz_expand : z (∑ i, ψ i) = ∑ i, z (ψ i) := map_sum z _ _
        have hdiff_eq : -∑ i, ψ i (a i) = ∑ i, (z - j (a i)) (ψ i) := by
          have hj_apply (i : Fin n) : (j (a i)) (ψ i) = ψ i (a i) := rfl
          simp only [sub_apply, hj_apply]
          rw [Finset.sum_sub_distrib, ← hz_expand, hz0, zero_sub]
        rw [hdiff_eq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hzi : ‖z - j (a i)‖ ≤ r i := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hz i
        calc (z - j (a i)) (ψ i) ≤ ‖(z - j (a i)) (ψ i)‖ := Real.le_norm_self _
          _ ≤ ‖z - j (a i)‖ * ‖ψ i‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ r i * ‖ψ i‖ := mul_le_mul_of_nonneg_right hzi (norm_nonneg _)
      have hS_pos : 0 < ∑ i, r i * ‖ψ i‖ := by linarith
      have hR₀_mul : R₀ * ∑ i, r i * ‖ψ i‖ = ∑ i, (R₀ * r i) * ‖ψ i‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hR₀_le : R₀ * ∑ i, r i * ‖ψ i‖ ≤ 1 * ∑ i, r i * ‖ψ i‖ := by
        linarith
      linarith [le_of_mul_le_mul_right hR₀_le hS_pos]
  tfae_have 1 → 3 := by
    intro h1 f hf_cont hf_mono hf_coerc
    let S : Set ℝ := Set.range fun x : X ↦ f (fun i ↦ ‖x - a i‖)
    have hS_ne : S.Nonempty := ⟨f (fun i ↦ ‖a 0 - a i‖), ⟨a 0, rfl⟩⟩
    have hS_bdd : BddBelow S := by
      obtain ⟨M₀, hM₀⟩ := hf_coerc (f 0)
      let K₀ : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc 0 (max M₀ 0)
      have hK₀_comp : IsCompact K₀ := isCompact_univ_pi fun _ ↦ isCompact_Icc
      have hK₀_ne : K₀.Nonempty := ⟨0, fun _ _ ↦ ⟨le_rfl, le_max_right _ _⟩⟩
      obtain ⟨u₀, _, hu₀⟩ := hK₀_comp.exists_isMinOn hK₀_ne hf_cont.continuousOn
      refine ⟨min (f 0) (f u₀), ?_⟩
      rintro _ ⟨x, rfl⟩
      by_cases hex : ∃ i, M₀ ≤ ‖x - a i‖
      · exact (min_le_left _ _).trans (hM₀ _ (fun _ ↦ norm_nonneg _) hex)
      · push Not at hex
        have hxK : (fun i ↦ ‖x - a i‖) ∈ K₀ := fun i _ ↦
          ⟨norm_nonneg _, (hex i).le.trans (le_max_left _ _)⟩
        exact (min_le_right _ _).trans (hu₀ hxK)
    set R₀ := sInf S
    have hex_seq (m : ℕ) : ∃ x : X, f (fun i ↦ ‖x - a i‖) < R₀ + 1 / (m + 1 : ℝ) := by
      have hpos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right R₀ hpos)
      exact ⟨x, hx⟩
    choose xseq hxseq using hex_seq
    obtain ⟨M₁, hM₁⟩ := hf_coerc (R₀ + 1)
    let M : ℝ := max M₁ 0
    have hxseq_bound (m : ℕ) (i : Fin n) : ‖xseq m - a i‖ ≤ M := by
      by_contra hgt
      push Not at hgt
      have hM₁_lt : M₁ < ‖xseq m - a i‖ := (le_max_left _ _).trans_lt hgt
      have hge := hM₁ (fun k ↦ ‖xseq m - a k‖) (fun _ ↦ norm_nonneg _) ⟨i, hM₁_lt.le⟩
      have hlt1 : f (fun k ↦ ‖xseq m - a k‖) < R₀ + 1 := by
        have hle1 : (1 : ℝ) / (m + 1 : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith [hxseq m]
      linarith
    let K_box : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc 0 M
    have hK_box_comp : IsCompact K_box := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hu_mem (m : ℕ) : (fun i ↦ ‖xseq m - a i‖) ∈ K_box := fun i _ ↦
      ⟨norm_nonneg _, hxseq_bound m i⟩
    obtain ⟨r, hr_mem, φ, hφ_mono, hr_tendsto⟩ := hK_box_comp.tendsto_subseq hu_mem
    have hfr_eq : f r = R₀ := by
      have ht1 : Tendsto (fun m ↦ f (fun i ↦ ‖xseq (φ m) - a i‖)) atTop (nhds (f r)) :=
        (hf_cont.tendsto r).comp hr_tendsto
      have ht_lower : ∀ m, R₀ ≤ f (fun i ↦ ‖xseq (φ m) - a i‖) := fun m ↦
        csInf_le hS_bdd ⟨xseq (φ m), rfl⟩
      have ht_upper : ∀ m, f (fun i ↦ ‖xseq (φ m) - a i‖) ≤ R₀ + 1 / (m + 1 : ℝ) := fun m ↦ by
        have hφm : (m : ℝ) ≤ φ m := Nat.cast_le.mpr (hφ_mono.id_le m)
        have hdiv : (1 : ℝ) / (φ m + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith [hxseq (φ m)]
      have ht_right : Tendsto (fun m : ℕ ↦ R₀ + 1 / (m + 1 : ℝ)) atTop (nhds R₀) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact le_antisymm (le_of_tendsto_of_tendsto ht1 ht_right (Eventually.of_forall ht_upper))
        (ge_of_tendsto ht1 (Eventually.of_forall ht_lower))
    let w : ℕ → WeakDual ℝ (StrongDual ℝ X) :=
      fun m ↦ WeakDual.toStrongDual.symm (j (xseq (φ m)))
    let K_dual : Set (WeakDual ℝ (StrongDual ℝ X)) :=
      WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (M + ‖a 0‖)
    have hK_dual_comp : IsCompact K_dual := WeakDual.isCompact_closedBall 0 (M + ‖a 0‖)
    have hw_mem (m : ℕ) : w m ∈ K_dual := by
      simp only [K_dual, w, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      calc ‖j (xseq (φ m))‖ = ‖xseq (φ m)‖ :=
            (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map _
        _ ≤ ‖xseq (φ m) - a 0‖ + ‖a 0‖ := by
            simpa [sub_add_cancel] using norm_add_le (xseq (φ m) - a 0) (a 0)
        _ ≤ M + ‖a 0‖ := add_le_add_left (hxseq_bound (φ m) 0) _
    obtain ⟨z_w, _, hz_cluster⟩ :=
      hK_dual_comp.exists_clusterPt (f := Filter.map w atTop)
        (Filter.le_principal_iff.mpr (Eventually.of_forall (p := fun m ↦ w m ∈ K_dual) hw_mem))
    let z : StrongDual ℝ (StrongDual ℝ X) := WeakDual.toStrongDual z_w
    have hz_ball (i : Fin n) : ‖z - j (a i)‖ ≤ r i := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let C_ball : Set (WeakDual ℝ (StrongDual ℝ X)) :=
        WeakDual.toStrongDual ⁻¹' Metric.closedBall (j (a i)) (r i + ε)
      have hC_closed : IsClosed C_ball := by
        have hC_eq : C_ball = ⋂ f' : StrongDual ℝ X,
            {ψ : WeakDual ℝ (StrongDual ℝ X) | |ψ f' - j (a i) f'| ≤ (r i + ε) * ‖f'‖} := by
          ext ψ
          simp only [C_ball, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm,
            Set.mem_iInter, Set.mem_ofPred_eq]
          refine ⟨fun h f' ↦ ?_, fun h ↦ ?_⟩
          · calc |WeakDual.toStrongDual ψ f' - j (a i) f'|
                = ‖(WeakDual.toStrongDual ψ - j (a i)) f'‖ := rfl
              _ ≤ ‖WeakDual.toStrongDual ψ - j (a i)‖ * ‖f'‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ (r i + ε) * ‖f'‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
          · refine ContinuousLinearMap.opNorm_le_bound _ (by
              have : 0 ≤ r i := (hr_mem i (Set.mem_univ i)).1
              linarith) fun f' ↦ h f'
        rw [hC_eq]
        refine isClosed_iInter fun f' ↦ isClosed_le ?_ continuous_const
        exact (continuous_abs.comp ((WeakDual.eval_continuous f').sub continuous_const))
      have hev_r : ∀ᶠ m in atTop, ‖xseq (φ m) - a i‖ ≤ r i + ε := by
        have hri_tendsto : Tendsto (fun m ↦ ‖xseq (φ m) - a i‖) atTop (nhds (r i)) :=
          (continuous_apply i).continuousAt.tendsto.comp hr_tendsto
        exact (hri_tendsto.eventually (gt_mem_nhds (by linarith))).mono fun m hm ↦ hm.le
      have hev_C : ∀ᶠ m in atTop, w m ∈ C_ball := by
        refine hev_r.mono fun m hm ↦ ?_
        simp only [C_ball, w, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
        calc ‖j (xseq (φ m)) - j (a i)‖
            = ‖NormedSpace.inclusionInDoubleDualLi ℝ (E := X) (xseq (φ m) - a i)‖ := by
                rw [map_sub]; rfl
          _ = ‖xseq (φ m) - a i‖ :=
                (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map _
          _ ≤ r i + ε := hm
      have hz_in : z_w ∈ C_ball := by
        rw [← hC_closed.closure_eq, mem_closure_iff_clusterPt]
        exact hz_cluster.mono (Filter.le_principal_iff.mpr hev_C)
      simpa [C_ball, z, Metric.mem_closedBall, dist_eq_norm] using hz_in
    by_cases hzero : ∃ i₀ : Fin n, r i₀ = 0
    · obtain ⟨i₀, hi₀⟩ := hzero
      have hz_eq : z = j (a i₀) := by
        have hle0 : ‖z - j (a i₀)‖ ≤ 0 := hi₀ ▸ hz_ball i₀
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
      refine ⟨a i₀, fun x ↦ ?_⟩
      have hmono := hf_mono (fun i ↦ ‖a i₀ - a i‖) r (fun _ ↦ norm_nonneg _) fun i ↦ by
        calc ‖a i₀ - a i‖
            = ‖NormedSpace.inclusionInDoubleDualLi ℝ (E := X) (a i₀ - a i)‖ :=
                ((NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map _).symm
          _ = ‖z - j (a i)‖ := by rw [hz_eq, map_sub]; rfl
          _ ≤ r i := hz_ball i
      rw [hfr_eq] at hmono
      exact hmono.trans (csInf_le hS_bdd ⟨x, rfl⟩)
    · push Not at hzero
      have hr_pos : ∀ i : Fin n, 0 < r i := fun i ↦
        lt_of_le_of_ne (hr_mem i (Set.mem_univ i)).1 (Ne.symm (hzero i))
      obtain ⟨x₀, hx₀⟩ := h1 r hr_pos ⟨z, Set.mem_iInter.mpr fun i ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hz_ball i⟩
      rw [Set.mem_iInter] at hx₀
      refine ⟨x₀, fun x ↦ ?_⟩
      have hmono := hf_mono (fun i ↦ ‖x₀ - a i‖) r (fun _ ↦ norm_nonneg _) fun i ↦ by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx₀ i
      rw [hfr_eq] at hmono
      exact hmono.trans (csInf_le hS_bdd ⟨x, rfl⟩)
  tfae_finish

/-- A real normed space `X` belongs to the class `(GC)` if every nonempty finite tuple in `X`
satisfies the double-dual ball intersection property of Theorem 1.4 (`\label{6}`). -/
@[expose] def HasClassGC (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (n : ℕ) [NeZero n] (a : Fin n → X), HasTupleDoubleDualBallIntersection X a

/-- Definitional unfolding of `HasClassGC`. -/
theorem hasClassGC_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    HasClassGC X ↔
      ∀ (n : ℕ) [NeZero n] (a : Fin n → X), HasTupleDoubleDualBallIntersection X a := Iff.rfl

/-- Characterization of `HasClassGC` via weighted Chebyshev centers for positive weights. -/
theorem hasClassGC_iff_weightedChebyshev {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    HasClassGC X ↔ ∀ (n : ℕ) [NeZero n] (a : Fin n → X), HasTupleWeightedChebyshevCenter X a :=
  ⟨fun h n _ a ↦ ((theorem_1_4 a).out 1 2).mp (h n a),
    fun h n _ a ↦ ((theorem_1_4 a).out 1 2).mpr (h n a)⟩

/-- Characterization of `HasClassGC` via `f`-centers for continuous monotone coercive
functionals. -/
theorem hasClassGC_iff_fCenter {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    HasClassGC X ↔ ∀ (n : ℕ) [NeZero n] (a : Fin n → X), HasTupleFCenter X a :=
  ⟨fun h n _ a ↦ ((theorem_1_4 a).out 1 3).mp (h n a),
    fun h n _ a ↦ ((theorem_1_4 a).out 1 3).mpr (h n a)⟩

/-- Class `(GC)` is preserved under surjective linear isometries. -/
theorem LinearIsometryEquiv.hasClassGC_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₗᵢ[ℝ] Y) :
    HasClassGC X ↔ HasClassGC Y := by
  let eCLM : X →L[ℝ] Y := e.toContinuousLinearEquiv.toContinuousLinearMap
  let eSymmCLM : Y →L[ℝ] X := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have heCLM_norm : ‖eCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [eCLM]
  have heSymmCLM_norm : ‖eSymmCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by simp [eSymmCLM]
  let e_dual : StrongDual ℝ Y ≃ₗᵢ[ℝ] StrongDual ℝ X :=
    { toLinearEquiv :=
        { toFun := fun g ↦ g.comp eCLM
          map_add' := fun g₁ g₂ ↦ by ext x; simp
          map_smul' := fun c g ↦ by ext x; simp
          invFun := fun f ↦ f.comp eSymmCLM
          left_inv := fun g ↦ by ext y; simp [eCLM, eSymmCLM]
          right_inv := fun f ↦ by ext x; simp [eCLM, eSymmCLM] }
      norm_map' := fun g ↦ by
        refine le_antisymm ?_ ?_
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_right (norm_nonneg _) heCLM_norm)
        · have h1 : g = (g.comp eCLM).comp eSymmCLM := by
            ext y; simp [eCLM, eSymmCLM]
          conv_lhs => rw [h1]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_right (norm_nonneg _) heSymmCLM_norm) }
  let edCLM : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X :=
    e_dual.toContinuousLinearEquiv.toContinuousLinearMap
  let edSymmCLM : StrongDual ℝ X →L[ℝ] StrongDual ℝ Y :=
    e_dual.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hedCLM_norm : ‖edCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ by simp [edCLM]
  have hedSymmCLM_norm : ‖edSymmCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by simp [edSymmCLM]
  let e_bidual : StrongDual ℝ (StrongDual ℝ X) ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ Y) :=
    { toLinearEquiv :=
        { toFun := fun z ↦ z.comp edCLM
          map_add' := fun z₁ z₂ ↦ by ext g; simp
          map_smul' := fun c z ↦ by ext g; simp
          invFun := fun w ↦ w.comp edSymmCLM
          left_inv := fun z ↦ by ext f; simp [edCLM, edSymmCLM]
          right_inv := fun w ↦ by ext g; simp [edCLM, edSymmCLM] }
      norm_map' := fun z ↦ by
        refine le_antisymm ?_ ?_
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_right (norm_nonneg _) hedCLM_norm)
        · have h1 : z = (z.comp edCLM).comp edSymmCLM := by
            ext f; simp [edCLM, edSymmCLM]
          conv_lhs => rw [h1]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_right (norm_nonneg _) hedSymmCLM_norm) }
  have hcomm (x : X) :
      e_bidual (NormedSpace.inclusionInDoubleDual ℝ X x) =
        NormedSpace.inclusionInDoubleDual ℝ Y (e x) := by
    ext g
    simp [e_bidual, edCLM, e_dual, eCLM]
  refine ⟨fun hX n _ b r hr ⟨w, hw⟩ ↦ ?_, fun hY n _ a r hr ⟨z, hz⟩ ↦ ?_⟩
  · rw [Set.mem_iInter] at hw
    have hex_X : (⋂ i, Metric.closedBall
        (NormedSpace.inclusionInDoubleDual ℝ X (e.symm (b i))) (r i)).Nonempty := by
      refine ⟨e_bidual.symm w, Set.mem_iInter.mpr fun i ↦ ?_⟩
      have hw_i : ‖w - NormedSpace.inclusionInDoubleDual ℝ Y (b i)‖ ≤ r i := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hw i
      have hmap : e_bidual (e_bidual.symm w -
          NormedSpace.inclusionInDoubleDual ℝ X (e.symm (b i))) =
          w - NormedSpace.inclusionInDoubleDual ℝ Y (b i) := by
        rw [map_sub, e_bidual.apply_symm_apply, hcomm, e.apply_symm_apply]
      rw [Metric.mem_closedBall, dist_eq_norm, ← e_bidual.norm_map, hmap]
      exact hw_i
    obtain ⟨x, hx⟩ := hX n (fun i ↦ e.symm (b i)) r hr hex_X
    rw [Set.mem_iInter] at hx
    refine ⟨e x, Set.mem_iInter.mpr fun i ↦ ?_⟩
    simpa [Metric.mem_closedBall, dist_eq_norm, ← e.norm_map] using hx i
  · rw [Set.mem_iInter] at hz
    have hex_Y : (⋂ i, Metric.closedBall
        (NormedSpace.inclusionInDoubleDual ℝ Y (e (a i))) (r i)).Nonempty := by
      refine ⟨e_bidual z, Set.mem_iInter.mpr fun i ↦ ?_⟩
      have hz_i : ‖z - NormedSpace.inclusionInDoubleDual ℝ X (a i)‖ ≤ r i := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz i
      rw [Metric.mem_closedBall, dist_eq_norm, ← hcomm, ← map_sub, e_bidual.norm_map]
      exact hz_i
    obtain ⟨y, hy⟩ := hY n (fun i ↦ e (a i)) r hr hex_Y
    rw [Set.mem_iInter] at hy
    refine ⟨e.symm y, Set.mem_iInter.mpr fun i ↦ ?_⟩
    have hy_i : ‖y - e (a i)‖ ≤ r i := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy i
    rw [Metric.mem_closedBall, dist_eq_norm, ← e.norm_map, map_sub, e.apply_symm_apply]
    exact hy_i

end ClassGC

end Papers.arxiv_2311_15818
