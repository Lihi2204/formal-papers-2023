module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Quanyan Zhu, "Detection in
   Human-sensor Systems under Quantum Prospect Theory using Bayesian Persuasion Frameworks",
   arXiv:2303.11566 (v2), https://arxiv.org/abs/2303.11566. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11566.RealHilbert
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Real-Hilbert-Space Section 4 Witnesses, Gaussian States, and Counterexamples

This module completes the real-Hilbert-space formalization (`InnerProductSpace ℝ H`, matching
`main.tex:176, 287`) with Section 4 witnesses, continuous Gaussian mixed prospect operators, and
$\mathbb{R}^3$ Proposition 1 counterexamples:

1. `prisoners_dilemma_tensor_qlrt_stp_violation_real`: QLRT-derived Prisoner's Dilemma violation
   of the sure-thing principle on $\mathbb{R}^2 \otimes_{\mathbb{R}} \mathbb{R}^5$ ($d = 2, K = 5$,
   $\epsilon = 1$) maximizing the Section 4 reward objective $(20, 5, 10, 25)$.
2. `exists_isBayesianPersuasionSolutionReal_witness`: non-degenerate Stackelberg Bayesian
   persuasion equilibrium witness on $\mathbb{R}^2$.
3. `isPositive_gaussianMixedProspectStateReal`, `trace_gaussianMixedProspectStateReal_eq_one`, and
   `exists_gaussianMixedProspectStateReal_witness`: continuous Gaussian mixed prospect density
   operators over $\mathbb{R}^2 \otimes_{\mathbb{R}} \mathbb{R}^2$.
4. `strict_qlrt_not_globally_optimal_counterexample_real`,
   `strict_qlrt_not_projective_optimal_real`, `strict_qlrt_not_isOptimalReceiverMeasurementReal`,
   and `strict_qlrt_not_isOptimalReceiverMeasurementReal_optimistic`: non-degenerate $\mathbb{R}^3$
   counterexamples refuting literal nonlinear ($\epsilon \ne 1$) Proposition 1 over real Hilbert
   spaces.
-/

public section

namespace Papers.arxiv_2303_11566

open scoped InnerProductSpace TensorProduct NNReal

section RealPrisonersDilemma

private lemma trace_rankOne_self_real_ex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (u : E) :
    LinearMap.trace ℝ E (InnerProductSpace.rankOne ℝ u u : E →ₗ[ℝ] E) = ‖u‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, real_inner_smul_right]
  have hsum : ∑ i, ⟪u, b i⟫_ℝ * ⟪b i, u⟫_ℝ = ∑ i, ‖⟪b i, u⟫_ℝ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm u (b i), Real.norm_eq_abs, sq_abs, sq]
  rw [hsum, b.sum_sq_norm_inner_right u]

private lemma qlrtProjectorReal_rankOne_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {u w : E} (hu : ⟪u, u⟫_ℝ = 1)
    (hw : ⟪w, w⟫_ℝ = 1) (huw : ⟪u, w⟫_ℝ = 0) {τ : ℝ} (hτ : 0 ≤ τ)
    (hρ₁ : ((InnerProductSpace.rankOne ℝ u u : E →ₗ[ℝ] E)).IsSymmetric)
    (hρ₀ : ((InnerProductSpace.rankOne ℝ w w : E →ₗ[ℝ] E)).IsSymmetric) :
    qlrtProjectorReal hρ₁ hρ₀ τ = (InnerProductSpace.rankOne ℝ u u : E →ₗ[ℝ] E) := by
  let ρ₁ : E →ₗ[ℝ] E := (InnerProductSpace.rankOne ℝ u u : E →ₗ[ℝ] E)
  let ρ₀ : E →ₗ[ℝ] E := (InnerProductSpace.rankOne ℝ w w : E →ₗ[ℝ] E)
  have hwu : ⟪w, u⟫_ℝ = 0 := by rw [real_inner_comm, huw]
  have hDu : likelihoodDiffReal ρ₁ ρ₀ τ u = (1 : ℝ) • u := by
    rw [likelihoodDiffReal_def, LinearMap.sub_apply, LinearMap.smul_apply]
    change ⟪u, u⟫_ℝ • u - τ • (⟪w, u⟫_ℝ • w) = (1 : ℝ) • u
    rw [hu, hwu, zero_smul, smul_zero, sub_zero]
  have hDw : likelihoodDiffReal ρ₁ ρ₀ τ w = (-τ) • w := by
    rw [likelihoodDiffReal_def, LinearMap.sub_apply, LinearMap.smul_apply]
    change ⟪u, w⟫_ℝ • u - τ • (⟪w, w⟫_ℝ • w) = (-τ) • w
    rw [huw, hw, one_smul, zero_smul, zero_sub, neg_smul]
  have hPu : qlrtProjectorReal hρ₁ hρ₀ τ u = u :=
    qlrtProjectorReal_apply_of_eigenvector_pos hρ₁ hρ₀ τ one_pos hDu
  have hPw : qlrtProjectorReal hρ₁ hρ₀ τ w = 0 :=
    qlrtProjectorReal_apply_of_eigenvector_nonpos hρ₁ hρ₀ τ (by linarith only [hτ]) hDw
  refine LinearMap.ext fun x ↦ ?_
  let z : E := x - ⟪u, x⟫_ℝ • u - ⟪w, x⟫_ℝ • w
  have huz : ⟪u, z⟫_ℝ = 0 := by
    simp only [z, inner_sub_right, real_inner_smul_right, hu, huw, mul_one, mul_zero, sub_self]
  have hwz : ⟪w, z⟫_ℝ = 0 := by
    simp only [z, inner_sub_right, real_inner_smul_right, hwu, hw, mul_zero, mul_one, sub_zero,
      sub_self]
  have hDz : likelihoodDiffReal ρ₁ ρ₀ τ z = (0 : ℝ) • z := by
    rw [likelihoodDiffReal_def, LinearMap.sub_apply, LinearMap.smul_apply]
    change ⟪u, z⟫_ℝ • u - τ • (⟪w, z⟫_ℝ • w) = (0 : ℝ) • z
    rw [huz, hwz]; simp only [zero_smul, smul_zero, sub_zero]
  have hPz : qlrtProjectorReal hρ₁ hρ₀ τ z = 0 :=
    qlrtProjectorReal_apply_of_eigenvector_nonpos hρ₁ hρ₀ τ le_rfl hDz
  have hx : x = ⟪u, x⟫_ℝ • u + ⟪w, x⟫_ℝ • w + z := by dsimp [z]; abel
  conv_lhs => rw [hx]
  rw [map_add, map_add, map_smul, map_smul, hPu, hPw, hPz, smul_zero, add_zero, add_zero]; rfl

private lemma humanWeightedRiskReal_shifted_loss_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (ρ₁ ρ₀ P : E →ₗ[ℝ] E) (p₀ p₁ : ℝ)
    (Φ : E) (hden : p₀ * ⟪Φ, ρ₀ Φ⟫_ℝ + p₁ * ⟪Φ, ρ₁ Φ⟫_ℝ ≠ 0) :
    humanWeightedRiskReal (prospectWeight 1) (-5) 10 5 (-10) ρ₁ ρ₀ P p₀ p₁ Φ =
      15 - humanWeightedRiskReal (prospectWeight 1) 20 5 10 25 ρ₁ ρ₀ P p₀ p₁ Φ := by
  have hsum := posteriorNormalReal_add_posteriorAbnormalReal_eq_one ρ₀ ρ₁ p₀ p₁ Φ hden
  simp only [humanWeightedRiskReal_def, prospectWeight_one_exp]
  linear_combination 15 * hsum

private lemma qlrt_real_rew_max {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ρ₁ ρ₀ P : E →ₗ[ℝ] E} {Φ : E}
    (hden : (1 / 2 : ℝ) * ⟪Φ, ρ₀ Φ⟫_ℝ + (1 / 2 : ℝ) * ⟪Φ, ρ₁ Φ⟫_ℝ ≠ 0)
    (hopt : IsOptimalReceiverMeasurementReal (prospectWeight 1) (-5) 10 5 (-10) ρ₁ ρ₀ P
      (1 / 2) (1 / 2) Φ)
    {P' : E →ₗ[ℝ] E} (hP'₀ : P'.IsPositive) (hP'₁ : (1 - P').IsPositive) :
    humanWeightedRiskReal (prospectWeight 1) 20 5 10 25 ρ₁ ρ₀ P' (1 / 2) (1 / 2) Φ ≤
      humanWeightedRiskReal (prospectWeight 1) 20 5 10 25 ρ₁ ρ₀ P (1 / 2) (1 / 2) Φ := by
  have hle := hopt.2.2.2 P' hP'₀ hP'₁
  rw [humanWeightedRiskReal_shifted_loss_eq ρ₁ ρ₀ P (1 / 2) (1 / 2) Φ hden,
    humanWeightedRiskReal_shifted_loss_eq ρ₁ ρ₀ P' (1 / 2) (1 / 2) Φ hden] at hle
  linarith

private abbrev PDRealE := EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 5)

private noncomputable def pdReal_e2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single i (1 : ℝ)

private noncomputable def pdReal_ψ : Unit → EuclideanSpace ℝ (Fin 2) := fun _ ↦ pdReal_e2 0

private noncomputable def pdReal_φ : Fin 5 → EuclideanSpace ℝ (Fin 5) :=
  fun i ↦ EuclideanSpace.single i (1 : ℝ)

private noncomputable def pdReal_a : Unit → Fin 5 → ℝ :=
  fun _ k ↦ if k = 0 ∨ k = 1 then Real.sqrt (1 / 2) else 0

private noncomputable def pdReal_u : PDRealE :=
  Real.sqrt (26 / 100) • (pdReal_e2 0 ⊗ₜ[ℝ] pdReal_φ 0) +
    Real.sqrt (39 / 100) • (pdReal_e2 0 ⊗ₜ[ℝ] pdReal_φ 1) +
    Real.sqrt (35 / 100) • (pdReal_e2 1 ⊗ₜ[ℝ] pdReal_φ 0)

private noncomputable def pdReal_w : PDRealE :=
  (Real.sqrt (39 / 100) / Real.sqrt (65 / 100)) • (pdReal_e2 0 ⊗ₜ[ℝ] pdReal_φ 0) -
    (Real.sqrt (26 / 100) / Real.sqrt (65 / 100)) • (pdReal_e2 0 ⊗ₜ[ℝ] pdReal_φ 1)

private noncomputable def pdReal_ρ₁ : PDRealE →ₗ[ℝ] PDRealE :=
  (InnerProductSpace.rankOne ℝ pdReal_u pdReal_u : PDRealE →ₗ[ℝ] PDRealE)

private noncomputable def pdReal_ρ₀ : PDRealE →ₗ[ℝ] PDRealE :=
  (InnerProductSpace.rankOne ℝ pdReal_w pdReal_w : PDRealE →ₗ[ℝ] PDRealE)

private lemma pdReal_facts :
    ∃ (hρ₁ : pdReal_ρ₁.IsPositive) (hρ₀ : pdReal_ρ₀.IsPositive),
      let Φ := prospectStateReal pdReal_ψ pdReal_φ pdReal_a ()
      let τ : ℝ := linearOptimalThresholdReal (-5) 10 5 (-10) pdReal_ρ₁ pdReal_ρ₀ (1 / 2) (1 / 2) Φ
      let P := qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric τ
      (∀ s, ‖pdReal_ψ s‖ = 1) ∧
      Orthonormal ℝ pdReal_φ ∧
      (∀ s, ∑ k, (pdReal_a s k) ^ 2 = 1) ∧
      (∀ k : Fin 5, k ≠ 0 → k ≠ 1 → pdReal_a () k = 0) ∧
      ‖Φ‖ = 1 ∧
      LinearMap.trace ℝ PDRealE pdReal_ρ₁ = 1 ∧
      LinearMap.trace ℝ PDRealE pdReal_ρ₀ = 1 ∧
      pdReal_ρ₁ ≠ pdReal_ρ₀ ∧
      0 < (1 / 2 : ℝ) * ⟪Φ, pdReal_ρ₁ Φ⟫_ℝ ∧
      0 < (1 / 2 : ℝ) * ⟪Φ, pdReal_ρ₀ Φ⟫_ℝ ∧
      0 < τ ∧
      P = pdReal_ρ₁ ∧
      decisionProbReal P (pdReal_ψ () ⊗ₜ[ℝ] pdReal_φ 0) = 26 / 100 ∧
      decisionProbReal P (pdReal_ψ () ⊗ₜ[ℝ] pdReal_φ 1) = 39 / 100 ∧
      utilityFactorReal P (fun k ↦ pdReal_a () k • (pdReal_ψ () ⊗ₜ[ℝ] pdReal_φ k)) = 65 / 200 ∧
      (1 : ℝ) / 1000 < attractionFactorReal P Φ
        (fun k ↦ pdReal_a () k • (pdReal_ψ () ⊗ₜ[ℝ] pdReal_φ k)) ∧
      decisionProbReal P Φ ∉ Set.Icc (26 / 100 : ℝ) (39 / 100) := by
  let shalf : ℝ := Real.sqrt (1 / 2)
  let b₀ : ℝ := Real.sqrt (26 / 100)
  let b₁ : ℝ := Real.sqrt (39 / 100)
  let b₂ : ℝ := Real.sqrt (35 / 100)
  let c : ℝ := Real.sqrt (65 / 100)
  let t00 : PDRealE := pdReal_e2 0 ⊗ₜ[ℝ] pdReal_φ 0
  let t01 : PDRealE := pdReal_e2 0 ⊗ₜ[ℝ] pdReal_φ 1
  let t10 : PDRealE := pdReal_e2 1 ⊗ₜ[ℝ] pdReal_φ 0
  have hshalf_sq : shalf ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hb₀_sq : b₀ ^ 2 = 26 / 100 := Real.sq_sqrt (by norm_num)
  have hb₁_sq : b₁ ^ 2 = 39 / 100 := Real.sq_sqrt (by norm_num)
  have hb₂_sq : b₂ ^ 2 = 35 / 100 := Real.sq_sqrt (by norm_num)
  have hc_sq : c ^ 2 = 65 / 100 := Real.sq_sqrt (by norm_num)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have he2_inner : ∀ i j : Fin 2, ⟪pdReal_e2 i, pdReal_e2 j⟫_ℝ = if i = j then 1 else 0 :=
    fun i j ↦ by simp [pdReal_e2, EuclideanSpace.inner_single_left, PiLp.single_apply]
  have hφ_inner : ∀ i j : Fin 5, ⟪pdReal_φ i, pdReal_φ j⟫_ℝ = if i = j then 1 else 0 :=
    fun i j ↦ by simp [pdReal_φ, EuclideanSpace.inner_single_left, PiLp.single_apply]
  have hψ_orth : Orthonormal ℝ pdReal_e2 := orthonormal_iff_ite.mpr he2_inner
  have hφ_orth : Orthonormal ℝ pdReal_φ := orthonormal_iff_ite.mpr hφ_inner
  have hψ_norm : ∀ s, ‖pdReal_ψ s‖ = 1 := fun _ ↦ hψ_orth.1 0
  have ha_norm : ∀ s, ∑ k, (pdReal_a s k) ^ 2 = 1 := fun _ ↦ by
    rw [Fin.sum_univ_five]
    simp only [pdReal_a, Fin.isValue, true_or, or_true, reduceIte,
      show ¬((2 : Fin 5) = 0 ∨ (2 : Fin 5) = 1) by decide,
      show ¬((3 : Fin 5) = 0 ∨ (3 : Fin 5) = 1) by decide,
      show ¬((4 : Fin 5) = 0 ∨ (4 : Fin 5) = 1) by decide, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    change shalf ^ 2 + shalf ^ 2 = 1
    linear_combination hshalf_sq + hshalf_sq
  have ha_supp : ∀ k : Fin 5, k ≠ 0 → k ≠ 1 → pdReal_a () k = 0 := fun k hk0 hk1 ↦ by
    simp [pdReal_a, hk0, hk1]
  have hΦ_norm : ‖prospectStateReal pdReal_ψ pdReal_φ pdReal_a ()‖ = 1 :=
    norm_prospectStateReal_eq_one () (hψ_norm ()) hφ_orth (ha_norm ())
  have ht_inner : ∀ (i₁ i₂ : Fin 2) (j₁ j₂ : Fin 5),
      ⟪pdReal_e2 i₁ ⊗ₜ[ℝ] pdReal_φ j₁, pdReal_e2 i₂ ⊗ₜ[ℝ] pdReal_φ j₂⟫_ℝ =
        if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 := fun i₁ i₂ j₁ j₂ ↦ by
    rw [TensorProduct.inner_tmul, he2_inner, hφ_inner]
    split_ifs <;> simp_all
  have hu_t00 : ⟪t00, pdReal_u⟫_ℝ = b₀ := by
    simp only [pdReal_u, t00, inner_add_right, real_inner_smul_right]
    rw [ht_inner 0 0 0 0, ht_inner 0 0 0 1, ht_inner 0 1 0 0]
    simp [b₀]
  have hu_t01 : ⟪t01, pdReal_u⟫_ℝ = b₁ := by
    simp only [pdReal_u, t01, inner_add_right, real_inner_smul_right]
    rw [ht_inner 0 0 1 0, ht_inner 0 0 1 1, ht_inner 0 1 1 0]
    simp [b₁]
  have hu_t10 : ⟪t10, pdReal_u⟫_ℝ = b₂ := by
    simp only [pdReal_u, t10, inner_add_right, real_inner_smul_right]
    rw [ht_inner 1 0 0 0, ht_inner 1 0 0 1, ht_inner 1 1 0 0]
    simp [b₂]
  have hu_inner : ⟪pdReal_u, pdReal_u⟫_ℝ = 1 := by
    have hlhs : ⟪pdReal_u, pdReal_u⟫_ℝ =
        b₀ * ⟪t00, pdReal_u⟫_ℝ + b₁ * ⟪t01, pdReal_u⟫_ℝ + b₂ * ⟪t10, pdReal_u⟫_ℝ := by
      dsimp [pdReal_u, b₀, b₁, b₂, t00, t01, t10]
      simp only [inner_add_left, real_inner_smul_left]
    rw [hlhs, hu_t00, hu_t01, hu_t10]
    linear_combination hb₀_sq + hb₁_sq + hb₂_sq
  have hu_norm : ‖pdReal_u‖ = 1 := by
    have hsq : ‖pdReal_u‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hu_inner]
    nlinarith [norm_nonneg pdReal_u]
  have hw_t00 : ⟪t00, pdReal_w⟫_ℝ = b₁ / c := by
    simp only [pdReal_w, t00, inner_sub_right, real_inner_smul_right]
    rw [ht_inner 0 0 0 0, ht_inner 0 0 0 1]
    simp [b₁, c]
  have hw_t01 : ⟪t01, pdReal_w⟫_ℝ = -(b₀ / c) := by
    simp only [pdReal_w, t01, inner_sub_right, real_inner_smul_right]
    rw [ht_inner 0 0 1 0, ht_inner 0 0 1 1]
    simp [b₀, c]
  have hw_t10 : ⟪t10, pdReal_w⟫_ℝ = 0 := by
    simp only [pdReal_w, t10, inner_sub_right, real_inner_smul_right]
    rw [ht_inner 1 0 0 0, ht_inner 1 0 0 1]
    simp
  have hw_inner : ⟪pdReal_w, pdReal_w⟫_ℝ = 1 := by
    have hlhs : ⟪pdReal_w, pdReal_w⟫_ℝ =
        (b₁ / c) * ⟪t00, pdReal_w⟫_ℝ - (b₀ / c) * ⟪t01, pdReal_w⟫_ℝ := by
      dsimp [pdReal_w, b₀, b₁, c, t00, t01]
      simp only [inner_sub_left, real_inner_smul_left]
    rw [hlhs, hw_t00, hw_t01]
    have hc_ne : c ≠ 0 := hc_pos.ne'
    field_simp [hc_ne]
    linear_combination hb₀_sq + hb₁_sq - hc_sq
  have hw_norm : ‖pdReal_w‖ = 1 := by
    have hsq : ‖pdReal_w‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hw_inner]
    nlinarith [norm_nonneg pdReal_w]
  have huw_inner : ⟪pdReal_u, pdReal_w⟫_ℝ = 0 := by
    have hlhs : ⟪pdReal_u, pdReal_w⟫_ℝ =
        b₀ * ⟪t00, pdReal_w⟫_ℝ + b₁ * ⟪t01, pdReal_w⟫_ℝ + b₂ * ⟪t10, pdReal_w⟫_ℝ := by
      dsimp [pdReal_u, b₀, b₁, b₂, t00, t01, t10]
      simp only [inner_add_left, real_inner_smul_left]
    rw [hlhs, hw_t00, hw_t01, hw_t10]
    ring
  have hwu_inner : ⟪pdReal_w, pdReal_u⟫_ℝ = 0 := by rw [real_inner_comm, huw_inner]
  have hρ₁ : pdReal_ρ₁.IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (InnerProductSpace.isPositive_rankOne_self pdReal_u)
  have hρ₀ : pdReal_ρ₀.IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (InnerProductSpace.isPositive_rankOne_self pdReal_w)
  have htr₁ : LinearMap.trace ℝ PDRealE pdReal_ρ₁ = 1 := by
    rw [show pdReal_ρ₁ = (InnerProductSpace.rankOne ℝ pdReal_u pdReal_u : PDRealE →ₗ[ℝ] PDRealE)
      from rfl, trace_rankOne_self_real_ex, hu_norm, one_pow]
  have htr₀ : LinearMap.trace ℝ PDRealE pdReal_ρ₀ = 1 := by
    rw [show pdReal_ρ₀ = (InnerProductSpace.rankOne ℝ pdReal_w pdReal_w : PDRealE →ₗ[ℝ] PDRealE)
      from rfl, trace_rankOne_self_real_ex, hw_norm, one_pow]
  have hρ_ne : pdReal_ρ₁ ≠ pdReal_ρ₀ := fun h ↦ by
    have h0 := congr_arg (fun T : PDRealE →ₗ[ℝ] PDRealE ↦ ⟪pdReal_u, T pdReal_u⟫_ℝ) h
    simp only [pdReal_ρ₁, pdReal_ρ₀, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      hu_inner, hwu_inner, one_smul, zero_smul, inner_zero_right] at h0
    exact one_ne_zero h0
  have hΦ_eq : prospectStateReal pdReal_ψ pdReal_φ pdReal_a () = shalf • t00 + shalf • t01 := by
    rw [prospectStateReal_def, Fin.sum_univ_five]
    simp only [pdReal_a, pdReal_ψ, t00, t01, Fin.isValue, true_or, or_true, reduceIte,
      show ¬((2 : Fin 5) = 0 ∨ (2 : Fin 5) = 1) by decide,
      show ¬((3 : Fin 5) = 0 ∨ (3 : Fin 5) = 1) by decide,
      show ¬((4 : Fin 5) = 0 ∨ (4 : Fin 5) = 1) by decide, zero_smul, add_zero]
    dsimp only [shalf]
  have hu_Φ : ⟪pdReal_u, prospectStateReal pdReal_ψ pdReal_φ pdReal_a ()⟫_ℝ =
      shalf * (b₀ + b₁) := by
    have h0 : ⟪pdReal_u, t00⟫_ℝ = b₀ := by rw [real_inner_comm, hu_t00]
    have h1 : ⟪pdReal_u, t01⟫_ℝ = b₁ := by rw [real_inner_comm, hu_t01]
    rw [hΦ_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, h0, h1]
    ring
  have hw_Φ : ⟪pdReal_w, prospectStateReal pdReal_ψ pdReal_φ pdReal_a ()⟫_ℝ =
      shalf * (b₁ - b₀) / c := by
    have h0 : ⟪pdReal_w, t00⟫_ℝ = b₁ / c := by rw [real_inner_comm, hw_t00]
    have h1 : ⟪pdReal_w, t01⟫_ℝ = -(b₀ / c) := by rw [real_inner_comm, hw_t01]
    rw [hΦ_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, h0, h1]
    ring
  have hinner₁_val :
      ⟪prospectStateReal pdReal_ψ pdReal_φ pdReal_a (),
        pdReal_ρ₁ (prospectStateReal pdReal_ψ pdReal_φ pdReal_a ())⟫_ℝ =
      (shalf * (b₀ + b₁)) ^ 2 := by
    have hΦu : ⟪prospectStateReal pdReal_ψ pdReal_φ pdReal_a (), pdReal_u⟫_ℝ =
        shalf * (b₀ + b₁) := by
      rw [real_inner_comm, hu_Φ]
    simp only [pdReal_ρ₁, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
    rw [real_inner_smul_right, hu_Φ, hΦu]
    ring
  have hinner₀_val :
      ⟪prospectStateReal pdReal_ψ pdReal_φ pdReal_a (),
        pdReal_ρ₀ (prospectStateReal pdReal_ψ pdReal_φ pdReal_a ())⟫_ℝ =
      (shalf * (b₁ - b₀) / c) ^ 2 := by
    have hΦw : ⟪prospectStateReal pdReal_ψ pdReal_φ pdReal_a (), pdReal_w⟫_ℝ =
        shalf * (b₁ - b₀) / c := by
      rw [real_inner_comm, hw_Φ]
    simp only [pdReal_ρ₀, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
    rw [real_inner_smul_right, hw_Φ, hΦw]
    ring
  have hshalf_pos : 0 < shalf := Real.sqrt_pos.mpr (by norm_num)
  have hb₀_lt_b₁ : b₀ < b₁ := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos₁ : 0 < (1 / 2 : ℝ) *
      ⟪prospectStateReal pdReal_ψ pdReal_φ pdReal_a (),
        pdReal_ρ₁ (prospectStateReal pdReal_ψ pdReal_φ pdReal_a ())⟫_ℝ := by
    rw [hinner₁_val]
    positivity
  have hpos₀ : 0 < (1 / 2 : ℝ) *
      ⟪prospectStateReal pdReal_ψ pdReal_φ pdReal_a (),
        pdReal_ρ₀ (prospectStateReal pdReal_ψ pdReal_φ pdReal_a ())⟫_ℝ := by
    rw [hinner₀_val]
    have hdiff : 0 < shalf * (b₁ - b₀) / c :=
      div_pos (mul_pos hshalf_pos (sub_pos.mpr hb₀_lt_b₁)) hc_pos
    positivity
  let τ : ℝ := linearOptimalThresholdReal (-5) 10 5 (-10) pdReal_ρ₁ pdReal_ρ₀ (1 / 2) (1 / 2)
    (prospectStateReal pdReal_ψ pdReal_φ pdReal_a ())
  have hτ_pos : 0 < τ := by
    dsimp [τ]
    rw [linearOptimalThresholdReal_def]
    exact div_pos (mul_pos hpos₀ (by norm_num)) (mul_pos hpos₁ (by norm_num))
  have hprod : (31 : ℝ) / 100 < b₀ * b₁ := by
    have hb_prod_sq : (b₀ * b₁) ^ 2 = (26 / 100) * (39 / 100) := by
      calc
        (b₀ * b₁) ^ 2 = b₀ ^ 2 * b₁ ^ 2 := by ring
        _ = (26 / 100) * (39 / 100) := by rw [hb₀_sq, hb₁_sq]
    have hlt : ((31 : ℝ) / 100) ^ 2 < (b₀ * b₁) ^ 2 := by rw [hb_prod_sq]; norm_num
    have hb_nonneg : 0 ≤ b₀ * b₁ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith only [hlt, hb_nonneg]
  have hρ₁_apply : ∀ v : PDRealE, pdReal_ρ₁ v = ⟪pdReal_u, v⟫_ℝ • pdReal_u := fun _ ↦ rfl
  let P : PDRealE →ₗ[ℝ] PDRealE := qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric τ
  have hP_eq : P = pdReal_ρ₁ :=
    qlrtProjectorReal_rankOne_eq hu_inner hw_inner huw_inner hτ_pos.le
      hρ₁.isSymmetric hρ₀.isSymmetric
  have hp0_val : decisionProbReal P (pdReal_ψ () ⊗ₜ[ℝ] pdReal_φ 0) = 26 / 100 := by
    have h0 : ⟪pdReal_u, t00⟫_ℝ = b₀ := by rw [real_inner_comm, hu_t00]
    rw [hP_eq, decisionProbReal_def, show pdReal_ψ () ⊗ₜ[ℝ] pdReal_φ 0 = t00 from rfl,
      hρ₁_apply t00, real_inner_smul_right, h0, hu_t00, ← sq, hb₀_sq]
  have hp1_val : decisionProbReal P (pdReal_ψ () ⊗ₜ[ℝ] pdReal_φ 1) = 39 / 100 := by
    have h1 : ⟪pdReal_u, t01⟫_ℝ = b₁ := by rw [real_inner_comm, hu_t01]
    rw [hP_eq, decisionProbReal_def, show pdReal_ψ () ⊗ₜ[ℝ] pdReal_φ 1 = t01 from rfl,
      hρ₁_apply t01, real_inner_smul_right, h1, hu_t01, ← sq, hb₁_sq]
  have hutil_val :
      utilityFactorReal P (fun k ↦ pdReal_a () k • (pdReal_ψ () ⊗ₜ[ℝ] pdReal_φ k)) = 65 / 200 := by
    rw [utilityFactorReal_def, Fin.sum_univ_five]
    simp only [pdReal_a, Fin.isValue, true_or, or_true, reduceIte,
      show ¬((2 : Fin 5) = 0 ∨ (2 : Fin 5) = 1) by decide,
      show ¬((3 : Fin 5) = 0 ∨ (3 : Fin 5) = 1) by decide,
      show ¬((4 : Fin 5) = 0 ∨ (4 : Fin 5) = 1) by decide, zero_smul, map_zero,
      inner_zero_right, add_zero]
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
    rw [decisionProbReal_def] at hp0_val hp1_val
    rw [hp0_val, hp1_val]
    calc
      shalf * (shalf * (26 / 100)) + shalf * (shalf * (39 / 100)) =
          shalf ^ 2 * (65 / 100) := by ring
      _ = (1 / 2) * (65 / 100) := by rw [hshalf_sq]
      _ = 65 / 200 := by norm_num
  have hdec_val : decisionProbReal P (prospectStateReal pdReal_ψ pdReal_φ pdReal_a ()) =
      65 / 200 + b₀ * b₁ := by
    rw [hP_eq, decisionProbReal_def, hinner₁_val]
    calc
      (shalf * (b₀ + b₁)) ^ 2 = shalf ^ 2 * (b₀ ^ 2 + b₁ ^ 2 + 2 * (b₀ * b₁)) := by ring
      _ = (1 / 2) * (26 / 100 + 39 / 100 + 2 * (b₀ * b₁)) := by
        rw [hshalf_sq, hb₀_sq, hb₁_sq]
      _ = 65 / 200 + b₀ * b₁ := by ring
  refine ⟨hρ₁, hρ₀, hψ_norm, hφ_orth, ha_norm, ha_supp, hΦ_norm, htr₁, htr₀, hρ_ne, hpos₁, hpos₀,
    hτ_pos, hP_eq, hp0_val, hp1_val, hutil_val, ?_, ?_⟩
  · rw [attractionFactorReal_def, hdec_val, hutil_val]; linarith only [hprod]
  · intro hmem
    have hle : decisionProbReal P (prospectStateReal pdReal_ψ pdReal_φ pdReal_a ()) ≤ 39 / 100 :=
      hmem.2
    linarith only [hle, hdec_val, hprod]

/-- Real-Hilbert-space Section 4 Prisoner's Dilemma violation of the sure-thing principle on
$\mathbb{R}^2 \otimes_{\mathbb{R}} \mathbb{R}^5$ ($d = 2, K = 5$, $\epsilon = 1$) derived
directly from `isOptimalReceiverMeasurementReal_qlrtProjectorReal_linear` with shifted
reward-to-loss payoffs $(-5, 10, 5, -10) = 15 - (20, 5, 10, 25)$ and literal maximization of
the Section 4 reward objective $(20, 5, 10, 25)$. -/
theorem prisoners_dilemma_tensor_qlrt_stp_violation_real :
    ∃ (ψ : Unit → EuclideanSpace ℝ (Fin 2))
      (φ : Fin 5 → EuclideanSpace ℝ (Fin 5))
      (a : Unit → Fin 5 → ℝ)
      (ρ₁ ρ₀ : (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 5)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 5)))
      (hρ₁ : ρ₁.IsPositive) (hρ₀ : ρ₀.IsPositive)
      (Φ : EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 5))
      (P : (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 5)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 5))),
      Φ = prospectStateReal ψ φ a () ∧
      P = qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric
        (linearOptimalThresholdReal (-5) 10 5 (-10) ρ₁ ρ₀ (1 / 2) (1 / 2) Φ) ∧
      (∀ s, ‖ψ s‖ = 1) ∧
      Orthonormal ℝ φ ∧
      (∀ s, ∑ k, (a s k) ^ 2 = 1) ∧
      (∀ k : Fin 5, k ≠ 0 → k ≠ 1 → a () k = 0) ∧
      ‖Φ‖ = 1 ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 5)) ρ₁ = 1 ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 5)) ρ₀ = 1 ∧
      ρ₁ ≠ ρ₀ ∧
      IsValidPrior (1 / 2) (1 / 2) ∧
      0 < (1 / 2 : ℝ) * ⟪Φ, ρ₁ Φ⟫_ℝ ∧
      0 < linearOptimalThresholdReal (-5) 10 5 (-10) ρ₁ ρ₀ (1 / 2) (1 / 2) Φ ∧
      IsStarProjection P ∧
      IsOptimalReceiverMeasurementReal (prospectWeight 1) (-5) 10 5 (-10) ρ₁ ρ₀ P
        (1 / 2) (1 / 2) Φ ∧
      (∀ P' : (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 5)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 5)),
        P'.IsPositive → (1 - P').IsPositive →
        humanWeightedRiskReal (prospectWeight 1) 20 5 10 25 ρ₁ ρ₀ P' (1 / 2) (1 / 2) Φ ≤
          humanWeightedRiskReal (prospectWeight 1) 20 5 10 25 ρ₁ ρ₀ P (1 / 2) (1 / 2) Φ) ∧
      decisionProbReal P (ψ () ⊗ₜ[ℝ] φ 0) = 26 / 100 ∧
      decisionProbReal P (ψ () ⊗ₜ[ℝ] φ 1) = 39 / 100 ∧
      utilityFactorReal P (fun k ↦ a () k • (ψ () ⊗ₜ[ℝ] φ k)) ∈
        Set.Icc (26 / 100 : ℝ) (39 / 100) ∧
      (1 : ℝ) / 1000 < attractionFactorReal P Φ (fun k ↦ a () k • (ψ () ⊗ₜ[ℝ] φ k)) ∧
      decisionProbReal P Φ ∉ Set.Icc (26 / 100 : ℝ) (39 / 100) := by
  obtain ⟨hρ₁, hρ₀, hψ_norm, hφ_orth, ha_norm, ha_supp, hΦ_norm, htr₁, htr₀, hρ_ne, hpos₁, hpos₀,
    hτ_pos, _, hp0_val, hp1_val, hutil_val, hq_pos, hnot_mem⟩ := pdReal_facts
  have hprior : IsValidPrior (1 / 2) (1 / 2) := ⟨by norm_num, by norm_num, by norm_num⟩
  have hopt := isOptimalReceiverMeasurementReal_qlrtProjectorReal_linear hρ₁ hρ₀
    (u₀₀ := -5) (u₀₁ := 10) (u₁₀ := 5) (u₁₁ := -10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hprior hpos₁
  have hden_ne :
      (1 / 2 : ℝ) * ⟪prospectStateReal pdReal_ψ pdReal_φ pdReal_a (),
          pdReal_ρ₀ (prospectStateReal pdReal_ψ pdReal_φ pdReal_a ())⟫_ℝ +
        (1 / 2 : ℝ) * ⟪prospectStateReal pdReal_ψ pdReal_φ pdReal_a (),
          pdReal_ρ₁ (prospectStateReal pdReal_ψ pdReal_φ pdReal_a ())⟫_ℝ ≠ 0 := by
    linarith [hpos₀, hpos₁]
  set τ : ℝ := linearOptimalThresholdReal (-5) 10 5 (-10) pdReal_ρ₁ pdReal_ρ₀ (1 / 2) (1 / 2)
    (prospectStateReal pdReal_ψ pdReal_φ pdReal_a ())
  have hutil_mem :
      utilityFactorReal
          (qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric τ)
          (fun k ↦ pdReal_a () k • (pdReal_ψ () ⊗ₜ[ℝ] pdReal_φ k)) ∈
        Set.Icc (26 / 100 : ℝ) (39 / 100) := by
    rw [hutil_val]
    norm_num
  exact ⟨pdReal_ψ, pdReal_φ, pdReal_a, pdReal_ρ₁, pdReal_ρ₀, hρ₁, hρ₀,
    prospectStateReal pdReal_ψ pdReal_φ pdReal_a (),
    qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric τ, rfl, rfl,
    hψ_norm, hφ_orth, ha_norm, ha_supp, hΦ_norm, htr₁, htr₀, hρ_ne, hprior, hpos₁, hτ_pos,
    isStarProjection_qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric τ, hopt,
    fun P' hP'₀ hP'₁ ↦ qlrt_real_rew_max hden_ne hopt hP'₀ hP'₁,
    hp0_val, hp1_val, hutil_mem, hq_pos, hnot_mem⟩

/-- Non-degenerate real-Hilbert-space Stackelberg Bayesian persuasion equilibrium witness for
`IsBayesianPersuasionSolutionReal` on $\mathbb{R}^2$. -/
theorem exists_isBayesianPersuasionSolutionReal_witness :
    ∃ (Φ : EuclideanSpace ℝ (Fin 2))
      (ρ₁_star ρ₀_star P_star : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      ‖Φ‖ = 1 ∧
      ρ₁_star ≠ ρ₀_star ∧
      detectionRateReal ρ₁_star P_star - falseAlarmRateReal ρ₀_star P_star = 1 ∧
      IsBayesianPersuasionSolutionReal
        (fun ρ₁ ρ₀ P ↦ detectionRateReal ρ₁ P - falseAlarmRateReal ρ₀ P)
        (prospectWeight 1) (-1) 1 1 (-1) (1 / 2) (1 / 2)
        Φ ρ₁_star ρ₀_star P_star := by
  let R2 := EuclideanSpace ℝ (Fin 2)
  let e : Fin 2 → R2 := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let e0 : R2 := e 0
  let e1 : R2 := e 1
  let s : ℝ := Real.sqrt (1 / 2)
  have hs_sq : s ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  let Φ : R2 := s • e0 + s • e1
  let ρ₁_star : R2 →ₗ[ℝ] R2 := (InnerProductSpace.rankOne ℝ e0 e0 : R2 →ₗ[ℝ] R2)
  let ρ₀_star : R2 →ₗ[ℝ] R2 := (InnerProductSpace.rankOne ℝ e1 e1 : R2 →ₗ[ℝ] R2)
  let P_star : R2 →ₗ[ℝ] R2 := ρ₁_star
  have he_inner : ∀ i j : Fin 2, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 := fun i j ↦ by
    dsimp only [e, R2]
    simp [EuclideanSpace.inner_single_left, PiLp.single_apply]
  have h00 : ⟪e0, e0⟫_ℝ = 1 := by simpa [e0] using he_inner 0 0
  have h11 : ⟪e1, e1⟫_ℝ = 1 := by simpa [e1] using he_inner 1 1
  have h01 : ⟪e0, e1⟫_ℝ = 0 := by simpa [e0, e1] using he_inner 0 1
  have h10 : ⟪e1, e0⟫_ℝ = 0 := by rw [real_inner_comm, h01]
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, h00]
    nlinarith [norm_nonneg e0]
  have he1_norm : ‖e1‖ = 1 := by
    have hsq : ‖e1‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, h11]
    nlinarith [norm_nonneg e1]
  have hΦ_norm : ‖Φ‖ = 1 := by
    have hsq : ‖Φ‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [Φ, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, h00, h11, h01, h10, mul_one, mul_zero, add_zero, zero_add]
      linear_combination hs_sq + hs_sq
    nlinarith [norm_nonneg Φ]
  have hne : ρ₁_star ≠ ρ₀_star := fun h ↦ by
    have h0 := congr_arg (fun T : R2 →ₗ[ℝ] R2 ↦ ⟪e0, T e0⟫_ℝ) h
    simp only [ρ₁_star, ρ₀_star, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      h00, h10, one_smul, zero_smul, inner_zero_right] at h0
    exact one_ne_zero h0
  have hρ₁_pos : ρ₁_star.IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (InnerProductSpace.isPositive_rankOne_self e0)
  have hρ₀_pos : ρ₀_star.IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (InnerProductSpace.isPositive_rankOne_self e1)
  have hρ₁_tr : LinearMap.trace ℝ R2 ρ₁_star = 1 := by
    rw [show ρ₁_star = (InnerProductSpace.rankOne ℝ e0 e0 : R2 →ₗ[ℝ] R2) from rfl,
      trace_rankOne_self_real_ex, he0_norm, one_pow]
  have hρ₀_tr : LinearMap.trace ℝ R2 ρ₀_star = 1 := by
    rw [show ρ₀_star = (InnerProductSpace.rankOne ℝ e1 e1 : R2 →ₗ[ℝ] R2) from rfl,
      trace_rankOne_self_real_ex, he1_norm, one_pow]
  have hPD_star : detectionRateReal ρ₁_star P_star = 1 := by
    have hmul : ρ₁_star * ρ₁_star = ρ₁_star := by
      refine LinearMap.ext fun x ↦ ?_
      simp [ρ₁_star, mul_apply_eq_comp, he0_norm]
    rw [detectionRateReal_def, show P_star = ρ₁_star from rfl, hmul, hρ₁_tr]
  have hPF_star : falseAlarmRateReal ρ₀_star P_star = 0 := by
    have hmul : ρ₁_star * ρ₀_star = 0 := by
      refine LinearMap.ext fun x ↦ ?_
      simp [ρ₁_star, ρ₀_star, mul_apply_eq_comp, h01]
    rw [falseAlarmRateReal_def, show P_star = ρ₁_star from rfl, hmul, map_zero]
  have hV_star : detectionRateReal ρ₁_star P_star - falseAlarmRateReal ρ₀_star P_star = 1 := by
    rw [hPD_star, hPF_star]
    norm_num
  have hΦ_e0 : ⟪e0, Φ⟫_ℝ = s := by
    simp only [Φ, inner_add_right, real_inner_smul_right, h00, h01, mul_one, mul_zero, add_zero]
  have hΦ_e1 : ⟪e1, Φ⟫_ℝ = s := by
    simp only [Φ, inner_add_right, real_inner_smul_right, h10, h11, mul_one, mul_zero, zero_add]
  have hinner₁ : ⟪Φ, ρ₁_star Φ⟫_ℝ = 1 / 2 := by
    have hΦe0 : ⟪Φ, e0⟫_ℝ = s := by rw [real_inner_comm, hΦ_e0]
    simp only [ρ₁_star, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      real_inner_smul_right, hΦ_e0, hΦe0]
    linear_combination hs_sq
  have hinner₀ : ⟪Φ, ρ₀_star Φ⟫_ℝ = 1 / 2 := by
    have hΦe1 : ⟪Φ, e1⟫_ℝ = s := by rw [real_inner_comm, hΦ_e1]
    simp only [ρ₀_star, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      real_inner_smul_right, hΦ_e1, hΦe1]
    linear_combination hs_sq
  have hprior : IsValidPrior (1 / 2) (1 / 2) := ⟨by norm_num, by norm_num, by norm_num⟩
  have hpos₁ : 0 < (1 / 2 : ℝ) * ⟪Φ, ρ₁_star Φ⟫_ℝ := by
    rw [hinner₁]
    norm_num
  have hqlrt_opt := isOptimalReceiverMeasurementReal_qlrtProjectorReal_linear
    hρ₁_pos hρ₀_pos (u₀₀ := -1) (u₀₁ := 1) (u₁₀ := 1) (u₁₁ := -1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hprior hpos₁
  have hτ_eq :
      linearOptimalThresholdReal (-1) 1 1 (-1) ρ₁_star ρ₀_star (1 / 2) (1 / 2) Φ = 1 := by
    rw [linearOptimalThresholdReal_def, hinner₀, hinner₁]
    norm_num
  have hqlrt_eq : qlrtProjectorReal hρ₁_pos.isSymmetric hρ₀_pos.isSymmetric 1 = P_star :=
    qlrtProjectorReal_rankOne_eq h00 h11 h01 zero_le_one
      hρ₁_pos.isSymmetric hρ₀_pos.isSymmetric
  have hopt_star :
      IsOptimalReceiverMeasurementReal (prospectWeight 1) (-1) 1 1 (-1)
        ρ₁_star ρ₀_star P_star (1 / 2) (1 / 2) Φ := by
    rw [hτ_eq, hqlrt_eq] at hqlrt_opt
    exact hqlrt_opt
  refine ⟨Φ, ρ₁_star, ρ₀_star, P_star, hΦ_norm, hne, hV_star,
    ⟨hρ₁_pos, hρ₁_tr⟩, ⟨hρ₀_pos, hρ₀_tr⟩, hopt_star, ?_⟩
  intro ρ₁ ρ₀ P hρ₁ hρ₀ hP
  have hPD : detectionRateReal ρ₁ P ≤ 1 :=
    (detectionRateReal_mem_Icc hρ₁.1 hρ₁.2 hP.2.1 hP.2.2.1).2
  have hPF : 0 ≤ falseAlarmRateReal ρ₀ P :=
    (falseAlarmRateReal_mem_Icc hρ₀.1 hρ₀.2 hP.2.1 hP.2.2.1).1
  dsimp only
  rw [hV_star]
  linarith

end RealPrisonersDilemma

section RealGaussianProspectState

private lemma isProbDensity_gaussianPDFReal_real (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsProbDensity MeasureTheory.volume (ProbabilityTheory.gaussianPDFReal μ v) :=
  ⟨Filter.Eventually.of_forall (ProbabilityTheory.gaussianPDFReal_nonneg μ v),
    ProbabilityTheory.integral_gaussianPDFReal_eq_one μ hv⟩

private lemma norm_rankOne_sub_rankOne_le_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u w : E) :
    ‖(InnerProductSpace.rankOne ℝ u u : E →L[ℝ] E) -
        (InnerProductSpace.rankOne ℝ w w : E →L[ℝ] E)‖ ≤
      (‖u‖ + ‖w‖) * ‖u - w‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg w)) (norm_nonneg (u - w))) fun x ↦ ?_
  have hsub :
      ((InnerProductSpace.rankOne ℝ u u : E →L[ℝ] E) -
          (InnerProductSpace.rankOne ℝ w w : E →L[ℝ] E)) x =
        ⟪u - w, x⟫_ℝ • u + ⟪w, x⟫_ℝ • (u - w) := by
    simp only [sub_apply, InnerProductSpace.rankOne_apply, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [hsub]
  calc
    ‖⟪u - w, x⟫_ℝ • u + ⟪w, x⟫_ℝ • (u - w)‖
        ≤ ‖⟪u - w, x⟫_ℝ • u‖ + ‖⟪w, x⟫_ℝ • (u - w)‖ := norm_add_le _ _
    _ = ‖⟪u - w, x⟫_ℝ‖ * ‖u‖ + ‖⟪w, x⟫_ℝ‖ * ‖u - w‖ := by rw [norm_smul, norm_smul]
    _ ≤ (‖u - w‖ * ‖x‖) * ‖u‖ + (‖w‖ * ‖x‖) * ‖u - w‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg u))
        (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg (u - w)))
    _ = (‖u‖ + ‖w‖) * ‖u - w‖ * ‖x‖ := by ring

private lemma continuous_rankOne_self_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Continuous (fun u : E ↦ (InnerProductSpace.rankOne ℝ u u : E →L[ℝ] E)) := by
  rw [Metric.continuous_iff]
  intro w ε hε
  let M : ℝ := 2 * ‖w‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (2 * M)), lt_min one_pos (div_pos hε (by positivity)), fun u hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have hu1 : ‖u - w‖ < 1 := lt_of_lt_of_le hu (min_le_left _ _)
  have hu2 : ‖u - w‖ < ε / (2 * M) := lt_of_lt_of_le hu (min_le_right _ _)
  have hu_bound : ‖u‖ ≤ ‖w‖ + 1 := by
    have htri := norm_le_norm_sub_add u w
    linarith
  have hle : ‖u‖ + ‖w‖ ≤ M := by
    dsimp [M]
    linarith
  have hop := norm_rankOne_sub_rankOne_le_real u w
  calc
    ‖(InnerProductSpace.rankOne ℝ u u : E →L[ℝ] E) -
        (InnerProductSpace.rankOne ℝ w w : E →L[ℝ] E)‖
        ≤ (‖u‖ + ‖w‖) * ‖u - w‖ := hop
    _ ≤ M * ‖u - w‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hu2 hM
    _ = ε / 2 := by
      have hM_ne : M ≠ 0 := hM.ne'
      field_simp [hM_ne]
    _ < ε := half_lt_self hε

private lemma continuous_prospectStateReal {H_C H_I : Type*} [NormedAddCommGroup H_C]
    [InnerProductSpace ℝ H_C] [NormedAddCommGroup H_I] [InnerProductSpace ℝ H_I]
    {K : Type*} [Fintype K] {ψ : ℝ → H_C} {φ : K → H_I} {a : ℝ → K → ℝ}
    (hψ_cont : Continuous ψ) (ha_cont : Continuous a) :
    Continuous (prospectStateReal ψ φ a) := by
  have hfun : prospectStateReal ψ φ a = fun s ↦ ∑ k, a s k • (ψ s ⊗ₜ[ℝ] φ k) :=
    funext (prospectStateReal_def ψ φ a)
  rw [hfun]
  have hk : ∀ k : K, Continuous (fun s ↦ a s k • (ψ s ⊗ₜ[ℝ] φ k)) := by
    intro k
    have ha_k : Continuous (fun s ↦ a s k) := (continuous_apply k).comp ha_cont
    have htmul : Continuous (fun s ↦ ψ s ⊗ₜ[ℝ] φ k) :=
      TensorProduct.continuous_tmul.comp (hψ_cont.prodMk continuous_const)
    exact ha_k.smul htmul
  have hsum : ∀ S : Finset K, Continuous (fun s ↦ ∑ k ∈ S, a s k • (ψ s ⊗ₜ[ℝ] φ k)) := by
    intro S
    classical
    induction S using Finset.induction with
    | empty =>
      simpa using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : H_C ⊗[ℝ] H_I)))
    | insert k S hkS ih =>
      have : (fun s ↦ ∑ j ∈ insert k S, a s j • (ψ s ⊗ₜ[ℝ] φ j)) =
          fun s ↦ a s k • (ψ s ⊗ₜ[ℝ] φ k) + ∑ j ∈ S, a s j • (ψ s ⊗ₜ[ℝ] φ j) := by
        ext s
        exact Finset.sum_insert hkS
      rw [this]
      exact (hk k).add ih
  exact hsum Finset.univ

/-- Every real Gaussian continuous-signal mixed prospect state
`integralMixedProspectStateReal MeasureTheory.volume (ProbabilityTheory.gaussianPDFReal μ v) ψ φ a`
is positive (`main.tex:365-368`, Figure 3). -/
theorem isPositive_gaussianMixedProspectStateReal
    {H_C H_I : Type*} [NormedAddCommGroup H_C] [InnerProductSpace ℝ H_C] [FiniteDimensional ℝ H_C]
    [NormedAddCommGroup H_I] [InnerProductSpace ℝ H_I] [FiniteDimensional ℝ H_I]
    {K : Type*} [Fintype K] (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (ψ : ℝ → H_C) (φ : K → H_I) (a : ℝ → K → ℝ)
    (hψ_cont : Continuous ψ) (ha_cont : Continuous a)
    (hψ : ∀ s, ‖ψ s‖ = 1) (hφ : Orthonormal ℝ φ) (ha : ∀ s, ∑ k, (a s k) ^ 2 = 1) :
    (integralMixedProspectStateReal MeasureTheory.volume
      (ProbabilityTheory.gaussianPDFReal μ v) ψ φ a).IsPositive := by
  have hcont :
      Continuous (fun s ↦
        (InnerProductSpace.rankOne ℝ (prospectStateReal ψ φ a s)
          (prospectStateReal ψ φ a s) : (H_C ⊗[ℝ] H_I) →L[ℝ] (H_C ⊗[ℝ] H_I))) :=
    continuous_rankOne_self_real.comp (continuous_prospectStateReal hψ_cont ha_cont)
  exact isPositive_integralMixedProspectStateReal
    (isProbDensity_gaussianPDFReal_real μ hv) hcont.aestronglyMeasurable hψ hφ ha

/-- Every real Gaussian continuous-signal mixed prospect state has unit trace (`main.tex:365-368`,
Figure 3). -/
theorem trace_gaussianMixedProspectStateReal_eq_one
    {H_C H_I : Type*} [NormedAddCommGroup H_C] [InnerProductSpace ℝ H_C] [FiniteDimensional ℝ H_C]
    [NormedAddCommGroup H_I] [InnerProductSpace ℝ H_I] [FiniteDimensional ℝ H_I]
    {K : Type*} [Fintype K] (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (ψ : ℝ → H_C) (φ : K → H_I) (a : ℝ → K → ℝ)
    (hψ_cont : Continuous ψ) (ha_cont : Continuous a)
    (hψ : ∀ s, ‖ψ s‖ = 1) (hφ : Orthonormal ℝ φ) (ha : ∀ s, ∑ k, (a s k) ^ 2 = 1) :
    LinearMap.trace ℝ (H_C ⊗[ℝ] H_I)
      (integralMixedProspectStateReal MeasureTheory.volume
        (ProbabilityTheory.gaussianPDFReal μ v) ψ φ a) = 1 := by
  have hcont :
      Continuous (fun s ↦
        (InnerProductSpace.rankOne ℝ (prospectStateReal ψ φ a s)
          (prospectStateReal ψ φ a s) : (H_C ⊗[ℝ] H_I) →L[ℝ] (H_C ⊗[ℝ] H_I))) :=
    continuous_rankOne_self_real.comp (continuous_prospectStateReal hψ_cont ha_cont)
  exact trace_integralMixedProspectStateReal_eq_one
    (isProbDensity_gaussianPDFReal_real μ hv) hcont.aestronglyMeasurable hψ hφ ha

/-- Non-degenerate real-Hilbert-space Gaussian continuous-signal mixed prospect witness with
$f_0 = \mathcal{N}(0, 1)$ and $f_1 = \mathcal{N}(1, 1)$ (`main.tex:365-368`, Figure 3) on
$\mathbb{R}^2 \otimes_{\mathbb{R}} \mathbb{R}^2$, yielding distinct positive unit-trace
operators $\rho_1 \ne \rho_0$. -/
theorem exists_gaussianMixedProspectStateReal_witness :
    ∃ (ψ : ℝ → EuclideanSpace ℝ (Fin 2))
      (φ : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (a : ℝ → Fin 2 → ℝ),
      Continuous ψ ∧ Continuous a ∧
      (∀ s, ‖ψ s‖ = 1) ∧ Orthonormal ℝ φ ∧ (∀ s, ∑ k, (a s k) ^ 2 = 1) ∧
      (integralMixedProspectStateReal MeasureTheory.volume
        (ProbabilityTheory.gaussianPDFReal 0 1) ψ φ a).IsPositive ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2))
        (integralMixedProspectStateReal MeasureTheory.volume
          (ProbabilityTheory.gaussianPDFReal 0 1) ψ φ a) = 1 ∧
      (integralMixedProspectStateReal MeasureTheory.volume
        (ProbabilityTheory.gaussianPDFReal 1 1) ψ φ a).IsPositive ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2))
        (integralMixedProspectStateReal MeasureTheory.volume
          (ProbabilityTheory.gaussianPDFReal 1 1) ψ φ a) = 1 ∧
      integralMixedProspectStateReal MeasureTheory.volume
          (ProbabilityTheory.gaussianPDFReal 1 1) ψ φ a ≠
        integralMixedProspectStateReal MeasureTheory.volume
          (ProbabilityTheory.gaussianPDFReal 0 1) ψ φ a := by
  let R2 := EuclideanSpace ℝ (Fin 2)
  let e : Fin 2 → R2 := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have he_inner : ∀ i j : Fin 2, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 := fun i j ↦ by
    dsimp only [e, R2]
    simp [EuclideanSpace.inner_single_left, PiLp.single_apply]
  have he_orth : Orthonormal ℝ e := orthonormal_iff_ite.mpr he_inner
  let ψ : ℝ → R2 := fun _ ↦ e 0
  let φ : Fin 2 → R2 := e
  let denom : ℝ → ℝ := fun s ↦ Real.sqrt (1 + s ^ 2)
  let a : ℝ → Fin 2 → ℝ := fun s k ↦ if k = 0 then 1 / denom s else s / denom s
  have hdenom_pos : ∀ s, 0 < denom s := fun s ↦ Real.sqrt_pos.mpr (by positivity)
  have hdenom_sq : ∀ s, denom s ^ 2 = 1 + s ^ 2 := fun s ↦ Real.sq_sqrt (by positivity)
  have hdenom_cont : Continuous denom := (continuous_const.add (continuous_pow 2)).sqrt
  have hψ_cont : Continuous ψ := continuous_const
  have ha_cont : Continuous a := by
    rw [continuous_pi_iff]
    intro k
    fin_cases k
    · have h0 : Continuous fun s : ℝ ↦ 1 / denom s :=
        continuous_const.div hdenom_cont fun s ↦ (hdenom_pos s).ne'
      simpa [a] using h0
    · have h1 : Continuous fun s : ℝ ↦ s / denom s :=
        continuous_id.div hdenom_cont fun s ↦ (hdenom_pos s).ne'
      simpa [a] using h1
  have hψ_norm : ∀ s, ‖ψ s‖ = 1 := fun _ ↦ he_orth.1 0
  have ha_norm : ∀ s, ∑ k, (a s k) ^ 2 = 1 := fun s ↦ by
    rw [Fin.sum_univ_two]
    simp only [a, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, div_pow,
      one_pow, hdenom_sq]
    have hpos : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hpos]
  let ρ₀ := integralMixedProspectStateReal MeasureTheory.volume
    (ProbabilityTheory.gaussianPDFReal 0 1) ψ φ a
  let ρ₁ := integralMixedProspectStateReal MeasureTheory.volume
    (ProbabilityTheory.gaussianPDFReal 1 1) ψ φ a
  have hρ₀_pos : ρ₀.IsPositive :=
    isPositive_gaussianMixedProspectStateReal 0 one_ne_zero ψ φ a
      hψ_cont ha_cont hψ_norm he_orth ha_norm
  have hρ₀_tr : LinearMap.trace ℝ (R2 ⊗[ℝ] R2) ρ₀ = 1 :=
    trace_gaussianMixedProspectStateReal_eq_one 0 one_ne_zero ψ φ a
      hψ_cont ha_cont hψ_norm he_orth ha_norm
  have hρ₁_pos : ρ₁.IsPositive :=
    isPositive_gaussianMixedProspectStateReal 1 one_ne_zero ψ φ a
      hψ_cont ha_cont hψ_norm he_orth ha_norm
  have hρ₁_tr : LinearMap.trace ℝ (R2 ⊗[ℝ] R2) ρ₁ = 1 :=
    trace_gaussianMixedProspectStateReal_eq_one 1 one_ne_zero ψ φ a
      hψ_cont ha_cont hψ_norm he_orth ha_norm
  let E := R2 ⊗[ℝ] R2
  let t00 : E := e 0 ⊗ₜ[ℝ] e 0
  let t01 : E := e 0 ⊗ₜ[ℝ] e 1
  let sh : ℝ := Real.sqrt (1 / 2)
  let u : E := sh • t00 + sh • t01
  let P : E →ₗ[ℝ] E := (InnerProductSpace.rankOne ℝ u u : E →ₗ[ℝ] E)
  have hsh_sq : sh ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have ht_inner : ∀ (i₁ i₂ j₁ j₂ : Fin 2),
      ⟪e i₁ ⊗ₜ[ℝ] e j₁, e i₂ ⊗ₜ[ℝ] e j₂⟫_ℝ = if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 :=
    fun i₁ i₂ j₁ j₂ ↦ by
      rw [TensorProduct.inner_tmul, he_inner, he_inner]
      split_ifs <;> simp_all
  have hdp : ∀ s : ℝ, decisionProbReal P (prospectStateReal ψ φ a s) = 1 / 2 + s / (1 + s ^ 2) := by
    intro s
    have hΦ : prospectStateReal ψ φ a s = (1 / denom s) • t00 + (s / denom s) • t01 := by
      rw [prospectStateReal_def, Fin.sum_univ_two]
      simp [ψ, φ, a, t00, t01]
    have hu_t00 : ⟪u, t00⟫_ℝ = sh := by
      simp only [u, inner_add_left, real_inner_smul_left]
      rw [ht_inner 0 0 0 0, ht_inner 0 0 1 0]
      simp
    have hu_t01 : ⟪u, t01⟫_ℝ = sh := by
      simp only [u, inner_add_left, real_inner_smul_left]
      rw [ht_inner 0 0 0 1, ht_inner 0 0 1 1]
      simp
    have hu_Φ : ⟪u, prospectStateReal ψ φ a s⟫_ℝ = sh * ((1 + s) / denom s) := by
      rw [hΦ, inner_add_right, real_inner_smul_right, real_inner_smul_right, hu_t00, hu_t01]
      ring
    have hΦ_u : ⟪prospectStateReal ψ φ a s, u⟫_ℝ = sh * ((1 + s) / denom s) := by
      rw [real_inner_comm, hu_Φ]
    rw [decisionProbReal_def]
    change ⟪prospectStateReal ψ φ a s, ⟪u, prospectStateReal ψ φ a s⟫_ℝ • u⟫_ℝ = _
    rw [real_inner_smul_right, hu_Φ, hΦ_u]
    have hpos : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
    calc
      sh * ((1 + s) / denom s) * (sh * ((1 + s) / denom s))
          = sh ^ 2 * ((1 + s) ^ 2 / denom s ^ 2) := by ring
      _ = (1 / 2) * ((1 + s) ^ 2 / (1 + s ^ 2)) := by rw [hsh_sq, hdenom_sq]
      _ = 1 / 2 + s / (1 + s ^ 2) := by field_simp [hpos]; ring
  have hcont_rank :
      Continuous (fun s ↦
        (InnerProductSpace.rankOne ℝ (prospectStateReal ψ φ a s)
          (prospectStateReal ψ φ a s) : E →L[ℝ] E)) :=
    continuous_rankOne_self_real.comp (continuous_prospectStateReal hψ_cont ha_cont)
  have hFA0 : falseAlarmRateReal ρ₀ P =
      ∫ s : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 s * (1 / 2 + s / (1 + s ^ 2)) := by
    rw [falseAlarmRateReal_integralMixedProspectStateReal
      (isProbDensity_gaussianPDFReal_real 0 one_ne_zero)
      hcont_rank.aestronglyMeasurable hψ_norm he_orth ha_norm P]
    simp_rw [hdp]
  have hFA1 : falseAlarmRateReal ρ₁ P =
      ∫ s : ℝ, ProbabilityTheory.gaussianPDFReal 1 1 s * (1 / 2 + s / (1 + s ^ 2)) := by
    rw [falseAlarmRateReal_integralMixedProspectStateReal
      (isProbDensity_gaussianPDFReal_real 1 one_ne_zero)
      hcont_rank.aestronglyMeasurable hψ_norm he_orth ha_norm P]
    simp_rw [hdp]
  let g0 : ℝ → ℝ := fun s ↦ ProbabilityTheory.gaussianPDFReal 0 1 s * (s / (1 + s ^ 2))
  let g1 : ℝ → ℝ := fun s ↦ ProbabilityTheory.gaussianPDFReal 1 1 s * (s / (1 + s ^ 2))
  have hbound : ∀ s : ℝ, |s / (1 + s ^ 2)| ≤ 1 := fun s ↦ by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + s ^ 2), div_le_one (by positivity)]
    nlinarith [sq_abs s]
  have hrat_cont : Continuous (fun s : ℝ ↦ s / (1 + s ^ 2)) :=
    continuous_id.div (continuous_const.add (continuous_pow 2)) fun s ↦ by
      have hs : (0 : ℝ) < 1 + s ^ 2 := by positivity
      exact hs.ne'
  have hg_int : ∀ μ : ℝ, MeasureTheory.Integrable
      (fun s : ℝ ↦ ProbabilityTheory.gaussianPDFReal μ 1 s * (s / (1 + s ^ 2)))
      MeasureTheory.volume := fun μ ↦ by
    refine (ProbabilityTheory.integrable_gaussianPDFReal μ 1).mono
      ((ProbabilityTheory.stronglyMeasurable_gaussianPDFReal μ 1).mul
        hrat_cont.stronglyMeasurable).aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    calc |ProbabilityTheory.gaussianPDFReal μ 1 s| * |s / (1 + s ^ 2)|
        ≤ |ProbabilityTheory.gaussianPDFReal μ 1 s| * 1 :=
          mul_le_mul_of_nonneg_left (hbound s) (abs_nonneg _)
      _ = |ProbabilityTheory.gaussianPDFReal μ 1 s| := mul_one _
  have hg0_int : MeasureTheory.Integrable g0 MeasureTheory.volume := hg_int 0
  have hg1_int : MeasureTheory.Integrable g1 MeasureTheory.volume := hg_int 1
  have hg0_odd : ∫ s : ℝ, g0 s = 0 := by
    have hneg : ∀ s : ℝ, g0 (-s) = -g0 s := fun s ↦ by
      simp only [g0, ProbabilityTheory.gaussianPDFReal, sub_zero, neg_sq]; ring
    have hself := MeasureTheory.integral_neg_eq_self g0 MeasureTheory.volume
    have hneg_int : ∫ s : ℝ, g0 (-s) = -∫ s : ℝ, g0 s := by
      simp_rw [hneg]; exact MeasureTheory.integral_neg g0
    linarith
  have hg1_pos : 0 < ∫ s : ℝ, g1 s := by
    have hself := MeasureTheory.integral_neg_eq_self g1 MeasureTheory.volume
    have hsum_int := hg1_int.add hg1_int.comp_neg
    have hsum_eq : ∀ s : ℝ, g1 s + g1 (-s) =
        (ProbabilityTheory.gaussianPDFReal 1 1 s - ProbabilityTheory.gaussianPDFReal 1 1 (-s)) *
          (s / (1 + s ^ 2)) := fun s ↦ by simp only [g1, neg_sq]; ring
    have hnonneg : ∀ s : ℝ, 0 ≤ g1 s + g1 (-s) := fun s ↦ by
      rw [hsum_eq s]
      rcases lt_trichotomy s 0 with hs | rfl | hs
      · have hexp : ProbabilityTheory.gaussianPDFReal 1 1 s <
            ProbabilityTheory.gaussianPDFReal 1 1 (-s) := by
          simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one]
          exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) (by positivity)
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hexp.le)
          (div_neg_of_neg_of_pos hs (by positivity)).le
      · simp
      · have hexp : ProbabilityTheory.gaussianPDFReal 1 1 (-s) <
            ProbabilityTheory.gaussianPDFReal 1 1 s := by
          simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one]
          exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) (by positivity)
        exact mul_nonneg (sub_nonneg.mpr hexp.le) (div_pos hs (by positivity)).le
    have hcont_sum : Continuous (fun s : ℝ ↦ g1 s + g1 (-s)) := by
      have hpdf1_cont : Continuous (ProbabilityTheory.gaussianPDFReal 1 1) := by
        rw [ProbabilityTheory.gaussianPDFReal_def]; fun_prop
      exact (hpdf1_cont.mul hrat_cont).add ((hpdf1_cont.mul hrat_cont).comp continuous_neg)
    have hpos1 : 0 < g1 1 + g1 (-1) := by
      rw [hsum_eq 1]
      have hexp : ProbabilityTheory.gaussianPDFReal 1 1 (-1) <
          ProbabilityTheory.gaussianPDFReal 1 1 1 := by
        simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one]
        exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) (by positivity)
      exact mul_pos (sub_pos.mpr hexp) (by norm_num : (0 : ℝ) < 1 / (1 + 1 ^ 2))
    have hpos_int : 0 < ∫ s : ℝ, (g1 s + g1 (-s)) :=
      (MeasureTheory.integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall hnonneg) hsum_int).mpr
        ((isOpen_ne.preimage hcont_sum).measure_pos MeasureTheory.volume ⟨1, hpos1.ne'⟩)
    have hint_sum : ∫ s : ℝ, (g1 s + g1 (-s)) = 2 * ∫ s : ℝ, g1 s := by
      rw [MeasureTheory.integral_add hg1_int hg1_int.comp_neg, hself]; ring
    linarith
  have hFA0_val : falseAlarmRateReal ρ₀ P = 1 / 2 := by
    have hhalf := (ProbabilityTheory.integrable_gaussianPDFReal 0 1).mul_const (1 / 2)
    have hsplit : (fun s : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 s * (1 / 2 + s / (1 + s ^ 2)))
        = fun s ↦ ProbabilityTheory.gaussianPDFReal 0 1 s * (1 / 2) + g0 s := funext fun s ↦ by
      dsimp [g0]; ring
    rw [hFA0, hsplit, MeasureTheory.integral_add hhalf hg0_int, hg0_odd, add_zero,
      MeasureTheory.integral_mul_const,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero, one_mul]
  have hFA1_gt : 1 / 2 < falseAlarmRateReal ρ₁ P := by
    have hhalf := (ProbabilityTheory.integrable_gaussianPDFReal 1 1).mul_const (1 / 2)
    have hsplit : (fun s : ℝ ↦ ProbabilityTheory.gaussianPDFReal 1 1 s * (1 / 2 + s / (1 + s ^ 2)))
        = fun s ↦ ProbabilityTheory.gaussianPDFReal 1 1 s * (1 / 2) + g1 s := funext fun s ↦ by
      dsimp [g1]; ring
    rw [hFA1, hsplit, MeasureTheory.integral_add hhalf hg1_int, MeasureTheory.integral_mul_const,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one 1 one_ne_zero, one_mul]
    linarith
  refine ⟨ψ, φ, a, hψ_cont, ha_cont, hψ_norm, he_orth, ha_norm, hρ₀_pos, hρ₀_tr,
    hρ₁_pos, hρ₁_tr, fun heq ↦ ?_⟩
  change ρ₁ = ρ₀ at heq; rw [heq] at hFA1_gt; linarith

end RealGaussianProspectState

section RealQutritCounterexample

private abbrev Qutrit3Real := EuclideanSpace ℝ (Fin 3)

private noncomputable def e3Real (i : Fin 3) : Qutrit3Real :=
  EuclideanSpace.single i (1 : ℝ)

private lemma inner_e3Real (i j : Fin 3) : ⟪e3Real i, e3Real j⟫_ℝ = if i = j then 1 else 0 := by
  simp [e3Real, EuclideanSpace.inner_single_left, PiLp.single_apply]

private lemma norm_e3Real (i : Fin 3) : ‖e3Real i‖ = 1 := by
  have h : ‖e3Real i‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_e3Real]; simp
  nlinarith [norm_nonneg (e3Real i)]

private lemma qutrit3Real_eq_sum (x : Qutrit3Real) :
    x = x 0 • e3Real 0 + x 1 • e3Real 1 + x 2 • e3Real 2 := by
  ext j; fin_cases j <;> simp [e3Real]

private lemma eq_of_apply_e3Real {S T : Qutrit3Real →ₗ[ℝ] Qutrit3Real}
    (h0 : S (e3Real 0) = T (e3Real 0)) (h1 : S (e3Real 1) = T (e3Real 1))
    (h2 : S (e3Real 2) = T (e3Real 2)) : S = T := by
  refine LinearMap.ext fun x ↦ ?_
  rw [qutrit3Real_eq_sum x]; simp only [map_add, map_smul, h0, h1, h2]

private noncomputable def rankOne3Real (v : Qutrit3Real) : Qutrit3Real →ₗ[ℝ] Qutrit3Real :=
  (InnerProductSpace.rankOne ℝ v v : Qutrit3Real →ₗ[ℝ] Qutrit3Real)

private lemma rankOne3Real_apply (v x : Qutrit3Real) : rankOne3Real v x = ⟪v, x⟫_ℝ • v := rfl

private lemma isPositive_rankOne3Real (v : Qutrit3Real) : (rankOne3Real v).IsPositive :=
  (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
    (InnerProductSpace.isPositive_rankOne_self v)

private lemma isPositive_smul_rankOne3Real {c : ℝ} (hc : 0 ≤ c) (v : Qutrit3Real) :
    (c • rankOne3Real v).IsPositive := by
  have hr := isPositive_rankOne3Real v
  refine (LinearMap.isPositive_iff _).mpr ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
      hr.isSymmetric x y]
  · simp only [LinearMap.smul_apply, real_inner_smul_left]
    exact mul_nonneg hc (hr.inner_nonneg_left x)

private lemma isPositive_add3Real {A B : Qutrit3Real →ₗ[ℝ] Qutrit3Real}
    (hA : A.IsPositive) (hB : B.IsPositive) : (A + B).IsPositive := by
  refine (LinearMap.isPositive_iff _).mpr ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp only [LinearMap.add_apply, inner_add_left, inner_add_right,
      hA.isSymmetric x y, hB.isSymmetric x y]
  · simp only [LinearMap.add_apply, inner_add_left]
    exact add_nonneg (hA.inner_nonneg_left x) (hB.inner_nonneg_left x)

private noncomputable def diagOp3Real (a₀ a₁ a₂ : ℝ) : Qutrit3Real →ₗ[ℝ] Qutrit3Real :=
  a₀ • rankOne3Real (e3Real 0) + a₁ • rankOne3Real (e3Real 1) + a₂ • rankOne3Real (e3Real 2)

private lemma diagOp3Real_apply_e3 (a₀ a₁ a₂ : ℝ) (i : Fin 3) :
    diagOp3Real a₀ a₁ a₂ (e3Real i) =
      (if i = 0 then a₀ else if i = 1 then a₁ else a₂) • e3Real i := by
  fin_cases i <;>
    simp [diagOp3Real, rankOne3Real_apply, inner_e3Real, norm_e3Real,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private lemma isPositive_diagOp3Real {a₀ a₁ a₂ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) :
    (diagOp3Real a₀ a₁ a₂).IsPositive :=
  isPositive_add3Real (isPositive_add3Real (isPositive_smul_rankOne3Real ha₀ (e3Real 0))
    (isPositive_smul_rankOne3Real ha₁ (e3Real 1))) (isPositive_smul_rankOne3Real ha₂ (e3Real 2))

private lemma trace_diagOp3Real (a₀ a₁ a₂ : ℝ) :
    LinearMap.trace ℝ Qutrit3Real (diagOp3Real a₀ a₁ a₂) = a₀ + a₁ + a₂ := by
  simp only [diagOp3Real, map_add, map_smul, rankOne3Real,
    trace_rankOne_self_real_ex, norm_e3Real, one_pow, smul_eq_mul, mul_one]

private lemma ker_diagOp3Real_eq_bot {a₀ a₁ a₂ : ℝ} (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0)
    (ha₂ : a₂ ≠ 0) :
    LinearMap.ker (diagOp3Real a₀ a₁ a₂) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have hcoord : ∀ i : Fin 3, x i = 0 := by
    intro i
    have hip : ⟪e3Real i, diagOp3Real a₀ a₁ a₂ x⟫_ℝ = 0 := by rw [hx, inner_zero_right]
    simp only [diagOp3Real, LinearMap.add_apply, LinearMap.smul_apply, rankOne3Real_apply,
      inner_add_right, real_inner_smul_right] at hip
    have hinner : ∀ j : Fin 3, ⟪e3Real j, x⟫_ℝ = x j := fun j ↦ by
      simp [e3Real, EuclideanSpace.inner_single_left]
    rw [inner_e3Real i 0, inner_e3Real i 1, inner_e3Real i 2, hinner 0, hinner 1,
      hinner 2] at hip
    fin_cases i <;> simp at hip
    · exact hip.resolve_left ha₀
    · exact hip.resolve_left ha₁
    · exact hip.resolve_left ha₂
  ext j; exact hcoord j

private lemma likelihoodDiffReal_diagOp3 (a₀ a₁ a₂ b₀ b₁ b₂ τ : ℝ) :
    likelihoodDiffReal (diagOp3Real a₀ a₁ a₂) (diagOp3Real b₀ b₁ b₂) τ =
      diagOp3Real (a₀ - τ * b₀) (a₁ - τ * b₁) (a₂ - τ * b₂) := by
  refine eq_of_apply_e3Real ?_ ?_ ?_ <;>
    · rw [likelihoodDiffReal_def, LinearMap.sub_apply, LinearMap.smul_apply]
      simp only [diagOp3Real_apply_e3, Fin.isValue, ite_true, show (1 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false,
        smul_smul, ← sub_smul]

private lemma diagOp3Real_mul_diagOp3Real (c₀ c₁ c₂ b₀ b₁ b₂ : ℝ) :
    diagOp3Real c₀ c₁ c₂ * diagOp3Real b₀ b₁ b₂ = diagOp3Real (c₀ * b₀) (c₁ * b₁) (c₂ * b₂) := by
  refine eq_of_apply_e3Real ?_ ?_ ?_ <;>
    · simp only [mul_apply_eq_comp, diagOp3Real_apply_e3, Fin.isValue, ite_true,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, ite_false, map_smul, smul_smul]
      congr 1; ring

private lemma falseAlarmRateReal_diagOp3 (b₀ b₁ b₂ c₀ c₁ c₂ : ℝ) :
    falseAlarmRateReal (diagOp3Real b₀ b₁ b₂) (diagOp3Real c₀ c₁ c₂) =
      c₀ * b₀ + c₁ * b₁ + c₂ * b₂ := by
  rw [falseAlarmRateReal_def, diagOp3Real_mul_diagOp3Real, trace_diagOp3Real]

private lemma detectionRateReal_diagOp3 (a₀ a₁ a₂ c₀ c₁ c₂ : ℝ) :
    detectionRateReal (diagOp3Real a₀ a₁ a₂) (diagOp3Real c₀ c₁ c₂) =
      c₀ * a₀ + c₁ * a₁ + c₂ * a₂ := by
  rw [detectionRateReal_def, ← falseAlarmRateReal_def]
  exact falseAlarmRateReal_diagOp3 a₀ a₁ a₂ c₀ c₁ c₂

private lemma qlrtProjectorReal_eq_diag3 {ρ₁ ρ₀ : Qutrit3Real →ₗ[ℝ] Qutrit3Real}
    (hρ₁ : ρ₁.IsSymmetric) (hρ₀ : ρ₀.IsSymmetric) {τ d₀ d₁ d₂ : ℝ}
    (hD_eq : likelihoodDiffReal ρ₁ ρ₀ τ = diagOp3Real d₀ d₁ d₂) :
    qlrtProjectorReal hρ₁ hρ₀ τ =
      diagOp3Real (if 0 < d₀ then 1 else 0) (if 0 < d₁ then 1 else 0)
        (if 0 < d₂ then 1 else 0) := by
  set hD := isSymmetric_likelihoodDiffReal hρ₁ hρ₀ τ
  set b := hD.eigenvectorBasis rfl
  set η := hD.eigenvalues rfl
  let d : Fin 3 → ℝ := ![d₀, d₁, d₂]
  have hT_e3 : ∀ j : Fin 3, likelihoodDiffReal ρ₁ ρ₀ τ (e3Real j) = d j • e3Real j := by
    intro j
    rw [hD_eq, diagOp3Real_apply_e3]
    fin_cases j <;> simp [d]
  have h_eigen_eq : ∀ (i : Fin (Module.finrank ℝ Qutrit3Real)) (j : Fin 3),
      ⟪b i, e3Real j⟫_ℝ ≠ 0 → η i = d j := by
    intro i j hij
    have hlhs : ⟪likelihoodDiffReal ρ₁ ρ₀ τ (b i), e3Real j⟫_ℝ = η i * ⟪b i, e3Real j⟫_ℝ := by
      dsimp only [b, η]
      rw [hD.apply_eigenvectorBasis rfl i, real_inner_smul_left]; rfl
    have hrhs : ⟪likelihoodDiffReal ρ₁ ρ₀ τ (b i), e3Real j⟫_ℝ = d j * ⟪b i, e3Real j⟫_ℝ := by
      rw [hD (b i) (e3Real j), hT_e3 j, real_inner_smul_right]
    have hdiff0 : (η i - d j) * ⟪b i, e3Real j⟫_ℝ = 0 := by
      rw [sub_mul, ← hlhs, ← hrhs, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_right hij)
  have h_pos : ∀ j : Fin 3, 0 < d j → qlrtProjectorReal hρ₁ hρ₀ τ (e3Real j) = e3Real j := by
    intro j hdj
    rw [qlrtProjectorReal_def, ContinuousLinearMap.coe_coe, Submodule.starProjection_eq_self_iff,
      qlrtSubspaceReal_def, hD.mem_positiveSpectralSubspace_iff rfl]
    intro i hi
    have hrep : b.repr (e3Real j) i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hij : ⟪b i, e3Real j⟫_ℝ ≠ 0 := by rwa [← b.repr_apply_apply]
    change 0 < η i
    rw [h_eigen_eq i j hij]
    exact hdj
  have h_nonpos : ∀ j : Fin 3, d j ≤ 0 → qlrtProjectorReal hρ₁ hρ₀ τ (e3Real j) = 0 := by
    intro j hdj
    rw [qlrtProjectorReal_def, ContinuousLinearMap.coe_coe,
      Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal']
    intro u hu
    rw [qlrtSubspaceReal_def, hD.mem_positiveSpectralSubspace_iff rfl] at hu
    rw [← b.sum_repr u, inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [real_inner_smul_right]
    by_cases hri : b.repr u i = 0
    · simp [hri]
    · have hmem : i ∈ (b.toBasis.repr u).support := Finsupp.mem_support_iff.mpr hri
      have hηpos : 0 < η i := hu i hmem
      have hij : ⟪b i, e3Real j⟫_ℝ = 0 := by
        by_contra hne
        have heq := h_eigen_eq i j hne
        linarith
      have hij' : ⟪e3Real j, b i⟫_ℝ = 0 := by rw [real_inner_comm, hij]
      simp [hij']
  refine eq_of_apply_e3Real ?_ ?_ ?_
  · rw [diagOp3Real_apply_e3]
    simp only [Fin.isValue, ite_true]
    by_cases h0 : 0 < d₀
    · simp [h0, h_pos 0 (by simpa [d] using h0)]
    · simp [h0, h_nonpos 0 (by simpa [d] using le_of_not_gt h0)]
  · rw [diagOp3Real_apply_e3]
    simp only [Fin.isValue, show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
    by_cases h1 : 0 < d₁
    · simp [h1, h_pos 1 (by simpa [d] using h1)]
    · simp [h1, h_nonpos 1 (by simpa [d] using le_of_not_gt h1)]
  · rw [diagOp3Real_apply_e3]
    simp only [Fin.isValue, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ite_false]
    by_cases h2 : 0 < d₂
    · simp [h2, h_pos 2 (by simpa [d] using h2)]
    · simp [h2, h_nonpos 2 (by simpa [d] using le_of_not_gt h2)]

private noncomputable def ρ₁_exReal : Qutrit3Real →ₗ[ℝ] Qutrit3Real :=
  diagOp3Real (2 / 100) (97 / 100) (1 / 100)

private noncomputable def ρ₀_exReal : Qutrit3Real →ₗ[ℝ] Qutrit3Real :=
  diagOp3Real (1 / 100) (97 / 100) (2 / 100)

private lemma hρ₁_exReal_pos : ρ₁_exReal.IsPositive :=
  isPositive_diagOp3Real (by norm_num) (by norm_num) (by norm_num)

private lemma hρ₀_exReal_pos : ρ₀_exReal.IsPositive :=
  isPositive_diagOp3Real (by norm_num) (by norm_num) (by norm_num)

private lemma hρ₁_exReal_tr : LinearMap.trace ℝ Qutrit3Real ρ₁_exReal = 1 := by
  rw [ρ₁_exReal, trace_diagOp3Real]; norm_num

private lemma hρ₀_exReal_tr : LinearMap.trace ℝ Qutrit3Real ρ₀_exReal = 1 := by
  rw [ρ₀_exReal, trace_diagOp3Real]; norm_num

private lemma hρ_exReal_ne : ρ₁_exReal ≠ ρ₀_exReal := by
  intro heq
  have hip : ⟪e3Real 0, ρ₁_exReal (e3Real 0)⟫_ℝ = ⟪e3Real 0, ρ₀_exReal (e3Real 0)⟫_ℝ := by rw [heq]
  simp only [ρ₁_exReal, ρ₀_exReal, diagOp3Real_apply_e3, Fin.isValue, ite_true,
    real_inner_smul_right, inner_e3Real, mul_one] at hip
  norm_num at hip

private lemma hρ₁_exReal_ker : LinearMap.ker ρ₁_exReal = ⊥ :=
  ker_diagOp3Real_eq_bot (by norm_num) (by norm_num) (by norm_num)

private lemma hρ₀_exReal_ker : LinearMap.ker ρ₀_exReal = ⊥ :=
  ker_diagOp3Real_eq_bot (by norm_num) (by norm_num) (by norm_num)

private lemma hΦ_exReal_inner₀ : ⟪e3Real 1, ρ₀_exReal (e3Real 1)⟫_ℝ = 97 / 100 := by
  simp only [ρ₀_exReal, diagOp3Real_apply_e3, Fin.isValue, show (1 : Fin 3) ≠ 0 by decide,
    ite_false, ite_true, real_inner_smul_right, inner_e3Real, mul_one]

private lemma hΦ_exReal_inner₁ : ⟪e3Real 1, ρ₁_exReal (e3Real 1)⟫_ℝ = 97 / 100 := by
  simp only [ρ₁_exReal, diagOp3Real_apply_e3, Fin.isValue, show (1 : Fin 3) ≠ 0 by decide,
    ite_false, ite_true, real_inner_smul_right, inner_e3Real, mul_one]

private lemma hΦ_exReal_den :
    0 < (1 / 2 : ℝ) * ⟪e3Real 1, ρ₀_exReal (e3Real 1)⟫_ℝ +
      (1 / 2 : ℝ) * ⟪e3Real 1, ρ₁_exReal (e3Real 1)⟫_ℝ := by
  rw [hΦ_exReal_inner₀, hΦ_exReal_inner₁]; norm_num

private lemma hpost₀_exReal :
    posteriorNormalReal ρ₀_exReal ρ₁_exReal (1 / 2) (1 / 2) (e3Real 1) = 1 / 2 := by
  rw [posteriorNormalReal_def, hΦ_exReal_inner₀, hΦ_exReal_inner₁]; norm_num

private lemma hpost₁_exReal :
    posteriorAbnormalReal ρ₀_exReal ρ₁_exReal (1 / 2) (1 / 2) (e3Real 1) = 1 / 2 := by
  rw [posteriorAbnormalReal_def, hΦ_exReal_inner₀, hΦ_exReal_inner₁]; norm_num

private lemma qlrt_exReal_rates (τ : ℝ) :
    let P_star := qlrtProjectorReal hρ₁_exReal_pos.isSymmetric hρ₀_exReal_pos.isSymmetric τ
    (falseAlarmRateReal ρ₀_exReal P_star = 1 ∧ detectionRateReal ρ₁_exReal P_star = 1) ∨
    (falseAlarmRateReal ρ₀_exReal P_star = 98 / 100 ∧
      detectionRateReal ρ₁_exReal P_star = 99 / 100) ∨
    (falseAlarmRateReal ρ₀_exReal P_star = 1 / 100 ∧
      detectionRateReal ρ₁_exReal P_star = 2 / 100) ∨
    (falseAlarmRateReal ρ₀_exReal P_star = 0 ∧ detectionRateReal ρ₁_exReal P_star = 0) := by
  intro P_star
  have hD_eq : likelihoodDiffReal ρ₁_exReal ρ₀_exReal τ =
      diagOp3Real (2 / 100 - τ * (1 / 100)) (97 / 100 - τ * (97 / 100))
        (1 / 100 - τ * (2 / 100)) :=
    likelihoodDiffReal_diagOp3 _ _ _ _ _ _ τ
  have hP_eq : P_star =
      diagOp3Real (if 0 < 2 / 100 - τ * (1 / 100) then 1 else 0)
        (if 0 < 97 / 100 - τ * (97 / 100) then 1 else 0)
        (if 0 < 1 / 100 - τ * (2 / 100) then 1 else 0) :=
    qlrtProjectorReal_eq_diag3 hρ₁_exReal_pos.isSymmetric hρ₀_exReal_pos.isSymmetric hD_eq
  by_cases h1 : τ < 1 / 2
  · left
    simp only [show 0 < 2 / 100 - τ * (1 / 100) by linarith,
      show 0 < 97 / 100 - τ * (97 / 100) by linarith,
      show 0 < 1 / 100 - τ * (2 / 100) by linarith, ↓reduceIte] at hP_eq
    rw [hP_eq]
    exact ⟨by rw [ρ₀_exReal, falseAlarmRateReal_diagOp3]; norm_num,
      by rw [ρ₁_exReal, detectionRateReal_diagOp3]; norm_num⟩
  · push Not at h1
    by_cases h2 : τ < 1
    · right; left
      simp only [show 0 < 2 / 100 - τ * (1 / 100) by linarith,
        show 0 < 97 / 100 - τ * (97 / 100) by linarith,
        show ¬(0 < 1 / 100 - τ * (2 / 100)) by linarith, ↓reduceIte] at hP_eq
      rw [hP_eq]
      exact ⟨by rw [ρ₀_exReal, falseAlarmRateReal_diagOp3]; norm_num,
        by rw [ρ₁_exReal, detectionRateReal_diagOp3]; norm_num⟩
    · push Not at h2
      by_cases h3 : τ < 2
      · right; right; left
        simp only [show 0 < 2 / 100 - τ * (1 / 100) by linarith,
          show ¬(0 < 97 / 100 - τ * (97 / 100)) by linarith,
          show ¬(0 < 1 / 100 - τ * (2 / 100)) by linarith, ↓reduceIte] at hP_eq
        rw [hP_eq]
        exact ⟨by rw [ρ₀_exReal, falseAlarmRateReal_diagOp3]; norm_num,
          by rw [ρ₁_exReal, detectionRateReal_diagOp3]; norm_num⟩
      · push Not at h3
        right; right; right
        simp only [show ¬(0 < 2 / 100 - τ * (1 / 100)) by linarith,
          show ¬(0 < 97 / 100 - τ * (97 / 100)) by linarith,
          show ¬(0 < 1 / 100 - τ * (2 / 100)) by linarith, ↓reduceIte] at hP_eq
        rw [hP_eq]
        exact ⟨by rw [ρ₀_exReal, falseAlarmRateReal_diagOp3]; norm_num,
          by rw [ρ₁_exReal, detectionRateReal_diagOp3]; norm_num⟩

private noncomputable def v_exReal : Qutrit3Real :=
  Real.sqrt (1 / 2) • e3Real 1 + Real.sqrt (1 / 2) • e3Real 2

private noncomputable def P'_exReal : Qutrit3Real →ₗ[ℝ] Qutrit3Real := rankOne3Real v_exReal

private lemma inner_v_exReal_linComb (c₁ c₂ : ℝ) :
    ⟪v_exReal, c₁ • e3Real 1 + c₂ • e3Real 2⟫_ℝ = Real.sqrt (1 / 2) * (c₁ + c₂) := by
  simp only [v_exReal, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_e3Real, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  ring

private lemma hv_exReal_inner : ⟪v_exReal, v_exReal⟫_ℝ = 1 := by
  have hsq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hv : v_exReal = Real.sqrt (1 / 2) • e3Real 1 + Real.sqrt (1 / 2) • e3Real 2 := rfl
  calc ⟪v_exReal, v_exReal⟫_ℝ
      = ⟪v_exReal, Real.sqrt (1 / 2) • e3Real 1 + Real.sqrt (1 / 2) • e3Real 2⟫_ℝ := by
          conv_rhs => rw [← hv]
    _ = Real.sqrt (1 / 2) * (Real.sqrt (1 / 2) + Real.sqrt (1 / 2)) :=
          inner_v_exReal_linComb _ _
    _ = 1 := by linear_combination hsq + hsq

private lemma hP'_exReal_proj : IsStarProjection P'_exReal := by
  rw [LinearMap.isStarProjection_iff_isSymmetricProjection]
  refine ⟨?_, (isPositive_rankOne3Real v_exReal).isSymmetric⟩
  ext x
  simp only [P'_exReal, mul_apply_eq_comp, rankOne3Real_apply, real_inner_smul_right,
    hv_exReal_inner, mul_one]

private lemma trace_mul_rankOne_self_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) (u : E) :
    LinearMap.trace ℝ E (A * (InnerProductSpace.rankOne ℝ u u : E →ₗ[ℝ] E)) = ⟪u, A u⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [mul_apply_eq_comp, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
    map_smul, real_inner_smul_right]
  have hsum : ∑ i, ⟪u, b i⟫_ℝ * ⟪b i, A u⟫_ℝ = ⟪∑ i, ⟪b i, u⟫_ℝ • b i, A u⟫_ℝ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm u (b i)]
  rw [hsum, b.sum_repr' u]

private lemma hP'_exReal_falseAlarm : falseAlarmRateReal ρ₀_exReal P'_exReal = 99 / 200 := by
  have hsq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  rw [falseAlarmRateReal_def, LinearMap.trace_mul_comm]
  dsimp [P'_exReal, rankOne3Real]
  rw [trace_mul_rankOne_self_real]
  have happly : ρ₀_exReal v_exReal =
      (Real.sqrt (1 / 2) * (97 / 100)) • e3Real 1 +
        (Real.sqrt (1 / 2) * (2 / 100)) • e3Real 2 := by
    simp only [v_exReal, map_add, map_smul, ρ₀_exReal, diagOp3Real_apply_e3, Fin.isValue,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ite_false, ite_true, smul_smul]
  rw [happly, inner_v_exReal_linComb]
  linear_combination (99 / 100) * hsq

private lemma hP'_exReal_detection : detectionRateReal ρ₁_exReal P'_exReal = 98 / 200 := by
  have hsq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  rw [detectionRateReal_def, LinearMap.trace_mul_comm]
  dsimp [P'_exReal, rankOne3Real]
  rw [trace_mul_rankOne_self_real]
  have happly : ρ₁_exReal v_exReal =
      (Real.sqrt (1 / 2) * (97 / 100)) • e3Real 1 +
        (Real.sqrt (1 / 2) * (1 / 100)) • e3Real 2 := by
    simp only [v_exReal, map_add, map_smul, ρ₁_exReal, diagOp3Real_apply_e3, Fin.isValue,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ite_false, ite_true, smul_smul]
  rw [happly, inner_v_exReal_linComb]
  linear_combination (98 / 100) * hsq

private lemma hqlrt_exReal_pessimistic_gt (τ : ℝ) :
    (-39 / 5 : ℝ) <
      humanWeightedRiskReal (prospectWeight (1 / 2)) (-10) 1 1 (-10) ρ₁_exReal ρ₀_exReal
        (qlrtProjectorReal hρ₁_exReal_pos.isSymmetric hρ₀_exReal_pos.isSymmetric τ)
        (1 / 2) (1 / 2) (e3Real 1) := by
  have hsqrt_half : Real.sqrt (1 / 2) < 3 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt_99 : Real.sqrt (99 / 200) < 3 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt_98 : Real.sqrt (98 / 200) = 7 / 10 := by
    rw [show (98 / 200 : ℝ) = (7 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_2 : Real.sqrt (2 / 200) = 1 / 10 := by
    rw [show (2 / 200 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_1_pos : 0 ≤ Real.sqrt (1 / 200) := Real.sqrt_nonneg _
  rcases qlrt_exReal_rates τ with ⟨hPF, hPD⟩ | ⟨hPF, hPD⟩ | ⟨hPF, hPD⟩ | ⟨hPF, hPD⟩
  · simp only [humanWeightedRiskReal_def, hpost₀_exReal, hpost₁_exReal, hPF, hPD,
      prospectWeight_def]
    have hs0 : ((1 / 2 : ℝ) * (1 - 1)) ^ (1 / 2 : ℝ) = 0 := by norm_num
    have hs1 : ((1 / 2 : ℝ) * 1) ^ (1 / 2 : ℝ) = Real.sqrt (1 / 2) := by
      rw [mul_one, ← Real.sqrt_eq_rpow]
    rw [hs0, hs1]; linarith
  · simp only [humanWeightedRiskReal_def, hpost₀_exReal, hpost₁_exReal, hPF, hPD,
      prospectWeight_def]
    rw [show (1 / 2 : ℝ) * (98 / 100) = 98 / 200 by norm_num,
      show (1 / 2 : ℝ) * (99 / 100) = 99 / 200 by norm_num,
      show (1 / 2 : ℝ) * (1 - 98 / 100) = 2 / 200 by norm_num,
      show (1 / 2 : ℝ) * (1 - 99 / 100) = 1 / 200 by norm_num]
    simp only [← Real.sqrt_eq_rpow, hsqrt_98, hsqrt_2]; linarith
  · simp only [humanWeightedRiskReal_def, hpost₀_exReal, hpost₁_exReal, hPF, hPD,
      prospectWeight_def]
    rw [show (1 / 2 : ℝ) * (1 / 100) = 1 / 200 by norm_num,
      show (1 / 2 : ℝ) * (2 / 100) = 2 / 200 by norm_num,
      show (1 / 2 : ℝ) * (1 - 1 / 100) = 99 / 200 by norm_num,
      show (1 / 2 : ℝ) * (1 - 2 / 100) = 98 / 200 by norm_num]
    simp only [← Real.sqrt_eq_rpow, hsqrt_98, hsqrt_2]; linarith
  · simp only [humanWeightedRiskReal_def, hpost₀_exReal, hpost₁_exReal, hPF, hPD,
      prospectWeight_def]
    have hs0 : ((1 / 2 : ℝ) * 0) ^ (1 / 2 : ℝ) = 0 := by norm_num
    have hs1 : ((1 / 2 : ℝ) * (1 - 0)) ^ (1 / 2 : ℝ) = Real.sqrt (1 / 2) := by
      rw [sub_zero, mul_one, ← Real.sqrt_eq_rpow]
    rw [hs0, hs1]; linarith

private lemma hP'_exReal_pessimistic_lt :
    humanWeightedRiskReal (prospectWeight (1 / 2)) (-10) 1 1 (-10) ρ₁_exReal ρ₀_exReal P'_exReal
      (1 / 2) (1 / 2) (e3Real 1) < -169 / 20 := by
  have hsqrt_99 : Real.sqrt (99 / 400) < 1 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt_102 : Real.sqrt (102 / 400) < 11 / 20 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt_98 : (9 / 20 : ℝ) < Real.sqrt (98 / 400) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_101 : (1 / 2 : ℝ) < Real.sqrt (101 / 400) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  simp only [humanWeightedRiskReal_def, hpost₀_exReal, hpost₁_exReal,
    hP'_exReal_falseAlarm, hP'_exReal_detection, prospectWeight_def]
  rw [show (1 / 2 : ℝ) * (99 / 200) = 99 / 400 by norm_num,
    show (1 / 2 : ℝ) * (98 / 200) = 98 / 400 by norm_num,
    show (1 / 2 : ℝ) * (1 - 99 / 200) = 101 / 400 by norm_num,
    show (1 / 2 : ℝ) * (1 - 98 / 200) = 102 / 400 by norm_num]
  simp only [← Real.sqrt_eq_rpow]; linarith

/-- Non-degenerate $\mathbb{R}^3$ counterexample refuting unguarded Proposition 1 over real Hilbert
spaces (`main.tex:176, 288-314`). -/
theorem strict_qlrt_not_globally_optimal_counterexample_real :
    ∃ (ρ₁ ρ₀ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (Φ : EuclideanSpace ℝ (Fin 3))
      (hρ₁ : ρ₁.IsPositive) (hρ₀ : ρ₀.IsPositive),
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) ρ₁ = 1 ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) ρ₀ = 1 ∧
      ρ₁ ≠ ρ₀ ∧ LinearMap.ker ρ₁ = ⊥ ∧ LinearMap.ker ρ₀ = ⊥ ∧ ‖Φ‖ = 1 ∧
      IsValidPrior (1 / 2) (1 / 2) ∧
      0 < (1 / 2 : ℝ) * ⟪Φ, ρ₀ Φ⟫_ℝ + (1 / 2 : ℝ) * ⟪Φ, ρ₁ Φ⟫_ℝ ∧
      (∀ τ : ℝ, 0 ≤ τ →
        (-39 / 5 : ℝ) <
          humanWeightedRiskReal (prospectWeight (1 / 2)) (-10) 1 1 (-10) ρ₁ ρ₀
            (qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric τ)
            (1 / 2) (1 / 2) Φ) ∧
      ∃ P' : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
        IsStarProjection P' ∧
        humanWeightedRiskReal (prospectWeight (1 / 2)) (-10) 1 1 (-10) ρ₁ ρ₀ P'
          (1 / 2) (1 / 2) Φ < -169 / 20 ∧
        ∀ τ : ℝ, 0 ≤ τ →
          humanWeightedRiskReal (prospectWeight (1 / 2)) (-10) 1 1 (-10) ρ₁ ρ₀ P'
            (1 / 2) (1 / 2) Φ <
          humanWeightedRiskReal (prospectWeight (1 / 2)) (-10) 1 1 (-10) ρ₁ ρ₀
            (qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric τ)
            (1 / 2) (1 / 2) Φ := by
  refine ⟨ρ₁_exReal, ρ₀_exReal, e3Real 1, hρ₁_exReal_pos, hρ₀_exReal_pos,
    hρ₁_exReal_tr, hρ₀_exReal_tr, hρ_exReal_ne, hρ₁_exReal_ker, hρ₀_exReal_ker,
    norm_e3Real 1, ⟨by norm_num, by norm_num, by norm_num⟩, hΦ_exReal_den,
    fun τ _ ↦ hqlrt_exReal_pessimistic_gt τ, P'_exReal, hP'_exReal_proj,
    hP'_exReal_pessimistic_lt, fun τ _ ↦ by
      linarith [hP'_exReal_pessimistic_lt, hqlrt_exReal_pessimistic_gt τ]⟩

/-- Refutation of projective optimality in Proposition 1 over $\mathbb{R}^3$ (`main.tex:176,
288-314`). -/
theorem strict_qlrt_not_projective_optimal_real :
    ∃ (ρ₁ ρ₀ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (Φ : EuclideanSpace ℝ (Fin 3))
      (hρ₁ : ρ₁.IsPositive) (hρ₀ : ρ₀.IsPositive),
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) ρ₁ = 1 ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) ρ₀ = 1 ∧
      ρ₁ ≠ ρ₀ ∧ LinearMap.ker ρ₁ = ⊥ ∧ LinearMap.ker ρ₀ = ⊥ ∧ ‖Φ‖ = 1 ∧
      IsValidPrior (1 / 2) (1 / 2) ∧
      0 < (1 / 2 : ℝ) * ⟪Φ, ρ₀ Φ⟫_ℝ + (1 / 2 : ℝ) * ⟪Φ, ρ₁ Φ⟫_ℝ ∧
      ∀ τ : ℝ, 0 ≤ τ →
        ¬ (∀ P : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
            IsStarProjection P →
            humanWeightedRiskReal (prospectWeight (1 / 2)) (-10) 1 1 (-10) ρ₁ ρ₀
              (qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric τ)
              (1 / 2) (1 / 2) Φ ≤
            humanWeightedRiskReal (prospectWeight (1 / 2)) (-10) 1 1 (-10) ρ₁ ρ₀ P
              (1 / 2) (1 / 2) Φ) := by
  rcases strict_qlrt_not_globally_optimal_counterexample_real with
    ⟨ρ₁, ρ₀, Φ, hρ₁, hρ₀, htr₁, htr₀, hne, hker₁, hker₀, hΦ, hprior, hden, _,
      P', hP', _, hstrict⟩
  exact ⟨ρ₁, ρ₀, Φ, hρ₁, hρ₀, htr₁, htr₀, hne, hker₁, hker₀, hΦ, hprior, hden,
    fun τ hτ hopt ↦ not_le_of_gt (hstrict τ hτ) (hopt P' hP')⟩

private lemma isPositive_of_isStarProjection_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {P : E →ₗ[ℝ] E} (hP : IsStarProjection P) :
    P.IsPositive := by
  rcases LinearMap.isStarProjection_iff_isSymmetricProjection.mp hP with ⟨hidem, hsym⟩
  refine (LinearMap.isPositive_iff _).mpr ⟨hsym, fun x ↦ ?_⟩
  have hidemx : P (P x) = P x := by
    have h := congr_arg (fun T : E →ₗ[ℝ] E ↦ T x) hidem; simpa [mul_apply_eq_comp] using h
  have hxp : ⟪P x, P x⟫_ℝ = ⟪x, P x⟫_ℝ := by rw [hsym x (P x), hidemx]
  rw [← real_inner_comm (P x) x, ← hxp]; exact real_inner_self_nonneg

private lemma isPositive_one_sub_of_isStarProjection_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {P : E →ₗ[ℝ] E} (hP : IsStarProjection P) :
    (1 - P).IsPositive := by
  rcases LinearMap.isStarProjection_iff_isSymmetricProjection.mp hP with ⟨hidem, hsym⟩
  have hsym1 : (1 - P).IsSymmetric := fun x y ↦ by
    change ⟪x - P x, y⟫_ℝ = ⟪x, y - P y⟫_ℝ
    simp only [inner_sub_left, inner_sub_right, hsym x y]
  refine (LinearMap.isPositive_iff _).mpr ⟨hsym1, fun x ↦ ?_⟩
  have hidemx : P (P x) = P x := by
    have h := congr_arg (fun T : E →ₗ[ℝ] E ↦ T x) hidem; simpa [mul_apply_eq_comp] using h
  have hxp : ⟪P x, P x⟫_ℝ = ⟪x, P x⟫_ℝ := by rw [hsym x (P x), hidemx]
  have hnonneg : 0 ≤ ⟪x - P x, x - P x⟫_ℝ := real_inner_self_nonneg
  rw [inner_sub_left, inner_sub_right, inner_sub_right, ← real_inner_comm (P x) x, hxp] at hnonneg
  change 0 ≤ ⟪x - P x, x⟫_ℝ
  rw [inner_sub_left, ← real_inner_comm (P x) x]; linarith

/-- Direct refutation of unguarded `IsOptimalReceiverMeasurementReal` for $\epsilon = 1/2$
(`main.tex:176, 288-314`). -/
theorem strict_qlrt_not_isOptimalReceiverMeasurementReal :
    ∃ (ρ₁ ρ₀ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (Φ : EuclideanSpace ℝ (Fin 3))
      (hρ₁ : ρ₁.IsPositive) (hρ₀ : ρ₀.IsPositive),
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) ρ₁ = 1 ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) ρ₀ = 1 ∧
      ρ₁ ≠ ρ₀ ∧ LinearMap.ker ρ₁ = ⊥ ∧ LinearMap.ker ρ₀ = ⊥ ∧ ‖Φ‖ = 1 ∧
      IsValidPrior (1 / 2) (1 / 2) ∧
      0 < (1 / 2 : ℝ) * ⟪Φ, ρ₀ Φ⟫_ℝ + (1 / 2 : ℝ) * ⟪Φ, ρ₁ Φ⟫_ℝ ∧
      ∀ τ : ℝ, 0 ≤ τ →
        ¬ IsOptimalReceiverMeasurementReal (prospectWeight (1 / 2)) (-10) 1 1 (-10)
          ρ₁ ρ₀ (qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric τ) (1 / 2) (1 / 2) Φ := by
  rcases strict_qlrt_not_globally_optimal_counterexample_real with
    ⟨ρ₁, ρ₀, Φ, hρ₁, hρ₀, htr₁, htr₀, hne, hker₁, hker₀, hΦ, hprior, hden, _,
      P', hP', _, hstrict⟩
  refine ⟨ρ₁, ρ₀, Φ, hρ₁, hρ₀, htr₁, htr₀, hne, hker₁, hker₀, hΦ, hprior, hden,
    fun τ hτ hopt ↦ not_le_of_gt (hstrict τ hτ) (hopt.2.2.2 P'
      (isPositive_of_isStarProjection_real hP') (isPositive_one_sub_of_isStarProjection_real hP'))⟩

/-- Refutation of unguarded `IsOptimalReceiverMeasurementReal` in the optimistic weighting regime
$\epsilon = 2 > 1$ over $\mathbb{R}^3$ (`main.tex:176, 269, 288-314`). -/
theorem strict_qlrt_not_isOptimalReceiverMeasurementReal_optimistic :
    ∃ (ρ₁ ρ₀ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (Φ : EuclideanSpace ℝ (Fin 3))
      (hρ₁ : ρ₁.IsPositive) (hρ₀ : ρ₀.IsPositive),
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) ρ₁ = 1 ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) ρ₀ = 1 ∧
      ρ₁ ≠ ρ₀ ∧ LinearMap.ker ρ₁ = ⊥ ∧ LinearMap.ker ρ₀ = ⊥ ∧ ‖Φ‖ = 1 ∧
      IsValidPrior (1 / 2) (1 / 2) ∧
      0 < (1 / 2 : ℝ) * ⟪Φ, ρ₀ Φ⟫_ℝ + (1 / 2 : ℝ) * ⟪Φ, ρ₁ Φ⟫_ℝ ∧
      ∀ τ : ℝ, 0 ≤ τ →
        ¬ IsOptimalReceiverMeasurementReal (prospectWeight 2) (-1) 10 10 (-1)
          ρ₁ ρ₀ (qlrtProjectorReal hρ₁.isSymmetric hρ₀.isSymmetric τ) (1 / 2) (1 / 2) Φ := by
  have hP'_risk :
      humanWeightedRiskReal (prospectWeight 2) (-1) 10 10 (-1) ρ₁_exReal ρ₀_exReal P'_exReal
        (1 / 2) (1 / 2) (e3Real 1) = 36449 / 32000 := by
    simp only [humanWeightedRiskReal_def, hpost₀_exReal, hpost₁_exReal,
      hP'_exReal_falseAlarm, hP'_exReal_detection, prospectWeight_def, Real.rpow_two]; norm_num
  have hqlrt_risk_gt : ∀ τ : ℝ, (36449 / 32000 : ℝ) <
      humanWeightedRiskReal (prospectWeight 2) (-1) 10 10 (-1) ρ₁_exReal ρ₀_exReal
        (qlrtProjectorReal hρ₁_exReal_pos.isSymmetric hρ₀_exReal_pos.isSymmetric τ)
        (1 / 2) (1 / 2) (e3Real 1) := fun τ ↦ by
    rcases qlrt_exReal_rates τ with ⟨hPF, hPD⟩ | ⟨hPF, hPD⟩ | ⟨hPF, hPD⟩ | ⟨hPF, hPD⟩ <;>
      · simp only [humanWeightedRiskReal_def, hpost₀_exReal, hpost₁_exReal, hPF, hPD,
          prospectWeight_def, Real.rpow_two]; norm_num
  refine ⟨ρ₁_exReal, ρ₀_exReal, e3Real 1, hρ₁_exReal_pos, hρ₀_exReal_pos,
    hρ₁_exReal_tr, hρ₀_exReal_tr, hρ_exReal_ne, hρ₁_exReal_ker, hρ₀_exReal_ker,
    norm_e3Real 1, ⟨by norm_num, by norm_num, by norm_num⟩, hΦ_exReal_den, fun τ _ hopt ↦ ?_⟩
  have hle := hopt.2.2.2 P'_exReal (isPositive_of_isStarProjection_real hP'_exReal_proj)
    (isPositive_one_sub_of_isStarProjection_real hP'_exReal_proj)
  linarith [hP'_risk, hqlrt_risk_gt τ]

end RealQutritCounterexample

end Papers.arxiv_2303_11566
