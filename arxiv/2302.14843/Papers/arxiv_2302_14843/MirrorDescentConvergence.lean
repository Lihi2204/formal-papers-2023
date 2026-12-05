module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Liu, Ta Duy Nguyen, Thien Hang
   Nguyen, Alina Ene, Huy Lê Nguyen, "High Probability Convergence of Stochastic Gradient
   Methods", arXiv:2302.14843, https://arxiv.org/abs/2302.14843. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14843.MirrorDescent

/-!
# Convex Stochastic Mirror Descent: Convergence Rates and Witness (`arXiv:2302.14843`, Section 3.1)

This module proves the constant step-size convergence corollary
(`cor:md-convergence-constant-stepsize`), the time-varying step-size convergence corollary
(`cor:md-convergence-varying-stepsize`), the main Stochastic Mirror Descent convergence theorem
(`thm:md-convergence`, parts 1 and 2), and a concrete Rademacher non-vacuity witness on an
arbitrary real normed vector space `E` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_14843.smd_convergence_constant_stepsize`: constant step-size guarantee
  (`cor:md-convergence-constant-stepsize`).
- `Papers.arxiv_2302_14843.smd_convergence_varying_stepsize`: time-varying step-size guarantee
  (`cor:md-convergence-varying-stepsize`).
- `Papers.arxiv_2302_14843.smd_convergence`: main high-probability convergence theorem for
  Stochastic Mirror Descent (`thm:md-convergence`, parts 1 and 2).
- `Papers.arxiv_2302_14843.smdWitnessIter`,
  `Papers.arxiv_2302_14843.smd_rademacher_witness`: concrete Rademacher non-vacuity witness.

## Source correspondence

- `appendix.tex:152-222`:
  `smd_convergence_constant_stepsize`.
- `appendix.tex:226-302`:
  `smd_convergence_varying_stepsize`.
- `convex.tex:43-63`: `smd_convergence`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2302_14843

/-! ### Constant and Time-Varying Step-Size Corollaries (`cor:md-convergence-*`) -/

section ConvergenceCorollaries

private lemma smd_zero_step_stationary {Ω E : Type*} [m0 : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ℱ : Filtration ℕ m0) (T : ℕ) {𝒳 : Set E}
    {ψ : E → ℝ} {x : ℕ → Ω → E} {hn : ℕ → Ω → StrongDual ℝ E} {xStar : E}
    (hψ : StrongConvexOn 𝒳 1 ψ) (hψ_diff : ∀ z ∈ 𝒳, DifferentiableAt ℝ ψ z)
    (hsmd : IsSMDSequence ℱ T 𝒳 ψ (fun _ ↦ (0 : ℝ)) x hn)
    (hx1 : ∀ ω, x 1 ω = xStar) :
    ∀ t ∈ Finset.Icc 1 (T + 1), ∀ ω, x t ω = xStar := by
  intro t ht ω
  rw [Finset.mem_Icc] at ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht.1
  induction k with
  | zero => exact hx1 ω
  | succ k ih =>
    have hk : k + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, by omega⟩
    have hprev : x (k + 1) ω = xStar := ih (by omega)
    have hmin_k := ((isSMDSequence_iff.mp hsmd).2 (k + 1) hk).2 ω
    simp only [zero_smul] at hmin_k
    have hmem_prev := ((isSMDSequence_iff.mp hsmd).1 (k + 1)
      (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, by omega⟩)).2 ω
    have hmem_next := ((isSMDSequence_iff.mp hsmd).1 (k + 2)
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2 ω
    have heq := eq_of_isMinOn_bregmanProxObj_zero hψ hmem_prev hmem_next
      (hψ_diff _ hmem_prev) hmin_k
    exact heq.trans hprev

private lemma sqrt_opt_balance {D₀ M : ℝ} (hD₀ : 0 < D₀) (hM : 0 < M) :
    let η : ℝ := Real.sqrt (D₀ / (6 * M))
    η ^ 2 = D₀ / (6 * M) ∧
    D₀ / η = Real.sqrt 6 * Real.sqrt (D₀ * M) ∧
    12 * M * η = 2 * Real.sqrt 6 * Real.sqrt (D₀ * M) := by
  intro η
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hη_sq : η ^ 2 = D₀ / (6 * M) := Real.sq_sqrt (by positivity)
  have hM_ne : M ≠ 0 := hM.ne'
  have h1 : D₀ / η = Real.sqrt 6 * Real.sqrt (D₀ * M) := by
    have hsq : (D₀ / η) ^ 2 = (Real.sqrt 6 * Real.sqrt (D₀ * M)) ^ 2 := by
      rw [div_pow, hη_sq, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hM_ne]
    nlinarith [show (0 : ℝ) ≤ D₀ / η by positivity,
      show (0 : ℝ) ≤ Real.sqrt 6 * Real.sqrt (D₀ * M) by positivity]
  have h2 : 12 * M * η = 2 * Real.sqrt 6 * Real.sqrt (D₀ * M) := by
    have hsq : (12 * M * η) ^ 2 = (2 * Real.sqrt 6 * Real.sqrt (D₀ * M)) ^ 2 := by
      rw [mul_pow, mul_pow, hη_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
      field_simp [hM_ne]; ring
    nlinarith [show (0 : ℝ) ≤ 12 * M * η by positivity,
      show (0 : ℝ) ≤ 2 * Real.sqrt 6 * Real.sqrt (D₀ * M) by positivity]
  exact ⟨hη_sq, h1, h2⟩

private lemma div_sqrt_mul_div_sqrt_eq {T : ℕ} (hT : 1 ≤ T) {η S : ℝ} (hη : 0 < η) :
    (1 / (η * Real.sqrt (T : ℝ))) * ((η / Real.sqrt (T : ℝ)) * S) = (1 / (T : ℝ)) * S := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
  calc
    (1 / (η * Real.sqrt (T : ℝ))) * ((η / Real.sqrt (T : ℝ)) * S)
        = (η / (η * (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)))) * S := by ring
    _ = (η / (η * (T : ℝ))) * S := by rw [hsq]
    _ = (1 / (T : ℝ)) * S := by field_simp [hη.ne', hT_pos.ne']

variable {Ω E : Type*} [m0 : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure[m0] Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Shared backward-weight reduction for Stochastic Mirror Descent with non-increasing positive
step sizes `ηs`. -/
private lemma smd_backward_weight_bound (ℱ : Filtration ℕ m0) {T : ℕ} (hT : 1 ≤ T)
    {𝒳 : Set E} {f ψ : E → ℝ} {gradf : E → StrongDual ℝ E} {G σ δ : ℝ} {ηs : ℕ → ℝ}
    {x : ℕ → Ω → E} {hn : ℕ → Ω → StrongDual ℝ E} {xStar : E}
    (hf : ConvexOn ℝ 𝒳 f) (hgradf : ∀ z ∈ 𝒳, HasFDerivWithinAt f (gradf z) 𝒳 z)
    (hG : ∀ z ∈ 𝒳, ‖gradf z‖ ≤ G)
    (hψ : StrongConvexOn 𝒳 1 ψ) (hψ_diff : ∀ z ∈ 𝒳, DifferentiableAt ℝ ψ z)
    (hψ_fderiv_cont : ContinuousOn (fderiv ℝ ψ) 𝒳)
    (hxStar : xStar ∈ 𝒳) (hmin : ∀ z ∈ 𝒳, f xStar ≤ f z)
    (hδ : 0 < δ) (hηs_pos : ∀ t ∈ Finset.Icc 1 T, 0 < ηs t)
    (hηs_ge : ∀ t ∈ Finset.Icc 1 T, ηs T ≤ ηs t)
    (hsmd : IsSMDSequence ℱ T 𝒳 ψ ηs x hn)
    (hξm : ∀ t ∈ Finset.Icc 1 T, AEStronglyMeasurable (fun ω ↦ hn t ω - gradf (x t ω)) P)
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P) :
    1 - δ ≤ P.real {ω |
      ηs T * ∑ t ∈ Finset.Icc 1 T, (f (x t ω) - f xStar) +
          bregmanDivergence ψ xStar (x (T + 1) ω) ≤
        2 * bregmanDivergence ψ xStar (x 1 ω) +
          12 * (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) * ∑ t ∈ Finset.Icc 1 T, ηs t ^ 2} := by
  have hσ : 0 < σ := (hξ_sg 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)).pos
  let a : ℕ → ℝ := fun t ↦ 6 * σ ^ 2 * ηs t ^ 2
  have ha_nn : ∀ i ∈ Finset.Icc 1 T, 0 ≤ a i := fun _ _ ↦ by positivity
  set C : ℝ := ∑ i ∈ Finset.Icc 1 T, a i
  have hC_eq : C = 6 * σ ^ 2 * ∑ t ∈ Finset.Icc 1 T, ηs t ^ 2 := by
    rw [Finset.mul_sum]
  have hC_pos : 0 < C := Finset.sum_pos
    (fun i hi ↦ by dsimp [a]; exact mul_pos (by positivity) (sq_pos_of_pos (hηs_pos i hi)))
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  let w := backwardWeightSeq a T (1 / (2 * C))
  obtain ⟨hw_lo, hw_hi, _⟩ := backwardWeightSeq_bounds ha_nn hC_pos
  have hw_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ w t := fun t ht ↦
    le_trans (by positivity : (0 : ℝ) ≤ 1 / (2 * C)) (hw_lo t (Finset.mem_Icc.mp ht).2)
  have hw_le_invC : ∀ t ≤ T, w t ≤ 1 / C := fun t ht ↦ by
    refine (hw_hi t ht).trans (one_div_le_one_div_of_le hC_pos ?_)
    have hsnn : 0 ≤ ∑ i ∈ Finset.Icc 1 t, a i :=
      Finset.sum_nonneg fun i hi ↦ ha_nn i (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hi).1, le_trans (Finset.mem_Icc.mp hi).2 ht⟩)
    linarith
  have hwη : ∀ t ∈ Finset.Icc 1 T, w t * ηs t ^ 2 ≤ 1 / (4 * σ ^ 2) := fun t ht ↦ by
    have ha_le_C : a t ≤ C := Finset.single_le_sum ha_nn ht
    have hηt_pos : 0 < ηs t := hηs_pos t ht
    calc
      w t * ηs t ^ 2 ≤ (1 / C) * ηs t ^ 2 :=
        mul_le_mul_of_nonneg_right (hw_le_invC t (Finset.mem_Icc.mp ht).2) (sq_nonneg _)
      _ ≤ (1 / (6 * σ ^ 2 * ηs t ^ 2)) * ηs t ^ 2 :=
        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) ha_le_C) (sq_nonneg _)
      _ = 1 / (6 * σ ^ 2) := by field_simp [hηt_pos.ne', hσ.ne']
      _ ≤ 1 / (4 * σ ^ 2) := one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg σ])
  have hw_rec : ∀ t ∈ Finset.Icc 1 T, w t + 6 * σ ^ 2 * ηs t ^ 2 * w t ^ 2 ≤ w (t - 1) :=
    fun t ht ↦ by
      rw [Finset.mem_Icc] at ht
      exact le_of_eq (backwardWeightSeq_pred a (1 / (2 * C)) ht.1 ht.2).symm
  have hprob := smd_convergence_of_weights ℱ T hf hgradf hG hψ hψ_diff hψ_fderiv_cont hxStar hsmd
    hξm hξ_mean hξ_sg (fun t ht ↦ (hηs_pos t ht).le) hw_nn hwη hw_rec hδ
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hηT_pos : 0 < ηs T := hηs_pos T (Finset.mem_Icc.mpr ⟨hT, le_rfl⟩)
  have hsum_f_le : (1 / (2 * C)) * ηs T * ∑ t ∈ Finset.Icc 1 T, (f (x t ω) - f xStar) ≤
      ∑ t ∈ Finset.Icc 1 T, w t * ηs t * (f (x t ω) - f xStar) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hgap : 0 ≤ f (x t ω) - f xStar := sub_nonneg.mpr
      (hmin (x t ω) (((isSMDSequence_iff.mp hsmd).1 t (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp ht).1, Nat.le_succ_of_le (Finset.mem_Icc.mp ht).2⟩)).2 ω))
    have hmul : (1 / (2 * C)) * ηs T ≤ w t * ηs t :=
      mul_le_mul (hw_lo t (Finset.mem_Icc.mp ht).2) (hηs_ge t ht) hηT_pos.le (hw_nn t ht)
    exact mul_le_mul_of_nonneg_right hmul hgap
  have hsum_wη_le : ∑ t ∈ Finset.Icc 1 T, w t * ηs t ^ 2 ≤
      (1 / C) * ∑ t ∈ Finset.Icc 1 T, ηs t ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht ↦
      mul_le_mul_of_nonneg_right (hw_le_invC t (Finset.mem_Icc.mp ht).2) (sq_nonneg _)
  have hD0_nn : 0 ≤ bregmanDivergence ψ xStar (x 1 ω) := le_trans (by positivity)
    (Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ hxStar
      (((isSMDSequence_iff.mp hsmd).1 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 T⟩)).2 ω)
      (hψ_diff _ (((isSMDSequence_iff.mp hsmd).1 1
        (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 T⟩)).2 ω)))
  have hw0_le : w 0 * bregmanDivergence ψ xStar (x 1 ω) ≤
      (1 / C) * bregmanDivergence ψ xStar (x 1 ω) :=
    mul_le_mul_of_nonneg_right (hw_le_invC 0 (Nat.zero_le T)) hD0_nn
  have hwT_eq : w T = 1 / (2 * C) := backwardWeightSeq_top a T (1 / (2 * C))
  have hcomb_div :
      (1 / (2 * C)) * (ηs T * ∑ t ∈ Finset.Icc 1 T, (f (x t ω) - f xStar) +
        bregmanDivergence ψ xStar (x (T + 1) ω)) ≤
      (1 / C) * bregmanDivergence ψ xStar (x 1 ω) +
        (G ^ 2 + 3 * σ ^ 2) * ((1 / C) * ∑ t ∈ Finset.Icc 1 T, ηs t ^ 2) + Real.log (1 / δ) := by
    have hmul_sum := mul_le_mul_of_nonneg_left hsum_wη_le
      (show (0 : ℝ) ≤ G ^ 2 + 3 * σ ^ 2 by positivity)
    rw [hwT_eq] at hω
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb_div (show (0 : ℝ) ≤ 2 * C by positivity)
  have hCne : C ≠ 0 := hC_pos.ne'
  have hlhs : 2 * C * ((1 / (2 * C)) * (ηs T * ∑ t ∈ Finset.Icc 1 T, (f (x t ω) - f xStar) +
      bregmanDivergence ψ xStar (x (T + 1) ω))) =
      ηs T * ∑ t ∈ Finset.Icc 1 T, (f (x t ω) - f xStar) +
        bregmanDivergence ψ xStar (x (T + 1) ω) := by
    field_simp [hCne]
  have hrhs : 2 * C * ((1 / C) * bregmanDivergence ψ xStar (x 1 ω) +
      (G ^ 2 + 3 * σ ^ 2) * ((1 / C) * ∑ t ∈ Finset.Icc 1 T, ηs t ^ 2) + Real.log (1 / δ)) =
      2 * bregmanDivergence ψ xStar (x 1 ω) +
        2 * (G ^ 2 + 3 * σ ^ 2) * ∑ t ∈ Finset.Icc 1 T, ηs t ^ 2 + 2 * C * Real.log (1 / δ) := by
    field_simp [hCne]
  rw [hlhs, hrhs, hC_eq] at hmul
  have hS_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 T, ηs t ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hfactor : 2 * (G ^ 2 + 3 * σ ^ 2) + 12 * σ ^ 2 * Real.log (1 / δ) ≤
      12 * (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) := by
    nlinarith [sq_nonneg G, sq_nonneg σ]
  have hmul_S := mul_le_mul_of_nonneg_right hfactor hS_nn
  linarith

/-- Constant step-size high-probability convergence for Stochastic Mirror Descent
(`cor:md-convergence-constant-stepsize`). -/
theorem smd_convergence_constant_stepsize (ℱ : Filtration ℕ m0) {T : ℕ} (hT : 1 ≤ T)
    {𝒳 : Set E} {f ψ : E → ℝ} {gradf : E → StrongDual ℝ E} {G σ η δ : ℝ}
    {x : ℕ → Ω → E} {hn : ℕ → Ω → StrongDual ℝ E} {xStar : E}
    (hf : ConvexOn ℝ 𝒳 f) (hgradf : ∀ z ∈ 𝒳, HasFDerivWithinAt f (gradf z) 𝒳 z)
    (hG : ∀ z ∈ 𝒳, ‖gradf z‖ ≤ G)
    (hψ : StrongConvexOn 𝒳 1 ψ) (hψ_diff : ∀ z ∈ 𝒳, DifferentiableAt ℝ ψ z)
    (hψ_fderiv_cont : ContinuousOn (fderiv ℝ ψ) 𝒳)
    (hxStar : xStar ∈ 𝒳) (hmin : ∀ z ∈ 𝒳, f xStar ≤ f z)
    (hη : 0 < η) (hδ : 0 < δ)
    (hsmd : IsSMDSequence ℱ T 𝒳 ψ (fun _ ↦ η / Real.sqrt (T : ℝ)) x hn)
    (hξm : ∀ t ∈ Finset.Icc 1 T, AEStronglyMeasurable (fun ω ↦ hn t ω - gradf (x t ω)) P)
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P) :
    1 - δ ≤ P.real {ω |
      bregmanDivergence ψ xStar (x (T + 1) ω) ≤
        2 * bregmanDivergence ψ xStar (x 1 ω) +
          12 * (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) * η ^ 2 ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (f (x t ω) - f xStar) ≤
        (1 / Real.sqrt (T : ℝ)) * (2 * bregmanDivergence ψ xStar (x 1 ω) / η) +
          (12 / Real.sqrt (T : ℝ)) * (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) * η} := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hprob := smd_backward_weight_bound ℱ hT hf hgradf hG hψ hψ_diff hψ_fderiv_cont hxStar hmin
    hδ (fun _ _ ↦ by positivity) (fun _ _ ↦ le_rfl) hsmd hξm hξ_mean hξ_sg
  have hsum_sq : ∑ _t ∈ Finset.Icc 1 T, (η / Real.sqrt (T : ℝ)) ^ 2 = η ^ 2 := by
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, div_pow,
      Real.sq_sqrt hT_pos.le]
    field_simp [hT_pos.ne']
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq, hsum_sq] at hω ⊢
  have hDT_nn : 0 ≤ bregmanDivergence ψ xStar (x (T + 1) ω) := le_trans (by positivity)
    (Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ hxStar
      (((isSMDSequence_iff.mp hsmd).1 (T + 1)
        (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 T, le_rfl⟩)).2 ω)
      (hψ_diff _ (((isSMDSequence_iff.mp hsmd).1 (T + 1)
        (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 T, le_rfl⟩)).2 ω)))
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 T, (f (x t ω) - f xStar) :=
    Finset.sum_nonneg fun t ht ↦ sub_nonneg.mpr
      (hmin _ (((isSMDSequence_iff.mp hsmd).1 t (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp ht).1, Nat.le_succ_of_le (Finset.mem_Icc.mp ht).2⟩)).2 ω))
  refine ⟨by nlinarith [mul_nonneg (show (0 : ℝ) ≤ η / Real.sqrt (T : ℝ) by positivity) hsum_nn],
    ?_⟩
  have hobj : (η / Real.sqrt (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (f (x t ω) - f xStar) ≤
      2 * bregmanDivergence ψ xStar (x 1 ω) +
        12 * (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) * η ^ 2 := by linarith
  have hdiv := mul_le_mul_of_nonneg_left hobj
    (show (0 : ℝ) ≤ 1 / (η * Real.sqrt (T : ℝ)) by positivity)
  have hrt_ne : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
  have hrhs : (1 / (η * Real.sqrt (T : ℝ))) *
      (2 * bregmanDivergence ψ xStar (x 1 ω) +
        12 * (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) * η ^ 2) =
      (1 / Real.sqrt (T : ℝ)) * (2 * bregmanDivergence ψ xStar (x 1 ω) / η) +
        (12 / Real.sqrt (T : ℝ)) * (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) * η := by
    field_simp [hrt_ne, hη.ne']
  rwa [div_sqrt_mul_div_sqrt_eq hT hη, hrhs] at hdiv

/-- Time-varying step-size high-probability convergence for Stochastic Mirror Descent
(`cor:md-convergence-varying-stepsize`). -/
theorem smd_convergence_varying_stepsize (ℱ : Filtration ℕ m0) {T : ℕ} (hT : 1 ≤ T)
    {𝒳 : Set E} {f ψ : E → ℝ} {gradf : E → StrongDual ℝ E} {G σ η δ : ℝ}
    {x : ℕ → Ω → E} {hn : ℕ → Ω → StrongDual ℝ E} {xStar : E}
    (hf : ConvexOn ℝ 𝒳 f) (hgradf : ∀ z ∈ 𝒳, HasFDerivWithinAt f (gradf z) 𝒳 z)
    (hG : ∀ z ∈ 𝒳, ‖gradf z‖ ≤ G)
    (hψ : StrongConvexOn 𝒳 1 ψ) (hψ_diff : ∀ z ∈ 𝒳, DifferentiableAt ℝ ψ z)
    (hψ_fderiv_cont : ContinuousOn (fderiv ℝ ψ) 𝒳)
    (hxStar : xStar ∈ 𝒳) (hmin : ∀ z ∈ 𝒳, f xStar ≤ f z)
    (hη : 0 < η) (hδ : 0 < δ)
    (hsmd : IsSMDSequence ℱ T 𝒳 ψ (fun t ↦ η / Real.sqrt (t : ℝ)) x hn)
    (hξm : ∀ t ∈ Finset.Icc 1 T, AEStronglyMeasurable (fun ω ↦ hn t ω - gradf (x t ω)) P)
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P) :
    1 - δ ≤ P.real {ω |
      bregmanDivergence ψ xStar (x (T + 1) ω) ≤
        2 * bregmanDivergence ψ xStar (x 1 ω) +
          12 * (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) * η ^ 2 * (1 + Real.log (T : ℝ)) ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (f (x t ω) - f xStar) ≤
        (1 / Real.sqrt (T : ℝ)) * (2 * bregmanDivergence ψ xStar (x 1 ω) / η) +
          (12 / Real.sqrt (T : ℝ)) * (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) * η *
            (1 + Real.log (T : ℝ))} := by
  by_cases hδ1 : 1 ≤ δ
  · exact le_trans (by linarith) measureReal_nonneg
  push Not at hδ1
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hprob := smd_backward_weight_bound ℱ hT hf hgradf hG hψ hψ_diff hψ_fderiv_cont hxStar hmin
    hδ
    (fun t ht ↦ div_pos hη (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.mem_Icc.mp ht).1)))
    (fun t ht ↦ div_le_div_of_nonneg_left hη.le
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.mem_Icc.mp ht).1))
      (Real.sqrt_le_sqrt (by exact_mod_cast (Finset.mem_Icc.mp ht).2)))
    hsmd hξm hξ_mean hξ_sg
  have hsum_sq_le : ∑ t ∈ Finset.Icc 1 T, (η / Real.sqrt (t : ℝ)) ^ 2 ≤
      η ^ 2 * (1 + Real.log (T : ℝ)) := by
    have heq : ∑ t ∈ Finset.Icc 1 T, (η / Real.sqrt (t : ℝ)) ^ 2 =
        η ^ 2 * ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg t), mul_one_div]
    rw [heq]
    exact mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log hT) (sq_nonneg η)
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hcomb : (η / Real.sqrt (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (f (x t ω) - f xStar) +
      bregmanDivergence ψ xStar (x (T + 1) ω) ≤
      2 * bregmanDivergence ψ xStar (x 1 ω) +
        12 * (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) * η ^ 2 * (1 + Real.log (T : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_sq_le
      (show (0 : ℝ) ≤ 12 * (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) by positivity)
    linarith
  have hDT_nn : 0 ≤ bregmanDivergence ψ xStar (x (T + 1) ω) := le_trans (by positivity)
    (Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ hxStar
      (((isSMDSequence_iff.mp hsmd).1 (T + 1)
        (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 T, le_rfl⟩)).2 ω)
      (hψ_diff _ (((isSMDSequence_iff.mp hsmd).1 (T + 1)
        (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 T, le_rfl⟩)).2 ω)))
  have hsum_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 T, (f (x t ω) - f xStar) :=
    Finset.sum_nonneg fun t ht ↦ sub_nonneg.mpr
      (hmin _ (((isSMDSequence_iff.mp hsmd).1 t (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp ht).1, Nat.le_succ_of_le (Finset.mem_Icc.mp ht).2⟩)).2 ω))
  refine ⟨by nlinarith [mul_nonneg (show (0 : ℝ) ≤ η / Real.sqrt (T : ℝ) by positivity) hsum_nn],
    ?_⟩
  have hobj : (η / Real.sqrt (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (f (x t ω) - f xStar) ≤
      2 * bregmanDivergence ψ xStar (x 1 ω) +
        12 * (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) * η ^ 2 * (1 + Real.log (T : ℝ)) := by
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hobj
    (show (0 : ℝ) ≤ 1 / (η * Real.sqrt (T : ℝ)) by positivity)
  have hrt_ne : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
  have hrhs : (1 / (η * Real.sqrt (T : ℝ))) *
      (2 * bregmanDivergence ψ xStar (x 1 ω) +
        12 * (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) * η ^ 2 * (1 + Real.log (T : ℝ))) =
      (1 / Real.sqrt (T : ℝ)) * (2 * bregmanDivergence ψ xStar (x 1 ω) / η) +
        (12 / Real.sqrt (T : ℝ)) * (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) * η *
          (1 + Real.log (T : ℝ)) := by
    field_simp [hrt_ne, hη.ne']
  rwa [div_sqrt_mul_div_sqrt_eq hT hη, hrhs] at hdiv

/-- Main high-probability convergence theorem for Stochastic Mirror Descent (`thm:md-convergence`,
parts 1 and 2). -/
theorem smd_convergence (ℱ : Filtration ℕ m0) {T : ℕ} (hT : 1 ≤ T)
    {𝒳 : Set E} {f ψ : E → ℝ} {gradf : E → StrongDual ℝ E} {G σ δ : ℝ}
    {x : ℕ → Ω → E} {hn : ℕ → Ω → StrongDual ℝ E} {xStar x₁ : E}
    (hf : ConvexOn ℝ 𝒳 f) (hgradf : ∀ z ∈ 𝒳, HasFDerivWithinAt f (gradf z) 𝒳 z)
    (hG : ∀ z ∈ 𝒳, ‖gradf z‖ ≤ G)
    (hψ : StrongConvexOn 𝒳 1 ψ) (hψ_diff : ∀ z ∈ 𝒳, DifferentiableAt ℝ ψ z)
    (hψ_fderiv_cont : ContinuousOn (fderiv ℝ ψ) 𝒳)
    (hxStar : xStar ∈ 𝒳) (hmin : ∀ z ∈ 𝒳, f xStar ≤ f z)
    (hx₁ : x₁ ∈ 𝒳) (hx1 : ∀ ω, x 1 ω = x₁) (hδ : 0 < δ)
    (hξm : ∀ t ∈ Finset.Icc 1 T, AEStronglyMeasurable (fun ω ↦ hn t ω - gradf (x t ω)) P)
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P) :
    (IsSMDSequence ℱ T 𝒳 ψ
        (fun _ ↦ Real.sqrt (bregmanDivergence ψ xStar x₁ /
          (6 * (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) * (T : ℝ)))) x hn →
      1 - δ ≤ P.real {ω |
        bregmanDivergence ψ xStar (x (T + 1) ω) ≤ 4 * bregmanDivergence ψ xStar x₁ ∧
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (f (x t ω) - f xStar) ≤
          4 * Real.sqrt 6 / Real.sqrt (T : ℝ) *
            Real.sqrt (bregmanDivergence ψ xStar x₁ *
              (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))))}) ∧
    (IsSMDSequence ℱ T 𝒳 ψ
        (fun t ↦ Real.sqrt (bregmanDivergence ψ xStar x₁ /
          (6 * (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))) * (t : ℝ)))) x hn →
      1 - δ ≤ P.real {ω |
        bregmanDivergence ψ xStar (x (T + 1) ω) ≤
          2 * (2 + Real.log (T : ℝ)) * bregmanDivergence ψ xStar x₁ ∧
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (f (x t ω) - f xStar) ≤
          2 * Real.sqrt 6 / Real.sqrt (T : ℝ) * (2 + Real.log (T : ℝ)) *
            Real.sqrt (bregmanDivergence ψ xStar x₁ *
              (G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))))}) := by
  have hσ : 0 < σ := (hξ_sg 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)).pos
  set D₀ : ℝ := bregmanDivergence ψ xStar x₁
  set M : ℝ := G ^ 2 + σ ^ 2 * (1 + Real.log (1 / δ))
  have hD₀_nn : 0 ≤ D₀ := le_trans (by positivity)
    (Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ hxStar hx₁ (hψ_diff x₁ hx₁))
  have hzero_case : ∀ {c₁ c₂ : ℝ}, D₀ = 0 →
      IsSMDSequence ℱ T 𝒳 ψ (fun _ ↦ (0 : ℝ)) x hn →
      1 - δ ≤ P.real {ω |
        bregmanDivergence ψ xStar (x (T + 1) ω) ≤ c₁ * D₀ ∧
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (f (x t ω) - f xStar) ≤ c₂ * Real.sqrt (D₀ * M)} := by
    intro c₁ c₂ hD₀_eq hsmd0
    have hx1_star : x₁ = xStar := by
      have hq := Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ hxStar hx₁ (hψ_diff x₁ hx₁)
      have hnorm0 : ‖xStar - x₁‖ = 0 := by nlinarith [sq_nonneg ‖xStar - x₁‖]
      exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
    have hstat := smd_zero_step_stationary ℱ T hψ hψ_diff hsmd0 (fun ω ↦ (hx1 ω).trans hx1_star)
    have huniv : {ω | bregmanDivergence ψ xStar (x (T + 1) ω) ≤ c₁ * D₀ ∧
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (f (x t ω) - f xStar) ≤
          c₂ * Real.sqrt (D₀ * M)} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hD₀_eq, mul_zero, zero_mul,
        Real.sqrt_zero]
      refine ⟨?_, ?_⟩
      · rw [hstat (T + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 T, le_rfl⟩) ω,
          bregmanDivergence_self]
      · have hzero : ∑ t ∈ Finset.Icc 1 T, (f (x t ω) - f xStar) = 0 :=
          Finset.sum_eq_zero fun t ht ↦ by
            rw [hstat t (Finset.mem_Icc.mpr
              ⟨(Finset.mem_Icc.mp ht).1, Nat.le_succ_of_le (Finset.mem_Icc.mp ht).2⟩) ω,
              sub_self]
        rw [hzero, mul_zero]
    rw [huniv]; simp [measureReal_def]; linarith
  constructor <;> intro hsmd
  · by_cases hδ1 : 1 ≤ δ
    · exact le_trans (by linarith) measureReal_nonneg
    push Not at hδ1
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
    have hM_pos : 0 < M := by dsimp [M]; positivity
    rcases eq_or_lt_of_le hD₀_nn with hD₀_eq | hD₀_pos
    · exact hzero_case hD₀_eq.symm (by simpa only [← hD₀_eq, zero_div, Real.sqrt_zero] using hsmd)
    · let η : ℝ := Real.sqrt (D₀ / (6 * M))
      have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
      have hη_eq : (fun _ : ℕ ↦ Real.sqrt (D₀ / (6 * M * (T : ℝ)))) =
          fun _ ↦ η / Real.sqrt (T : ℝ) := by
        ext _; dsimp [η]
        rw [← Real.sqrt_div (by positivity : 0 ≤ D₀ / (6 * M)), div_div]
      rw [hη_eq] at hsmd
      have hcor := smd_convergence_constant_stepsize ℱ hT hf hgradf hG hψ hψ_diff hψ_fderiv_cont
        hxStar hmin hη_pos hδ hsmd hξm hξ_mean hξ_sg
      obtain ⟨hη_sq, h1, h2⟩ := sqrt_opt_balance hD₀_pos hM_pos
      refine hcor.trans (measureReal_mono fun ω hω ↦ ?_)
      simp only [Set.mem_ofPred_eq, hx1 ω] at hω ⊢
      have hterm1 : 2 * D₀ + 12 * M * η ^ 2 = 4 * D₀ := by
        rw [hη_sq]; field_simp [hM_pos.ne']; ring
      have hterm2 : (1 / Real.sqrt (T : ℝ)) * (2 * D₀ / η) +
          (12 / Real.sqrt (T : ℝ)) * M * η =
          4 * Real.sqrt 6 / Real.sqrt (T : ℝ) * Real.sqrt (D₀ * M) := by
        calc
          (1 / Real.sqrt (T : ℝ)) * (2 * D₀ / η) + (12 / Real.sqrt (T : ℝ)) * M * η
              = (1 / Real.sqrt (T : ℝ)) * (2 * (D₀ / η) + 12 * M * η) := by ring
          _ = (1 / Real.sqrt (T : ℝ)) * (2 * (Real.sqrt 6 * Real.sqrt (D₀ * M)) +
                2 * Real.sqrt 6 * Real.sqrt (D₀ * M)) := by rw [h1, h2]
          _ = 4 * Real.sqrt 6 / Real.sqrt (T : ℝ) * Real.sqrt (D₀ * M) := by ring
      exact ⟨hterm1 ▸ hω.1, hterm2 ▸ hω.2⟩
  · by_cases hδ1 : 1 ≤ δ
    · exact le_trans (by linarith) measureReal_nonneg
    push Not at hδ1
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)
    have hM_pos : 0 < M := by dsimp [M]; positivity
    rcases eq_or_lt_of_le hD₀_nn with hD₀_eq | hD₀_pos
    · exact hzero_case hD₀_eq.symm (by simpa only [← hD₀_eq, zero_div, Real.sqrt_zero] using hsmd)
    · let η : ℝ := Real.sqrt (D₀ / (6 * M))
      have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
      have hη_eq : (fun t : ℕ ↦ Real.sqrt (D₀ / (6 * M * (t : ℝ)))) =
          fun t : ℕ ↦ η / Real.sqrt (t : ℝ) := by
        ext t; dsimp [η]
        rw [← Real.sqrt_div (by positivity : 0 ≤ D₀ / (6 * M)), div_div]
      rw [hη_eq] at hsmd
      have hcor := smd_convergence_varying_stepsize ℱ hT hf hgradf hG hψ hψ_diff hψ_fderiv_cont
        hxStar hmin hη_pos hδ hsmd hξm hξ_mean hξ_sg
      obtain ⟨hη_sq, h1, h2⟩ := sqrt_opt_balance hD₀_pos hM_pos
      refine hcor.trans (measureReal_mono fun ω hω ↦ ?_)
      simp only [Set.mem_ofPred_eq, hx1 ω] at hω ⊢
      have hterm1 : 2 * D₀ + 12 * M * η ^ 2 * (1 + Real.log (T : ℝ)) =
          2 * (2 + Real.log (T : ℝ)) * D₀ := by
        rw [hη_sq]; field_simp [hM_pos.ne']; ring
      have hterm2 : (1 / Real.sqrt (T : ℝ)) * (2 * D₀ / η) +
          (12 / Real.sqrt (T : ℝ)) * M * η * (1 + Real.log (T : ℝ)) =
          2 * Real.sqrt 6 / Real.sqrt (T : ℝ) * (2 + Real.log (T : ℝ)) *
            Real.sqrt (D₀ * M) := by
        calc
          (1 / Real.sqrt (T : ℝ)) * (2 * D₀ / η) +
              (12 / Real.sqrt (T : ℝ)) * M * η * (1 + Real.log (T : ℝ))
              = (1 / Real.sqrt (T : ℝ)) *
                (2 * (D₀ / η) + (12 * M * η) * (1 + Real.log (T : ℝ))) := by ring
          _ = (1 / Real.sqrt (T : ℝ)) *
                (2 * (Real.sqrt 6 * Real.sqrt (D₀ * M)) +
                  (2 * Real.sqrt 6 * Real.sqrt (D₀ * M)) * (1 + Real.log (T : ℝ))) := by
            rw [h1, h2]
          _ = 2 * Real.sqrt 6 / Real.sqrt (T : ℝ) * (2 + Real.log (T : ℝ)) *
                Real.sqrt (D₀ * M) := by ring
      exact ⟨hterm1 ▸ hω.1, hterm2 ▸ hω.2⟩

end ConvergenceCorollaries

/-! ### Non-Vacuity Witness on the Rademacher Product Space -/

section NonVacuityWitness

/-- Projected Euclidean SMD iterate sequence on `[-1, 1]` with `f(x) = x^2`, `ψ(x) = (1/2) x^2`,
and Rademacher noise `rademacherNoise T 1`. -/
noncomputable def smdWitnessIter (T : ℕ) (η : ℕ → ℝ) : ℕ → (Fin T → Bool) → ℝ
  | 0 => fun _ ↦ 1
  | 1 => fun _ ↦ 1
  | t + 2 => fun ω ↦
    let prev := smdWitnessIter T η (t + 1) ω
    max (-1) (min 1 (prev - η (t + 1) * (2 * prev + rademacherNoise T 1 (t + 1) ω)))

private lemma smdWitnessIter_adapted (T : ℕ) (η : ℕ → ℝ) :
    ∀ t ∈ Finset.Icc 1 (T + 1),
      StronglyMeasurable[rademacherFiltration T t] (smdWitnessIter T η t) ∧
        ∀ ω, smdWitnessIter T η t ω ∈ Set.Icc (-1 : ℝ) 1 := by
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht.1
  induction k with
  | zero =>
    refine ⟨stronglyMeasurable_const, fun _ ↦ ?_⟩
    simp only [smdWitnessIter, Set.mem_Icc]; norm_num
  | succ k ih =>
    obtain ⟨hsm_prev, _⟩ := ih (by omega)
    have hk_mem : k + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, by omega⟩
    have hsm_noise := stronglyMeasurable_rademacherNoise T 1 hk_mem
    have hsm_prev' : StronglyMeasurable[rademacherFiltration T (k + 2)]
        (smdWitnessIter T η (k + 1)) :=
      hsm_prev.mono ((rademacherFiltration T).mono (Nat.le_succ (k + 1)))
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        max (-1 : ℝ) (min 1 (p.1 - η (k + 1) * (2 * p.1 + p.2)))) := by
      fun_prop
    refine ⟨hcont.comp_stronglyMeasurable (hsm_prev'.prodMk hsm_noise), fun ω ↦ ?_⟩
    simp only [smdWitnessIter, Set.mem_Icc]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Concrete non-vacuity witness for `smd_convergence` on the Rademacher product space with
`E = ℝ`, `𝒳 = [-1, 1]`, `ψ(x) = (1/2) x^2`, `f(x) = x^2`, `G = 2`, `σ = 1`, `x* = 0`, `x₁ = 1`,
and `D_ψ(x*, x₁) = 1/2 > 0`. -/
theorem smd_rademacher_witness (T : ℕ) (hT : 1 ≤ T) (δ : ℝ) (hδ : 0 < δ) :
    let ψ : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z ^ 2
    let f : ℝ → ℝ := fun z ↦ z ^ 2
    let ηs : ℕ → ℝ := fun _ ↦ Real.sqrt (bregmanDivergence ψ 0 1 /
      (6 * ((2 : ℝ) ^ 2 + (1 : ℝ) ^ 2 * (1 + Real.log (1 / δ))) * (T : ℝ)))
    let x := smdWitnessIter T ηs
    let hn : ℕ → (Fin T → Bool) → StrongDual ℝ ℝ :=
      fun t ω ↦ (2 * x t ω + rademacherNoise T 1 t ω) • ContinuousLinearMap.id ℝ ℝ
    bregmanDivergence ψ 0 1 = 1 / 2 ∧
    IsSMDSequence (rademacherFiltration T) T (Set.Icc (-1 : ℝ) 1) ψ ηs x hn ∧
    (1 - δ ≤ (rademacherProdMeasure T).real {ω |
      bregmanDivergence ψ 0 (x (T + 1) ω) ≤ 4 * bregmanDivergence ψ 0 1 ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (f (x t ω) - f 0) ≤
        4 * Real.sqrt 6 / Real.sqrt (T : ℝ) *
          Real.sqrt (bregmanDivergence ψ 0 1 *
            ((2 : ℝ) ^ 2 + (1 : ℝ) ^ 2 * (1 + Real.log (1 / δ))))}) := by
  intro ψ f ηs x hn
  obtain ⟨hD0, hψ_sc, hψ_diff, hψ_fderiv_cont, _, _⟩ := half_sq_Icc_props
  let gradf : ℝ → StrongDual ℝ ℝ := fun z ↦ (2 * z) • ContinuousLinearMap.id ℝ ℝ
  have htoSpan : ∀ c : ℝ,
      ContinuousLinearMap.toSpanSingleton ℝ c = c • ContinuousLinearMap.id ℝ ℝ := fun c ↦ by
    ext; simp [ContinuousLinearMap.toSpanSingleton_apply]
  have hf_fderiv : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      HasFDerivWithinAt f (gradf z) (Set.Icc (-1 : ℝ) 1) z := fun z _ ↦ by
    have hd : HasDerivAt f (2 * z) z := by simpa using hasDerivAt_pow 2 z
    have hfd : HasFDerivAt f (gradf z) z := by simpa only [gradf, htoSpan] using hd.hasFDerivAt
    exact hfd.hasFDerivWithinAt
  have hf_conv : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) f := by
    rw [convexOn_iff_tangent_le_of_hasFDerivWithinAt (convex_Icc (-1) 1) hf_fderiv]
    intro u _ v _
    simp only [f, gradf, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    nlinarith [sq_nonneg (u - v)]
  have hG : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ‖gradf z‖ ≤ 2 := fun z hz ↦ by
    simp only [gradf, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id]
    have habs : |z| ≤ 1 := abs_le.mpr hz
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_one]
    linarith
  have hadapt := smdWitnessIter_adapted T ηs
  let smulId : ℝ →L[ℝ] StrongDual ℝ ℝ :=
    ContinuousLinearMap.smulRight (1 : StrongDual ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
  have hsmd : IsSMDSequence (rademacherFiltration T) T (Set.Icc (-1 : ℝ) 1) ψ ηs x hn := by
    rw [isSMDSequence_iff]
    refine ⟨hadapt, fun t ht ↦ ?_⟩
    rw [Finset.mem_Icc] at ht
    have hsm_x := (hadapt t (Finset.mem_Icc.mpr ⟨ht.1, Nat.le_succ_of_le ht.2⟩)).1.mono
      ((rademacherFiltration T).mono (Nat.le_succ t))
    have hsm_r := stronglyMeasurable_rademacherNoise T 1 (Finset.mem_Icc.mpr ht)
    have hsm_hn : StronglyMeasurable[rademacherFiltration T (t + 1)] (hn t) := by
      have heq : hn t = fun ω ↦ smulId (2 * x t ω + rademacherNoise T 1 t ω) :=
        funext fun ω ↦ by simp [smulId, hn]
      rw [heq]
      exact smulId.continuous.comp_stronglyMeasurable ((hsm_x.const_mul 2).add hsm_r)
    refine ⟨hsm_hn, fun ω ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht.1
    change IsMinOn (Optimization.bregmanProxObj ψ (ηs (k + 1) • hn (k + 1) ω) 1 (x (k + 1) ω))
      (Set.Icc (-1 : ℝ) 1) (max (-1) (min 1 (x (k + 1) ω -
        ηs (k + 1) * (2 * x (k + 1) ω + rademacherNoise T 1 (k + 1) ω))))
    have hsmul_eq : ηs (k + 1) • hn (k + 1) ω =
        (ηs (k + 1) * (2 * x (k + 1) ω + rademacherNoise T 1 (k + 1) ω)) •
          ContinuousLinearMap.id ℝ ℝ := by
      dsimp [hn]; rw [smul_smul]
    rw [hsmul_eq]
    exact isMinOn_bregmanProxObj_Icc_clamp (x (k + 1) ω)
      (2 * x (k + 1) ω + rademacherNoise T 1 (k + 1) ω) (ηs (k + 1))
  obtain ⟨hξm, hξ_mean, hξ_sg⟩ := rademacherDualNoise_props T (x := x) (gradf := gradf) (hn := hn)
    fun t ω ↦ by dsimp [hn, gradf]; rw [add_smul, add_sub_cancel_left]
  have hconv := (smd_convergence (rademacherFiltration T) hT hf_conv hf_fderiv hG hψ_sc hψ_diff
    hψ_fderiv_cont (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    (fun z _ ↦ by dsimp [f]; nlinarith [sq_nonneg z])
    (⟨by norm_num, by norm_num⟩ : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    (fun _ ↦ rfl) hδ hξm hξ_mean hξ_sg).1 hsmd
  exact ⟨hD0, hsmd, hconv⟩

end NonVacuityWitness

end Papers.arxiv_2302_14843
