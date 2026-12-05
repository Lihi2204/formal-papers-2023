module

/- Source paper attribution (adapted work):
   Adapted from: Wlodzimierz Bryc and Yizao Wang, "Limit theorems for random Motzkin paths near
   boundary", arXiv:2304.00924 (https://arxiv.org/abs/2304.00924), Bernoulli (2024),
   DOI: https://doi.org/10.3150/23-bej1669. Copyright (c) 2023 Wlodzimierz Bryc and Yizao Wang.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2304_00924.GeometricMeasure
public import Papers.arxiv_2304_00924.MarkovMatrix
public import PaperLib.Probability.GeneratingFunction.MultivariateConvergence
public import PaperLib.Probability.Process.DiscreteWeakConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Phase Transition with Geometric Right Boundary Weights (Theorem 1.5)

Formalization of Theorem 1.5 (`\label{T-rho}`, Section 1.3) and its Section 4 proof
from Bryc and Wang, *Limit theorems for random Motzkin paths near boundary*
(`arXiv:2304.00924v3`).

When the right-endpoint weights are geometric `β_n = ρ₁^n` with `ρ₁ ≥ 1`, `σ > 0`, and left
weights `α` satisfy `∑ n α_n ρ₁^n < ∞`, the right endpoint `γ_L^{(L)}` escapes to `∞`
(non-tightness), while the left boundary process `{γ_k^{(L)}}_{k ≥ 0}` and the reversed step
increments `{γ_{L-k}^{(L)} - γ_{L+1-k}^{(L)}}_{k ≥ 1}` converge jointly in distribution to an
independent pair consisting of the `q`-Bessel Markov chain `motzkinQChainLaw σ ρ₁ α` and the i.i.d.
increment sequence `motzkinXiSeqLaw σ ρ₁`. Pushing forward along the continuous partial-sum map
yields the convergence of the shifted reversed walk `{γ_{L-k}^{(L)} - γ_L^{(L)}}_{k ≥ 1}` to the
cumulative sums of `{ξ_k}_{k ≥ 1}`. All results are proved under standard Lean axioms.

## Main declarations

- `isProbabilityMeasure_motzkinPathMeasure_geom`: `motzkinPathMeasure` with geometric right weights
  `β_n = ρ₁^n` is a probability measure for every `L : ℕ`.
- `tendsto_endpoint_zpow_zero_of_geom`: convergence `𝔼[z₁^{γ_L^{(L)}}] → 0` for `z₁ ∈ (0, ρ₁⁻¹)`.
- `tendsto_endpoint_le_real_zero_of_geom`: non-tightness `Pr_L(γ_L^{(L)} ≤ M) → 0` for all `M : ℕ`.
- `tendstoInDistribution_motzkinBoundary_steps_of_geom`: joint weak convergence of
  `(motzkinForwardPath L γ, fun k : ℕ+ ↦ motzkinReversedStep L γ k)` to
  `(motzkinQChainLaw σ ρ₁ α).prod (motzkinXiSeqLaw σ ρ₁)`.
- `tendstoInDistribution_motzkinBoundary_walk_of_geom`: joint weak convergence of
  `(motzkinForwardPath L γ, fun k : ℕ+ ↦ motzkinShiftedReversedPath L γ k -`
  `motzkinShiftedReversedPath L γ 0)` to the cumulative-sum pushforward of
  `(motzkinQChainLaw σ ρ₁ α).prod (motzkinXiSeqLaw σ ρ₁)`.
- `tendstoInDistribution_motzkinBoundary_shiftedWalk_of_geom`: simplified form using
  `motzkinShiftedReversedPath L γ 0 = 0`.

## Source correspondence (`arXiv:2304.00924v3`)

- Section 1.3, Theorem 1.5 (`\label{T-rho}`) & Section 4:
  - Part (a), endpoint non-tightness (`\eqref{previously}`):
    `tendsto_endpoint_zpow_zero_of_geom`, `tendsto_endpoint_le_real_zero_of_geom`.
  - Part (b), joint convergence (`\eqref{*-rho}`, `\eqref{eq:r}`, `\eqref{*-rho-1}`, `\eqref{*rho}`,
    `\eqref{eq:s}`, `\eqref{eq:t}`):
    `tendstoInDistribution_motzkinBoundary_steps_of_geom`,
    `tendstoInDistribution_motzkinBoundary_walk_of_geom`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Combinatorics TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2304_00924

/-! ### Section 4: Summability, Chebyshev Bounds, and Series-Integral Interchange -/

private lemma summable_alpha_mul_pow {α : ℕ → ℝ} {ρ₁ : ℝ}
    (hα : ∀ n, 0 ≤ α n) (hρ₁ : 1 ≤ ρ₁)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ₁ ^ n)) :
    Summable (fun n : ℕ ↦ α n * ρ₁ ^ n) := by
  have hρ₁_nn : 0 ≤ ρ₁ := by linarith
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hα (n + 1)) (pow_nonneg hρ₁_nn _))
    (fun n ↦ ?_) ((summable_nat_add_iff 1).mpr hs)
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hnn : 0 ≤ α (n + 1) * ρ₁ ^ (n + 1) := mul_nonneg (hα (n + 1)) (pow_nonneg hρ₁_nn _)
  calc α (n + 1) * ρ₁ ^ (n + 1)
      = 1 * (α (n + 1) * ρ₁ ^ (n + 1)) := (one_mul _).symm
    _ ≤ ((n + 1 : ℕ) : ℝ) * (α (n + 1) * ρ₁ ^ (n + 1)) :=
        mul_le_mul_of_nonneg_right hn1 hnn
    _ = ((n + 1 : ℕ) : ℝ) * α (n + 1) * ρ₁ ^ (n + 1) := by ring

private lemma summable_succ_mul_alpha_mul_pow {α : ℕ → ℝ} {ρ₁ : ℝ}
    (hα : ∀ n, 0 ≤ α n) (hρ₁ : 1 ≤ ρ₁)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ₁ ^ n)) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * α n * ρ₁ ^ n) := by
  have hrew : (fun n : ℕ ↦ ((n : ℝ) + 1) * α n * ρ₁ ^ n) =
      fun n : ℕ ↦ (n : ℝ) * α n * ρ₁ ^ n + α n * ρ₁ ^ n := funext fun n ↦ by ring
  rw [hrew]
  exact hs.add (summable_alpha_mul_pow hα hρ₁ hs)

private lemma abs_chebyshev_S_eval_le_of_mem_Icc {ρ₁ x : ℝ} (hρ₁ : 1 ≤ ρ₁)
    (hx : x ∈ Set.Icc (-2) (ρ₁ + ρ₁⁻¹)) (n : ℕ) :
    |(Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x| ≤ ((n : ℝ) + 1) * ρ₁ ^ n := by
  have hρ₁_pos : 0 < ρ₁ := by linarith
  by_cases hx2 : x ≤ 2
  · calc |(Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x|
        ≤ (n : ℝ) + 1 := abs_chebyshev_S_eval_le ⟨hx.1, hx2⟩ n
      _ = ((n : ℝ) + 1) * 1 := (mul_one _).symm
      _ ≤ ((n : ℝ) + 1) * ρ₁ ^ n :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hρ₁) (by positivity)
  · push Not at hx2
    have hx_sq : 0 ≤ x ^ 2 - 4 := by nlinarith
    let r : ℝ := (x + √(x ^ 2 - 4)) / 2
    have hr1 : 1 ≤ r := by
      have : 0 ≤ √(x ^ 2 - 4) := Real.sqrt_nonneg _
      dsimp [r]; linarith
    have hr0 : 0 < r := by linarith
    have hr_quad : r ^ 2 + 1 = r * x := by
      have hsq : (2 * r - x) ^ 2 = x ^ 2 - 4 := by
        have h1 : 2 * r - x = √(x ^ 2 - 4) := by dsimp [r]; ring
        rw [h1, Real.sq_sqrt hx_sq]
      linarith
    have hr_add : r + r⁻¹ = x := by
      field_simp [hr0.ne']
      linarith
    have hr_le : r ≤ ρ₁ := by
      rcases eq_or_lt_of_le hρ₁ with rfl | hρ₁_gt
      · norm_num at hx
        linarith [hx.2]
      · have hprod_pos : 0 < ρ₁ * r - 1 := by nlinarith
        have hfac : (ρ₁ - r) * (ρ₁ * r - 1) = ρ₁ * r * ((ρ₁ + ρ₁⁻¹) - (r + r⁻¹)) := by
          field_simp [hρ₁_pos.ne', hr0.ne']
          ring
        have hrhs_nn : 0 ≤ ρ₁ * r * ((ρ₁ + ρ₁⁻¹) - (r + r⁻¹)) :=
          mul_nonneg (by positivity) (by linarith [hx.2, hr_add])
        rw [← hfac] at hrhs_nn
        have : 0 ≤ ρ₁ - r := nonneg_of_mul_nonneg_left hrhs_nn hprod_pos
        linarith
    rw [← hr_add, chebyshev_S_eval_add_inv hr0.ne']
    have hq_nn : 0 ≤ qNat (r ^ 2) (n + 1) := (qNat_pos (sq_nonneg r) n).le
    have hS_nn : 0 ≤ r⁻¹ ^ n * qNat (r ^ 2) (n + 1) :=
      mul_nonneg (pow_nonneg (inv_nonneg.mpr hr0.le) n) hq_nn
    have hq_le : qNat (r ^ 2) (n + 1) ≤ ((n : ℝ) + 1) * r ^ (2 * n) := by
      rw [qNat_def]
      calc ∑ k ∈ Finset.range (n + 1), (r ^ 2) ^ k
          ≤ ∑ _k ∈ Finset.range (n + 1), r ^ (2 * n) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [← pow_mul]
            exact pow_le_pow_right₀ hr1 (by omega)
        _ = ((n + 1 : ℕ) : ℝ) * r ^ (2 * n) := by simp
        _ = ((n : ℝ) + 1) * r ^ (2 * n) := by push_cast; ring
    rw [abs_of_nonneg hS_nn]
    calc r⁻¹ ^ n * qNat (r ^ 2) (n + 1)
        ≤ r⁻¹ ^ n * (((n : ℝ) + 1) * r ^ (2 * n)) :=
          mul_le_mul_of_nonneg_left hq_le (pow_nonneg (inv_nonneg.mpr hr0.le) n)
      _ = ((n : ℝ) + 1) * ((r⁻¹ * r) ^ n * r ^ n) := by
          rw [mul_pow, show 2 * n = n + n by omega, pow_add]; ring
      _ = ((n : ℝ) + 1) * r ^ n := by rw [inv_mul_cancel₀ hr0.ne', one_pow, one_mul]
      _ ≤ ((n : ℝ) + 1) * ρ₁ ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr_le n) (by positivity)

private lemma continuousOn_tsum_chebyshev_S {ρ₁ : ℝ} (hρ₁ : 1 ≤ ρ₁) {c : ℕ → ℝ}
    (hc : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * |c n| * ρ₁ ^ n)) :
    ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, c n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x)
      (Set.Icc (-2) (ρ₁ + ρ₁⁻¹)) := by
  refine continuousOn_tsum (fun n ↦ by fun_prop) hc fun n x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc |c n| * |(Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x|
      ≤ |c n| * (((n : ℝ) + 1) * ρ₁ ^ n) :=
        mul_le_mul_of_nonneg_left (abs_chebyshev_S_eval_le_of_mem_Icc hρ₁ hx n) (abs_nonneg _)
    _ = ((n : ℝ) + 1) * |c n| * ρ₁ ^ n := by ring

private lemma tsum_mul_integral_chebyshev_S_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ρ₁ : ℝ} (hρ₁ : 1 ≤ ρ₁) (hsupp : μ.support ⊆ Set.Icc (-2) (ρ₁ + ρ₁⁻¹))
    {c : ℕ → ℝ} (hc : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * |c n| * ρ₁ ^ n))
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-2) (ρ₁ + ρ₁⁻¹))) :
    ∑' n : ℕ, c n * ∫ x, g x * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x ∂μ =
      ∫ x, g x * (∑' n : ℕ, c n * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x) ∂μ := by
  have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc (-2) (ρ₁ + ρ₁⁻¹) :=
    (ae_iff.mpr (Measure.measure_compl_support (μ := μ))).mono fun _ hx ↦ hsupp hx
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hB : ∀ x ∈ Set.Icc (-2) (ρ₁ + ρ₁⁻¹), ‖g x‖ ≤ B := fun x hx ↦
    (hB₀ x hx).trans (le_max_left _ _)
  let F : ℕ → ℝ → ℝ := fun n x ↦ c n * (g x * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦ by
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    exact (continuousOn_const.mul (hg.mul (by fun_prop : Continuous fun x : ℝ ↦
      (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x).continuousOn)).integrableOn_Icc
  have hF_norm : ∀ n : ℕ, ∫ x, ‖F n x‖ ∂μ ≤ B * (((n : ℝ) + 1) * |c n| * ρ₁ ^ n) := fun n ↦ by
    have hpt : ∀ᵐ x ∂μ, ‖F n x‖ ≤ B * (((n : ℝ) + 1) * |c n| * ρ₁ ^ n) := by
      filter_upwards [hae] with x hx
      dsimp [F]
      rw [abs_mul, abs_mul]
      have hgx : |g x| ≤ B := by simpa [Real.norm_eq_abs] using hB x hx
      calc |c n| * (|g x| * |(Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x|)
          ≤ |c n| * (B * (((n : ℝ) + 1) * ρ₁ ^ n)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hgx (abs_chebyshev_S_eval_le_of_mem_Icc hρ₁ hx n) (abs_nonneg _) hB_nn)
              (abs_nonneg _)
        _ = B * (((n : ℝ) + 1) * |c n| * ρ₁ ^ n) := by ring
    calc ∫ x, ‖F n x‖ ∂μ
        ≤ ∫ _ : ℝ, B * (((n : ℝ) + 1) * |c n| * ρ₁ ^ n) ∂μ :=
          integral_mono_ae (hF_int n).norm (integrable_const _) hpt
      _ = B * (((n : ℝ) + 1) * |c n| * ρ₁ ^ n) := by simp
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ x, ‖F n x‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hF_norm (hc.mul_left B)
  have h_lt : ∑' n : ℕ, ∫⁻ x, ‖F n x‖ₑ ∂μ < ∞ := by
    have heq : (fun n : ℕ ↦ ∫⁻ x, ‖F n x‖ₑ ∂μ) = fun n : ℕ ↦ ENNReal.ofReal (∫ x, ‖F n x‖ ∂μ) :=
      funext fun n ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF_int n)).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hsum_norm]
    exact ENNReal.ofReal_lt_top
  rw [show (fun n ↦ c n * ∫ x, g x * (Polynomial.Chebyshev.S ℝ (n : ℤ)).eval x ∂μ) =
      fun n ↦ ∫ x, F n x ∂μ from funext fun n ↦ (integral_const_mul _ _).symm,
    ← MeasureTheory.integral_tsum (fun n ↦ (hF_int n).1) h_lt.ne]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp [F]
  rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ by ring

private lemma tsum_motzkinWeightSum_mul_eq_iterate_tridiagOp (σ : ℝ) (L m : ℕ) (v : ℕ → ℝ) :
    (∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m b * v b) =
      ((tridiagOp σ 1)^[L] v) m := by
  have hfin : ∀ (L' m' : ℕ),
      (∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L' m' b * v b) =
      ∑ b ∈ Finset.range (m' + L' + 1),
        motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L' m' b * v b := fun L' m' ↦
    tsum_eq_sum fun b hb ↦ by
      rw [Finset.mem_range, not_lt] at hb
      rw [motzkinWeightSum_const_eq_zero_of_lt σ (by omega), zero_mul]
  induction L generalizing m with
  | zero =>
    rw [hfin 0 m]
    simp only [Function.iterate_zero, id_eq, motzkinWeightSum_zero]
    rw [Finset.sum_eq_single m (fun _ _ hn ↦ by simp [Ne.symm hn])
      (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm)]
    simp
  | succ L ih =>
    rw [hfin (L + 1) m, Function.iterate_succ_apply', tridiagOp_apply]
    have hsum_eq : ∀ k ≤ m + 1,
        ∑ n ∈ Finset.range (k + L + 1), motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L k n * v n =
          ∑ n ∈ Finset.range (m + (L + 1) + 1),
            motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L k n * v n := fun k hk ↦ by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hnk ↦ ?_
      rw [Finset.mem_range, not_lt] at hnk
      rw [motzkinWeightSum_const_eq_zero_of_lt σ (by omega), zero_mul]
    simp_rw [motzkinWeightSum_succ_left, one_mul, add_mul, mul_assoc]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← hsum_eq (m + 1) le_rfl, ← hfin L (m + 1), ih (m + 1),
      ← hsum_eq m (by omega), ← hfin L m, ih m]
    cases m with
    | zero => simp; ring
    | succ m' =>
      simp only [show m' + 1 ≠ 0 by omega, ↓reduceIte, add_tsub_cancel_right, inv_one, one_mul]
      rw [← hsum_eq m' (by omega), ← hfin L m', ih m']
      ring

private lemma motzkinConstNormConst_geom_eq_integral_motzkinMuRho
    {σ ρ₁ : ℝ} (hσ : 0 ≤ σ) (hρ₁ : 1 ≤ ρ₁) {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ₁ ^ n)) (L : ℕ) :
    motzkinConstNormConst α (fun n ↦ ρ₁ ^ n) σ L =
      ∫ x, chebyshevGeneratingPhi α 1 x * (x + σ) ^ L ∂(motzkinMuRho ρ₁) := by
  have hρ₁_pos : 0 < ρ₁ := by linarith
  have _ := isProbabilityMeasure_motzkinMuRho hρ₁_pos.le
  have hs₀ := summable_alpha_mul_pow hα hρ₁ hs
  have hs₁ := summable_succ_mul_alpha_mul_pow hα hρ₁ hs
  have hnorm := summable_motzkinNormConst_of_geom hσ hρ₁_pos hα hs₀ L
  have hrow : ∀ m : ℕ, Summable (fun n : ℕ ↦
      α m * motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m n * ρ₁ ^ n) := fun m ↦
    summable_of_ne_finset_zero (s := Finset.range (m + L + 1)) fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      rw [motzkinWeightSum_const_eq_zero_of_lt σ (by omega), mul_zero, zero_mul]
  rw [motzkinConstNormConst_def, hnorm.tsum_prod' hrow]
  have hterm : ∀ m : ℕ, (∑' n : ℕ, α m * motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m n * ρ₁ ^ n) =
      α m * ∫ x, (x + σ) ^ L * (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval x
        ∂(motzkinMuRho ρ₁) := fun m ↦ by
    simp_rw [mul_assoc]
    rw [tsum_mul_left, tsum_motzkinWeightSum_mul_eq_iterate_tridiagOp,
      iterate_tridiagOp_geom_eq_integral_motzkinMuRho hσ hρ₁_pos L m]
  simp_rw [hterm]
  have hc : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * |α n| * ρ₁ ^ n) := by
    simpa [abs_of_nonneg (hα _)] using hs₁
  rw [tsum_mul_integral_chebyshev_S_eq (g := fun x : ℝ ↦ (x + σ) ^ L)
    hρ₁ (support_motzkinMuRho_subset hρ₁) hc
    (((continuous_id.add continuous_const).pow L).continuousOn)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [chebyshevGeneratingPhi_def, one_pow, mul_one]
  ring

private lemma tendsto_motzkinConstNormConst_geom_div_integral
    {σ ρ₁ : ℝ} (hσ : 0 < σ) (hρ₁ : 1 ≤ ρ₁) {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ₁ ^ n)) :
    Tendsto (fun L : ℕ ↦
        motzkinConstNormConst α (fun n ↦ ρ₁ ^ n) σ L /
          (∫ x, (x + σ) ^ L ∂(motzkinMuRho ρ₁)))
      atTop (𝓝 (motzkinInitAlphaRhoNormConst α ρ₁)) := by
  have hs₁ := summable_succ_mul_alpha_mul_pow hα hρ₁ hs
  have hc : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * |α n| * ρ₁ ^ n) := by
    simpa [abs_of_nonneg (hα _)] using hs₁
  have hcont : ContinuousOn (fun x : ℝ ↦ chebyshevGeneratingPhi α 1 x)
      (Set.Icc (-2) (ρ₁ + ρ₁⁻¹)) := by
    simp only [chebyshevGeneratingPhi_def, one_pow, mul_one]
    exact continuousOn_tsum_chebyshev_S hρ₁ hc
  have hlim := tendsto_motzkinMuRho_ratio hσ hρ₁ hcont
  have hval : chebyshevGeneratingPhi α 1 (ρ₁ + ρ₁⁻¹) = motzkinInitAlphaRhoNormConst α ρ₁ := by
    simp [chebyshevGeneratingPhi_def, motzkinInitAlphaRhoNormConst_def]
  rw [hval] at hlim
  exact hlim.congr fun L ↦ by
    rw [motzkinConstNormConst_geom_eq_integral_motzkinMuRho hσ.le hρ₁ hα hs L]

/-! ### Section 4: Ratio Limit `\eqref{previously}` and Non-Tightness (Theorem 1.5(a)) -/

private lemma ae_mem_Ioo_semicircleReal_zero_one :
    ∀ᵐ x ∂(semicircleReal 0 1), x ∈ Set.Ioo (-2 : ℝ) 2 := by
  have hIcc : ∀ᵐ x ∂(semicircleReal 0 1), x ∈ Set.Icc (-2 : ℝ) 2 := by
    simpa using ae_mem_Icc_semicircleReal 0 1
  have hnull : (semicircleReal 0 1) ({-2, 2} : Set ℝ) = 0 := by
    rw [semicircleReal_eq_withDensity 0 zero_lt_one]
    exact withDensity_absolutelyContinuous _ _ (by
      rw [Set.insert_eq, measure_union_null_iff]
      exact ⟨measure_singleton _, measure_singleton _⟩)
  filter_upwards [hIcc, compl_mem_ae_iff.mpr hnull] with x hx hne
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hne.1), lt_of_le_of_ne hx.2 hne.2⟩

private lemma tendsto_semicircle_div_motzkinMuRho_zero
    {σ ρ₁ : ℝ} (hσ : 0 < σ) (hρ₁ : 1 ≤ ρ₁) :
    Tendsto (fun L : ℕ ↦
        (∫ x, (x + σ) ^ L ∂(semicircleReal 0 1)) /
          (∫ x, (x + σ) ^ L ∂(motzkinMuRho ρ₁)))
      atTop (𝓝 0) := by
  have hρ₁_pos : 0 < ρ₁ := by linarith
  let F : ℝ → ℝ := fun x ↦ 1 - x * ρ₁ + ρ₁ ^ 2
  have hF_cont : ContinuousOn F (Set.Icc (-2) (ρ₁ + ρ₁⁻¹)) := by dsimp [F]; fun_prop
  have hF_end : F (ρ₁ + ρ₁⁻¹) = 0 := by
    dsimp [F]
    field_simp [hρ₁_pos.ne']
    ring
  have hlim := tendsto_motzkinMuRho_ratio hσ hρ₁ hF_cont
  rw [hF_end] at hlim
  refine hlim.congr fun L ↦ ?_
  congr 1
  have hcont_prod : ContinuousOn (fun x : ℝ ↦ F x * (x + σ) ^ L)
      (Set.Icc (-2) (max 2 (ρ₁ + ρ₁⁻¹))) := by dsimp [F]; fun_prop
  rw [integral_motzkinMuRho hρ₁_pos hcont_prod, hF_end, zero_mul, mul_zero, add_zero]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_semicircleReal_zero_one] with x hx
  have hquad_pos : 0 < 1 - x * ρ₁ + ρ₁ ^ 2 := by
    have h2x : 0 < 2 - x := sub_pos.mpr hx.2
    have hsq : 0 ≤ (1 - ρ₁) ^ 2 := sq_nonneg _
    have hid : 1 - x * ρ₁ + ρ₁ ^ 2 = (1 - ρ₁) ^ 2 + ρ₁ * (2 - x) := by ring
    nlinarith
  dsimp [F]
  exact div_eq_of_eq_mul hquad_pos.ne' (by ring)

/-- For `σ > 0`, `ρ₁ ≥ 1`, nonnegative left weights `α` with `α m₀ > 0` and `∑ n α_n ρ₁^n < ∞`,
and every `z₁ ∈ (0, ρ₁⁻¹)`, the right-endpoint generating function `𝔼[z₁^{γ_L^{(L)}}]` under
`motzkinPathMeasure` with geometric right weights `β_n = ρ₁^n` converges to `0` as `L → ∞`. -/
theorem tendsto_endpoint_zpow_zero_of_geom {σ ρ₁ : ℝ} (hσ : 0 < σ) (hρ₁ : 1 ≤ ρ₁)
    {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) (hm₀ : ∃ m₀, 0 < α m₀)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ₁ ^ n))
    {z₁ : ℝ} (hz₁ : z₁ ∈ Set.Ioo (0 : ℝ) ρ₁⁻¹) :
    Tendsto (fun L : ℕ ↦
        ∫ γ, z₁ ^ γ.2.1
          ∂(motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L))
      atTop (𝓝 0) := by
  have hρ₁_pos : 0 < ρ₁ := by linarith
  have hz₁_pos : 0 < z₁ := hz₁.1
  have hz₁_lt_inv : z₁ < ρ₁⁻¹ := hz₁.2
  have hz₁_lt_one : z₁ < 1 := lt_of_lt_of_le hz₁_lt_inv (inv_le_one_of_one_le₀ hρ₁)
  have hzr_pos : 0 < z₁ * ρ₁ := mul_pos hz₁_pos hρ₁_pos
  have hzr_lt_one : z₁ * ρ₁ < 1 := by
    calc z₁ * ρ₁ < ρ₁⁻¹ * ρ₁ := mul_lt_mul_of_pos_right hz₁_lt_inv hρ₁_pos
      _ = 1 := inv_mul_cancel₀ hρ₁_pos.ne'
  have hs₀ := summable_alpha_mul_pow hα hρ₁ hs
  have hs₁ := summable_succ_mul_alpha_mul_pow hα hρ₁ hs
  have hc : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * |α n| * ρ₁ ^ n) := by
    simpa [abs_of_nonneg (hα _)] using hs₁
  have hc1 : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * |α n| * (1 : ℝ) ^ n) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hc
    have hpow : (1 : ℝ) ^ n ≤ ρ₁ ^ n := pow_le_pow_left₀ zero_le_one hρ₁ n
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hsupp_sc1 : (semicircleReal 0 1).support ⊆ Set.Icc (-2) ((1 : ℝ) + (1 : ℝ)⁻¹) := by
    have h1 : (semicircleReal 0 1).support ⊆ Set.Icc (-2) 2 := by simp [support_semicircleReal]
    have h2 : (1 : ℝ) + (1 : ℝ)⁻¹ = 2 := by norm_num
    rwa [h2]
  have hquad_pos : ∀ x ∈ Set.Icc (-2 : ℝ) 2, 0 < 1 - x * (z₁ * ρ₁) + (z₁ * ρ₁) ^ 2 := by
    intro x hx
    have hsq : 0 < (1 - z₁ * ρ₁) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hzr_lt_one.ne')
    have h2x : 0 ≤ (z₁ * ρ₁) * (2 - x) := mul_nonneg hzr_pos.le (sub_nonneg.mpr hx.2)
    have hid : 1 - x * (z₁ * ρ₁) + (z₁ * ρ₁) ^ 2 =
        (1 - z₁ * ρ₁) ^ 2 + (z₁ * ρ₁) * (2 - x) := by ring
    linarith
  have hquad_pos1 : ∀ x ∈ Set.Icc (-2) ((1 : ℝ) + (1 : ℝ)⁻¹),
      0 < 1 - x * (z₁ * ρ₁) + (z₁ * ρ₁) ^ 2 := by
    have h2 : (1 : ℝ) + (1 : ℝ)⁻¹ = 2 := by norm_num
    rwa [h2]
  have hnum_eq : ∀ L : ℕ,
      (∑' m : ℕ, α m *
        (∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m b * (z₁ ^ b * ρ₁ ^ b))) =
      ∫ x, (chebyshevGeneratingPhi α 1 x / (1 - x * (z₁ * ρ₁) + (z₁ * ρ₁) ^ 2)) *
        (x + σ) ^ L ∂(semicircleReal 0 1) := by
    intro L
    have hterm : ∀ m : ℕ,
        α m * (∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) L m b * (z₁ ^ b * ρ₁ ^ b)) =
        α m * ∫ x, ((x + σ) ^ L / (1 - x * (z₁ * ρ₁) + (z₁ * ρ₁) ^ 2)) *
          (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval x ∂(semicircleReal 0 1) := by
      intro m
      congr 1
      simp_rw [← mul_pow]
      rw [tsum_motzkinWeightSum_mul_eq_iterate_tridiagOp,
        iterate_tridiagOp_geom_eq_integral_motzkinMuRho hσ.le hzr_pos L m,
        integral_motzkinMuRho hzr_pos (by fun_prop)]
      have hle : 1 - 1 / (z₁ * ρ₁) ^ 2 ≤ 0 := by
        have : 1 ≤ 1 / (z₁ * ρ₁) ^ 2 :=
          (le_div_iff₀ (sq_pos_of_pos hzr_pos)).mpr (by nlinarith)
        linarith
      rw [max_eq_left hle, zero_mul, add_zero]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      ring
    simp_rw [hterm]
    have hg_cont : ContinuousOn
        (fun x : ℝ ↦ (x + σ) ^ L / (1 - x * (z₁ * ρ₁) + (z₁ * ρ₁) ^ 2))
        (Set.Icc (-2) ((1 : ℝ) + (1 : ℝ)⁻¹)) :=
      ((continuous_id.add continuous_const).pow L).continuousOn.div
        (by fun_prop) fun x hx ↦ (hquad_pos1 x hx).ne'
    rw [tsum_mul_integral_chebyshev_S_eq (le_rfl : (1 : ℝ) ≤ 1) hsupp_sc1 hc1 hg_cont]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [chebyshevGeneratingPhi_def, one_pow, mul_one]
    ring
  have hF1_cont : ContinuousOn
      (fun x : ℝ ↦ chebyshevGeneratingPhi α 1 x / (1 - x * (z₁ * ρ₁) + (z₁ * ρ₁) ^ 2))
      (Set.Icc (-2) 2) := by
    have hphi : ContinuousOn (fun x : ℝ ↦ chebyshevGeneratingPhi α 1 x) (Set.Icc (-2) 2) := by
      have h2 : (1 : ℝ) + (1 : ℝ)⁻¹ = 2 := by norm_num
      have hcont1 := continuousOn_tsum_chebyshev_S (le_rfl : (1 : ℝ) ≤ 1) hc1
      rw [h2] at hcont1
      simp only [chebyshevGeneratingPhi_def, one_pow, mul_one]
      exact hcont1
    exact hphi.div (by fun_prop) fun x hx ↦ (hquad_pos x hx).ne'
  have hlim1 := tendsto_integral_div_integral_semicircleReal hσ hF1_cont
  have hlim2 := tendsto_semicircle_div_motzkinMuRho_zero hσ hρ₁
  have hlim3 := tendsto_motzkinConstNormConst_geom_div_integral hσ hρ₁ hα hs
  have hC_pos : motzkinInitAlphaRhoNormConst α ρ₁ ≠ 0 :=
    (motzkinInitAlphaRhoNormConst_pos hα hm₀ hρ₁_pos
      (summable_motzkinInitAlphaRhoNormConst hα hρ₁ hs)).ne'
  have hcomb : Tendsto (fun L : ℕ ↦
      ((∫ x, (chebyshevGeneratingPhi α 1 x / (1 - x * (z₁ * ρ₁) + (z₁ * ρ₁) ^ 2)) *
          (x + σ) ^ L ∂(semicircleReal 0 1)) / (∫ x, (x + σ) ^ L ∂(semicircleReal 0 1))) *
      ((∫ x, (x + σ) ^ L ∂(semicircleReal 0 1)) / (∫ x, (x + σ) ^ L ∂(motzkinMuRho ρ₁))) /
      (motzkinConstNormConst α (fun n ↦ ρ₁ ^ n) σ L /
        (∫ x, (x + σ) ^ L ∂(motzkinMuRho ρ₁))))
      atTop (𝓝 ((chebyshevGeneratingPhi α 1 2 /
        (1 - 2 * (z₁ * ρ₁) + (z₁ * ρ₁) ^ 2)) * 0 / motzkinInitAlphaRhoNormConst α ρ₁)) :=
    (hlim1.mul hlim2).div hlim3 hC_pos
  rw [mul_zero, zero_div] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_pos_integral_add_pow_motzkinMuRho hσ hρ₁] with L hden_mu
  have hden_sc : (∫ x, (x + σ) ^ L ∂(semicircleReal 0 1)) ≠ 0 :=
    (integral_add_pow_semicircleReal_pos hσ L).ne'
  have hsplit := integral_motzkinPathMeasure_split_eq (Nat.zero_le L) hσ.le hρ₁_pos hα
    (fun n ↦ pow_nonneg hρ₁_pos.le n)
    (motzkinConstNormConst_pos_of_geom hσ hρ₁_pos hα hs₀ hm₀ L)
    (summable_motzkinNormConst_of_geom hσ.le hρ₁_pos hα hs₀ L)
    1 z₁ ![] ![] (C := 1) (fun n ↦ by
      rw [abs_mul, abs_pow, abs_pow, abs_of_pos hz₁_pos, abs_of_pos hρ₁_pos]
      exact mul_le_mul_of_nonneg_right (pow_le_one₀ hz₁_pos.le hz₁_lt_one.le)
        (pow_nonneg hρ₁_pos.le n))
    (by simpa [abs_of_nonneg (hα _)] using hs₀)
  simp only [one_pow, one_mul, Finset.univ_eq_empty, Finset.prod_empty, mul_one, List.ofFn_zero,
    List.foldr_nil, List.foldl_nil, Nat.sub_zero] at hsplit
  rw [div_mul_div_cancel₀ hden_sc, div_div_div_cancel_right₀ hden_mu.ne', hsplit, hnum_eq L]

/-- Non-tightness of the right endpoint under geometric right weights: for `σ > 0`, `ρ₁ ≥ 1`,
`α ≥ 0` with `α m₀ > 0` and `∑ n α_n ρ₁^n < ∞`, and every bound `M : ℕ`,
`lim_{L → ∞} Pr_L(γ_L^{(L)} ≤ M) = 0`. -/
theorem tendsto_endpoint_le_real_zero_of_geom {σ ρ₁ : ℝ} (hσ : 0 < σ) (hρ₁ : 1 ≤ ρ₁)
    {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) (hm₀ : ∃ m₀, 0 < α m₀)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ₁ ^ n)) (M : ℕ) :
    Tendsto (fun L : ℕ ↦
        (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L).real
          {γ | γ.2.1 ≤ M})
      atTop (𝓝 0) := by
  have hρ₁_pos : 0 < ρ₁ := by linarith
  have hs₀ := summable_alpha_mul_pow hα hρ₁ hs
  let z₁ : ℝ := (2 * ρ₁)⁻¹
  have hz₁_pos : 0 < z₁ := inv_pos.mpr (by positivity)
  have hz₁_lt_inv : z₁ < ρ₁⁻¹ := inv_strictAnti₀ hρ₁_pos (by linarith)
  have hz₁_le_one : z₁ ≤ 1 := (inv_le_one_of_one_le₀ (by linarith : 1 ≤ 2 * ρ₁))
  have hzM_pos : 0 < z₁ ^ M := pow_pos hz₁_pos M
  have hlim := (tendsto_endpoint_zpow_zero_of_geom hσ hρ₁ hα hm₀ hs ⟨hz₁_pos, hz₁_lt_inv⟩).const_mul
    (z₁ ^ M)⁻¹
  rw [mul_zero] at hlim
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun L ↦ ?_) hlim
  let μ : Measure (MotzkinPathSpace L) :=
    motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L
  have hnn : ∀ γ : MotzkinPathSpace L,
      0 ≤ α γ.1 * motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) γ.2.2 * ρ₁ ^ γ.2.1 :=
    fun γ ↦ mul_nonneg (mul_nonneg (hα γ.1)
      (motzkinPathWeight₃_nonneg (fun _ ↦ zero_le_one) (fun _ ↦ hσ.le)
        (fun _ ↦ zero_le_one) γ.2.2)) (pow_nonneg hρ₁_pos.le γ.2.1)
  have hs_w : Summable (fun γ : MotzkinPathSpace L ↦
      α γ.1 * motzkinPathWeight₃ (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) γ.2.2 * ρ₁ ^ γ.2.1) :=
    summable_motzkinPathSpace_weight_of_nonneg (fun _ ↦ zero_le_one) (fun _ ↦ hσ.le)
      (fun _ ↦ zero_le_one) hα (fun n ↦ pow_nonneg hρ₁_pos.le n)
      (by simpa [motzkinWeightSum₃_const_eq] using
        summable_motzkinNormConst_of_geom hσ.le hρ₁_pos hα hs₀ L)
  have hpos : 0 < motzkinNormConst (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L :=
    motzkinConstNormConst_pos_of_geom hσ hρ₁_pos hα hs₀ hm₀ L
  have _ := isProbabilityMeasure_motzkinPathMeasure hnn hpos hs_w
  have hmeas_set : MeasurableSet {γ : MotzkinPathSpace L | γ.2.1 ≤ M} :=
    (Set.to_countable _).measurableSet
  have hint_ind : Integrable ({γ : MotzkinPathSpace L | γ.2.1 ≤ M}.indicator fun _ ↦ z₁ ^ M) μ :=
    (integrable_const (z₁ ^ M)).indicator hmeas_set
  have hint_pow : Integrable (fun γ : MotzkinPathSpace L ↦ z₁ ^ γ.2.1) μ :=
    integrable_motzkinPathMeasure_of_bdd hnn hpos hs_w (B := 1) fun γ ↦ by
      rw [abs_pow, abs_of_pos hz₁_pos]
      exact pow_le_one₀ hz₁_pos.le hz₁_le_one
  have hle_int : z₁ ^ M * μ.real {γ | γ.2.1 ≤ M} ≤ ∫ γ, z₁ ^ γ.2.1 ∂μ := by
    calc z₁ ^ M * μ.real {γ | γ.2.1 ≤ M}
        = ∫ γ, ({γ : MotzkinPathSpace L | γ.2.1 ≤ M}.indicator fun _ ↦ z₁ ^ M) γ ∂μ := by
          rw [integral_indicator_const _ hmeas_set, smul_eq_mul, mul_comm]
      _ ≤ ∫ γ, z₁ ^ γ.2.1 ∂μ := by
          refine integral_mono hint_ind hint_pow fun γ ↦ ?_
          by_cases hγ : γ.2.1 ≤ M
          · rw [Set.indicator_of_mem hγ]
            exact pow_le_pow_of_le_one hz₁_pos.le hz₁_le_one hγ
          · rw [Set.indicator_of_notMem hγ]
            exact pow_nonneg hz₁_pos.le _
  exact (le_inv_mul_iff₀ hzM_pos).mpr hle_int

/-! ### Section 4: Finite-Prefix PGF Asymptotics (`\eqref{*-rho}`–`\eqref{eq:t}`) -/

private lemma continuous_listFoldr_tridiagOp_chebyshev (σ : ℝ) :
    ∀ (ts : List ℝ) (m : ℕ),
      Continuous (fun x : ℝ ↦
        ((ts.foldr (fun r u ↦ tridiagOp σ r u)
          (fun a ↦ (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x))) m)
  | [], _ => by dsimp; fun_prop
  | r :: ts, m => by
    simp only [List.foldr_cons, tridiagOp_apply]
    have h0 : Continuous (fun x : ℝ ↦ if m = 0 then (0 : ℝ) else
        r⁻¹ * (ts.foldr (fun r' u ↦ tridiagOp σ r' u)
          (fun a ↦ (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x)) (m - 1)) := by
      split_ifs
      · exact continuous_const
      · exact (continuous_listFoldr_tridiagOp_chebyshev σ ts (m - 1)).const_mul r⁻¹
    exact (h0.add ((continuous_listFoldr_tridiagOp_chebyshev σ ts m).const_mul σ)).add
      ((continuous_listFoldr_tridiagOp_chebyshev σ ts (m + 1)).const_mul r)

private lemma listFoldr_tridiagOp_integral_mul_chebyshev_eq
    (σ : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] {ρ₁ : ℝ} (hρ₁ : 1 ≤ ρ₁)
    (hsupp : μ.support ⊆ Set.Icc (-2) (ρ₁ + ρ₁⁻¹))
    {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc (-2) (ρ₁ + ρ₁⁻¹))) :
    ∀ (ts : List ℝ) (m : ℕ),
      ((ts.foldr (fun r u ↦ tridiagOp σ r u)
        (fun a ↦ ∫ x, w x * (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x ∂μ))) m =
      ∫ x, w x *
        ((ts.foldr (fun r u ↦ tridiagOp σ r u)
          (fun a ↦ (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x))) m ∂μ
  | [], _ => rfl
  | r :: ts, m => by
    have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc (-2) (ρ₁ + ρ₁⁻¹) :=
      (ae_iff.mpr (Measure.measure_compl_support (μ := μ))).mono fun _ hx ↦ hsupp hx
    have hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ w x *
        ((ts.foldr (fun r' u ↦ tridiagOp σ r' u)
          (fun a ↦ (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x))) k) μ := fun k ↦ by
      rw [← Measure.restrict_eq_self_of_ae_mem hae]
      exact (hw.mul (continuous_listFoldr_tridiagOp_chebyshev σ ts k).continuousOn).integrableOn_Icc
    simp only [List.foldr_cons, tridiagOp_apply]
    cases m with
    | zero =>
      simp only [↓reduceIte, zero_add]
      rw [listFoldr_tridiagOp_integral_mul_chebyshev_eq σ μ hρ₁ hsupp hw ts 0,
        listFoldr_tridiagOp_integral_mul_chebyshev_eq σ μ hρ₁ hsupp hw ts 1,
        ← integral_const_mul σ, ← integral_const_mul r,
        ← integral_add ((hint 0).const_mul σ) ((hint 1).const_mul r)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      ring
    | succ m' =>
      simp only [show m' + 1 ≠ 0 by omega, ↓reduceIte, add_tsub_cancel_right]
      have h12 :
          (∫ x, r⁻¹ * (w x * ((ts.foldr (fun r' u ↦ tridiagOp σ r' u)
            (fun a ↦ (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x))) m') ∂μ) +
          (∫ x, σ * (w x * ((ts.foldr (fun r' u ↦ tridiagOp σ r' u)
            (fun a ↦ (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x))) (m' + 1)) ∂μ) =
          ∫ x, (((fun x ↦ r⁻¹ * (w x * ((ts.foldr (fun r' u ↦ tridiagOp σ r' u)
            (fun a ↦ (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x))) m')) +
            (fun x ↦ σ * (w x * ((ts.foldr (fun r' u ↦ tridiagOp σ r' u)
            (fun a ↦ (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x))) (m' + 1)))) x) ∂μ :=
        (integral_add ((hint m').const_mul r⁻¹) ((hint (m' + 1)).const_mul σ)).symm
      rw [listFoldr_tridiagOp_integral_mul_chebyshev_eq σ μ hρ₁ hsupp hw ts m',
        listFoldr_tridiagOp_integral_mul_chebyshev_eq σ μ hρ₁ hsupp hw ts (m' + 1),
        listFoldr_tridiagOp_integral_mul_chebyshev_eq σ μ hρ₁ hsupp hw ts (m' + 2),
        ← integral_const_mul r⁻¹, ← integral_const_mul σ, ← integral_const_mul r,
        h12,
        ← integral_add (((hint m').const_mul r⁻¹).add ((hint (m' + 1)).const_mul σ))
          ((hint (m' + 2)).const_mul r)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.add_apply]
      ring

private lemma continuousOn_tsum_alpha_listFoldr_chebyshev
    {σ ρ₁ : ℝ} (hρ₁ : 1 ≤ ρ₁) {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ₁ ^ n)) (ts : List ℝ) :
    ContinuousOn (fun x : ℝ ↦ ∑' m : ℕ, α m *
        ((ts.foldr (fun r w ↦ tridiagOp σ r w)
          (fun a ↦ (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x))) m)
      (Set.Icc (-2) (ρ₁ + ρ₁⁻¹)) := by
  let C : ℝ := (ts.map (fun r ↦ |r⁻¹| + |σ| + 2 * |r| * ρ₁)).prod * 1
  have hs₁ := summable_succ_mul_alpha_mul_pow hα hρ₁ hs
  refine continuousOn_tsum
    (fun m ↦ (continuous_const.mul (continuous_listFoldr_tridiagOp_chebyshev σ ts m)).continuousOn)
    (hs₁.mul_left C) fun m x hx ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hα m)]
  have hbd := abs_listFoldr_tridiagOp_le (σ := σ) (ρ := ρ₁) (C := 1) zero_le_one hρ₁
    (fun k ↦ by simpa only [one_mul] using abs_chebyshev_S_eval_le_of_mem_Icc hρ₁ hx k) ts m
  calc α m * |((ts.foldr (fun r w ↦ tridiagOp σ r w)
          (fun a ↦ (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x))) m|
      ≤ α m * (C * ((m : ℝ) + 1) * ρ₁ ^ m) := mul_le_mul_of_nonneg_left hbd (hα m)
    _ = C * (((m : ℝ) + 1) * α m * ρ₁ ^ m) := by ring

private lemma tsum_alpha_listFoldr_integral_mul_chebyshev_eq
    {σ ρ₁ : ℝ} (hρ₁ : 1 ≤ ρ₁) {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ₁ ^ n))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hsupp : μ.support ⊆ Set.Icc (-2) (ρ₁ + ρ₁⁻¹))
    (ts : List ℝ) {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc (-2) (ρ₁ + ρ₁⁻¹))) :
    (∑' m : ℕ, α m * ((ts.foldr (fun r u ↦ tridiagOp σ r u)
        (fun a ↦ ∫ x, w x * (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x ∂μ))) m) =
      ∫ x, (∑' m : ℕ, α m * ((ts.foldr (fun r u ↦ tridiagOp σ r u)
        (fun a ↦ (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x))) m) * w x ∂μ := by
  have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc (-2) (ρ₁ + ρ₁⁻¹) :=
    (ae_iff.mpr (Measure.measure_compl_support (μ := μ))).mono fun _ hx ↦ hsupp hx
  let C : ℝ := (ts.map (fun r ↦ |r⁻¹| + |σ| + 2 * |r| * ρ₁)).prod * 1
  have hC_nn : 0 ≤ C := mul_nonneg
    (List.prod_nonneg fun y hy ↦ by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hy; positivity)
    zero_le_one
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  let B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hB : ∀ x ∈ Set.Icc (-2) (ρ₁ + ρ₁⁻¹), ‖w x‖ ≤ B := fun x hx ↦
    (hB₀ x hx).trans (le_max_left _ _)
  have hs₁ := summable_succ_mul_alpha_mul_pow hα hρ₁ hs
  let F : ℕ → ℝ → ℝ := fun m x ↦ α m * ((ts.foldr (fun r u ↦ tridiagOp σ r u)
      (fun a ↦ (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x))) m * w x
  have hF_int : ∀ m : ℕ, Integrable (F m) μ := fun m ↦ by
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    exact ((continuous_const.mul
      (continuous_listFoldr_tridiagOp_chebyshev σ ts m)).continuousOn.mul hw).integrableOn_Icc
  have hF_norm : ∀ m : ℕ, ∫ x, ‖F m x‖ ∂μ ≤ (B * C) * (((m : ℝ) + 1) * α m * ρ₁ ^ m) := fun m ↦ by
    have hpt : ∀ᵐ x ∂μ, ‖F m x‖ ≤ (B * C) * (((m : ℝ) + 1) * α m * ρ₁ ^ m) := by
      filter_upwards [hae] with x hx
      dsimp [F]
      rw [abs_mul, abs_mul, abs_of_nonneg (hα m)]
      have hbd := abs_listFoldr_tridiagOp_le (σ := σ) (ρ := ρ₁) (C := 1) zero_le_one hρ₁
        (fun k ↦ by simpa only [one_mul] using abs_chebyshev_S_eval_le_of_mem_Icc hρ₁ hx k) ts m
      have hwx : |w x| ≤ B := by simpa [Real.norm_eq_abs] using hB x hx
      calc α m * |((ts.foldr (fun r u ↦ tridiagOp σ r u)
              (fun a ↦ (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x))) m| * |w x|
          ≤ α m * (C * ((m : ℝ) + 1) * ρ₁ ^ m) * B :=
            mul_le_mul (mul_le_mul_of_nonneg_left hbd (hα m)) hwx (abs_nonneg _)
              (mul_nonneg (hα m) (by positivity))
        _ = (B * C) * (((m : ℝ) + 1) * α m * ρ₁ ^ m) := by ring
    calc ∫ x, ‖F m x‖ ∂μ
        ≤ ∫ _ : ℝ, (B * C) * (((m : ℝ) + 1) * α m * ρ₁ ^ m) ∂μ :=
          integral_mono_ae (hF_int m).norm (integrable_const _) hpt
      _ = (B * C) * (((m : ℝ) + 1) * α m * ρ₁ ^ m) := by simp
  have hsum_norm : Summable (fun m : ℕ ↦ ∫ x, ‖F m x‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hF_norm (hs₁.mul_left (B * C))
  have h_lt : ∑' m : ℕ, ∫⁻ x, ‖F m x‖ₑ ∂μ < ∞ := by
    have heq : (fun m : ℕ ↦ ∫⁻ x, ‖F m x‖ₑ ∂μ) = fun m : ℕ ↦ ENNReal.ofReal (∫ x, ‖F m x‖ ∂μ) :=
      funext fun m ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF_int m)).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hsum_norm]
    exact ENNReal.ofReal_lt_top
  have hterm : ∀ m : ℕ, α m * ((ts.foldr (fun r u ↦ tridiagOp σ r u)
      (fun a ↦ ∫ x, w x * (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x ∂μ))) m =
      ∫ x, F m x ∂μ := fun m ↦ by
    rw [listFoldr_tridiagOp_integral_mul_chebyshev_eq σ μ hρ₁ hsupp hw ts m, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp [F]
    ring
  simp_rw [hterm]
  rw [← MeasureTheory.integral_tsum (fun m ↦ (hF_int m).1) h_lt.ne]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp [F]
  rw [tsum_mul_right]

private lemma tendsto_prefix_pgf_of_geom {σ ρ₁ : ℝ} (hσ : 0 < σ) (hρ₁ : 1 ≤ ρ₁)
    {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) (hm₀ : ∃ m₀, 0 < α m₀)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ₁ ^ n))
    {z₀ : ℝ} (hz₀ : z₀ ∈ Set.Ioo (0 : ℝ) 1)
    {K₁ K₂ : ℕ} (t : Fin K₁ → ℝ) (s : Fin K₂ → ℝ)
    (ht : ∀ j, t j ∈ Set.Ioo (0 : ℝ) 1) (hs_ioo : ∀ j, s j ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun L : ℕ ↦
        ∫ γ, z₀ ^ γ.1 *
          (∏ j : Fin K₁, t j ^
            ((motzkinForwardPath L γ (j.1 + 1) : ℤ) - (motzkinForwardPath L γ j.1 : ℤ))) *
          (∏ j : Fin K₂, s j ^ motzkinReversedStep L γ ⟨j.1 + 1, Nat.succ_pos j.1⟩)
          ∂(motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L))
      atTop (𝓝 (∫ p : (ℕ → ℕ) × (ℕ+ → ℤ),
        z₀ ^ (p.1 0) *
          (∏ j : Fin K₁, t j ^ ((p.1 (j.1 + 1) : ℤ) - (p.1 j.1 : ℤ))) *
          (∏ j : Fin K₂, s j ^ (p.2 ⟨j.1 + 1, Nat.succ_pos j.1⟩))
          ∂((motzkinQChainLaw σ ρ₁ α).prod (motzkinXiSeqLaw σ ρ₁)))) := by
  have hρ₁_pos : 0 < ρ₁ := by linarith
  have _ := isProbabilityMeasure_motzkinMuRho hρ₁_pos.le
  have hz₀_pos : 0 < z₀ := hz₀.1
  have hz₀_le : z₀ ≤ 1 := hz₀.2.le
  have hs₀ := summable_alpha_mul_pow hα hρ₁ hs
  have hs₁ := summable_succ_mul_alpha_mul_pow hα hρ₁ hs
  let α' : ℕ → ℝ := fun m ↦ z₀ ^ m * α m
  have hα' : ∀ m, 0 ≤ α' m := fun m ↦ mul_nonneg (pow_nonneg hz₀_pos.le m) (hα m)
  have hs' : Summable (fun m : ℕ ↦ (m : ℝ) * α' m * ρ₁ ^ m) := by
    refine Summable.of_nonneg_of_le (fun m ↦ by dsimp [α']; positivity [hα m]) (fun m ↦ ?_) hs
    dsimp [α']
    have hpow : z₀ ^ m ≤ 1 := pow_le_one₀ hz₀_pos.le hz₀_le
    have hnn : 0 ≤ (m : ℝ) * α m * ρ₁ ^ m := by positivity [hα m]
    calc (m : ℝ) * (z₀ ^ m * α m) * ρ₁ ^ m
        = z₀ ^ m * ((m : ℝ) * α m * ρ₁ ^ m) := by ring
      _ ≤ 1 * ((m : ℝ) * α m * ρ₁ ^ m) := mul_le_mul_of_nonneg_right hpow hnn
      _ = (m : ℝ) * α m * ρ₁ ^ m := one_mul _
  have hs'₁ := summable_succ_mul_alpha_mul_pow hα' hρ₁ hs'
  have ht_pos : ∀ j, 0 < t j := fun j ↦ (ht j).1
  have hs_pos : ∀ j, 0 < s j := fun j ↦ (hs_ioo j).1
  obtain ⟨R, hR_supp, hR_eq⟩ :=
    tridiagOp_listFoldl_geom_sub σ hρ₁_pos.ne' s (fun j ↦ (hs_pos j).ne')
  let cs : ℝ := ∏ j : Fin K₂, (s j / ρ₁ + σ + ρ₁ / s j)
  let F_left : ℝ → ℝ := fun x ↦ ∑' m : ℕ, α' m *
    ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w)
      (fun a ↦ (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x)) m
  have hF_left_cont : ContinuousOn F_left (Set.Icc (-2) (ρ₁ + ρ₁⁻¹)) :=
    continuousOn_tsum_alpha_listFoldr_chebyshev hρ₁ hα' hs' (List.ofFn t)
  have hC_pos : motzkinInitAlphaRhoNormConst α ρ₁ ≠ 0 :=
    (motzkinInitAlphaRhoNormConst_pos hα hm₀ hρ₁_pos
      (summable_motzkinInitAlphaRhoNormConst hα hρ₁ hs)).ne'
  have hden_rho : ρ₁ + ρ₁⁻¹ + σ ≠ 0 := by positivity
  let G : ℝ → ℝ := fun x ↦ (x + σ) ^ (K₁ + K₂)
  have hG_cont : ContinuousOn G (Set.Icc (-2) (ρ₁ + ρ₁⁻¹)) := by dsimp [G]; fun_prop
  have hG_pos : G (ρ₁ + ρ₁⁻¹) ≠ 0 := by
    dsimp [G]
    have : 0 < ρ₁ + ρ₁⁻¹ + σ := by positivity
    positivity
  have htarget_eq : cs * F_left (ρ₁ + ρ₁⁻¹) * (G (ρ₁ + ρ₁⁻¹))⁻¹ /
      motzkinInitAlphaRhoNormConst α ρ₁ =
      ∫ p : (ℕ → ℕ) × (ℕ+ → ℤ),
        z₀ ^ (p.1 0) *
          (∏ j : Fin K₁, t j ^ ((p.1 (j.1 + 1) : ℤ) - (p.1 j.1 : ℤ))) *
          (∏ j : Fin K₂, s j ^ (p.2 ⟨j.1 + 1, Nat.succ_pos j.1⟩))
          ∂((motzkinQChainLaw σ ρ₁ α).prod (motzkinXiSeqLaw σ ρ₁)) := by
    have hxi : (∏ j : Fin K₂, (s j * ρ₁⁻¹ + σ + ρ₁ * (s j)⁻¹) / (ρ₁ + ρ₁⁻¹ + σ)) =
        ∫ ω, (∏ j : Fin K₂, s j ^ (ω ⟨j.1 + 1, Nat.succ_pos j.1⟩))
          ∂(motzkinXiSeqLaw σ ρ₁) :=
      prod_motzkinXi_mgf_eq_integral_motzkinXiSeqLaw hσ.le hρ₁_pos s hs_pos
    have hq : (motzkinInitAlphaRhoNormConst α ρ₁ * (ρ₁ + ρ₁⁻¹ + σ) ^ K₁)⁻¹ *
        F_left (ρ₁ + ρ₁⁻¹) =
        ∫ x, z₀ ^ (x 0) * (∏ j : Fin K₁, t j ^ ((x (j.1 + 1) : ℤ) - (x j.1 : ℤ)))
          ∂(motzkinQChainLaw σ ρ₁ α) := by
      simpa [F_left, α'] using
        tsum_alpha_zpow_listFoldr_tridiagOp_chebyshev_eq_integral_qChainLaw
          hα hm₀ hρ₁ hs hσ.le hz₀_pos hz₀_le t ht_pos
    have hprod_int :
        ∫ p : (ℕ → ℕ) × (ℕ+ → ℤ),
          (z₀ ^ (p.1 0) * (∏ j : Fin K₁, t j ^ ((p.1 (j.1 + 1) : ℤ) - (p.1 j.1 : ℤ)))) *
            (∏ j : Fin K₂, s j ^ (p.2 ⟨j.1 + 1, Nat.succ_pos j.1⟩))
            ∂((motzkinQChainLaw σ ρ₁ α).prod (motzkinXiSeqLaw σ ρ₁)) =
        (∫ x, z₀ ^ (x 0) * (∏ j : Fin K₁, t j ^ ((x (j.1 + 1) : ℤ) - (x j.1 : ℤ)))
            ∂(motzkinQChainLaw σ ρ₁ α)) *
          (∫ ω, (∏ j : Fin K₂, s j ^ (ω ⟨j.1 + 1, Nat.succ_pos j.1⟩))
            ∂(motzkinXiSeqLaw σ ρ₁)) :=
      MeasureTheory.integral_prod_mul
        (fun x : ℕ → ℕ ↦ z₀ ^ (x 0) * (∏ j : Fin K₁, t j ^ ((x (j.1 + 1) : ℤ) - (x j.1 : ℤ))))
        (fun ω : ℕ+ → ℤ ↦ ∏ j : Fin K₂, s j ^ (ω ⟨j.1 + 1, Nat.succ_pos j.1⟩))
    rw [hprod_int, ← hq, ← hxi]
    have hcs_eq : cs = ∏ j : Fin K₂, (s j * ρ₁⁻¹ + σ + ρ₁ * (s j)⁻¹) :=
      Finset.prod_congr rfl fun j _ ↦ by simp only [div_eq_mul_inv]
    dsimp [G]
    rw [hcs_eq, pow_add, mul_inv, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp [hC_pos, hden_rho]
  have hev0 : ∀ᶠ L in atTop, 0 < ∫ x, (x + σ) ^ L ∂(motzkinMuRho ρ₁) :=
    eventually_pos_integral_add_pow_motzkinMuRho hσ hρ₁
  have hev1 : ∀ᶠ L in atTop,
      0 < ∫ x, (x + σ) ^ (L - (K₁ + K₂)) ∂(motzkinMuRho ρ₁) :=
    (tendsto_sub_atTop_nat (K₁ + K₂)).eventually hev0
  have hPhi_lim : Tendsto (fun L : ℕ ↦
      (cs * (∑' m : ℕ, α' m * ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w)
        (fun a ↦ ∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) a b *
          ρ₁ ^ b)) m)) / motzkinConstNormConst α (fun n ↦ ρ₁ ^ n) σ L)
      atTop (𝓝 (∫ p : (ℕ → ℕ) × (ℕ+ → ℤ),
        z₀ ^ (p.1 0) *
          (∏ j : Fin K₁, t j ^ ((p.1 (j.1 + 1) : ℤ) - (p.1 j.1 : ℤ))) *
          (∏ j : Fin K₂, s j ^ (p.2 ⟨j.1 + 1, Nat.succ_pos j.1⟩))
          ∂((motzkinQChainLaw σ ρ₁ α).prod (motzkinXiSeqLaw σ ρ₁)))) := by
    have hnum_eq : ∀ L : ℕ,
        (∑' m : ℕ, α' m * ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w)
          (fun a ↦ ∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) a b *
            ρ₁ ^ b)) m) =
        ∫ x, F_left x * (x + σ) ^ (L - K₁ - K₂) ∂(motzkinMuRho ρ₁) := by
      intro L
      have hv : (fun a : ℕ ↦ ∑' b : ℕ,
          motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) a b * ρ₁ ^ b) =
          fun a : ℕ ↦ ∫ x, (x + σ) ^ (L - K₁ - K₂) * (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x
            ∂(motzkinMuRho ρ₁) := funext fun a ↦ by
        rw [tsum_motzkinWeightSum_mul_eq_iterate_tridiagOp,
          iterate_tridiagOp_geom_eq_integral_motzkinMuRho hσ.le hρ₁_pos (L - K₁ - K₂) a]
      rw [hv]
      exact tsum_alpha_listFoldr_integral_mul_chebyshev_eq hρ₁ hα' hs'
        (motzkinMuRho ρ₁) (support_motzkinMuRho_subset hρ₁) (List.ofFn t) (by fun_prop)
    have h1 : Tendsto (fun L : ℕ ↦
        (∫ x, F_left x * (x + σ) ^ (L - K₁ - K₂) ∂(motzkinMuRho ρ₁)) /
          (∫ x, (x + σ) ^ (L - K₁ - K₂) ∂(motzkinMuRho ρ₁)))
        atTop (𝓝 (F_left (ρ₁ + ρ₁⁻¹))) := by
      have hsub : ∀ L : ℕ, L - K₁ - K₂ = L - (K₁ + K₂) := fun L ↦ by omega
      simp_rw [hsub]
      exact (tendsto_motzkinMuRho_ratio hσ hρ₁ hF_left_cont).comp
        (tendsto_sub_atTop_nat (K₁ + K₂))
    have h2_inv : Tendsto (fun L : ℕ ↦
        (∫ x, (x + σ) ^ L ∂(motzkinMuRho ρ₁)) /
          (∫ x, (x + σ) ^ (L - K₁ - K₂) ∂(motzkinMuRho ρ₁)))
        atTop (𝓝 (G (ρ₁ + ρ₁⁻¹))) := by
      have hlim := (tendsto_motzkinMuRho_ratio hσ hρ₁ hG_cont).comp
        (tendsto_sub_atTop_nat (K₁ + K₂))
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (K₁ + K₂)] with L hL
      dsimp only [Function.comp_apply, G]
      rw [show L - K₁ - K₂ = L - (K₁ + K₂) by omega]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← pow_add, Nat.add_sub_of_le hL]
    have h2 : Tendsto (fun L : ℕ ↦
        (∫ x, (x + σ) ^ (L - K₁ - K₂) ∂(motzkinMuRho ρ₁)) /
          (∫ x, (x + σ) ^ L ∂(motzkinMuRho ρ₁)))
        atTop (𝓝 ((G (ρ₁ + ρ₁⁻¹))⁻¹)) := by
      simpa only [inv_div] using h2_inv.inv₀ hG_pos
    have h3 := tendsto_motzkinConstNormConst_geom_div_integral hσ hρ₁ hα hs
    have hprod := (((h1.const_mul cs).mul h2).div h3 hC_pos)
    rw [htarget_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [hev1, hev0] with L hpos1 hpos2
    have hpos1' : (∫ x, (x + σ) ^ (L - K₁ - K₂) ∂(motzkinMuRho ρ₁)) ≠ 0 := by
      rw [show L - K₁ - K₂ = L - (K₁ + K₂) by omega]
      exact hpos1.ne'
    have hmul_eq :
        (cs * ((∫ x, F_left x * (x + σ) ^ (L - K₁ - K₂) ∂(motzkinMuRho ρ₁)) /
          (∫ x, (x + σ) ^ (L - K₁ - K₂) ∂(motzkinMuRho ρ₁)))) *
        ((∫ x, (x + σ) ^ (L - K₁ - K₂) ∂(motzkinMuRho ρ₁)) /
          (∫ x, (x + σ) ^ L ∂(motzkinMuRho ρ₁))) =
        (cs * (∫ x, F_left x * (x + σ) ^ (L - K₁ - K₂) ∂(motzkinMuRho ρ₁))) /
          (∫ x, (x + σ) ^ L ∂(motzkinMuRho ρ₁)) := by
      rw [mul_assoc, div_mul_div_cancel₀ hpos1', ← mul_div_assoc]
    dsimp only [Pi.div_apply]
    rw [hmul_eq, hnum_eq L, div_div_div_cancel_right₀ hpos2.ne']
  have hsupp_sc : (semicircleReal 0 1).support ⊆ Set.Icc (-2) (ρ₁ + ρ₁⁻¹) := by
    have h1 : (semicircleReal 0 1).support ⊆ Set.Icc (-2) 2 := by simp [support_semicircleReal]
    have h2 : (2 : ℝ) ≤ ρ₁ + ρ₁⁻¹ := by
      have : 0 ≤ (ρ₁ - 1) ^ 2 := sq_nonneg _
      have : ρ₁ * (ρ₁ + ρ₁⁻¹ - 2) = (ρ₁ - 1) ^ 2 := by field_simp [hρ₁_pos.ne']; ring
      nlinarith
    exact h1.trans (Set.Icc_subset_Icc_right h2)
  let P_R : ℝ → ℝ := fun x ↦ ∑ b ∈ Finset.range K₂, R b * (Polynomial.Chebyshev.S ℝ (b : ℤ)).eval x
  have hPR_cont : Continuous P_R := by dsimp [P_R]; fun_prop
  have hr_lim : Tendsto (fun L : ℕ ↦
      (∑' m : ℕ, α' m * ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w)
        (fun a ↦ ∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) a b *
          R b)) m) / motzkinConstNormConst α (fun n ↦ ρ₁ ^ n) σ L)
      atTop (𝓝 0) := by
    have hr_num_eq : ∀ L : ℕ,
        (∑' m : ℕ, α' m * ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w)
          (fun a ↦ ∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) a b *
            R b)) m) =
        ∫ x, (F_left x * P_R x) * (x + σ) ^ (L - K₁ - K₂) ∂(semicircleReal 0 1) := by
      intro L
      have hv : (fun a : ℕ ↦ ∑' b : ℕ,
          motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) a b * R b) =
          fun a : ℕ ↦ ∫ x, ((x + σ) ^ (L - K₁ - K₂) * P_R x) *
            (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x ∂(semicircleReal 0 1) := by
        ext a
        rw [tsum_eq_sum (s := Finset.range K₂) (fun b hb ↦ by
          rw [Finset.mem_range, not_lt] at hb
          rw [hR_supp b hb, mul_zero])]
        have hterm_b : ∀ b ∈ Finset.range K₂,
            motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) a b * R b =
              ∫ x, ((x + σ) ^ (L - K₁ - K₂) * (R b * (Polynomial.Chebyshev.S ℝ (b : ℤ)).eval x)) *
                (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x ∂(semicircleReal 0 1) := by
          intro b _
          rw [← integral_chebyshev_S_mul_add_pow_semicircleReal σ (L - K₁ - K₂) a b,
            ← integral_mul_const]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          ring
        have hint_b : ∀ b : ℕ, Integrable (fun x : ℝ ↦
            ((x + σ) ^ (L - K₁ - K₂) * (R b * (Polynomial.Chebyshev.S ℝ (b : ℤ)).eval x)) *
              (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x) (semicircleReal 0 1) := fun b ↦ by
          have hae : ∀ᵐ x ∂(semicircleReal 0 1), x ∈ Set.Icc (-2 : ℝ) 2 := by
            simpa using ae_mem_Icc_semicircleReal 0 1
          rw [← Measure.restrict_eq_self_of_ae_mem hae]
          exact (by fun_prop : Continuous fun x : ℝ ↦
            ((x + σ) ^ (L - K₁ - K₂) * (R b * (Polynomial.Chebyshev.S ℝ (b : ℤ)).eval x)) *
              (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x).continuousOn.integrableOn_Icc
        have hsum_int : ∀ S : Finset ℕ,
            Integrable (fun x ↦ ∑ b ∈ S, ((x + σ) ^ (L - K₁ - K₂) *
              (R b * (Polynomial.Chebyshev.S ℝ (b : ℤ)).eval x)) *
              (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x) (semicircleReal 0 1) ∧
            (∑ b ∈ S, ∫ x, ((x + σ) ^ (L - K₁ - K₂) *
              (R b * (Polynomial.Chebyshev.S ℝ (b : ℤ)).eval x)) *
              (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x ∂(semicircleReal 0 1)) =
            ∫ x, ∑ b ∈ S, ((x + σ) ^ (L - K₁ - K₂) *
              (R b * (Polynomial.Chebyshev.S ℝ (b : ℤ)).eval x)) *
              (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x ∂(semicircleReal 0 1) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert b S hb ih =>
            refine ⟨?_, ?_⟩
            · have hfun : (fun x ↦ ∑ j ∈ insert b S, ((x + σ) ^ (L - K₁ - K₂) *
                  (R j * (Polynomial.Chebyshev.S ℝ (j : ℤ)).eval x)) *
                  (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x) =
                (fun x ↦ ((x + σ) ^ (L - K₁ - K₂) *
                  (R b * (Polynomial.Chebyshev.S ℝ (b : ℤ)).eval x)) *
                  (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x) +
                (fun x ↦ ∑ j ∈ S, ((x + σ) ^ (L - K₁ - K₂) *
                  (R j * (Polynomial.Chebyshev.S ℝ (j : ℤ)).eval x)) *
                  (Polynomial.Chebyshev.S ℝ (a : ℤ)).eval x) :=
                funext fun x ↦ Finset.sum_insert hb
              rw [hfun]
              exact (hint_b b).add ih.1
            · rw [Finset.sum_insert hb, ih.2, ← integral_add (hint_b b) ih.1]
              refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
              dsimp only [Pi.add_apply]
              rw [Finset.sum_insert hb]
        rw [Finset.sum_congr rfl hterm_b, (hsum_int (Finset.range K₂)).2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp [P_R]
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hv, tsum_alpha_listFoldr_integral_mul_chebyshev_eq hρ₁ hα' hs'
        (semicircleReal 0 1) hsupp_sc (List.ofFn t) (by fun_prop)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp [F_left]
      ring
    have hFP_cont : ContinuousOn (fun x : ℝ ↦ F_left x * P_R x) (Set.Icc (-2) 2) := by
      have hsub : Set.Icc (-2 : ℝ) 2 ⊆ Set.Icc (-2) (ρ₁ + ρ₁⁻¹) := by
        have h2 : (2 : ℝ) ≤ ρ₁ + ρ₁⁻¹ := by
          have : 0 ≤ (ρ₁ - 1) ^ 2 := sq_nonneg _
          have : ρ₁ * (ρ₁ + ρ₁⁻¹ - 2) = (ρ₁ - 1) ^ 2 := by field_simp [hρ₁_pos.ne']; ring
          nlinarith
        exact Set.Icc_subset_Icc_right h2
      exact (hF_left_cont.mono hsub).mul hPR_cont.continuousOn
    have h1 : Tendsto (fun L : ℕ ↦
        (∫ x, (F_left x * P_R x) * (x + σ) ^ (L - K₁ - K₂) ∂(semicircleReal 0 1)) /
          (∫ x, (x + σ) ^ (L - K₁ - K₂) ∂(semicircleReal 0 1)))
        atTop (𝓝 (F_left 2 * P_R 2)) := by
      have hsub : ∀ L : ℕ, L - K₁ - K₂ = L - (K₁ + K₂) := fun L ↦ by omega
      simp_rw [hsub]
      exact (tendsto_integral_div_integral_semicircleReal hσ hFP_cont).comp
        (tendsto_sub_atTop_nat (K₁ + K₂))
    have h2 : Tendsto (fun L : ℕ ↦
        (∫ x, (x + σ) ^ (L - K₁ - K₂) ∂(semicircleReal 0 1)) /
          (∫ x, (x + σ) ^ L ∂(motzkinMuRho ρ₁)))
        atTop (𝓝 0) := by
      have h2a : Tendsto (fun L : ℕ ↦
          (∫ x, (x + σ) ^ (L - (K₁ + K₂)) ∂(semicircleReal 0 1)) /
            (∫ x, (x + σ) ^ (L - (K₁ + K₂)) ∂(motzkinMuRho ρ₁))) atTop (𝓝 0) :=
        (tendsto_semicircle_div_motzkinMuRho_zero hσ hρ₁).comp (tendsto_sub_atTop_nat (K₁ + K₂))
      let G' : ℝ → ℝ := fun x ↦ (x + σ) ^ (K₁ + K₂)
      have hG'_cont : ContinuousOn G' (Set.Icc (-2) (ρ₁ + ρ₁⁻¹)) := by dsimp [G']; fun_prop
      have hG'_pos : G' (ρ₁ + ρ₁⁻¹) ≠ 0 := by
        dsimp [G']
        have : 0 < ρ₁ + ρ₁⁻¹ + σ := by positivity
        positivity
      have h2b_inv : Tendsto (fun L : ℕ ↦
          (∫ x, (x + σ) ^ L ∂(motzkinMuRho ρ₁)) /
            (∫ x, (x + σ) ^ (L - (K₁ + K₂)) ∂(motzkinMuRho ρ₁)))
          atTop (𝓝 (G' (ρ₁ + ρ₁⁻¹))) := by
        have hlim := (tendsto_motzkinMuRho_ratio hσ hρ₁ hG'_cont).comp
          (tendsto_sub_atTop_nat (K₁ + K₂))
        refine hlim.congr' ?_
        filter_upwards [eventually_ge_atTop (K₁ + K₂)] with L hL
        dsimp only [Function.comp_apply, G']
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← pow_add, Nat.add_sub_of_le hL]
      have h2b : Tendsto (fun L : ℕ ↦
          (∫ x, (x + σ) ^ (L - (K₁ + K₂)) ∂(motzkinMuRho ρ₁)) /
            (∫ x, (x + σ) ^ L ∂(motzkinMuRho ρ₁)))
          atTop (𝓝 ((G' (ρ₁ + ρ₁⁻¹))⁻¹)) := by
        simpa only [inv_div] using h2b_inv.inv₀ hG'_pos
      have h2prod := h2a.mul h2b
      rw [zero_mul] at h2prod
      refine h2prod.congr' ?_
      filter_upwards [hev1] with L hpos
      rw [show L - K₁ - K₂ = L - (K₁ + K₂) by omega, div_mul_div_cancel₀ hpos.ne']
    have h3 := tendsto_motzkinConstNormConst_geom_div_integral hσ hρ₁ hα hs
    have hprod := ((h1.mul h2).div h3 hC_pos)
    rw [mul_zero, zero_div] at hprod
    refine hprod.congr' ?_
    filter_upwards [hev0] with L hden_mu
    have hden_sc : (∫ x, (x + σ) ^ (L - K₁ - K₂) ∂(semicircleReal 0 1)) ≠ 0 :=
      (integral_add_pow_semicircleReal_pos hσ (L - K₁ - K₂)).ne'
    have hmul_eq :
        ((∫ x, (F_left x * P_R x) * (x + σ) ^ (L - K₁ - K₂) ∂(semicircleReal 0 1)) /
          (∫ x, (x + σ) ^ (L - K₁ - K₂) ∂(semicircleReal 0 1))) *
        ((∫ x, (x + σ) ^ (L - K₁ - K₂) ∂(semicircleReal 0 1)) /
          (∫ x, (x + σ) ^ L ∂(motzkinMuRho ρ₁))) =
        (∫ x, (F_left x * P_R x) * (x + σ) ^ (L - K₁ - K₂) ∂(semicircleReal 0 1)) /
          (∫ x, (x + σ) ^ L ∂(motzkinMuRho ρ₁)) :=
      div_mul_div_cancel₀ hden_sc
    dsimp only [Pi.div_apply]
    rw [hmul_eq, hr_num_eq L, div_div_div_cancel_right₀ hden_mu.ne']
  have hdiff := hPhi_lim.sub hr_lim
  rw [sub_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop (K₁ + K₂)] with L hL
  have hsplit := integral_motzkinPathMeasure_split_eq hL hσ.le hρ₁_pos hα
    (fun n ↦ pow_nonneg hρ₁_pos.le n)
    (motzkinConstNormConst_pos_of_geom hσ hρ₁_pos hα hs₀ hm₀ L)
    (summable_motzkinNormConst_of_geom hσ.le hρ₁_pos hα hs₀ L)
    z₀ 1 t s (C := 1) (fun n ↦ by
      rw [abs_mul, abs_pow, abs_one, one_pow, one_mul, abs_pow, abs_of_pos hρ₁_pos]
      linarith [pow_nonneg hρ₁_pos.le n])
    (by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hs₀
      rw [abs_mul, abs_pow, abs_of_pos hz₀_pos, abs_of_nonneg (hα m)]
      have hpow : z₀ ^ m ≤ 1 := pow_le_one₀ hz₀_pos.le hz₀_le
      have hnn : 0 ≤ α m * ρ₁ ^ m := mul_nonneg (hα m) (pow_nonneg hρ₁_pos.le m)
      calc z₀ ^ m * α m * ρ₁ ^ m
          = z₀ ^ m * (α m * ρ₁ ^ m) := by ring
        _ ≤ 1 * (α m * ρ₁ ^ m) := mul_le_mul_of_nonneg_right hpow hnn
        _ = α m * ρ₁ ^ m := one_mul _)
  simp only [one_pow, one_mul, mul_one] at hsplit
  rw [hsplit]
  have hlin : (∑' m : ℕ, α' m * ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w)
      (fun a ↦ ∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) a b *
        ((List.ofFn s).foldl (fun w r ↦ tridiagOp σ r⁻¹ w) (fun n ↦ ρ₁ ^ n) b))) m) =
      cs * (∑' m : ℕ, α' m * ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w)
        (fun a ↦ ∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) a b *
          ρ₁ ^ b)) m) -
      (∑' m : ℕ, α' m * ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w)
        (fun a ↦ ∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) a b *
          R b)) m) := by
    let v₁ : ℕ → ℝ := fun a ↦
      ∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) a b * ρ₁ ^ b
    let v₂ : ℕ → ℝ := fun a ↦
      ∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) a b * R b
    have hvec : (fun a : ℕ ↦ ∑' b : ℕ,
        motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) a b *
          ((List.ofFn s).foldl (fun w r ↦ tridiagOp σ r⁻¹ w) (fun n ↦ ρ₁ ^ n) b)) =
        cs • v₁ - v₂ := by
      ext a
      rw [hR_eq]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v₁, v₂]
      have hfin_b : ∀ w : ℕ → ℝ,
          (∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) a b * w b) =
          ∑ b ∈ Finset.range (a + (L - K₁ - K₂) + 1),
            motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) a b * w b := fun w ↦
        tsum_eq_sum fun b hb ↦ by
          rw [Finset.mem_range, not_lt] at hb
          rw [motzkinWeightSum_const_eq_zero_of_lt σ (by omega), zero_mul]
      rw [hfin_b, hfin_b, hfin_b, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    let T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
      (List.ofFn t).foldr (fun r (w : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)) ↦ (tridiagOp σ r).comp w) LinearMap.id
    have hT_eq : ∀ (v : ℕ → ℝ) (m : ℕ),
        ((List.ofFn t).foldr (fun r w ↦ tridiagOp σ r w) v) m = T v m := by
      intro v m
      dsimp [T]
      induction List.ofFn t generalizing m with
      | nil => rfl
      | cons r ts ih =>
        simp only [List.foldr_cons, LinearMap.comp_apply, tridiagOp_apply, ih]
    have hv₁_bd : ∀ k : ℕ, |v₁ k| ≤ ((ρ₁ + ρ₁⁻¹ + σ) ^ (L - K₁ - K₂)) * ((k : ℝ) + 1) * ρ₁ ^ k := by
      intro k
      dsimp [v₁]
      rw [abs_of_nonneg (tsum_nonneg fun b ↦
        mul_nonneg (motzkinWeightSum_const_nonneg hσ.le _ k b) (pow_nonneg hρ₁_pos.le b))]
      have hle := motzkinWeightSum_const_mul_pow_le hσ.le hρ₁_pos (L - K₁ - K₂) k
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hnn : 0 ≤ (ρ₁ + ρ₁⁻¹ + σ) ^ (L - K₁ - K₂) * ρ₁ ^ k := by positivity
      calc ∑' b : ℕ, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) k b * ρ₁ ^ b
          ≤ (ρ₁ + ρ₁⁻¹ + σ) ^ (L - K₁ - K₂) * ρ₁ ^ k := hle
        _ ≤ ((k : ℝ) + 1) * ((ρ₁ + ρ₁⁻¹ + σ) ^ (L - K₁ - K₂) * ρ₁ ^ k) :=
            le_mul_of_one_le_left hnn hk1
        _ = (ρ₁ + ρ₁⁻¹ + σ) ^ (L - K₁ - K₂) * ((k : ℝ) + 1) * ρ₁ ^ k := by ring
    let CR : ℝ := ∑ b ∈ Finset.range K₂, |R b|
    have hCR_nn : 0 ≤ CR := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hv₂_bd : ∀ k : ℕ, |v₂ k| ≤ ((2 + σ) ^ (L - K₁ - K₂) * CR) * ((k : ℝ) + 1) * ρ₁ ^ k := by
      intro k
      dsimp [v₂]
      rw [tsum_eq_sum (s := Finset.range K₂) (fun b hb ↦ by
        rw [Finset.mem_range, not_lt] at hb; rw [hR_supp b hb, mul_zero])]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hρk : (1 : ℝ) ≤ ρ₁ ^ k := one_le_pow₀ hρ₁
      calc |∑ b ∈ Finset.range K₂, motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) k b * R b|
          ≤ ∑ b ∈ Finset.range K₂,
              |motzkinWeightSum (fun _ ↦ σ) (fun _ ↦ 1) (L - K₁ - K₂) k b * R b| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b ∈ Finset.range K₂, (2 + σ) ^ (L - K₁ - K₂) * |R b| := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (motzkinWeightSum_const_nonneg hσ.le _ k b)]
            have hW := (Finset.single_le_sum
              (fun j _ ↦ motzkinWeightSum_const_nonneg hσ.le (L - K₁ - K₂) k j)
              (Finset.mem_range.mpr (Nat.lt_succ_self b))).trans
              (sum_motzkinWeightSum_const_le_pow hσ.le (L - K₁ - K₂) k (b + 1))
            exact mul_le_mul_of_nonneg_right hW (abs_nonneg _)
        _ = (2 + σ) ^ (L - K₁ - K₂) * CR := by dsimp [CR]; rw [← Finset.mul_sum]
        _ ≤ ((2 + σ) ^ (L - K₁ - K₂) * CR) * (((k : ℝ) + 1) * ρ₁ ^ k) :=
            le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hk1 hρk)
        _ = ((2 + σ) ^ (L - K₁ - K₂) * CR) * ((k : ℝ) + 1) * ρ₁ ^ k := by ring
    let Ct : ℝ := ((List.ofFn t).map (fun r ↦ |r⁻¹| + |σ| + 2 * |r| * ρ₁)).prod
    have hsum1 : Summable (fun m : ℕ ↦ α' m * (cs * T v₁ m)) := by
      refine Summable.of_norm_bounded
        (hs'₁.mul_left (|cs| * (Ct * (ρ₁ + ρ₁⁻¹ + σ) ^ (L - K₁ - K₂))))
        fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hα' m), abs_mul]
      have hbd := abs_listFoldr_tridiagOp_le (σ := σ) (ρ := ρ₁)
        (C := (ρ₁ + ρ₁⁻¹ + σ) ^ (L - K₁ - K₂)) (by positivity) hρ₁ hv₁_bd (List.ofFn t) m
      rw [hT_eq] at hbd
      calc α' m * (|cs| * |T v₁ m|)
          ≤ α' m * (|cs| * (Ct * (ρ₁ + ρ₁⁻¹ + σ) ^ (L - K₁ - K₂) * ((m : ℝ) + 1) * ρ₁ ^ m)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd (abs_nonneg _)) (hα' m)
        _ = |cs| * (Ct * (ρ₁ + ρ₁⁻¹ + σ) ^ (L - K₁ - K₂)) * (((m : ℝ) + 1) * α' m * ρ₁ ^ m) := by
            ring
    have hsum2 : Summable (fun m : ℕ ↦ α' m * T v₂ m) := by
      refine Summable.of_norm_bounded (hs'₁.mul_left (Ct * ((2 + σ) ^ (L - K₁ - K₂) * CR)))
        fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hα' m)]
      have hbd := abs_listFoldr_tridiagOp_le (σ := σ) (ρ := ρ₁)
        (C := (2 + σ) ^ (L - K₁ - K₂) * CR) (by positivity) hρ₁ hv₂_bd (List.ofFn t) m
      rw [hT_eq] at hbd
      calc α' m * |T v₂ m|
          ≤ α' m * (Ct * ((2 + σ) ^ (L - K₁ - K₂) * CR) * ((m : ℝ) + 1) * ρ₁ ^ m) :=
            mul_le_mul_of_nonneg_left hbd (hα' m)
        _ = Ct * ((2 + σ) ^ (L - K₁ - K₂) * CR) * (((m : ℝ) + 1) * α' m * ρ₁ ^ m) := by ring
    simp_rw [hvec, hT_eq, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub]
    rw [hsum1.tsum_sub hsum2]
    congr 1
    simp_rw [← mul_assoc, mul_comm (α' _) cs, mul_assoc]
    rw [tsum_mul_left]
  rw [hlin, sub_div]

private lemma prod_pow_eq_zpow_zero_mul_prod_step :
    ∀ (K' : ℕ) (v : Fin (K' + 1) → ℝ), (∀ j, 0 < v j) → ∀ (x : ℕ → ℕ),
      (∏ j : Fin (K' + 1), v j ^ x j.1) =
        (∏ j : Fin (K' + 1), v j) ^ x 0 *
          ∏ r : Fin K',
            (∏ j ∈ Finset.univ.filter (fun j : Fin (K' + 1) ↦ r.1 < j.1), v j) ^
              ((x (r.1 + 1) : ℤ) - (x r.1 : ℤ))
  | 0, v, _, x => by simp
  | K' + 1, v, hv, x => by
    let v' : Fin (K' + 1) → ℝ := v ∘ Fin.succ
    have hv' : ∀ j, 0 < v' j := fun j ↦ hv j.succ
    let z₀' : ℝ := ∏ j : Fin (K' + 1), v' j
    have hz₀'_pos : 0 < z₀' := Finset.prod_pos fun j _ ↦ hv' j
    have ih := prod_pow_eq_zpow_zero_mul_prod_step K' v' hv' (fun n ↦ x (n + 1))
    have hlhs : (∏ j : Fin (K' + 2), v j ^ x j.1) =
        v 0 ^ x 0 * (∏ j : Fin (K' + 1), v' j ^ x (j.1 + 1)) := by
      rw [Fin.prod_univ_succ]; rfl
    have hrhs1 : (∏ j : Fin (K' + 2), v j) = v 0 * z₀' := by
      rw [Fin.prod_univ_succ]; rfl
    have hrhs2 :
        (∏ r : Fin (K' + 1),
          (∏ j ∈ Finset.univ.filter (fun j : Fin (K' + 2) ↦ r.1 < j.1), v j) ^
            ((x (r.1 + 1) : ℤ) - (x r.1 : ℤ))) =
        (∏ j ∈ Finset.univ.filter (fun j : Fin (K' + 2) ↦ (0 : ℕ) < j.1), v j) ^
          ((x 1 : ℤ) - (x 0 : ℤ)) *
        ∏ r : Fin K',
          (∏ j ∈ Finset.univ.filter (fun j : Fin (K' + 2) ↦ r.1 + 1 < j.1), v j) ^
            ((x (r.1 + 1 + 1) : ℤ) - (x (r.1 + 1) : ℤ)) := by
      rw [Fin.prod_univ_succ]; rfl
    have hfilt0 : (∏ j ∈ Finset.univ.filter (fun j : Fin (K' + 2) ↦ (0 : ℕ) < j.1), v j) = z₀' := by
      rw [Finset.prod_filter, Fin.prod_univ_succ]
      simp [z₀', v']
    have hfiltr : ∀ r : Fin K',
        (∏ j ∈ Finset.univ.filter (fun j : Fin (K' + 2) ↦ r.1 + 1 < j.1), v j) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin (K' + 1) ↦ r.1 < j.1), v' j := by
      intro r
      rw [Finset.prod_filter, Fin.prod_univ_succ, Finset.prod_filter]
      simp [v']
    rw [hlhs, hrhs1, hrhs2, ih, hfilt0]
    simp_rw [hfiltr]
    have hpow0 : z₀' ^ x 1 = z₀' ^ x 0 * z₀' ^ ((x 1 : ℤ) - (x 0 : ℤ)) := by
      have hsplit_z : z₀' ^ (x 1 : ℤ) = z₀' ^ (x 0 : ℤ) * z₀' ^ ((x 1 : ℤ) - (x 0 : ℤ)) := by
        rw [← zpow_add₀ hz₀'_pos.ne']
        congr 1; ring
      simpa only [zpow_natCast] using hsplit_z
    change v 0 ^ x 0 * (z₀' ^ x 1 * _) = _
    rw [mul_pow, hpow0]
    ring

/-! ### Section 4: Joint Weak Convergence of Steps and Cumulative Walk (Theorem 1.5(b)) -/

/-- Under `0 < σ`, `1 ≤ ρ₁`, `α ≥ 0` with `α m₀ > 0` and `∑ n α_n ρ₁^n < ∞`, the path measure
`motzkinPathMeasure` with geometric right weights `β_n = ρ₁^n` is a probability measure for every
length `L : ℕ`. -/
theorem isProbabilityMeasure_motzkinPathMeasure_geom
    {σ ρ₁ : ℝ} (hσ : 0 < σ) (hρ₁ : 1 ≤ ρ₁)
    {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) (hm₀ : ∃ m₀, 0 < α m₀)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ₁ ^ n)) (L : ℕ) :
    IsProbabilityMeasure
      (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L) := by
  have hρ₁_pos : 0 < ρ₁ := by linarith
  have hs₀ := summable_alpha_mul_pow hα hρ₁ hs
  exact isProbabilityMeasure_motzkinPathMeasure
    (fun γ ↦ mul_nonneg (mul_nonneg (hα γ.1)
      (motzkinPathWeight₃_nonneg (fun _ ↦ zero_le_one) (fun _ ↦ hσ.le)
        (fun _ ↦ zero_le_one) γ.2.2)) (pow_nonneg hρ₁_pos.le γ.2.1))
    (motzkinConstNormConst_pos_of_geom hσ hρ₁_pos hα hs₀ hm₀ L)
    (summable_motzkinPathSpace_weight_of_nonneg (fun _ ↦ zero_le_one) (fun _ ↦ hσ.le)
      (fun _ ↦ zero_le_one) hα (fun n ↦ pow_nonneg hρ₁_pos.le n)
      (by simpa [motzkinWeightSum₃_const_eq] using
        summable_motzkinNormConst_of_geom hσ.le hρ₁_pos hα hs₀ L))

private lemma reversedStep_ge_neg_succ (L K : ℕ) (γ : MotzkinPathSpace L) (j : Fin K) :
    -((K : ℤ) + 1) ≤ motzkinReversedStep L γ ⟨j.1 + 1, Nat.succ_pos j.1⟩ := by
  have hjK : j.1 + 1 ≤ K := j.2
  let k : ℕ+ := ⟨j.1 + 1, Nat.succ_pos j.1⟩
  change -((K : ℤ) + 1) ≤ motzkinReversedStep L γ k
  by_cases hle : j.1 + 1 ≤ L
  · have h1 := neg_one_le_motzkinReversedStep_of_le (k := k) hle γ
    omega
  · push Not at hle
    by_cases hlt : L < j.1
    · rw [motzkinReversedStep_def]
      change -((K : ℤ) + 1) ≤
        motzkinShiftedReversedPath L γ (j.1 + 1) - motzkinShiftedReversedPath L γ j.1
      rw [motzkinShiftedReversedPath_of_gt (by omega : L < j.1 + 1),
        motzkinShiftedReversedPath_of_gt hlt, sub_self]
      omega
    · have heq : j.1 = L := by omega
      rw [motzkinReversedStep_def]
      change -((K : ℤ) + 1) ≤
        motzkinShiftedReversedPath L γ (j.1 + 1) - motzkinShiftedReversedPath L γ j.1
      rw [motzkinShiftedReversedPath_of_gt (by omega : L < j.1 + 1), heq,
        motzkinShiftedReversedPath_self]
      have habs := natAbs_sub_le_length γ.2.2
      omega

private lemma sum_range_motzkinReversedStep (L : ℕ) (γ : MotzkinPathSpace L) (m : ℕ) :
    ∑ j ∈ Finset.range m, motzkinReversedStep L γ ⟨j + 1, Nat.succ_pos j⟩ =
      motzkinShiftedReversedPath L γ m - motzkinShiftedReversedPath L γ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    let k : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
    change motzkinShiftedReversedPath L γ m - motzkinShiftedReversedPath L γ 0 +
      motzkinReversedStep L γ k =
      motzkinShiftedReversedPath L γ (m + 1) - motzkinShiftedReversedPath L γ 0
    rw [motzkinReversedStep_def]
    change motzkinShiftedReversedPath L γ m - motzkinShiftedReversedPath L γ 0 +
      (motzkinShiftedReversedPath L γ (m + 1) - motzkinShiftedReversedPath L γ m) =
      motzkinShiftedReversedPath L γ (m + 1) - motzkinShiftedReversedPath L γ 0
    ring

private lemma prod_le_one_of_Ioo {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1) : (∏ i ∈ S, f i) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := hf a (Finset.mem_insert_self a S)
    have hS' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hnn : 0 ≤ ∏ i ∈ S, f i :=
      Finset.prod_nonneg fun i hi ↦ (hf i (Finset.mem_insert_of_mem hi)).1
    exact (mul_le_mul_of_nonneg_right ha'.2 hnn).trans (by simpa only [one_mul] using hS')

/-- Joint step-increment convergence under geometric right weights: for `σ > 0`, `ρ₁ ≥ 1`,
`α ≥ 0` with `α m₀ > 0` and `∑ n α_n ρ₁^n < ∞`, the left boundary path `{γ_k^{(L)}}_{k ≥ 0}` and
the reversed single-step increments `{γ_{L-k}^{(L)} - γ_{L+1-k}^{(L)}}_{k ≥ 1}` converge jointly
in distribution as `L → ∞` to `(motzkinQChainLaw σ ρ₁ α).prod (motzkinXiSeqLaw σ ρ₁)`. -/
theorem tendstoInDistribution_motzkinBoundary_steps_of_geom
    {σ ρ₁ : ℝ} (hσ : 0 < σ) (hρ₁ : 1 ≤ ρ₁)
    {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) (hm₀ : ∃ m₀, 0 < α m₀)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ₁ ^ n)) :
    let _ : ∀ L : ℕ, IsProbabilityMeasure
        (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L) :=
      isProbabilityMeasure_motzkinPathMeasure_geom hσ hρ₁ hα hm₀ hs
    TendstoInDistribution
      (fun L : ℕ ↦ fun γ : MotzkinPathSpace L ↦
        (motzkinForwardPath L γ, fun k : ℕ+ ↦ motzkinReversedStep L γ k))
      atTop
      (fun p : (ℕ → ℕ) × (ℕ+ → ℤ) ↦ p)
      (fun L ↦ motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L)
      ((motzkinQChainLaw σ ρ₁ α).prod (motzkinXiSeqLaw σ ρ₁)) := by
  let _ : ∀ L : ℕ, IsProbabilityMeasure
      (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L) :=
    isProbabilityMeasure_motzkinPathMeasure_geom hσ hρ₁ hα hm₀ hs
  have hρ₁_pos : 0 < ρ₁ := by linarith
  change TendstoInDistribution
    (fun L : ℕ ↦ fun γ : MotzkinPathSpace L ↦
      (motzkinForwardPath L γ, fun k : ℕ+ ↦ motzkinReversedStep L γ k))
    atTop id
    (fun L ↦ motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L)
    ((motzkinQChainLaw σ ρ₁ α).prod (motzkinXiSeqLaw σ ρ₁))
  rw [MeasureTheory.tendstoInDistribution_prod_pi_nat_pnat_iff_prefix
    (fun _ ↦ (measurable_of_countable _).aemeasurable) aemeasurable_id]
  intro K
  refine ProbabilityTheory.tendstoInDistribution_prod_pi_nat_int_of_boundedBelow_tendsto_pgf_Ioo
    (b := fun _ : Fin K ↦ -((K : ℤ) + 1))
    (fun _ ↦ (measurable_of_countable _).aemeasurable)
    (fun _ ↦ (measurable_of_countable _).aemeasurable)
    ((TauCeti.Probability.measurable_prefixProj K).comp measurable_fst).aemeasurable
    ((measurable_pi_iff.mpr fun j : Fin K ↦
      (measurable_pi_apply (⟨j.1 + 1, Nat.succ_pos _⟩ : ℕ+)).comp measurable_snd)).aemeasurable
    (fun L ↦ Filter.Eventually.of_forall fun γ j ↦ reversedStep_ge_neg_succ L K γ j) ?_
    ⟨1, zero_lt_one, 1, zero_lt_one, fun v s hv hs_ioo ↦ ?_⟩
  · have hae_j : ∀ j : Fin K, ∀ᵐ p ∂((motzkinQChainLaw σ ρ₁ α).prod (motzkinXiSeqLaw σ ρ₁)),
        -((K : ℤ) + 1) ≤ p.2 ⟨j.1 + 1, Nat.succ_pos j.1⟩ := by
      intro j
      let k : ℕ+ := ⟨j.1 + 1, Nat.succ_pos j.1⟩
      let E : Set ((ℕ → ℕ) × (ℕ+ → ℤ)) := {p | ¬ (-((K : ℤ) + 1) ≤ p.2 k)}
      rw [ae_iff]
      change ((motzkinQChainLaw σ ρ₁ α).prod (motzkinXiSeqLaw σ ρ₁)) E = 0
      have hpre : E = Set.univ ×ˢ ((fun ω : ℕ+ → ℤ ↦ ω k) ⁻¹'
          {ε : ℤ | ¬ (-((K : ℤ) + 1) ≤ ε)}) := by
        ext p; simp [E]
      rw [hpre, Measure.prod_prod, measure_univ, one_mul,
        ← Measure.map_apply (measurable_pi_apply k) (Set.to_countable _).measurableSet,
        motzkinXiSeqLaw_map_eval σ ρ₁ k]
      rw [← Measure.tsum_indicator_apply_singleton _ _ (Set.to_countable _).measurableSet]
      refine tsum_eq_zero_iff.mpr fun ε ↦ ?_
      by_cases hε : ε ∈ {ε : ℤ | ¬ (-((K : ℤ) + 1) ≤ ε)}
      · rw [Set.indicator_of_mem hε, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          motzkinXiPMF_apply_of_notMem hσ.le hρ₁_pos]
        · simp only [Set.mem_ofPred_eq, not_le] at hε; omega
        · simp only [Set.mem_ofPred_eq, not_le] at hε; omega
        · simp only [Set.mem_ofPred_eq, not_le] at hε; omega
      · exact Set.indicator_of_notMem hε _
    exact ae_all_iff.mpr hae_j
  · cases K with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, integral_const,
        Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      exact tendsto_const_nhds
    | succ K' =>
      let z₀ : ℝ := ∏ j : Fin (K' + 1), v j
      have hz₀ : z₀ ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨Finset.prod_pos fun j _ ↦ (hv j).1, ?_⟩
        dsimp [z₀]
        rw [Fin.prod_univ_succ]
        have hle1 : (∏ j : Fin K', v j.succ) ≤ 1 :=
          prod_le_one_of_Ioo _ _ fun j _ ↦ ⟨(hv j.succ).1.le, (hv j.succ).2.le⟩
        nlinarith [(hv 0).1, (hv 0).2]
      let t : Fin K' → ℝ := fun r ↦
        ∏ j ∈ Finset.univ.filter (fun j : Fin (K' + 1) ↦ r.1 < j.1), v j
      have ht : ∀ r : Fin K', t r ∈ Set.Ioo (0 : ℝ) 1 := by
        intro r
        have hmem : r.succ ∈ Finset.univ.filter (fun j : Fin (K' + 1) ↦ r.1 < j.1) := by
          simp
        refine ⟨Finset.prod_pos fun j _ ↦ (hv j).1, ?_⟩
        dsimp [t]
        rw [← Finset.mul_prod_erase _ _ hmem]
        have hle1 : (∏ j ∈ (Finset.univ.filter (fun j : Fin (K' + 1) ↦ r.1 < j.1)).erase r.succ,
            v j) ≤ 1 :=
          prod_le_one_of_Ioo _ _ fun j _ ↦ ⟨(hv j).1.le, (hv j).2.le⟩
        nlinarith [(hv r.succ).1, (hv r.succ).2]
      have hlim := tendsto_prefix_pgf_of_geom hσ hρ₁ hα hm₀ hs hz₀ t s ht hs_ioo
      have hrew_path : ∀ (L : ℕ) (γ : MotzkinPathSpace L),
          (∏ i : Fin (K' + 1), v i ^ TauCeti.Probability.prefixProj ℕ (K' + 1)
              (motzkinForwardPath L γ) i) *
            (∏ j : Fin (K' + 1), s j ^ motzkinReversedStep L γ ⟨j.1 + 1, Nat.succ_pos j.1⟩) =
          z₀ ^ γ.1 *
            (∏ r : Fin K', t r ^
              ((motzkinForwardPath L γ (r.1 + 1) : ℤ) - (motzkinForwardPath L γ r.1 : ℤ))) *
            (∏ j : Fin (K' + 1), s j ^ motzkinReversedStep L γ ⟨j.1 + 1, Nat.succ_pos j.1⟩) := by
        intro L γ
        congr 1
        simpa [TauCeti.Probability.prefixProj_apply, motzkinForwardPath_zero] using
          prod_pow_eq_zpow_zero_mul_prod_step K' v (fun j ↦ (hv j).1) (motzkinForwardPath L γ)
      have hrew_lim : ∀ p : (ℕ → ℕ) × (ℕ+ → ℤ),
          (∏ i : Fin (K' + 1), v i ^ TauCeti.Probability.prefixProj ℕ (K' + 1) p.1 i) *
            (∏ j : Fin (K' + 1), s j ^ p.2 ⟨j.1 + 1, Nat.succ_pos j.1⟩) =
          z₀ ^ (p.1 0) *
            (∏ r : Fin K', t r ^ ((p.1 (r.1 + 1) : ℤ) - (p.1 r.1 : ℤ))) *
            (∏ j : Fin (K' + 1), s j ^ p.2 ⟨j.1 + 1, Nat.succ_pos j.1⟩) := by
        intro p
        congr 1
        simpa [TauCeti.Probability.prefixProj_apply] using
          prod_pow_eq_zpow_zero_mul_prod_step K' v (fun j ↦ (hv j).1) p.1
      simpa only [hrew_path, hrew_lim] using hlim

/-- Joint cumulative-walk convergence under geometric right weights: pushing
`tendstoInDistribution_motzkinBoundary_steps_of_geom` forward along the continuous cumulative-sum
map yields the joint convergence in distribution of
`({γ_k^{(L)}}_{k ≥ 0}, {\tilde{γ}_k^{(L)} - \tilde{γ}_0^{(L)}}_{k ≥ 1})` to
`({Z_k}_{k ≥ 0}, {∑_{j=1}^k ξ_j}_{k ≥ 1})`. -/
theorem tendstoInDistribution_motzkinBoundary_walk_of_geom
    {σ ρ₁ : ℝ} (hσ : 0 < σ) (hρ₁ : 1 ≤ ρ₁)
    {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) (hm₀ : ∃ m₀, 0 < α m₀)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ₁ ^ n)) :
    let _ : ∀ L : ℕ, IsProbabilityMeasure
        (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L) :=
      isProbabilityMeasure_motzkinPathMeasure_geom hσ hρ₁ hα hm₀ hs
    TendstoInDistribution
      (fun L : ℕ ↦ fun γ : MotzkinPathSpace L ↦
        (motzkinForwardPath L γ,
          fun k : ℕ+ ↦ motzkinShiftedReversedPath L γ k - motzkinShiftedReversedPath L γ 0))
      atTop
      (fun p : (ℕ → ℕ) × (ℕ+ → ℤ) ↦
        (p.1, fun k : ℕ+ ↦ ∑ j ∈ Finset.range k.1, p.2 ⟨j + 1, Nat.succ_pos j⟩))
      (fun L ↦ motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L)
      ((motzkinQChainLaw σ ρ₁ α).prod (motzkinXiSeqLaw σ ρ₁)) := by
  let _ : ∀ L : ℕ, IsProbabilityMeasure
      (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L) :=
    isProbabilityMeasure_motzkinPathMeasure_geom hσ hρ₁ hα hm₀ hs
  let g : (ℕ → ℕ) × (ℕ+ → ℤ) → (ℕ → ℕ) × (ℕ+ → ℤ) := fun p ↦
    (p.1, fun k : ℕ+ ↦ ∑ j ∈ Finset.range k.1, p.2 ⟨j + 1, Nat.succ_pos j⟩)
  have hg_cont : Continuous g := by
    refine continuous_fst.prodMk (continuous_pi fun k : ℕ+ ↦ ?_)
    induction k.1 with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add ((continuous_apply (⟨m + 1, Nat.succ_pos m⟩ : ℕ+)).comp continuous_snd)
  have hsteps := tendstoInDistribution_motzkinBoundary_steps_of_geom hσ hρ₁ hα hm₀ hs
  have hcomp := hsteps.continuous_comp hg_cont
  have hfn_eq : ∀ L : ℕ, (g ∘ fun γ : MotzkinPathSpace L ↦
      (motzkinForwardPath L γ, fun k : ℕ+ ↦ motzkinReversedStep L γ k)) =
      fun γ : MotzkinPathSpace L ↦
        (motzkinForwardPath L γ,
          fun k : ℕ+ ↦ motzkinShiftedReversedPath L γ k - motzkinShiftedReversedPath L γ 0) := by
    intro L
    funext γ
    dsimp [g]
    congr 1
    funext k
    exact sum_range_motzkinReversedStep L γ k.1
  simp_rw [hfn_eq] at hcomp
  exact hcomp

/-- Simplified form of `tendstoInDistribution_motzkinBoundary_walk_of_geom` using
`motzkinShiftedReversedPath L γ 0 = 0`. -/
theorem tendstoInDistribution_motzkinBoundary_shiftedWalk_of_geom
    {σ ρ₁ : ℝ} (hσ : 0 < σ) (hρ₁ : 1 ≤ ρ₁)
    {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) (hm₀ : ∃ m₀, 0 < α m₀)
    (hs : Summable (fun n : ℕ ↦ (n : ℝ) * α n * ρ₁ ^ n)) :
    let _ : ∀ L : ℕ, IsProbabilityMeasure
        (motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L) :=
      isProbabilityMeasure_motzkinPathMeasure_geom hσ hρ₁ hα hm₀ hs
    TendstoInDistribution
      (fun L : ℕ ↦ fun γ : MotzkinPathSpace L ↦
        (motzkinForwardPath L γ, fun k : ℕ+ ↦ motzkinShiftedReversedPath L γ k))
      atTop
      (fun p : (ℕ → ℕ) × (ℕ+ → ℤ) ↦
        (p.1, fun k : ℕ+ ↦ ∑ j ∈ Finset.range k.1, p.2 ⟨j + 1, Nat.succ_pos j⟩))
      (fun L ↦ motzkinPathMeasure (fun _ ↦ 1) (fun _ ↦ σ) (fun _ ↦ 1) α (fun n ↦ ρ₁ ^ n) L)
      ((motzkinQChainLaw σ ρ₁ α).prod (motzkinXiSeqLaw σ ρ₁)) := by
  simpa only [motzkinShiftedReversedPath_zero, sub_zero] using
    tendstoInDistribution_motzkinBoundary_walk_of_geom hσ hρ₁ hα hm₀ hs

end Papers.arxiv_2304_00924
