module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Hoan Nguyen, Werner Zellinger, Sergei
   V. Pereverzyev, "On regularized Radon-Nikodym differentiation", arXiv:2308.07887,
   https://arxiv.org/abs/2308.07887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07887.PointwiseBounds
public import Papers.arxiv_2308_07887.RkhsRates

import Papers.arxiv_2308_07887.SymmCovConcentration
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# High-Probability Pointwise Convergence Rates

Formalization of the high-probability pointwise convergence rates in Section 5 of
`arXiv:2308.07887v1` (*On regularized Radon-Nikodym differentiation*, Nguyen, Zellinger, and
Pereverzyev), proved under standard Lean axioms:

1. **General high-probability pointwise rate for `λ ≥ λ_*` (`Theorem 5.3`, `thrm5.3`)**:
   `pointwise_error_rate_of_ge_lamStar` with the paper's `(log(2 / δ))^2` factor.
2. **Optimal balancing parameter rate (`Theorem 5.3`, `thrm5.3`)**:
   `pointwise_error_optimal_rate` with the paper's `(log(1 / δ))^2` factor.
3. **Power-law source and kernel decay rate (`Remark 5.4`, `rem5.4`)**:
   `power_law_pointwise_rate_exponent`.

## Main declarations

* `Papers.arxiv_2308_07887.pointwise_error_rate_of_ge_lamStar`
* `Papers.arxiv_2308_07887.pointwise_error_optimal_rate`
* `Papers.arxiv_2308_07887.power_law_pointwise_rate_exponent`

## Source correspondence

`sec_5_pointwise.tex` (`arXiv:2308.07887v1`):
* Lines 138–145 (`\label{thrm5.3}`, `Theorem 5.3`):
  `pointwise_error_rate_of_ge_lamStar`, `pointwise_error_optimal_rate`.
* Lines 147–155 (`\label{rem5.4}`, `Remark 5.4`):
  `power_law_pointwise_rate_exponent`.

## Formalization notes

* `Theorem 5.3` (`sec_5_pointwise.tex:138-145`) inherits the repaired `b_0^2 / n + 1 / m`
  variance term from `Lemma 2.1` and `ClassFIndexFun` (`IsOperatorLipschitzOn`, `ϑ(0) = 0`,
  `ψ(κ_0^2)`) from Section 3.2 / `Proposition 5.1(2)` (see `Papers/arxiv_2308_07887/README.md`
  § Formalization Notes). The logarithmic factor `(log(2 / δ))^2` (respectively `(log(1 / δ))^2`
  for `0 < δ ≤ 1 / 2`) matches `sec_5_pointwise.tex:141, 144` via symmetric normalized covariance
  concentration (`SymmCovConcentration.lean`) combined with a two-regime analysis.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace NNReal CStarAlgebra

namespace Papers.arxiv_2308_07887

/-! ### High-Probability Pointwise Convergence Rates (Theorem 5.3 & Remark 5.4) -/

section Theorem53AndRemark54

private lemma measureReal_pi_sum_inl_le {X : Type*} [MeasurableSpace X]
    {n m : ℕ} (p q : Measure X) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {S : Set (Fin n → X)} (hS : MeasurableSet S) :
    (Measure.pi (Sum.elim (fun _ : Fin n ↦ p) (fun _ : Fin m ↦ q))).real
      {z | (fun i ↦ z (Sum.inl i)) ∈ S} ≤ (Measure.pi (fun _ : Fin n ↦ p)).real S := by
  let μ : Fin n ⊕ Fin m → Measure X := Sum.elim (fun _ ↦ p) (fun _ ↦ q)
  have : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ by cases k <;> dsimp [μ] <;> infer_instance
  exact (congrArg ENNReal.toReal
    ((TauCeti.measurePreserving_pi_comp_embedding μ Function.Embedding.inl).measure_preimage
      hS.nullMeasurableSet)).le

private lemma one_le_mul_xi_div_of_le_norm.{u, v} {X : Type v} [MeasurableSpace X]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {p : Measure X} {c_ker : ℝ} {ξ : ℝ → ℝ}
    (hsrc : KernelSourceCondition H p c_ker ξ)
    {lam : ℝ} (hlam : 0 < lam) (hlam_T : lam ≤ ‖popCovOp H p‖) :
    0 < ξ ‖popCovOp H p‖ ∧ 1 ≤ (‖popCovOp H p‖ / ξ ‖popCovOp H p‖) * (ξ lam / lam) := by
  set T := popCovOp H p
  have hT_pos : 0 < ‖T‖ := hlam.trans_le hlam_T
  have hξT_sq : 0 < ξ ‖T‖ ^ 2 :=
    ((coversIndexFun_iff _ _ _).mp hsrc.xi_sq_covered).1 ‖T‖ ⟨hT_pos, le_rfl⟩
  have hξT_pos : 0 < ξ ‖T‖ := by
    rcases eq_or_lt_of_le (hsrc.xi_nonneg ‖T‖ ⟨hT_pos.le, le_rfl⟩) with h0 | hpos
    · rw [← h0] at hξT_sq; norm_num at hξT_sq
    · exact hpos
  refine ⟨hξT_pos, ?_⟩
  have hmid := hsrc.xi_opConcave.concaveOn.2
    ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩
    (sub_nonneg.mpr ((div_le_one hT_pos).mpr hlam_T))
    (div_nonneg hlam.le hT_pos.le) (sub_add_cancel 1 _)
  simp only [smul_eq_mul, hsrc.xi_zero, mul_zero, zero_add] at hmid
  rw [div_mul_cancel₀ _ hT_pos.ne'] at hmid
  rw [div_mul_div_comm, one_le_div (mul_pos hξT_pos hlam)]
  have hmul : ((lam / ‖T‖) * ξ ‖T‖) * ‖T‖ ≤ ξ lam * ‖T‖ :=
    mul_le_mul_of_nonneg_right hmid hT_pos.le
  have heq : ((lam / ‖T‖) * ξ ‖T‖) * ‖T‖ = ξ ‖T‖ * lam := by
    field_simp [hT_pos.ne']
  linarith [mul_comm (ξ lam) ‖T‖]

private lemma rpow_three_halves_le_two_mul_sq {L : ℝ} (hL58 : (5 / 8 : ℝ) < L) :
    L ^ (3 / 2 : ℝ) ≤ 2 * L ^ 2 := by
  have hL_nn : 0 ≤ L := by linarith
  have hsq : (L ^ (3 / 2 : ℝ)) ^ 2 ≤ (2 * L ^ 2) ^ 2 := by
    rw [← Real.rpow_natCast (L ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hL_nn,
      show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have h4L : 1 ≤ 4 * L := by linarith
    calc L ^ 3 = 1 * L ^ 3 := (one_mul _).symm
      _ ≤ (4 * L) * L ^ 3 := mul_le_mul_of_nonneg_right h4L (pow_nonneg hL_nn 3)
      _ = (2 * L ^ 2) ^ 2 := by ring
  exact (sq_le_sq₀ (Real.rpow_nonneg hL_nn _) (by positivity)).mp hsq

private lemma pw_approxBar_uniform_rate.{u, v} {X : Type v} [MeasurableSpace X]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {p : Measure X} (hTp : (popCovOp H p).IsPositive)
    {c_ker c κ₀ : ℝ} {ξ : ℝ → ℝ}
    (hsrc : KernelSourceCondition H p c_ker ξ)
    (hξ_mono : MonotoneOn ξ (Set.Icc 0 ‖popCovOp H p‖))
    (hκ₀ : 0 ≤ κ₀) (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀)
    (hTp_κ₀ : ‖popCovOp H p‖ ≤ κ₀ ^ 2) (hκ₀_sq : κ₀ ^ 2 ≤ c)
    {γ₀ γ_half γ_neg1 γ_three_half s γ_s L_ϑ : ℝ}
    {φ ϑ ψ : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {ν_q : H}
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hg_cont : ∀ {lam : ℝ}, 0 < lam → ContinuousOn (g lam) (Set.Icc 0 c))
    (hφ_smooth :
      (IsOperatorMonotoneOn.{u} c φ ∧ φ 0 = 0 ∧ CoversIndexFun c 1 φ ∧
        HasQualification c (3 / 2 : ℝ) γ_three_half g) ∨
      (ClassFIndexFun.{u} c L_ϑ φ ϑ ψ ∧ HasQualification c s γ_s g ∧
        CoversIndexFun c s (fun t ↦ ϑ t * t ^ (3 / 2 : ℝ)) ∧
        CoversIndexFun c 1 ψ)) :
    let C_Ξ₁ := 2 + 2 * (12 * κ₀ ^ 2 + 6 * κ₀)
    ∃ C_app > 0, ∀ {n : ℕ}, 0 < n → ∀ (X_p : Fin n → X) {lam δ : ℝ} (hlam : 0 < lam),
      lam ≤ ‖popCovOp H p‖ → 0 < δ → δ ≤ 1 →
      xiRatioOpNorm H p X_p hlam ≤ C_Ξ₁ * Real.log (2 / δ) →
      ‖popCovOp H p - empCovOp H X_p‖ ≤ (4 * κ₀ ^ 2 / Real.sqrt (n : ℝ)) * (3 * Real.log (2 / δ)) →
      let β := cfc φ (popCovOp H p) ν_q
      ‖cfc ξ (popCovOp H p) (β - approxBar H X_p g lam β)‖ ≤
        C_app * ξ lam * (φ lam + (n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ lam / lam)) *
          (Real.log (2 / δ)) ^ 2 := by
  intro C_Ξ₁
  have hC_Ξ₁_pos : 0 < C_Ξ₁ := by dsimp [C_Ξ₁]; positivity
  have hγ₀_pos : 0 < γ₀ := hg.constants_pos.1
  have hTc : ‖popCovOp H p‖ ≤ c := hTp_κ₀.trans hκ₀_sq
  rcases hφ_smooth with ⟨hφ_opMono, hφ0, hφ_cov, hq32⟩ |
      ⟨hF, hq_s, hcov32, hcov_psi⟩
  · obtain ⟨C₁, hC₁_pos, happ1⟩ := pw_approxBar_error_of_opMonotone.{u, v} hTp hsrc hξ_mono
      hφ_opMono hφ0 hφ_cov hg hg_cont hq32 hTc
    have hγ32_pos : 0 < γ_three_half :=
      ((hasQualification_iff c (3 / 2 : ℝ) γ_three_half g).mp hq32).2.1
    set C_app : ℝ := 2 * C₁ * (γ₀ + γ_three_half) * C_Ξ₁ ^ (3 / 2 : ℝ) * max ‖ν_q‖ 1
    refine ⟨C_app, by positivity, ?_⟩
    intro n hn X_p lam δ hlam hlam_T hδ₀ hδ₁ hΞ_le _ β
    set L := Real.log (2 / δ)
    have hL58 : (5 / 8 : ℝ) < L :=
      five_eighths_lt_log_two.trans_le
        (Real.log_le_log two_pos ((le_div_iff₀ hδ₀).mpr (by nlinarith)))
    have hL_nn : 0 ≤ L := by linarith
    have hTx_c : ‖empCovOp H X_p‖ ≤ c := (opNorm_empCovOp_le_sq X_p hκ₀ hκ).trans hκ₀_sq
    have hφlam_nn : 0 ≤ φ lam := hφ0 ▸ hφ_opMono.monotoneOn
      ⟨le_rfl, hlam.le.trans (hlam_T.trans hTc)⟩ ⟨hlam.le, hlam_T.trans hTc⟩ hlam.le
    have hξlam_nn : 0 ≤ ξ lam := hsrc.xi_nonneg lam ⟨hlam.le, hlam_T⟩
    have hΞ_nn : 0 ≤ xiRatioOpNorm H p X_p hlam := by
      rw [xiRatioOpNorm_def]; exact norm_nonneg _
    have hφ_le_sum : φ lam ≤ φ lam + (n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ lam / lam) :=
      le_add_of_nonneg_right (by positivity)
    have hν_le : ‖ν_q‖ ≤ max ‖ν_q‖ 1 := le_max_left _ _
    have hΞ_pow : (xiRatioOpNorm H p X_p hlam) ^ (3 / 2 : ℝ) ≤
        2 * C_Ξ₁ ^ (3 / 2 : ℝ) * L ^ 2 := by
      calc (xiRatioOpNorm H p X_p hlam) ^ (3 / 2 : ℝ)
          ≤ (C_Ξ₁ * L) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hΞ_nn hΞ_le (by norm_num)
        _ = C_Ξ₁ ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ) := Real.mul_rpow hC_Ξ₁_pos.le hL_nn
        _ ≤ C_Ξ₁ ^ (3 / 2 : ℝ) * (2 * L ^ 2) :=
            mul_le_mul_of_nonneg_left (rpow_three_halves_le_two_mul_sq hL58) (by positivity)
        _ = 2 * C_Ξ₁ ^ (3 / 2 : ℝ) * L ^ 2 := by ring
    calc ‖cfc ξ (popCovOp H p) (β - approxBar H X_p g lam β)‖
        ≤ C₁ * (γ₀ + γ_three_half) * (xiRatioOpNorm H p X_p hlam) ^ (3 / 2 : ℝ) *
            ξ lam * φ lam * ‖ν_q‖ := happ1 X_p hlam hlam_T hTx_c ν_q
      _ ≤ C₁ * (γ₀ + γ_three_half) * (2 * C_Ξ₁ ^ (3 / 2 : ℝ) * L ^ 2) *
            ξ lam * φ lam * max ‖ν_q‖ 1 := by gcongr
      _ = C_app * ξ lam * φ lam * L ^ 2 := by dsimp [C_app]; ring
      _ ≤ C_app * ξ lam * (φ lam + (n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ lam / lam)) * L ^ 2 := by
          gcongr
  · obtain ⟨C₂, hC₂_pos, happ2⟩ := pw_approxBar_error_of_classF.{u, v} hTp hsrc hξ_mono
      hF hg hg_cont hq_s hcov32 hcov_psi hTp_κ₀ hκ₀_sq
    have hγs_pos : 0 < γ_s := ((hasQualification_iff c s γ_s g).mp hq_s).2.1
    set T := popCovOp H p
    have hLϑ_nn : 0 ≤ L_ϑ := ((isOperatorLipschitzOn_iff c L_ϑ ϑ).mp hF.theta_opLip).1
    have h0_c : (0 : ℝ) ∈ Set.Icc 0 c := ⟨le_rfl, (sq_nonneg κ₀).trans hκ₀_sq⟩
    have hψκ₀_nn : 0 ≤ ψ (κ₀ ^ 2) :=
      hF.psi_zero ▸ hF.psi_opMono.monotoneOn h0_c ⟨sq_nonneg κ₀, hκ₀_sq⟩ (sq_nonneg κ₀)
    set K_f : ℝ := if 0 < ξ ‖T‖ then
      2 * (γ₀ + max γ₀ γ_s) * C_Ξ₁ ^ (1 / 2 : ℝ) * L_ϑ * ψ (κ₀ ^ 2) * (12 * κ₀ ^ 2) *
        (‖T‖ / ξ ‖T‖) else 1
    have hK_f_nn : 0 ≤ K_f := by
      dsimp [K_f]; split_ifs with hpos
      · have : 0 ≤ ‖T‖ / ξ ‖T‖ := div_nonneg (norm_nonneg T) hpos.le; positivity
      · exact zero_le_one
    set C_app : ℝ := C₂ * max (2 * C_Ξ₁ ^ (3 / 2 : ℝ)) K_f * max ‖ν_q‖ 1
    refine ⟨C_app, by positivity, ?_⟩
    intro n hn X_p lam δ hlam hlam_T hδ₀ hδ₁ hΞ_le hdiff_le β
    set L := Real.log (2 / δ)
    have hL58 : (5 / 8 : ℝ) < L :=
      five_eighths_lt_log_two.trans_le
        (Real.log_le_log two_pos ((le_div_iff₀ hδ₀).mpr (by nlinarith)))
    have hL_nn : 0 ≤ L := by linarith
    obtain ⟨hξT_pos, hone_le_xi⟩ := one_le_mul_xi_div_of_le_norm.{u, v} hsrc hlam hlam_T
    have hK_f_eq : K_f =
        2 * (γ₀ + max γ₀ γ_s) * C_Ξ₁ ^ (1 / 2 : ℝ) * L_ϑ * ψ (κ₀ ^ 2) * (12 * κ₀ ^ 2) *
          (‖T‖ / ξ ‖T‖) :=
      ite_eq_left_iff.mpr fun hnot ↦ absurd hξT_pos hnot
    have hTx_c : ‖empCovOp H X_p‖ ≤ c := (opNorm_empCovOp_le_sq X_p hκ₀ hκ).trans hκ₀_sq
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 c := ⟨le_rfl, hlam.le.trans (hlam_T.trans hTc)⟩
    have hφlam_nn : 0 ≤ φ lam := by
      rw [hF.split_eq lam]
      exact mul_nonneg (hF.theta_zero ▸ hF.theta_mono h0_mem ⟨hlam.le, hlam_T.trans hTc⟩ hlam.le)
        (hF.psi_zero ▸ hF.psi_opMono.monotoneOn h0_mem ⟨hlam.le, hlam_T.trans hTc⟩ hlam.le)
    have hξlam_nn : 0 ≤ ξ lam := hsrc.xi_nonneg lam ⟨hlam.le, hlam_T⟩
    have hΞ_nn : 0 ≤ xiRatioOpNorm H p X_p hlam := by
      rw [xiRatioOpNorm_def]; exact norm_nonneg _
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdiff_rpow : ‖T - empCovOp H X_p‖ ≤ 12 * κ₀ ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L := by
      rw [show (4 * κ₀ ^ 2 / Real.sqrt (n : ℝ)) * (3 * L) =
          12 * κ₀ ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hn_pos.le]; ring] at hdiff_le
      exact hdiff_le
    set M := max (2 * C_Ξ₁ ^ (3 / 2 : ℝ)) K_f
    have hM_nn : 0 ≤ M := le_max_of_le_right hK_f_nn
    have hterm1 : (xiRatioOpNorm H p X_p hlam) ^ (3 / 2 : ℝ) * φ lam ≤ M * φ lam * L ^ 2 := by
      have h1 : (xiRatioOpNorm H p X_p hlam) ^ (3 / 2 : ℝ) ≤
          2 * C_Ξ₁ ^ (3 / 2 : ℝ) * L ^ 2 := by
        calc (xiRatioOpNorm H p X_p hlam) ^ (3 / 2 : ℝ)
            ≤ (C_Ξ₁ * L) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow hΞ_nn hΞ_le (by norm_num)
          _ = C_Ξ₁ ^ (3 / 2 : ℝ) * L ^ (3 / 2 : ℝ) := Real.mul_rpow hC_Ξ₁_pos.le hL_nn
          _ ≤ C_Ξ₁ ^ (3 / 2 : ℝ) * (2 * L ^ 2) :=
              mul_le_mul_of_nonneg_left (rpow_three_halves_le_two_mul_sq hL58) (by positivity)
          _ = 2 * C_Ξ₁ ^ (3 / 2 : ℝ) * L ^ 2 := by ring
      calc (xiRatioOpNorm H p X_p hlam) ^ (3 / 2 : ℝ) * φ lam
          ≤ (2 * C_Ξ₁ ^ (3 / 2 : ℝ) * L ^ 2) * φ lam := mul_le_mul_of_nonneg_right h1 hφlam_nn
        _ ≤ (M * L ^ 2) * φ lam := by gcongr; exact le_max_left _ _
        _ = M * φ lam * L ^ 2 := by ring
    have hterm2 : (γ₀ + max γ₀ γ_s) * (xiRatioOpNorm H p X_p hlam) ^ (1 / 2 : ℝ) * L_ϑ *
        ψ (κ₀ ^ 2) * ‖T - empCovOp H X_p‖ ≤
        M * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ lam / lam)) * L ^ 2 := by
      have h1 : (xiRatioOpNorm H p X_p hlam) ^ (1 / 2 : ℝ) ≤
          C_Ξ₁ ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := by
        calc (xiRatioOpNorm H p X_p hlam) ^ (1 / 2 : ℝ)
            ≤ (C_Ξ₁ * L) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hΞ_nn hΞ_le (by norm_num)
          _ = C_Ξ₁ ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := Real.mul_rpow hC_Ξ₁_pos.le hL_nn
      have hL32 : L ^ (1 / 2 : ℝ) * L ≤ 2 * L ^ 2 := by
        have heq : L ^ (1 / 2 : ℝ) * L = L ^ (3 / 2 : ℝ) := by
          conv_lhs => arg 2; rw [← Real.rpow_one L]
          rw [← Real.rpow_add (by linarith)]; norm_num
        rw [heq]; exact rpow_three_halves_le_two_mul_sq hL58
      calc (γ₀ + max γ₀ γ_s) * (xiRatioOpNorm H p X_p hlam) ^ (1 / 2 : ℝ) * L_ϑ *
              ψ (κ₀ ^ 2) * ‖T - empCovOp H X_p‖
          ≤ (γ₀ + max γ₀ γ_s) * (C_Ξ₁ ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ)) * L_ϑ * ψ (κ₀ ^ 2) *
              (12 * κ₀ ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) * L) := by gcongr
        _ = ((γ₀ + max γ₀ γ_s) * C_Ξ₁ ^ (1 / 2 : ℝ) * L_ϑ * ψ (κ₀ ^ 2) * (12 * κ₀ ^ 2)) *
              (n : ℝ) ^ (-(1 / 2 : ℝ)) * (L ^ (1 / 2 : ℝ) * L) * 1 := by ring
        _ ≤ ((γ₀ + max γ₀ γ_s) * C_Ξ₁ ^ (1 / 2 : ℝ) * L_ϑ * ψ (κ₀ ^ 2) * (12 * κ₀ ^ 2)) *
              (n : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * L ^ 2) * ((‖T‖ / ξ ‖T‖) * (ξ lam / lam)) := by
            gcongr
        _ = K_f * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ lam / lam)) * L ^ 2 := by
            rw [hK_f_eq]; ring
        _ ≤ M * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ lam / lam)) * L ^ 2 := by
            gcongr; exact le_max_right _ _
    have hν_le : ‖ν_q‖ ≤ max ‖ν_q‖ 1 := le_max_left _ _
    calc ‖cfc ξ T (β - approxBar H X_p g lam β)‖
        ≤ C₂ * ξ lam * ((xiRatioOpNorm H p X_p hlam) ^ (3 / 2 : ℝ) * φ lam +
            (γ₀ + max γ₀ γ_s) * (xiRatioOpNorm H p X_p hlam) ^ (1 / 2 : ℝ) * L_ϑ *
              ψ (κ₀ ^ 2) * ‖T - empCovOp H X_p‖) * ‖ν_q‖ := happ2 X_p hlam hlam_T hTx_c ν_q
      _ ≤ C₂ * ξ lam * (M * φ lam * L ^ 2 +
            M * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ lam / lam)) * L ^ 2) * max ‖ν_q‖ 1 := by gcongr
      _ = C_app * ξ lam * (φ lam + (n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ lam / lam)) * L ^ 2 := by
          dsimp [C_app, M]; ring

private lemma measurableSet_bad_events {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [RKHS ℝ H X ℝ]
    (p : Measure X) (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1))
    {n m : ℕ} (lam : ℝ) (β : H) (t₀ t₁ t₂ t₃ : ℝ) :
    MeasurableSet {x : Fin n → X | t₀ <
      ‖((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))) ∘L
        (popCovOp H p - empCovOp H x) ∘L
        ((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ)))‖} ∧
    MeasurableSet {z : Fin n ⊕ Fin m → X | t₁ <
      ‖((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ)))
        (empCovOp H (fun i ↦ z (Sum.inl i)) β - empRHS H (fun j ↦ z (Sum.inr j)))‖} ∧
    MeasurableSet {x : Fin n → X | t₂ < ‖popCovOp H p - empCovOp H x‖} ∧
    MeasurableSet {x : Fin n → X | t₃ <
      ‖((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))) ∘L
        (popCovOp H p - empCovOp H x)‖} := by
  let W_half := (popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))
  have hβ_meas : Measurable (fun x : X ↦ β x) := by
    rw [show (fun x : X ↦ β x) = fun x ↦ ⟪RKHS.kerFun H x 1, β⟫_ℝ by
      ext x; rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]]
    exact (continuous_id.inner continuous_const).measurable.comp hker_meas
  have hβ_i : ∀ i : Fin n, StronglyMeasurable (fun z : Fin n ⊕ Fin m → X ↦ β (z (Sum.inl i))) :=
    fun i ↦ (hβ_meas.comp (measurable_pi_apply (Sum.inl i))).stronglyMeasurable
  have hW_i : ∀ i : Fin n, StronglyMeasurable
      (fun z : Fin n ⊕ Fin m → X ↦ W_half (RKHS.kerFun H (z (Sum.inl i)) 1)) :=
    fun i ↦ W_half.continuous.comp_stronglyMeasurable
      (hker_meas.comp (measurable_pi_apply (Sum.inl i))).stronglyMeasurable
  have hsum1 : StronglyMeasurable (fun z : Fin n ⊕ Fin m → X ↦
      ∑ i : Fin n, β (z (Sum.inl i)) • W_half (RKHS.kerFun H (z (Sum.inl i)) 1)) :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hβ_i i).smul (hW_i i)
  have hsum2 : StronglyMeasurable (fun z : Fin n ⊕ Fin m → X ↦
      ∑ j : Fin m, W_half (RKHS.kerFun H (z (Sum.inr j)) 1)) :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      W_half.continuous.comp_stronglyMeasurable
        (hker_meas.comp (measurable_pi_apply (Sum.inr j))).stronglyMeasurable
  have hsm_vec : StronglyMeasurable (fun z : Fin n ⊕ Fin m → X ↦
      W_half (empCovOp H (fun i ↦ z (Sum.inl i)) β - empRHS H (fun j ↦ z (Sum.inr j)))) := by
    have heq : (fun z : Fin n ⊕ Fin m → X ↦
        W_half (empCovOp H (fun i ↦ z (Sum.inl i)) β - empRHS H (fun j ↦ z (Sum.inr j)))) =
        fun z ↦ (n : ℝ)⁻¹ • ∑ i : Fin n,
            β (z (Sum.inl i)) • W_half (RKHS.kerFun H (z (Sum.inl i)) 1) -
          (m : ℝ)⁻¹ • ∑ j : Fin m, W_half (RKHS.kerFun H (z (Sum.inr j)) 1) := by
      funext z; rw [map_sub, empCovOp_apply, empRHS_def, map_smul, map_smul, map_sum, map_sum]
      refine congrArg (fun s : H ↦ (n : ℝ)⁻¹ • s -
        (m : ℝ)⁻¹ • ∑ j : Fin m, W_half (RKHS.kerFun H (z (Sum.inr j)) 1)) ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show RKHS.kerFun H (z (Sum.inl i)) (β (z (Sum.inl i))) =
          β (z (Sum.inl i)) • RKHS.kerFun H (z (Sum.inl i)) 1 by
        have hsm := (RKHS.kerFun H (z (Sum.inl i))).map_smul (β (z (Sum.inl i))) (1 : ℝ)
        simpa [smul_eq_mul, mul_one] using hsm, map_smul]
    rw [heq]; exact (hsum1.const_smul ((n : ℝ)⁻¹)).sub (hsum2.const_smul ((m : ℝ)⁻¹))
  have h_rank : ∀ y : X, (RKHS.kerFun H y).comp (RKHS.eval H y) =
      (innerSL ℝ (RKHS.kerFun H y 1)).smulRight (RKHS.kerFun H y 1) := fun y ↦ by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    simp only [comp_apply, RKHS.eval_apply, smulRight_apply, innerSL_apply_apply,
      RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial]
    have hsm := (RKHS.kerFun H y).map_smul (f y) (1 : ℝ)
    simpa [smul_eq_mul, mul_one] using hsm
  have hsum_cov : StronglyMeasurable (fun x : Fin n → X ↦
      ∑ i : Fin n, (innerSL ℝ (RKHS.kerFun H (x i) 1)).smulRight (RKHS.kerFun H (x i) 1)) :=
    Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      continuous_smulRight_self.comp_stronglyMeasurable
        (hker_meas.comp (measurable_pi_apply i)).stronglyMeasurable
  have hsm_diff : StronglyMeasurable (fun x : Fin n → X ↦ popCovOp H p - empCovOp H x) := by
    rw [show (empCovOp H : (Fin n → X) → H →L[ℝ] H) = fun x ↦ (n : ℝ)⁻¹ •
        ∑ i : Fin n, (innerSL ℝ (RKHS.kerFun H (x i) 1)).smulRight (RKHS.kerFun H (x i) 1) by
      ext x; simp_rw [empCovOp_def, RKHS.empiricalCovOp_def, h_rank]]
    exact stronglyMeasurable_const.sub (hsum_cov.const_smul ((n : ℝ)⁻¹))
  have hsm_wdiff : StronglyMeasurable (fun x : Fin n → X ↦
      W_half ∘L (popCovOp H p - empCovOp H x)) :=
    ((ContinuousLinearMap.compL ℝ H H H) W_half).continuous.comp_stronglyMeasurable hsm_diff
  have hsm_quad : StronglyMeasurable (fun x : Fin n → X ↦
      W_half ∘L ((popCovOp H p - empCovOp H x) ∘L W_half)) :=
    ((ContinuousLinearMap.compL ℝ H H H) W_half).continuous.comp_stronglyMeasurable
      ((((ContinuousLinearMap.compL ℝ H H H).flip) W_half).continuous.comp_stronglyMeasurable
        hsm_diff)
  exact ⟨measurableSet_lt measurable_const hsm_quad.norm.measurable,
    measurableSet_lt measurable_const hsm_vec.norm.measurable,
    measurableSet_lt measurable_const hsm_diff.norm.measurable,
    measurableSet_lt measurable_const hsm_wdiff.norm.measurable⟩

private lemma sqrt_variance_le_max_mul_Rmn {b₀ : ℝ} (hb₀ : 0 < b₀) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) :
    Real.sqrt (b₀ ^ 2 / (n : ℝ) + 1 / (m : ℝ)) ≤
      max b₀ 1 * ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt (by positivity), mul_pow,
    add_sq]
  have hm_sq : ((m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / (m : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num [Real.rpow_neg_one]
  have hn_sq : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num [Real.rpow_neg_one]
  rw [hm_sq, hn_sq]
  have hb_le : b₀ ^ 2 ≤ (max b₀ 1) ^ 2 := pow_le_pow_left₀ hb₀.le (le_max_left _ _) 2
  have h1_le : (1 : ℝ) ≤ (max b₀ 1) ^ 2 := one_le_pow₀ (le_max_right _ _)
  have hm_div : 1 / (m : ℝ) ≤ (max b₀ 1) ^ 2 * (1 / (m : ℝ)) :=
    le_mul_of_one_le_left (by positivity) h1_le
  have hn_div : b₀ ^ 2 / (n : ℝ) ≤ (max b₀ 1) ^ 2 * (1 / (n : ℝ)) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right hb_le (by positivity)
  have hcross : 0 ≤ 2 * (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  calc b₀ ^ 2 / (n : ℝ) + 1 / (m : ℝ)
      ≤ (max b₀ 1) ^ 2 * (1 / (n : ℝ)) + (max b₀ 1) ^ 2 * (1 / (m : ℝ)) :=
        add_le_add hn_div hm_div
    _ ≤ (max b₀ 1) ^ 2 * (1 / (m : ℝ) +
          2 * (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) + 1 / (n : ℝ)) := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

private lemma case2_regime_bounds {M δ effDim c_ker ξ_lam lam T_norm : ℝ} {n : ℕ}
    (hn : 0 < n) (hM_pos : 0 < M) (hlam : 0 < lam) (hlam_T : lam ≤ T_norm)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (heff_ge : 1 / 2 ≤ effDim)
    (hnl_half : 1 / 2 ≤ (n : ℝ) * lam) (heff_le : effDim ≤ (n : ℝ) * lam)
    (hM_le : M ≤ c_ker ^ 2 * (ξ_lam ^ 2 / lam))
    (hreg : 1 / 10 < M * Real.log (64 * effDim / δ) / (n : ℝ)) :
    1 ≤ 1280 * c_ker ^ 2 * ξ_lam ^ 2 * Real.log (2 / δ) ∧
    1 ≤ 1280 * c_ker ^ 2 * max 1 (Real.sqrt T_norm) *
      ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ_lam ^ 2 / lam)) * (Real.log (2 / δ)) ^ 2 := by
  set L : ℝ := Real.log (2 / δ)
  have hL58 : (5 / 8 : ℝ) < L :=
    five_eighths_lt_log_two.trans_le
      (Real.log_le_log two_pos ((le_div_iff₀ hδ₀).mpr (by nlinarith)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnl_pos : 0 < (n : ℝ) * lam := mul_pos hn_pos hlam
  have hL_pos : 0 < L := by linarith
  have h1_le_2L : (1 : ℝ) ≤ 2 * L := by linarith
  have h1_le_4L2 : (1 : ℝ) ≤ 4 * L ^ 2 := by
    have hsq : (5 / 8 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL58.le 2
    linarith
  have hβ₁_eq : Real.log (64 * effDim / δ) = L + Real.log (32 * effDim) := by
    rw [show 64 * effDim / δ = (2 / δ) * (32 * effDim) by ring,
      Real.log_mul (div_pos two_pos hδ₀).ne' (by linarith)]
  have hsum : 1 / 10 < M * L / (n : ℝ) + M * Real.log (32 * effDim) / (n : ℝ) := by
    rw [hβ₁_eq] at hreg; linarith [show M * (L + Real.log (32 * effDim)) / (n : ℝ) =
      M * L / (n : ℝ) + M * Real.log (32 * effDim) / (n : ℝ) by ring]
  have hsubcases : 1 / 20 < M * L / (n : ℝ) ∨ 1 / 20 < M * Real.log (32 * effDim) / (n : ℝ) := by
    by_contra h; push Not at h; linarith
  have hn_inv_le : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
    refine inv_anti₀ (Real.sqrt_pos.mpr hn_pos) ?_
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩
  rcases hsubcases with h2a | h2b
  · have hstep1 : 1 / 20 ≤ c_ker ^ 2 * ξ_lam ^ 2 * L / ((n : ℝ) * lam) := by
      calc 1 / 20 ≤ M * L / (n : ℝ) := h2a.le
        _ ≤ (c_ker ^ 2 * (ξ_lam ^ 2 / lam)) * L / (n : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le hL_pos.le) hn_pos.le
        _ = c_ker ^ 2 * ξ_lam ^ 2 * L / ((n : ℝ) * lam) := by ring
    have hbd1 : 1 ≤ 1280 * c_ker ^ 2 * ξ_lam ^ 2 * L := by
      have hmul : (1 / 20) * ((n : ℝ) * lam) ≤ c_ker ^ 2 * ξ_lam ^ 2 * L :=
        (le_div_iff₀ hnl_pos).mp hstep1
      have h40 : (1 / 40 : ℝ) ≤ c_ker ^ 2 * ξ_lam ^ 2 * L := by nlinarith
      nlinarith
    have hbd2 : 1 ≤ 1280 * c_ker ^ 2 * max 1 (Real.sqrt T_norm) *
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ_lam ^ 2 / lam)) * L ^ 2 := by
      have hstep2 : 1 / 20 ≤
          c_ker ^ 2 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ_lam ^ 2 / lam)) * L := by
        calc 1 / 20 ≤ M * L / (n : ℝ) := h2a.le
          _ ≤ (c_ker ^ 2 * (ξ_lam ^ 2 / lam)) * L / (n : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM_le hL_pos.le) hn_pos.le
          _ = c_ker ^ 2 * ((n : ℝ)⁻¹ * (ξ_lam ^ 2 / lam)) * L := by ring
          _ ≤ c_ker ^ 2 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ_lam ^ 2 / lam)) * L := by gcongr
      have h20 : 1 ≤ 20 * (c_ker ^ 2 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ_lam ^ 2 / lam)) * L) := by
        linarith
      have h1max : (1 : ℝ) ≤ max 1 (Real.sqrt T_norm) := le_max_left _ _
      calc (1 : ℝ)
          ≤ 20 * (c_ker ^ 2 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ_lam ^ 2 / lam)) * L) * 1 * 1 := by
            linarith
        _ ≤ 20 * (c_ker ^ 2 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ_lam ^ 2 / lam)) * L) *
              max 1 (Real.sqrt T_norm) * (2 * L) := by gcongr
        _ = 40 * c_ker ^ 2 * max 1 (Real.sqrt T_norm) *
              ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ_lam ^ 2 / lam)) * L ^ 2 := by ring
        _ ≤ 1280 * c_ker ^ 2 * max 1 (Real.sqrt T_norm) *
              ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ_lam ^ 2 / lam)) * L ^ 2 := by
            have hnn : 0 ≤ c_ker ^ 2 * max 1 (Real.sqrt T_norm) *
                ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ_lam ^ 2 / lam)) * L ^ 2 := by
              have : 0 ≤ max 1 (Real.sqrt T_norm) := le_trans zero_le_one (le_max_left _ _)
              positivity
            nlinarith
    exact ⟨hbd1, hbd2⟩
  · have hlog_le_lin : Real.log (32 * effDim) ≤ 32 * effDim := by
      have h := Real.log_le_sub_one_of_pos (show 0 < 32 * effDim by linarith)
      linarith
    have hlog_le_sqrt : Real.log (32 * effDim) ≤ 12 * Real.sqrt effDim := by
      have h32_le : 32 * effDim ≤ (6 * Real.sqrt effDim) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
      calc Real.log (32 * effDim)
          ≤ Real.log ((6 * Real.sqrt effDim) ^ 2) := Real.log_le_log (by linarith) h32_le
        _ = 2 * Real.log (6 * Real.sqrt effDim) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * (6 * Real.sqrt effDim - 1) := by
            gcongr; exact Real.log_le_sub_one_of_pos (by positivity)
        _ ≤ 12 * Real.sqrt effDim := by linarith
    have hbd1 : 1 ≤ 1280 * c_ker ^ 2 * ξ_lam ^ 2 * L := by
      have h1 : 1 / 20 ≤ 32 * c_ker ^ 2 * ξ_lam ^ 2 := by
        calc 1 / 20 ≤ M * Real.log (32 * effDim) / (n : ℝ) := h2b.le
          _ ≤ M * (32 * effDim) / (n : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le_lin hM_pos.le)
                hn_pos.le
          _ ≤ (c_ker ^ 2 * (ξ_lam ^ 2 / lam)) * (32 * ((n : ℝ) * lam)) / (n : ℝ) := by
              have h32 : 32 * effDim ≤ 32 * ((n : ℝ) * lam) := by linarith
              exact div_le_div_of_nonneg_right
                (mul_le_mul hM_le h32 (by linarith) (by positivity)) hn_pos.le
          _ = 32 * c_ker ^ 2 * ξ_lam ^ 2 := by field_simp [hlam.ne', hn_pos.ne']
      have h640 : 1 ≤ 640 * c_ker ^ 2 * ξ_lam ^ 2 := by linarith
      calc (1 : ℝ) ≤ (640 * c_ker ^ 2 * ξ_lam ^ 2) * 1 := by linarith
        _ ≤ (640 * c_ker ^ 2 * ξ_lam ^ 2) * (2 * L) :=
            mul_le_mul_of_nonneg_left h1_le_2L (by positivity)
        _ = 1280 * c_ker ^ 2 * ξ_lam ^ 2 * L := by ring
    have hbd2 : 1 ≤ 1280 * c_ker ^ 2 * max 1 (Real.sqrt T_norm) *
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ_lam ^ 2 / lam)) * L ^ 2 := by
      have hsqrt_eff : Real.sqrt effDim ≤ Real.sqrt (n : ℝ) * Real.sqrt lam := by
        rw [← Real.sqrt_mul hn_pos.le]
        exact Real.sqrt_le_sqrt heff_le
      have hsqrt_lam : Real.sqrt lam ≤ max 1 (Real.sqrt T_norm) :=
        (Real.sqrt_le_sqrt hlam_T).trans (le_max_right _ _)
      have hdiv_n : Real.sqrt (n : ℝ) / (n : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
        have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        field_simp [hsn_pos.ne', hn_pos.ne']
        exact Real.sq_sqrt hn_pos.le
      have h1 : 1 / 20 ≤ 12 * c_ker ^ 2 * max 1 (Real.sqrt T_norm) *
          ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ_lam ^ 2 / lam)) := by
        calc 1 / 20 ≤ M * Real.log (32 * effDim) / (n : ℝ) := h2b.le
          _ ≤ M * (12 * Real.sqrt effDim) / (n : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le_sqrt hM_pos.le)
                hn_pos.le
          _ ≤ (c_ker ^ 2 * (ξ_lam ^ 2 / lam)) * (12 * (Real.sqrt (n : ℝ) * Real.sqrt lam)) /
                (n : ℝ) := by
              have h12 : 12 * Real.sqrt effDim ≤ 12 * (Real.sqrt (n : ℝ) * Real.sqrt lam) := by
                linarith
              exact div_le_div_of_nonneg_right
                (mul_le_mul hM_le h12 (by positivity) (by positivity)) hn_pos.le
          _ = 12 * c_ker ^ 2 * Real.sqrt lam *
                ((Real.sqrt (n : ℝ) / (n : ℝ)) * (ξ_lam ^ 2 / lam)) := by ring
          _ = 12 * c_ker ^ 2 * Real.sqrt lam *
                ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ_lam ^ 2 / lam)) := by rw [hdiv_n]
          _ ≤ 12 * c_ker ^ 2 * max 1 (Real.sqrt T_norm) *
                ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ_lam ^ 2 / lam)) := by gcongr
      have h240 : 1 ≤ 240 * c_ker ^ 2 * max 1 (Real.sqrt T_norm) *
          ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ_lam ^ 2 / lam)) := by linarith
      have hmax_nn : 0 ≤ max 1 (Real.sqrt T_norm) := le_trans zero_le_one (le_max_left _ _)
      calc (1 : ℝ) ≤ (240 * c_ker ^ 2 * max 1 (Real.sqrt T_norm) *
              ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ_lam ^ 2 / lam))) * 1 := by linarith
        _ ≤ (240 * c_ker ^ 2 * max 1 (Real.sqrt T_norm) *
              ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ_lam ^ 2 / lam))) * (4 * L ^ 2) :=
            mul_le_mul_of_nonneg_left h1_le_4L2 (by positivity)
        _ = 960 * c_ker ^ 2 * max 1 (Real.sqrt T_norm) *
              ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ_lam ^ 2 / lam)) * L ^ 2 := by ring
        _ ≤ 1280 * c_ker ^ 2 * max 1 (Real.sqrt T_norm) *
              ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ_lam ^ 2 / lam)) * L ^ 2 := by
            have hnn : 0 ≤ c_ker ^ 2 * max 1 (Real.sqrt T_norm) *
                ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ_lam ^ 2 / lam)) * L ^ 2 := by positivity
            nlinarith
    exact ⟨hbd1, hbd2⟩

private lemma case2_pointwise_rate {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [RKHS ℝ H X ℝ]
    {p q : Measure X} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {c_ker c κ₀ b₀ γ₀ γ_half γ_neg1 lam δ : ℝ} {φ ξ : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {β : H}
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hκ₀_pos : 0 < κ₀) (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1))
    (hκ₀_sq : κ₀ ^ 2 ≤ c)
    (hq : q = p.withDensity (fun x ↦ ENNReal.ofReal (β x)))
    (hβ_nonneg : ∀ x, 0 ≤ β x) (hb₀ : 0 < b₀) (hβ_le : ∀ x, |β x| ≤ b₀)
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hg_cont : ContinuousOn (g lam) (Set.Icc 0 c))
    (hlam : 0 < lam) (hlam_c : lam ≤ c) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hφ_nn : 0 ≤ φ lam) (hξ_nn : 0 ≤ ξ lam)
    (hbd1 : 1 ≤ 1280 * c_ker ^ 2 * ξ lam ^ 2 * Real.log (2 / δ))
    (hbd2 : 1 ≤ 1280 * c_ker ^ 2 * max 1 (Real.sqrt ‖popCovOp H p‖) *
      ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ lam ^ 2 / lam)) * (Real.log (2 / δ)) ^ 2) :
    let C_c2 : ℝ := 1280 * κ₀ * γ₀ * max ‖β‖ 1 * c_ker ^ 2 * max 1 (Real.sqrt ‖popCovOp H p‖) +
      5120 * κ₀ ^ 2 * γ_neg1 * c_ker ^ 2 * max b₀ 1
    1 - δ ≤
      (Measure.pi (Sum.elim (fun _ : Fin n ↦ p) (fun _ : Fin m ↦ q))).real
        {z | ∀ x : X,
          |β x - genRegEstimator H (fun i ↦ z (Sum.inl i))
            (fun j ↦ z (Sum.inr j)) g lam x| ≤
            C_c2 * ξ lam * (φ lam + ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
              (ξ lam / lam)) * (Real.log (2 / δ)) ^ 2} := by
  intro C_c2
  set L : ℝ := Real.log (2 / δ)
  set Rmn : ℝ := (m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))
  set μ : Fin n ⊕ Fin m → Measure X := Sum.elim (fun _ : Fin n ↦ p) (fun _ : Fin m ↦ q)
  have : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ by cases k <;> dsimp [μ] <;> infer_instance
  have hL58 : (5 / 8 : ℝ) < L :=
    five_eighths_lt_log_two.trans_le
      (Real.log_le_log two_pos ((le_div_iff₀ hδ₀).mpr (by nlinarith)))
  have hL_nn : 0 ≤ L := by linarith
  have hβ_meas : Measurable (fun x : X ↦ β x) := by
    rw [show (fun x : X ↦ β x) = fun x ↦ ⟪RKHS.kerFun H x 1, β⟫_ℝ by
      ext x; rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]]
    exact (continuous_id.inner continuous_const).measurable.comp hker_meas
  let V : (Fin n ⊕ Fin m → X) → H := fun z ↦
    (m : ℝ)⁻¹ • ∑ j : Fin m, RKHS.kerFun H (z (Sum.inr j)) 1 -
      (n : ℝ)⁻¹ • ∑ i : Fin n, β (z (Sum.inl i)) • RKHS.kerFun H (z (Sum.inl i)) 1
  have hV_meas : Measurable V := by
    have hq_sum : Measurable (fun z : Fin n ⊕ Fin m → X ↦
        (m : ℝ)⁻¹ • ∑ j : Fin m, RKHS.kerFun H (z (Sum.inr j)) 1) :=
      (Finset.measurable_sum Finset.univ fun j _ ↦
        hker_meas.comp (measurable_pi_apply (Sum.inr j))).const_smul _
    have hp_sum : Measurable (fun z : Fin n ⊕ Fin m → X ↦
        (n : ℝ)⁻¹ • ∑ i : Fin n, β (z (Sum.inl i)) • RKHS.kerFun H (z (Sum.inl i)) 1) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦
        Measurable.smul (hβ_meas.comp (measurable_pi_apply (Sum.inl i)))
          (hker_meas.comp (measurable_pi_apply (Sum.inl i)))).const_smul _
    exact hq_sum.sub hp_sum
  set t_c2 : ℝ := (1 + Real.sqrt (2 * L)) * κ₀ * Real.sqrt (b₀ ^ 2 / (n : ℝ) + 1 / (m : ℝ))
  set E_c2 : Set (Fin n ⊕ Fin m → X) := {z | t_c2 < ‖V z‖}
  have hE_meas : MeasurableSet E_c2 :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp hV_meas)
  have hE_prob : (Measure.pi μ).real E_c2 ≤ δ :=
    huang_two_sample_concentration hβ_meas hq hβ_nonneg hb₀ hβ_le hker_meas hκ₀_pos hκ hn hm hδ₀
      (by linarith)
  have h_compl : 1 - δ ≤ (Measure.pi μ).real E_c2ᶜ := by
    rw [Measure.real, measure_compl hE_meas (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    linarith [show (Measure.pi μ E_c2).toReal ≤ δ from hE_prob]
  refine h_compl.trans (measureReal_mono fun z hz x ↦ ?_)
  simp only [Set.mem_compl_iff, E_c2, Set.mem_ofPred_eq, not_lt] at hz
  set X_p : Fin n → X := fun i ↦ z (Sum.inl i)
  set X_q : Fin m → X := fun j ↦ z (Sum.inr j)
  set Tx := empCovOp H X_p
  have hTx_sa : IsSelfAdjoint Tx := isSelfAdjoint_empCovOp H X_p
  have hTx_c : ‖Tx‖ ≤ c := (opNorm_empCovOp_le_sq X_p hκ₀_pos.le hκ).trans hκ₀_sq
  have hc_pos : 0 < c := hlam.trans_le hlam_c
  obtain ⟨hγ₀_ge1, hg0_le⟩ := filter_zero_bounds_of_continuousOn hg hg_cont hlam hc_pos
  have hγ₀_pos : 0 < γ₀ := hg.constants_pos.1
  have hγn1_pos : 0 < γ_neg1 := hg.constants_pos.2.2
  have hres_norm : ‖cfc (regResidual g lam) Tx‖ ≤ γ₀ := by
    refine opNorm_cfc_le_of_nonneg (nonneg_empCovOp H X_p) hTx_c hγ₀_pos.le
      (continuousOn_regResidual hg_cont) fun t ht ↦ ?_
    rw [regResidual_apply]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hγ₀_ge1
    · exact hg.residual_bound hlam ⟨ht_pos, ht.2⟩
  have hg_norm : ‖cfc (g lam) Tx‖ ≤ γ_neg1 / lam := by
    refine opNorm_cfc_le_of_nonneg (nonneg_empCovOp H X_p) hTx_c (div_nonneg hγn1_pos.le hlam.le)
      hg_cont fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hg0_le
    · exact hg.filter_bound hlam ⟨ht_pos, ht.2⟩
  have hspec_Tx : spectrum ℝ Tx ⊆ Set.Icc 0 c :=
    (spectrum_subset_Icc_norm_of_nonneg (nonneg_empCovOp H X_p)).trans
      (Set.Icc_subset_Icc_right hTx_c)
  have hβ_sub_bar : β - approxBar H X_p g lam β = cfc (regResidual g lam) Tx β := by
    have hop : cfc (regResidual g lam) Tx = 1 - (cfc (g lam) Tx).comp Tx := by
      have h1 : regResidual g lam = fun t ↦ 1 - g lam t * t := by
        ext t; rw [regResidual_apply]; ring
      rw [h1, cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ g lam t * t) Tx
        continuousOn_const ((hg_cont.mono hspec_Tx).mul continuousOn_id),
        cfc_const_one ℝ Tx,
        cfc_mul (g lam) (fun t : ℝ ↦ t) Tx (hg_cont.mono hspec_Tx) continuousOn_id,
        cfc_id' ℝ Tx]
      rfl
    rw [hop, sub_apply, one_apply_eq_self, comp_apply, approxBar_def]
  have happ_pt : |β x - approxBar H X_p g lam β x| ≤ κ₀ * γ₀ * max ‖β‖ 1 := by
    have hrep : β x - approxBar H X_p g lam β x =
        ⟪RKHS.kerFun H x 1, β - approxBar H X_p g lam β⟫_ℝ := by
      simp [inner_sub_right, RKHS.kerFun_inner]
    rw [hrep, hβ_sub_bar]
    calc |⟪RKHS.kerFun H x 1, cfc (regResidual g lam) Tx β⟫_ℝ|
        ≤ ‖RKHS.kerFun H x 1‖ * ‖cfc (regResidual g lam) Tx β‖ := abs_real_inner_le_norm _ _
      _ ≤ κ₀ * (γ₀ * ‖β‖) :=
          mul_le_mul (hκ x) ((le_opNorm _ β).trans
            (mul_le_mul_of_nonneg_right hres_norm (norm_nonneg β))) (norm_nonneg _) hκ₀_pos.le
      _ ≤ κ₀ * (γ₀ * max ‖β‖ 1) := by gcongr; exact le_max_left _ _
      _ = κ₀ * γ₀ * max ‖β‖ 1 := by ring
  have hVz_eq : V z = empRHS H X_q - Tx β := by
    dsimp [V]
    rw [empRHS_def, empCovOp_apply]
    refine congrArg (fun v : H ↦ (m : ℝ)⁻¹ • ∑ j : Fin m, RKHS.kerFun H (X_q j) 1 -
      (n : ℝ)⁻¹ • v) ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsm := (RKHS.kerFun H (X_p i)).map_smul (β (X_p i)) (1 : ℝ)
    simpa [smul_eq_mul, mul_one] using hsm.symm
  have h1sqrt2L : 1 + Real.sqrt (2 * L) ≤ 4 * L := by
    have hsq : Real.sqrt (2 * L) ≤ 2 * L :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    linarith
  have hprop_pt : |approxBar H X_p g lam β x - genRegEstimator H X_p X_q g lam x| ≤
      κ₀ ^ 2 * (γ_neg1 / lam) * (4 * L) * (max b₀ 1 * Rmn) := by
    have hrep : approxBar H X_p g lam β x - genRegEstimator H X_p X_q g lam x =
        ⟪RKHS.kerFun H x 1, -(cfc (g lam) Tx (V z))⟫_ℝ := by
      rw [hVz_eq, map_sub, neg_sub]
      simp [inner_sub_right, RKHS.kerFun_inner, approxBar_def, genRegEstimator_def, Tx]
    rw [hrep, inner_neg_right, abs_neg]
    have hV_le : ‖V z‖ ≤ (4 * L) * κ₀ * (max b₀ 1 * Rmn) := by
      refine hz.trans ?_
      dsimp [t_c2]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right h1sqrt2L hκ₀_pos.le)
        (sqrt_variance_le_max_mul_Rmn hb₀ hn hm) (Real.sqrt_nonneg _) (by positivity)
    calc |⟪RKHS.kerFun H x 1, cfc (g lam) Tx (V z)⟫_ℝ|
        ≤ ‖RKHS.kerFun H x 1‖ * ‖cfc (g lam) Tx (V z)‖ := abs_real_inner_le_norm _ _
      _ ≤ κ₀ * ((γ_neg1 / lam) * ((4 * L) * κ₀ * (max b₀ 1 * Rmn))) :=
          mul_le_mul (hκ x)
            ((le_opNorm _ (V z)).trans
              (mul_le_mul hg_norm hV_le (norm_nonneg _) (div_nonneg hγn1_pos.le hlam.le)))
            (norm_nonneg _) hκ₀_pos.le
      _ = κ₀ ^ 2 * (γ_neg1 / lam) * (4 * L) * (max b₀ 1 * Rmn) := by ring
  have hRmn_nn : 0 ≤ Rmn := by dsimp [Rmn]; positivity
  have hn_le_Rmn : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Rmn := by
    dsimp [Rmn]; exact le_add_of_nonneg_left (by positivity)
  have hterm_le : Rmn * (ξ lam / lam) ≤ φ lam + Rmn * (ξ lam / lam) :=
    le_add_of_nonneg_left hφ_nn
  have happ_scaled : |β x - approxBar H X_p g lam β x| ≤
      (1280 * κ₀ * γ₀ * max ‖β‖ 1 * c_ker ^ 2 * max 1 (Real.sqrt ‖popCovOp H p‖)) *
        ξ lam * (φ lam + Rmn * (ξ lam / lam)) * L ^ 2 := by
    have hmax_nn : 0 ≤ max 1 (Real.sqrt ‖popCovOp H p‖) := le_trans zero_le_one (le_max_left _ _)
    calc |β x - approxBar H X_p g lam β x|
        ≤ (κ₀ * γ₀ * max ‖β‖ 1) * 1 := by linarith
      _ ≤ (κ₀ * γ₀ * max ‖β‖ 1) * (1280 * c_ker ^ 2 * max 1 (Real.sqrt ‖popCovOp H p‖) *
            ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ lam ^ 2 / lam)) * L ^ 2) :=
          mul_le_mul_of_nonneg_left hbd2 (by positivity)
      _ = (1280 * κ₀ * γ₀ * max ‖β‖ 1 * c_ker ^ 2 * max 1 (Real.sqrt ‖popCovOp H p‖)) *
            ξ lam * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ lam / lam)) * L ^ 2 := by ring
      _ ≤ (1280 * κ₀ * γ₀ * max ‖β‖ 1 * c_ker ^ 2 * max 1 (Real.sqrt ‖popCovOp H p‖)) *
            ξ lam * (Rmn * (ξ lam / lam)) * L ^ 2 := by gcongr
      _ ≤ (1280 * κ₀ * γ₀ * max ‖β‖ 1 * c_ker ^ 2 * max 1 (Real.sqrt ‖popCovOp H p‖)) *
            ξ lam * (φ lam + Rmn * (ξ lam / lam)) * L ^ 2 := by gcongr
  have hprop_scaled : |approxBar H X_p g lam β x - genRegEstimator H X_p X_q g lam x| ≤
      (5120 * κ₀ ^ 2 * γ_neg1 * c_ker ^ 2 * max b₀ 1) *
        ξ lam * (φ lam + Rmn * (ξ lam / lam)) * L ^ 2 := by
    calc |approxBar H X_p g lam β x - genRegEstimator H X_p X_q g lam x|
        ≤ (κ₀ ^ 2 * (γ_neg1 / lam) * (4 * L) * (max b₀ 1 * Rmn)) * 1 := by linarith
      _ ≤ (κ₀ ^ 2 * (γ_neg1 / lam) * (4 * L) * (max b₀ 1 * Rmn)) *
            (1280 * c_ker ^ 2 * ξ lam ^ 2 * L) :=
          mul_le_mul_of_nonneg_left hbd1 (by positivity)
      _ = (5120 * κ₀ ^ 2 * γ_neg1 * c_ker ^ 2 * max b₀ 1) *
            ξ lam * (Rmn * (ξ lam / lam)) * L ^ 2 := by ring
      _ ≤ (5120 * κ₀ ^ 2 * γ_neg1 * c_ker ^ 2 * max b₀ 1) *
            ξ lam * (φ lam + Rmn * (ξ lam / lam)) * L ^ 2 := by gcongr
  calc |β x - genRegEstimator H X_p X_q g lam x|
      ≤ |β x - approxBar H X_p g lam β x| +
          |approxBar H X_p g lam β x - genRegEstimator H X_p X_q g lam x| := by
        simpa [sub_eq_add_neg, add_assoc] using
          abs_add_le (β x - approxBar H X_p g lam β x)
            (approxBar H X_p g lam β x - genRegEstimator H X_p X_q g lam x)
    _ ≤ (1280 * κ₀ * γ₀ * max ‖β‖ 1 * c_ker ^ 2 * max 1 (Real.sqrt ‖popCovOp H p‖)) *
          ξ lam * (φ lam + Rmn * (ξ lam / lam)) * L ^ 2 +
        (5120 * κ₀ ^ 2 * γ_neg1 * c_ker ^ 2 * max b₀ 1) *
          ξ lam * (φ lam + Rmn * (ξ lam / lam)) * L ^ 2 := add_le_add happ_scaled hprop_scaled
    _ = C_c2 * ξ lam * (φ lam + Rmn * (ξ lam / lam)) * L ^ 2 := by dsimp [C_c2]; ring

/-- **Theorem 5.3, general rate for `λ ≥ λ_*` (`thrm5.3`, `sec_5_pointwise.tex:138-142`)**:
under the kernel source condition `Assumption 3.2` and source smoothness of `β = φ(T_p) ν_q`
(either operator monotone `φ` with filter qualification `3 / 2`, or `φ = ϑ * ψ ∈ F(0, c)`),
for `λ_* ≤ λ ≤ ‖T_p‖` (`effectiveDim T_p hTp λ_* / λ_* = n`) and `0 < δ ≤ 1`, with probability
at least `1 - δ` simultaneously for all `x ∈ X`,
`|β(x) - β_X^λ(x)| ≤ C ξ(λ) (φ(λ) + (m^{-1/2} + n^{-1/2}) ξ(λ) / λ) (log(2 / δ))^2`. -/
theorem pointwise_error_rate_of_ge_lamStar.{u, v}
    {X : Type v} [MeasurableSpace X]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [RKHS ℝ H X ℝ]
    {p q : Measure X} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hTp : (popCovOp H p).IsPositive)
    {c_ker c κ₀ b₀ : ℝ} {ξ : ℝ → ℝ}
    (hsrc : KernelSourceCondition H p c_ker ξ)
    (hξ_mono : MonotoneOn ξ (Set.Icc 0 ‖popCovOp H p‖))
    (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1))
    (hκ₀_sq : κ₀ ^ 2 ≤ c)
    {β : H} (hq : q = p.withDensity (fun x ↦ ENNReal.ofReal (β x)))
    (hβ_nonneg : ∀ x, 0 ≤ β x) (hb₀ : 0 < b₀) (hβ_le : ∀ x, |β x| ≤ b₀)
    {γ₀ γ_half γ_neg1 γ_three_half s γ_s L_ϑ : ℝ}
    {φ ϑ ψ : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {ν_q : H}
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hg_cont : ∀ {lam : ℝ}, 0 < lam → ContinuousOn (g lam) (Set.Icc 0 c))
    (hβ_src : β = cfc φ (popCovOp H p) ν_q)
    (hφ_smooth :
      (IsOperatorMonotoneOn.{u} c φ ∧ φ 0 = 0 ∧ CoversIndexFun c 1 φ ∧
        HasQualification c (3 / 2 : ℝ) γ_three_half g) ∨
      (ClassFIndexFun.{u} c L_ϑ φ ϑ ψ ∧ HasQualification c s γ_s g ∧
        CoversIndexFun c s (fun t ↦ ϑ t * t ^ (3 / 2 : ℝ)) ∧
        CoversIndexFun c 1 ψ)) :
    ∃ C > 0, ∀ {n m : ℕ}, 0 < n → 0 < m →
      ∀ {lam_star lam δ : ℝ} (hlam_star : 0 < lam_star),
        lam_star ≤ lam → lam ≤ ‖popCovOp H p‖ →
        ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam_star / lam_star = (n : ℝ) →
        0 < δ → δ ≤ 1 →
        1 - δ ≤
          (Measure.pi (Sum.elim (fun _ : Fin n ↦ p) (fun _ : Fin m ↦ q))).real
            {z | ∀ x : X,
              |β x - genRegEstimator H (fun i ↦ z (Sum.inl i))
                (fun j ↦ z (Sum.inr j)) g lam x| ≤
                C * ξ lam * (φ lam + ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
                  (ξ lam / lam)) * (Real.log (2 / δ)) ^ 2} := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure p
  have : Nonempty X := ⟨x₀⟩
  have hκ₀ : 0 ≤ κ₀ := (norm_nonneg _).trans (hκ x₀)
  have hTp_κ₀ : ‖popCovOp H p‖ ≤ κ₀ ^ 2 := opNorm_popCovOp_le_sq p hκ₀ hκ hker_meas
  have hTc : ‖popCovOp H p‖ ≤ c := hTp_κ₀.trans hκ₀_sq
  have hγ₀_pos : 0 < γ₀ := hg.constants_pos.1
  have hγn1_pos : 0 < γ_neg1 := hg.constants_pos.2.2
  obtain ⟨C₃, hC₃_pos, hprop⟩ := pw_propagation_error_bound hTp hsrc hξ_mono hg hg_cont hTc
  obtain ⟨C_app, hC_app_pos, happ_u⟩ := pw_approxBar_uniform_rate.{u, v} (ν_q := ν_q) hTp hsrc
    hξ_mono hκ₀ hκ hTp_κ₀ hκ₀_sq hg hg_cont hφ_smooth
  set C_Ξ₁ : ℝ := 2 + 2 * (12 * κ₀ ^ 2 + 6 * κ₀)
  have hC_Ξ₁_pos : 0 < C_Ξ₁ := by dsimp [C_Ξ₁]; positivity
  set C_prop : ℝ := C₃ * (γ_neg1 + γ₀ + 1) * (10 * C_Ξ₁) * c_ker * max b₀ 1
  have hC_prop_nn : 0 ≤ C_prop := by have := hsrc.c_nonneg; dsimp [C_prop]; positivity
  set C_case1 : ℝ := max c_ker 1 * (C_app + C_prop)
  have hC_case1_pos : 0 < C_case1 := by positivity
  set C_case2 : ℝ := 1280 * κ₀ * γ₀ * max ‖β‖ 1 * c_ker ^ 2 * max 1 (Real.sqrt ‖popCovOp H p‖) +
    5120 * κ₀ ^ 2 * γ_neg1 * c_ker ^ 2 * max b₀ 1
  set C : ℝ := max C_case1 C_case2
  refine ⟨C, lt_of_lt_of_le hC_case1_pos (le_max_left _ _), ?_⟩
  intro n m hn hm lam_star lam δ hlam_star hlam_ge hlam_T hstar_eq hδ₀ hδ₁
  have hlam : 0 < lam := lt_of_lt_of_le hlam_star hlam_ge
  set T := popCovOp H p
  set W := (T + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))
  set M := supChristoffelFun H p hTp hlam
  set effDim := ContinuousLinearMap.effectiveDim T hTp hlam
  set Rmn : ℝ := (m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))
  set μ : Fin n ⊕ Fin m → Measure X := Sum.elim (fun _ : Fin n ↦ p) (fun _ : Fin m ↦ q)
  have : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ by cases k <;> dsimp [μ] <;> infer_instance
  set L : ℝ := Real.log (2 / δ)
  have hL58 : (5 / 8 : ℝ) < L :=
    five_eighths_lt_log_two.trans_le
      (Real.log_le_log two_pos ((le_div_iff₀ hδ₀).mpr (by nlinarith)))
  have hL_nn : 0 ≤ L := by linarith
  have hξlam_nn : 0 ≤ ξ lam := hsrc.xi_nonneg lam ⟨hlam.le, hlam_T⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 c := ⟨le_rfl, hlam.le.trans (hlam_T.trans hTc)⟩
  have hφlam_nn : 0 ≤ φ lam := by
    rcases hφ_smooth with ⟨hφ_opMono, hφ0, _, _⟩ | ⟨hF, _, _, _⟩
    · exact hφ0 ▸ hφ_opMono.monotoneOn h0_mem ⟨hlam.le, hlam_T.trans hTc⟩ hlam.le
    · rw [hF.split_eq lam]
      exact mul_nonneg (hF.theta_zero ▸ hF.theta_mono h0_mem ⟨hlam.le, hlam_T.trans hTc⟩ hlam.le)
        (hF.psi_zero ▸ hF.psi_opMono.monotoneOn h0_mem ⟨hlam.le, hlam_T.trans hTc⟩ hlam.le)
  have hRmn_nn : 0 ≤ Rmn := by dsimp [Rmn]; positivity
  obtain ⟨_, _, _, ⟨heff_ge, heff_le_M⟩, _⟩ :=
    normalized_popCovOp_props hTp hκ hker_meas hlam hlam_T
  have hM_pos : 0 < M := by linarith
  by_cases hreg : M * Real.log (64 * effDim / δ) / (n : ℝ) ≤ 1 / 10
  · let δ₄ : ℝ := δ / 4
    have hδ₄_pos : 0 < δ₄ := div_pos hδ₀ (by norm_num)
    have hδ₄_one : δ₄ ≤ 1 := by dsimp [δ₄]; linarith
    have hδ₄_two : δ₄ ≤ 2 := by linarith
    have hL4_le : Real.log (2 / δ₄) ≤ 3 * L := by
      have heq : (2 / δ₄ : ℝ) = (2 : ℝ) ^ 2 * (2 / δ) := by dsimp [δ₄]; ring
      have hlog2_le : Real.log 2 ≤ L :=
        Real.log_le_log two_pos ((le_div_iff₀ hδ₀).mpr (by nlinarith))
      rw [heq, Real.log_mul (by norm_num) (div_pos two_pos hδ₀).ne', Real.log_pow]
      norm_num; linarith
    obtain ⟨hS₀_meas, hE₁_meas, hS₂_meas, hS₃_meas⟩ :=
      measurableSet_bad_events p hker_meas (n := n) (m := m) lam β (1 / 2)
        ((1 + Real.sqrt (2 * Real.log (2 / δ₄))) * Real.sqrt M *
          Real.sqrt (b₀ ^ 2 / (n : ℝ) + 1 / (m : ℝ)))
        ((4 * κ₀ ^ 2 / Real.sqrt (n : ℝ)) * Real.log (2 / δ₄))
        (bnAux κ₀ n lam effDim * Real.log (2 / δ₄))
    set E₀ := {z : Fin n ⊕ Fin m → X |
      (1 / 2 : ℝ) < ‖W ∘L (T - empCovOp H (fun i ↦ z (Sum.inl i))) ∘L W‖}
    set E₁ := {z : Fin n ⊕ Fin m → X | (1 + Real.sqrt (2 * Real.log (2 / δ₄))) *
        Real.sqrt M * Real.sqrt (b₀ ^ 2 / (n : ℝ) + 1 / (m : ℝ)) <
      ‖W (empCovOp H (fun i ↦ z (Sum.inl i)) β - empRHS H (fun j ↦ z (Sum.inr j)))‖}
    set E₂ := {z : Fin n ⊕ Fin m → X | (4 * κ₀ ^ 2 / Real.sqrt (n : ℝ)) * Real.log (2 / δ₄) <
      ‖T - empCovOp H (fun i ↦ z (Sum.inl i))‖}
    set E₃ := {z : Fin n ⊕ Fin m → X |
      bnAux κ₀ n lam effDim * Real.log (2 / δ₄) <
      ‖W ∘L (T - empCovOp H (fun i ↦ z (Sum.inl i)))‖}
    have hproj_meas : Measurable (fun z : Fin n ⊕ Fin m → X ↦ fun i : Fin n ↦ z (Sum.inl i)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inl i)
    have hUnion_meas : MeasurableSet (E₀ ∪ E₁ ∪ E₂ ∪ E₃) :=
      (((hS₀_meas.preimage hproj_meas).union hE₁_meas).union
        (hS₂_meas.preimage hproj_meas)).union (hS₃_meas.preimage hproj_meas)
    have hμ_union : (Measure.pi μ).real (E₀ ∪ E₁ ∪ E₂ ∪ E₃) ≤ δ := by
      have h0 : (Measure.pi μ).real E₀ ≤ δ₄ :=
        (measureReal_pi_sum_inl_le p q hS₀_meas).trans
          (normalized_empCovOp_quad_concentration hTp hκ hker_meas hn hlam hlam_T hδ₀ hδ₁ hreg)
      have h1 : (Measure.pi μ).real E₁ ≤ δ₄ :=
        resolvent_empirical_residual_concentration hTp hlam hq hβ_nonneg hb₀ hβ_le hκ hker_meas
          hn hm hδ₄_pos hδ₄_two
      have h2 : (Measure.pi μ).real E₂ ≤ δ₄ := (measureReal_pi_sum_inl_le p q hS₂_meas).trans
        (empCovOp_concentration hκ hker_meas hn hδ₄_pos hδ₄_one)
      have h3 : (Measure.pi μ).real E₃ ≤ δ₄ := (measureReal_pi_sum_inl_le p q hS₃_meas).trans
        (weighted_empCovOp_concentration hTp hlam hκ hker_meas hn hδ₄_pos hδ₄_one)
      have hu01 := measureReal_union_le (μ := Measure.pi μ) E₀ E₁
      have hu012 := measureReal_union_le (μ := Measure.pi μ) (E₀ ∪ E₁) E₂
      have hu0123 := measureReal_union_le (μ := Measure.pi μ) (E₀ ∪ E₁ ∪ E₂) E₃
      have hsum : (Measure.pi μ).real (E₀ ∪ E₁ ∪ E₂ ∪ E₃) ≤ δ₄ + δ₄ + δ₄ + δ₄ := by linarith
      exact hsum.trans_eq (by dsimp [δ₄]; ring)
    have h_compl_prob : 1 - δ ≤ (Measure.pi μ).real (E₀ ∪ E₁ ∪ E₂ ∪ E₃)ᶜ := by
      rw [Measure.real, measure_compl hUnion_meas (measure_ne_top _ _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      linarith [show (Measure.pi μ (E₀ ∪ E₁ ∪ E₂ ∪ E₃)).toReal ≤ δ from hμ_union]
    refine h_compl_prob.trans (measureReal_mono fun z hz ↦ ?_)
    simp only [Set.mem_compl_iff, Set.mem_union, not_or, E₀, E₁, E₂, E₃, Set.mem_ofPred_eq,
      not_lt] at hz
    rcases hz with ⟨⟨⟨hz₀, hz₁⟩, hz₂⟩, hz₃⟩
    set X_p : Fin n → X := fun i ↦ z (Sum.inl i)
    set X_q : Fin m → X := fun j ↦ z (Sum.inr j)
    have hw_diff_le : ‖W ∘L (T - empCovOp H X_p)‖ ≤ bnAux κ₀ n lam effDim * (3 * L) :=
      hz₃.trans (mul_le_mul_of_nonneg_left hL4_le (by rw [bnAux_def]; positivity))
    have hdiff_le : ‖T - empCovOp H X_p‖ ≤ (4 * κ₀ ^ 2 / Real.sqrt (n : ℝ)) * (3 * L) :=
      hz₂.trans (mul_le_mul_of_nonneg_left hL4_le (by positivity))
    have hΞ_le : xiRatioOpNorm H p X_p hlam ≤ C_Ξ₁ * L :=
      xiRatioOpNorm_linear_of_ge_lamStar p hTp hn X_p hκ₀ hlam_star hlam_ge hlam_T hstar_eq hδ₀
        hδ₁ hz₀ hw_diff_le
    have hTx_c : ‖empCovOp H X_p‖ ≤ c := (opNorm_empCovOp_le_sq X_p hκ₀ hκ).trans hκ₀_sq
    have h_app_bound : ‖cfc ξ T (β - approxBar H X_p g lam β)‖ ≤
        C_app * ξ lam * (φ lam + Rmn * (ξ lam / lam)) * L ^ 2 := by
      calc ‖cfc ξ T (β - approxBar H X_p g lam β)‖
          ≤ C_app * ξ lam * (φ lam + (n : ℝ) ^ (-(1 / 2 : ℝ)) * (ξ lam / lam)) * L ^ 2 := by
            simpa only [hβ_src] using happ_u hn X_p hlam hlam_T hδ₀ hδ₁ hΞ_le hdiff_le
        _ ≤ C_app * ξ lam * (φ lam + Rmn * (ξ lam / lam)) * L ^ 2 := by
            dsimp [Rmn]; gcongr; exact le_add_of_nonneg_left (by positivity)
    have h_prop_bound : ‖cfc ξ T (approxBar H X_p g lam β - genRegEstimator H X_p X_q g lam)‖ ≤
        C_prop * ξ lam * (φ lam + Rmn * (ξ lam / lam)) * L ^ 2 := by
      have hlog_sqrt : 1 + Real.sqrt (2 * Real.log (2 / δ₄)) ≤ 5 * Real.sqrt L := by
        have h1_le : 1 ≤ 2 * Real.sqrt L := by
          have : (1 : ℝ) ^ 2 ≤ (2 * Real.sqrt L) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hL_nn]; linarith
          exact (sq_le_sq₀ zero_le_one (by positivity)).mp this
        have hsq_le : Real.sqrt (2 * Real.log (2 / δ₄)) ≤ 3 * Real.sqrt L := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          rw [mul_pow, Real.sq_sqrt hL_nn]; linarith
        linarith
      have hL_mul_sqrt : L * (5 * Real.sqrt L) ≤ 10 * L ^ 2 := by
        have h1 : L * Real.sqrt L ≤ 2 * L ^ 2 := by
          have heq : L * Real.sqrt L = L ^ (3 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow]
            conv_lhs => arg 1; rw [← Real.rpow_one L]
            rw [← Real.rpow_add (by linarith)]; norm_num
          rw [heq]; exact rpow_three_halves_le_two_mul_sq hL58
        linarith
      have hchris_factor : Real.sqrt M ≤ c_ker * (ξ lam / Real.sqrt lam) := by
        rw [← sq_le_sq₀ (Real.sqrt_nonneg _)
          (mul_nonneg hsrc.c_nonneg (div_nonneg hξlam_nn (Real.sqrt_nonneg lam))),
          Real.sq_sqrt hM_pos.le, mul_pow, div_pow, Real.sq_sqrt hlam.le]
        exact supChristoffelFun_le_of_kernelSourceCondition H p hTp hsrc hξ_mono ⟨hlam, hlam_T⟩
      have h_res_bound : ‖W (empRHS H X_q - empCovOp H X_p β)‖ ≤
          (5 * Real.sqrt L) * (c_ker * (ξ lam / Real.sqrt lam)) * (max b₀ 1 * Rmn) := by
        rw [← neg_sub (empCovOp H X_p β) (empRHS H X_q), map_neg, norm_neg]
        have h1_nn : 0 ≤ (5 * Real.sqrt L) * (c_ker * (ξ lam / Real.sqrt lam)) :=
          mul_nonneg (by positivity)
            (mul_nonneg hsrc.c_nonneg (div_nonneg hξlam_nn (Real.sqrt_nonneg lam)))
        exact hz₁.trans (mul_le_mul
          (mul_le_mul hlog_sqrt hchris_factor (Real.sqrt_nonneg _) (by positivity))
          (sqrt_variance_le_max_mul_Rmn hb₀ hn hm) (Real.sqrt_nonneg _) h1_nn)
      have hlam_sq : (ξ lam / Real.sqrt lam) * (ξ lam / Real.sqrt lam) = ξ lam * (ξ lam / lam) := by
        have hne := (Real.sqrt_pos.mpr hlam).ne'
        have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
        field_simp [hne]; rw [hsq]
      have hΞ_nn : 0 ≤ xiRatioOpNorm H p X_p hlam := by
        rw [xiRatioOpNorm_def]; exact norm_nonneg _
      have hc_ker_nn : 0 ≤ c_ker := hsrc.c_nonneg
      calc ‖cfc ξ T (approxBar H X_p g lam β - genRegEstimator H X_p X_q g lam)‖
          ≤ C₃ * (ξ lam / Real.sqrt lam) * xiRatioOpNorm H p X_p hlam * (γ_neg1 + γ₀ + 1) *
              ‖W (empRHS H X_q - empCovOp H X_p β)‖ := hprop X_p X_q hlam hlam_T hTx_c β
        _ ≤ C₃ * (ξ lam / Real.sqrt lam) * (C_Ξ₁ * L) * (γ_neg1 + γ₀ + 1) *
              ((5 * Real.sqrt L) * (c_ker * (ξ lam / Real.sqrt lam)) * (max b₀ 1 * Rmn)) := by
            gcongr
        _ = (C₃ * (γ_neg1 + γ₀ + 1) * C_Ξ₁ * c_ker * max b₀ 1) *
              ((ξ lam / Real.sqrt lam) * (ξ lam / Real.sqrt lam)) * Rmn *
              (L * (5 * Real.sqrt L)) := by ring
        _ ≤ (C₃ * (γ_neg1 + γ₀ + 1) * C_Ξ₁ * c_ker * max b₀ 1) *
              ((ξ lam / Real.sqrt lam) * (ξ lam / Real.sqrt lam)) * Rmn * (10 * L ^ 2) := by
            gcongr
        _ = C_prop * ξ lam * (Rmn * (ξ lam / lam)) * L ^ 2 := by
            rw [hlam_sq]; dsimp [C_prop]; ring
        _ ≤ C_prop * ξ lam * (φ lam + Rmn * (ξ lam / lam)) * L ^ 2 := by
            gcongr; exact le_add_of_nonneg_left hφlam_nn
    intro x
    calc |β x - genRegEstimator H X_p X_q g lam x|
        ≤ c_ker * (‖cfc ξ T (β - approxBar H X_p g lam β)‖ +
            ‖cfc ξ T (approxBar H X_p g lam β - genRegEstimator H X_p X_q g lam)‖) :=
          abs_beta_sub_genRegEstimator_le_add hsrc X_p X_q g lam β x
      _ ≤ max c_ker 1 * (C_app * ξ lam * (φ lam + Rmn * (ξ lam / lam)) * L ^ 2 +
            C_prop * ξ lam * (φ lam + Rmn * (ξ lam / lam)) * L ^ 2) := by
          gcongr; exact le_max_left _ _
      _ = C_case1 * ξ lam * (φ lam + Rmn * (ξ lam / lam)) * L ^ 2 := by dsimp [C_case1]; ring
      _ ≤ C * ξ lam * (φ lam + Rmn * (ξ lam / lam)) * L ^ 2 := by
          gcongr; exact le_max_left _ _
  · push Not at hreg
    have hκ₀_pos : 0 < κ₀ := by
      rcases eq_or_lt_of_le hκ₀ with rfl | hpos
      · have hT0 : ‖T‖ ≤ 0 := by simpa using hTp_κ₀
        linarith
      · exact hpos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_lam : 1 / 2 ≤ (n : ℝ) * lam_star :=
      half_le_nat_mul_lamStar_of_effectiveDim_div_eq T hTp hn hlam_star
        (hlam_ge.trans hlam_T) hstar_eq
    have hnl_half : 1 / 2 ≤ (n : ℝ) * lam :=
      hn_lam.trans (mul_le_mul_of_nonneg_left hlam_ge hn_pos.le)
    have heff_le : effDim ≤ (n : ℝ) * lam := (div_le_iff₀ hlam).mp
      ((effectiveDim_div_antitone T hTp hlam_star hlam hlam_ge).trans_eq hstar_eq)
    have hM_le : M ≤ c_ker ^ 2 * (ξ lam ^ 2 / lam) :=
      supChristoffelFun_le_of_kernelSourceCondition H p hTp hsrc hξ_mono ⟨hlam, hlam_T⟩
    obtain ⟨hbd1, hbd2⟩ := case2_regime_bounds hn hM_pos hlam hlam_T hδ₀ hδ₁ heff_ge hnl_half
      heff_le hM_le hreg
    have hc2 := case2_pointwise_rate (φ := φ) hn hm hκ₀_pos hκ hker_meas hκ₀_sq hq hβ_nonneg hb₀
      hβ_le hg (hg_cont hlam) hlam (hlam_T.trans hTc) hδ₀ hδ₁ hφlam_nn hξlam_nn hbd1 hbd2
    refine hc2.trans (measureReal_mono fun z hz x ↦ ?_)
    calc |β x - genRegEstimator H (fun i ↦ z (Sum.inl i)) (fun j ↦ z (Sum.inr j)) g lam x|
        ≤ C_case2 * ξ lam * (φ lam + Rmn * (ξ lam / lam)) * L ^ 2 := hz x
      _ ≤ C * ξ lam * (φ lam + Rmn * (ξ lam / lam)) * L ^ 2 := by
          gcongr; exact le_max_right _ _

/-- **Theorem 5.3, optimal parameter choice (`thrm5.3`, `sec_5_pointwise.tex:143-145`)**:
at the balancing regularization parameter `λ = λ_{m,n}` satisfying `λ_* ≤ λ ≤ ‖T_p‖` and
`φ(λ) λ / ξ(λ) = m^{-1/2} + n^{-1/2}` (for `0 < δ ≤ 1 / 2`), with probability at least `1 - δ`
simultaneously for all `x ∈ X`, `|β(x) - β_X^λ(x)| ≤ C ξ(λ) φ(λ) (log(1 / δ))^2`. -/
theorem pointwise_error_optimal_rate.{u, v}
    {X : Type v} [MeasurableSpace X]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [RKHS ℝ H X ℝ]
    {p q : Measure X} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hTp : (popCovOp H p).IsPositive)
    {c_ker c κ₀ b₀ : ℝ} {ξ : ℝ → ℝ}
    (hsrc : KernelSourceCondition H p c_ker ξ)
    (hξ_mono : MonotoneOn ξ (Set.Icc 0 ‖popCovOp H p‖))
    (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1))
    (hκ₀_sq : κ₀ ^ 2 ≤ c)
    {β : H} (hq : q = p.withDensity (fun x ↦ ENNReal.ofReal (β x)))
    (hβ_nonneg : ∀ x, 0 ≤ β x) (hb₀ : 0 < b₀) (hβ_le : ∀ x, |β x| ≤ b₀)
    {γ₀ γ_half γ_neg1 γ_three_half s γ_s L_ϑ : ℝ}
    {φ ϑ ψ : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {ν_q : H}
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hg_cont : ∀ {lam : ℝ}, 0 < lam → ContinuousOn (g lam) (Set.Icc 0 c))
    (hβ_src : β = cfc φ (popCovOp H p) ν_q)
    (hφ_smooth :
      (IsOperatorMonotoneOn.{u} c φ ∧ φ 0 = 0 ∧ CoversIndexFun c 1 φ ∧
        HasQualification c (3 / 2 : ℝ) γ_three_half g) ∨
      (ClassFIndexFun.{u} c L_ϑ φ ϑ ψ ∧ HasQualification c s γ_s g ∧
        CoversIndexFun c s (fun t ↦ ϑ t * t ^ (3 / 2 : ℝ)) ∧
        CoversIndexFun c 1 ψ)) :
    ∃ C > 0, ∀ {n m : ℕ}, 0 < n → 0 < m →
      ∀ {lam_star lam δ : ℝ} (hlam_star : 0 < lam_star),
        lam_star ≤ lam → lam ≤ ‖popCovOp H p‖ →
        0 < ξ lam →
        φ lam * lam / ξ lam = (m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ)) →
        ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam_star / lam_star = (n : ℝ) →
        0 < δ → δ ≤ 1 / 2 →
        1 - δ ≤
          (Measure.pi (Sum.elim (fun _ : Fin n ↦ p) (fun _ : Fin m ↦ q))).real
            {z | ∀ x : X,
              |β x - genRegEstimator H (fun i ↦ z (Sum.inl i))
                (fun j ↦ z (Sum.inr j)) g lam x| ≤
                C * ξ lam * φ lam * (Real.log (1 / δ)) ^ 2} := by
  obtain ⟨C₀, hC₀_pos, hgen⟩ := pointwise_error_rate_of_ge_lamStar.{u, v} hTp hsrc hξ_mono
    hκ hker_meas hκ₀_sq hq hβ_nonneg hb₀ hβ_le hg hg_cont hβ_src hφ_smooth
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure p
  have hκ₀ : 0 ≤ κ₀ := (norm_nonneg _).trans (hκ x₀)
  have hTc : ‖popCovOp H p‖ ≤ c := (opNorm_popCovOp_le_sq p hκ₀ hκ hker_meas).trans hκ₀_sq
  refine ⟨8 * C₀, by positivity, ?_⟩
  intro n m hn hm lam_star lam δ hlam_star hlam_ge hlam_T hξ_pos hbal hstar_eq hδ₀ hδ_half
  have : ∀ k, IsProbabilityMeasure (Sum.elim (fun _ : Fin n ↦ p) (fun _ : Fin m ↦ q) k) :=
    fun k ↦ by cases k <;> dsimp [Sum.elim] <;> infer_instance
  have hlam : 0 < lam := lt_of_lt_of_le hlam_star hlam_ge
  have hδ₁ : δ ≤ 1 := by linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 c := ⟨le_rfl, hlam.le.trans (hlam_T.trans hTc)⟩
  have hφ_nn : 0 ≤ φ lam := by
    rcases hφ_smooth with ⟨hφ_opMono, hφ0, _, _⟩ | ⟨hF, _, _, _⟩
    · exact hφ0 ▸ hφ_opMono.monotoneOn h0_mem ⟨hlam.le, hlam_T.trans hTc⟩ hlam.le
    · rw [hF.split_eq lam]
      exact mul_nonneg (hF.theta_zero ▸ hF.theta_mono h0_mem ⟨hlam.le, hlam_T.trans hTc⟩ hlam.le)
        (hF.psi_zero ▸ hF.psi_opMono.monotoneOn h0_mem ⟨hlam.le, hlam_T.trans hTc⟩ hlam.le)
  have hlog_le : (Real.log (2 / δ)) ^ 2 ≤ 4 * (Real.log (1 / δ)) ^ 2 := by
    have h2δ_pos : 0 < 2 / δ := div_pos two_pos hδ₀
    have h1δ_ge2 : 2 ≤ 1 / δ := (le_div_iff₀ hδ₀).mpr (by linarith)
    have h2δ_le_sq : 2 / δ ≤ (1 / δ) ^ 2 := by
      rw [div_pow, one_pow, div_le_div_iff₀ hδ₀ (sq_pos_of_pos hδ₀)]; nlinarith
    have hlog_ineq : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
      calc Real.log (2 / δ) ≤ Real.log ((1 / δ) ^ 2) := Real.log_le_log h2δ_pos h2δ_le_sq
        _ = 2 * Real.log (1 / δ) := by rw [Real.log_pow]; norm_num
    calc (Real.log (2 / δ)) ^ 2 ≤ (2 * Real.log (1 / δ)) ^ 2 :=
          pow_le_pow_left₀ (Real.log_nonneg ((one_le_div hδ₀).mpr (by linarith))) hlog_ineq 2
      _ = 4 * (Real.log (1 / δ)) ^ 2 := by ring
  have hbal_term : ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) * (ξ lam / lam) =
      φ lam := by rw [← hbal]; field_simp [hξ_pos.ne', hlam.ne']
  refine (hgen hn hm hlam_star hlam_ge hlam_T hstar_eq hδ₀ hδ₁).trans
    (measureReal_mono fun z hz x ↦ ?_)
  calc |β x - genRegEstimator H (fun i ↦ z (Sum.inl i)) (fun j ↦ z (Sum.inr j)) g lam x|
      ≤ C₀ * ξ lam * (φ lam + ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
          (ξ lam / lam)) * (Real.log (2 / δ)) ^ 2 := hz x
    _ = C₀ * ξ lam * (2 * φ lam) * (Real.log (2 / δ)) ^ 2 := by rw [hbal_term]; ring
    _ ≤ C₀ * ξ lam * (2 * φ lam) * (4 * (Real.log (1 / δ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = 8 * C₀ * ξ lam * φ lam * (Real.log (1 / δ)) ^ 2 := by ring

/-- **Remark 5.4 (`rem5.4`, `sec_5_pointwise.tex:147-155`)**: for power-law index functions
`φ(t) = t^η` and `ξ(t) = t^ς` (`η > 0`, `0 < ς < 1`) and optimal parameter
`λ = (m^{-1/2} + n^{-1/2})^{1 / (η + 1 - ς)}`, the balancing condition
`φ(λ) λ / ξ(λ) = m^{-1/2} + n^{-1/2}` holds and the pointwise rate factor simplifies to
`ξ(λ) φ(λ) = (m^{-1/2} + n^{-1/2})^{(η + ς) / (η + 1 - ς)}`. -/
theorem power_law_pointwise_rate_exponent
    {η ς : ℝ} (hη : 0 < η) (hς₀ : 0 < ς) (hς₁ : ς < 1)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    let r : ℝ := (m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))
    let lam : ℝ := r ^ (1 / (η + 1 - ς))
    let φ : ℝ → ℝ := fun t ↦ t ^ η
    let ξ : ℝ → ℝ := fun t ↦ t ^ ς
    0 < ξ lam * φ lam ∧ φ lam * lam / ξ lam = r ∧
      ξ lam * φ lam = r ^ ((η + ς) / (η + 1 - ς)) := by
  intro r lam φ ξ
  have hr_pos : 0 < r := add_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
  have hden_pos : 0 < η + 1 - ς := by linarith
  have hnum_pos : 0 < η + ς := by linarith
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hr_pos _
  refine ⟨mul_pos (Real.rpow_pos_of_pos hlam_pos _) (Real.rpow_pos_of_pos hlam_pos _), ?_, ?_⟩
  · dsimp [φ, ξ, lam]
    have hlam_eq : (r ^ (1 / (η + 1 - ς))) ^ η * r ^ (1 / (η + 1 - ς)) /
        (r ^ (1 / (η + 1 - ς))) ^ ς = (r ^ (1 / (η + 1 - ς))) ^ (η + 1 - ς) := by
      conv_lhs => lhs; rhs; rw [← Real.rpow_one (r ^ (1 / (η + 1 - ς)))]
      rw [← Real.rpow_add hlam_pos, ← Real.rpow_sub hlam_pos]
    rw [hlam_eq, ← Real.rpow_mul hr_pos.le, one_div_mul_cancel hden_pos.ne', Real.rpow_one]
  · dsimp [φ, ξ, lam]
    rw [← Real.rpow_add hlam_pos, ← Real.rpow_mul hr_pos.le]
    congr 1; field_simp [hden_pos.ne', hnum_pos.ne']; ring

end Theorem53AndRemark54

end Papers.arxiv_2308_07887

end
