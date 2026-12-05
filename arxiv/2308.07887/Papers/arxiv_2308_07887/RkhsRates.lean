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

public import Papers.arxiv_2308_07887.RkhsError

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive

/-!
# Effective-Dimension Calibration and RKHS Convergence Rates

Formalization of Lemma 4.4, Theorem 4.5, and Remark 4.6 (`sec_4_error_es.tex:96-152`) of
`arXiv:2308.07887v1` (*On regularized Radon-Nikodym differentiation*, Nguyen, Zellinger, and
Pereverzyev):

1. **Effective-dimension parameter calibration (`Lemma 4.4`)**:
   `effectiveDim_le_supChristoffelFun`, `effectiveDim_le_div_lam`,
   `exists_effectiveDim_div_eq_nat`, `bnAux_le_of_ge_lamStar`, `upsilonAux_le_of_ge_lamStar`,
   and `bnAux_mul_add_sqrt_le_of_ge_lamStar`.
2. **RKHS convergence rates & power-law specialization (`Theorem 4.5`,
   `Remark 4.6`, and Figure 1 `\label{fig_lam}`)**:
   `rkhs_error_rate_of_ge_lamStar`, `rkhs_error_optimal_rate`,
   `power_law_rkhs_rate_exponent`, and `optimal_lam_ge_lamStar_of_large_sample`.

## Main declarations

* `Papers.arxiv_2308_07887.effectiveDim_le_supChristoffelFun`
* `Papers.arxiv_2308_07887.effectiveDim_le_div_lam`
* `Papers.arxiv_2308_07887.effectiveDim_div_antitone`
* `Papers.arxiv_2308_07887.half_le_nat_mul_lamStar_of_effectiveDim_div_eq`
* `Papers.arxiv_2308_07887.exists_effectiveDim_div_eq_nat`
* `Papers.arxiv_2308_07887.bnAux_le_of_ge_lamStar`
* `Papers.arxiv_2308_07887.upsilonAux_le_of_ge_lamStar`
* `Papers.arxiv_2308_07887.bnAux_mul_add_sqrt_le_of_ge_lamStar`
* `Papers.arxiv_2308_07887.rkhs_error_rate_of_ge_lamStar`
* `Papers.arxiv_2308_07887.rkhs_error_optimal_rate`
* `Papers.arxiv_2308_07887.power_law_rkhs_rate_exponent`
* `Papers.arxiv_2308_07887.optimal_lam_ge_lamStar_of_large_sample`

## Source correspondence

`sec_4_error_es.tex` (`arXiv:2308.07887v1`):
* Lemma 4.4 (`\label{lem4.6}`, Lu et al. 2020 Lemma 4.6, lines 96–110):
  `exists_effectiveDim_div_eq_nat`, `bnAux_le_of_ge_lamStar`, `upsilonAux_le_of_ge_lamStar`,
  `bnAux_mul_add_sqrt_le_of_ge_lamStar`.
* Theorem 4.5 (`\label{thm4.5}`, lines 113–120): `rkhs_error_rate_of_ge_lamStar`,
  `rkhs_error_optimal_rate`.
* Remark 4.6 (`\label{rem_sec4}`, lines 124–146) & Figure 1 (`\label{fig_lam}`, lines 147–152):
  `power_law_rkhs_rate_exponent`, `optimal_lam_ge_lamStar_of_large_sample`.

## Formalization Notes

* `Theorem 4.5` (`sec_4_error_es.tex:113-120`) inherits the repaired `b_0^2 / n + 1 / m` variance
  term from `Lemma 2.1`, the explicit `s = 1` qualification condition and `CoversIndexFun c 1 φ`
  from `Proposition 4.1(1)`, and `ClassFIndexFun` (`IsOperatorLipschitzOn`, `CoversIndexFun c 1 ψ`,
  `ψ(κ_0^2)`) from `Proposition 4.1(2)` (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace NNReal

universe u

namespace Papers.arxiv_2308_07887

/-! ### 1. Effective-Dimension Parameter Calibration (`Lemma 4.4`) -/

section EffectiveDimCalibration

private lemma rpow_neg_half_sq_eq_posAddSmulEquiv_symm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H) (hTp : T.IsPositive)
    {lam : ℝ} (hlam : 0 < lam) :
    ((T + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))) *
        ((T + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))) =
      (ContinuousLinearMap.posAddSmulEquiv T hTp hlam).symm.toContinuousLinearMap := by
  have hsp := isStrictlyPositive_add_smul_one (nonneg_iff_isPositive.mpr hTp) hlam
  rw [← CFC.rpow_add hsp.isUnit, show (-(1 / 2 : ℝ)) + -(1 / 2 : ℝ) = -1 by norm_num]
  refine ContinuousLinearMap.ext fun w ↦ ?_
  apply (ContinuousLinearMap.posAddSmulEquiv T hTp hlam).injective
  rw [ContinuousLinearEquiv.coe_coe,
    (ContinuousLinearMap.posAddSmulEquiv T hTp hlam).apply_symm_apply,
    ContinuousLinearMap.posAddSmulEquiv_apply]
  change (T + lam • (1 : H →L[ℝ] H)) (((T + lam • (1 : H →L[ℝ] H)) ^ (-1 : ℝ)) w) = w
  rw [← comp_apply, ← mul_def,
    show (T + lam • (1 : H →L[ℝ] H)) * (T + lam • (1 : H →L[ℝ] H)) ^ (-1 : ℝ) = 1 by
      have h1 := CFC.rpow_mul_rpow_neg (a := T + lam • (1 : H →L[ℝ] H)) 1 hsp
      rwa [CFC.rpow_one (T + lam • (1 : H →L[ℝ] H))] at h1]
  rfl

variable {X : Type*} [MeasurableSpace X]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Upper bound `N(λ) ≤ N_∞(λ)` on a probability space (`def:N_inf`). -/
theorem effectiveDim_le_supChristoffelFun
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {p : Measure X} [IsProbabilityMeasure p]
    (hTp : (popCovOp H p).IsPositive) {lam κ₀ : ℝ} (hlam : 0 < lam)
    (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1)) :
    ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam ≤
      supChristoffelFun H p hTp hlam := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure p
  have hint_p := integrable_rankOne_kerFun_eval p hker_meas hκ
  set T := popCovOp H p
  set R_lam := (ContinuousLinearMap.posAddSmulEquiv T hTp hlam).symm.toContinuousLinearMap
  have hC_nn : ∀ x, 0 ≤ christoffelFun H p hTp hlam x := christoffelFun_nonneg H p hTp hlam
  have hsup_nn : 0 ≤ supChristoffelFun H p hTp hlam :=
    (hC_nn x₀).trans (christoffelFun_le_supChristoffelFun p hTp hlam hκ x₀)
  let B : H →L[ℝ] H := (popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))
  have hB_sa : IsSelfAdjoint B := (CFC.rpow_nonneg (y := -(1 / 2 : ℝ))).isSelfAdjoint
  have hBB : B * B = R_lam := rpow_neg_half_sq_eq_posAddSmulEquiv_symm T hTp hlam
  let ψ : X → H := fun x ↦ B (RKHS.kerFun H x 1)
  have hC_eq : ∀ x, christoffelFun H p hTp hlam x = ‖ψ x‖ ^ 2 :=
    christoffelFun_eq_norm_rpow_sq H p hTp hlam
  have hquad : ∀ u : H, ⟪u, (T.comp R_lam) u⟫_ℝ = ∫ x, ⟪u, ψ x⟫_ℝ ^ 2 ∂p := fun u ↦ by
    have hcomm_B : Commute T B := by
      have hcommA : Commute T (T + lam • (1 : H →L[ℝ] H)) :=
        (Commute.refl T).add_right ((Commute.one_right T).smul_right lam)
      have hstar : Commute (star (T + lam • (1 : H →L[ℝ] H))) T := by
        rw [ContinuousLinearMap.star_eq_adjoint, map_add, hTp.isSelfAdjoint.adjoint_eq,
          map_smul, adjoint_one]
        exact hcommA.symm
      dsimp [B]
      rw [CFC.rpow_eq_cfc_real (add_nonneg (nonneg_iff_isPositive.mpr hTp)
        (smul_nonneg hlam.le zero_le_one))]
      exact (hcommA.symm.cfc hstar (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)))).symm
    have hTR_factor : T.comp R_lam = B.comp (T.comp B) := by
      change T * R_lam = B * (T * B)
      conv_lhs => rw [← hBB, ← mul_assoc, hcomm_B.eq, mul_assoc]
    rw [hTR_factor, comp_apply, comp_apply, ← adjoint_inner_left, hB_sa.adjoint_eq,
      real_inner_comm]
    change ⟪popCovOp H p (B u), B u⟫_ℝ = _
    rw [popCovOp_def, RKHS.inner_covOp_eq_integral H hint_p (B u) (B u)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hev : (B u) x = ⟪u, ψ x⟫_ℝ := by
      calc (B u) x = ⟪B u, RKHS.kerFun H x 1⟫_ℝ := by
            rw [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul]
        _ = ⟪u, adjoint B (RKHS.kerFun H x 1)⟫_ℝ := (adjoint_inner_right _ _ _).symm
        _ = ⟪u, ψ x⟫_ℝ := by rw [hB_sa.adjoint_eq]
    rw [hev, RCLike.inner_apply, conj_trivial, sq]
  have hC_int : Integrable (christoffelFun H p hTp hlam) p := by
    have hmeas : Measurable (christoffelFun H p hTp hlam) := by
      rw [show christoffelFun H p hTp hlam =
        fun x ↦ ⟪RKHS.kerFun H x 1, R_lam (RKHS.kerFun H x 1)⟫_ℝ
        from funext fun x ↦ christoffelFun_def H p hTp hlam x]
      exact (continuous_id.inner R_lam.continuous).measurable.comp hker_meas
    exact Integrable.of_bound hmeas.aestronglyMeasurable (κ₀ ^ 2 / lam)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hC_nn x)]
        exact christoffelFun_le_sq_div_lam p hTp hlam hκ x)
  rw [ContinuousLinearMap.effectiveDim_def]
  refine ENNReal.toReal_le_of_le_ofReal hsup_nn ?_
  rw [ContinuousLinearMap.nuclearENorm_eq_iSup_kyFanGauge]; refine iSup_le fun k ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
  rw [ContinuousLinearMap.IsPositive.kyFanGauge_le_iff
    (ContinuousLinearMap.isPositive_comp_posAddSmulEquiv_symm T hTp hlam)]
  intro m _ v hv; simp only [RCLike.re_to_real]
  have h_inn_int : ∀ i : Fin m, Integrable (fun x ↦ ⟪v i, ψ x⟫_ℝ ^ 2) p := fun i ↦ by
    refine Integrable.of_bound
      ((continuous_const.inner (B.continuous.comp continuous_id)).measurable.comp hker_meas
        |>.pow_const 2 |>.aestronglyMeasurable) (κ₀ ^ 2 / lam) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have hcs : |⟪v i, ψ x⟫_ℝ| ≤ ‖ψ x‖ := by
      simpa [hv.1 i] using abs_real_inner_le_norm (v i) (ψ x)
    exact (pow_le_pow_left₀ (abs_nonneg _) hcs 2).trans
      ((hC_eq x).symm.trans_le (christoffelFun_le_sq_div_lam p hTp hlam hκ x))
  have hsum_int : ∀ s : Finset (Fin m), Integrable (fun x ↦ ∑ i ∈ s, ⟪v i, ψ x⟫_ℝ ^ 2) p ∧
      ∑ i ∈ s, ∫ x, ⟪v i, ψ x⟫_ℝ ^ 2 ∂p = ∫ x, ∑ i ∈ s, ⟪v i, ψ x⟫_ℝ ^ 2 ∂p := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(h_inn_int a).add ih.1, by rw [integral_add (h_inn_int a) ih.1, ih.2]⟩
  change ∑ i : Fin m, ⟪v i, (T.comp R_lam) (v i)⟫_ℝ ≤ _
  simp_rw [hquad]; rw [(hsum_int Finset.univ).2]
  calc ∫ x, ∑ i : Fin m, ⟪v i, ψ x⟫_ℝ ^ 2 ∂p
      ≤ ∫ x, christoffelFun H p hTp hlam x ∂p := by
        refine integral_mono (hsum_int Finset.univ).1 hC_int fun x ↦ ?_
        rw [hC_eq x]; simpa only [Real.norm_eq_abs, sq_abs] using hv.sum_inner_products_le (ψ x)
    _ ≤ ∫ _ : X, supChristoffelFun H p hTp hlam ∂p :=
        integral_mono hC_int (integrable_const _)
          (christoffelFun_le_supChristoffelFun p hTp hlam hκ)
    _ = supChristoffelFun H p hTp hlam := by simp

/-- Upper bound `N(λ) ≤ κ_0^2 / λ` on a probability space. -/
theorem effectiveDim_le_div_lam
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {p : Measure X} [IsProbabilityMeasure p]
    (hTp : (popCovOp H p).IsPositive) {lam κ₀ : ℝ} (hlam : 0 < lam)
    (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1)) :
    ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam ≤ κ₀ ^ 2 / lam := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure p
  refine (effectiveDim_le_supChristoffelFun H hTp hlam hκ hker_meas).trans ?_
  rw [supChristoffelFun_def]
  exact csSup_le (Set.range_nonempty _)
    (by rintro _ ⟨y, rfl⟩; exact christoffelFun_le_sq_div_lam p hTp hlam hκ y)

private lemma resolvent_comp_sub_resolvent_comp {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [CompleteSpace H₀] (T : H₀ →L[ℝ] H₀) (hTp : T.IsPositive)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let Ra := (ContinuousLinearMap.posAddSmulEquiv T hTp ha).symm.toContinuousLinearMap
    let Rb := (ContinuousLinearMap.posAddSmulEquiv T hTp hb).symm.toContinuousLinearMap
    T.comp Ra - T.comp Rb = (b - a) • ((T.comp Ra).comp Rb) := by
  intro Ra Rb; refine ContinuousLinearMap.ext fun v ↦ ?_
  have hRb : T (Rb v) + b • Rb v = v := by
    have h1 := (ContinuousLinearMap.posAddSmulEquiv T hTp hb).apply_symm_apply v
    rwa [ContinuousLinearMap.posAddSmulEquiv_apply] at h1
  have hdiff : Ra v - Rb v = (b - a) • (Ra (Rb v)) := by
    apply (ContinuousLinearMap.posAddSmulEquiv T hTp ha).injective
    rw [map_sub, map_smul, ContinuousLinearMap.posAddSmulEquiv_apply,
      ContinuousLinearMap.posAddSmulEquiv_apply, ContinuousLinearMap.posAddSmulEquiv_apply]
    have hRa1 : T (Ra v) + a • Ra v = v := by
      have h1 := (ContinuousLinearMap.posAddSmulEquiv T hTp ha).apply_symm_apply v
      rwa [ContinuousLinearMap.posAddSmulEquiv_apply] at h1
    have hRa2 : T (Ra (Rb v)) + a • Ra (Rb v) = Rb v := by
      have h1 := (ContinuousLinearMap.posAddSmulEquiv T hTp ha).apply_symm_apply (Rb v)
      rwa [ContinuousLinearMap.posAddSmulEquiv_apply] at h1
    rw [hRa1, hRa2]
    have hsub : v - (T (Rb v) + b • Rb v) = 0 := sub_eq_zero.mpr hRb.symm
    calc v - (T (Rb v) + a • Rb v)
        = (v - (T (Rb v) + b • Rb v)) + (b • Rb v - a • Rb v) := by abel
      _ = b • Rb v - a • Rb v := by rw [hsub, zero_add]
      _ = (b - a) • Rb v := by rw [sub_smul]
  simp only [sub_apply, comp_apply, smul_apply, ← map_sub, hdiff, map_smul]

/-- Monotonicity of `N(λ) / λ`: for `0 < a ≤ b`,
`effectiveDim T hTp b / b ≤ effectiveDim T hTp a / a`. -/
theorem effectiveDim_div_antitone {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [CompleteSpace H₀] (T : H₀ →L[ℝ] H₀) (hTp : T.IsPositive)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    ContinuousLinearMap.effectiveDim T hTp hb / b ≤
      ContinuousLinearMap.effectiveDim T hTp ha / a := by
  set Ra := (ContinuousLinearMap.posAddSmulEquiv T hTp ha).symm.toContinuousLinearMap
  set Rb := (ContinuousLinearMap.posAddSmulEquiv T hTp hb).symm.toContinuousLinearMap
  have hTRa := ContinuousLinearMap.isPositive_comp_posAddSmulEquiv_symm T hTp ha
  have hTRb := ContinuousLinearMap.isPositive_comp_posAddSmulEquiv_symm T hTp hb
  have hpos_diff : ((T.comp Ra) - (T.comp Rb)).IsPositive := by
    rw [resolvent_comp_sub_resolvent_comp T hTp ha hb]
    let S : H₀ →L[ℝ] H₀ := (T + b • (1 : H₀ →L[ℝ] H₀)) ^ (-(1 / 2 : ℝ))
    have hS_sa : IsSelfAdjoint S := (CFC.rpow_nonneg (y := -(1 / 2 : ℝ))).isSelfAdjoint
    have hSS : S * S = Rb := rpow_neg_half_sq_eq_posAddSmulEquiv_symm T hTp hb
    have hSSv : ∀ x, S (S x) = Rb x := fun x ↦ by rw [← comp_apply, ← mul_def, hSS]
    have hcommA : Commute (T.comp Ra) (T + b • (1 : H₀ →L[ℝ] H₀)) := by
      ext w; have h1 := congrArg (fun f : H₀ →L[ℝ] H₀ ↦ f w)
        (ContinuousLinearMap.comp_posAddSmulEquiv_symm_comm T hTp ha)
      simp only [mul_def, comp_apply, add_apply, smul_apply, one_apply_eq_self, map_add,
        map_smul] at h1 ⊢; rw [h1]
    have hstarA : Commute (star (T + b • (1 : H₀ →L[ℝ] H₀))) (T.comp Ra) := by
      rw [ContinuousLinearMap.star_eq_adjoint, map_add, hTp.isSelfAdjoint.adjoint_eq,
        map_smul, adjoint_one]
      exact hcommA.symm
    have hcommS : Commute (T.comp Ra) S := by
      dsimp [S]; rw [CFC.rpow_eq_cfc_real
        (add_nonneg (nonneg_iff_isPositive.mpr hTp) (smul_nonneg hb.le zero_le_one))]
      exact (hcommA.symm.cfc hstarA (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)))).symm
    have hprod_symm : ∀ u w : H₀,
        ⟪((T.comp Ra).comp Rb) u, w⟫_ℝ = ⟪u, ((T.comp Ra).comp Rb) w⟫_ℝ := by
      intro u w
      have h1 : (T.comp Ra).comp Rb = Rb.comp (T.comp Ra) := by
        have h2 := (hcommS.mul_right hcommS).eq; rw [hSS] at h2; exact h2
      have hRb_adj : adjoint Rb = Rb :=
        (ContinuousLinearMap.isSelfAdjoint_posAddSmulEquiv_symm T hTp hb).adjoint_eq
      have hTRa_adj : adjoint (T.comp Ra) = T.comp Ra := hTRa.isSelfAdjoint.adjoint_eq
      calc ⟪((T.comp Ra).comp Rb) u, w⟫_ℝ
          = ⟪Rb ((T.comp Ra) u), w⟫_ℝ := by rw [h1, comp_apply]
        _ = ⟪(T.comp Ra) u, adjoint Rb w⟫_ℝ := (adjoint_inner_right Rb _ _).symm
        _ = ⟪(T.comp Ra) u, Rb w⟫_ℝ := by rw [hRb_adj]
        _ = ⟪u, adjoint (T.comp Ra) (Rb w)⟫_ℝ := (adjoint_inner_right (T.comp Ra) _ _).symm
        _ = ⟪u, T (Ra (Rb w))⟫_ℝ := by rw [hTRa_adj, comp_apply]
        _ = ⟪u, ((T.comp Ra).comp Rb) w⟫_ℝ := by simp only [comp_apply]
    have hprod_pos : ((T.comp Ra).comp Rb).IsPositive := by
      refine (ContinuousLinearMap.isPositive_iff _).mpr ⟨fun u w ↦ hprod_symm u w, fun v ↦ ?_⟩
      calc 0 ≤ ⟪(T.comp Ra) (S v), S v⟫_ℝ := hTRa.inner_nonneg_left (S v)
        _ = ⟪S ((T.comp Ra) (S v)), v⟫_ℝ := by rw [← adjoint_inner_left, hS_sa.adjoint_eq]
        _ = ⟪((T.comp Ra).comp Rb) v, v⟫_ℝ := by
            have h1 := congrArg (fun f : H₀ →L[ℝ] H₀ ↦ f (S v)) hcommS.eq
            simp only [mul_def, comp_apply] at h1
            dsimp only [comp_apply]
            rw [← h1, hSSv]
    refine (ContinuousLinearMap.isPositive_iff' _).mpr
      ⟨isSelfAdjoint_iff_isSymmetric.mpr fun u w ↦ ?_, fun v ↦ ?_⟩
    · simp only [LinearMap.smul_apply, ContinuousLinearMap.toLinearMap_smul,
        real_inner_smul_left, real_inner_smul_right]
      congr 1
      exact hprod_symm u w
    · simp only [smul_apply, real_inner_smul_left]
      exact mul_nonneg (sub_nonneg.mpr hab) (hprod_pos.inner_nonneg_left v)
  have heff_le : ContinuousLinearMap.effectiveDim T hTp hb ≤
      ContinuousLinearMap.effectiveDim T hTp ha := by
    rw [ContinuousLinearMap.effectiveDim_def, ContinuousLinearMap.effectiveDim_def]
    by_cases htop : (T.comp Ra).nuclearENorm = ⊤
    · have htop_b : (T.comp Rb).nuclearENorm = ⊤ := by
        by_contra hfin
        have hfac : T.comp Ra =
            (1 : H₀ →L[ℝ] H₀).comp ((T.comp Rb).comp ((T + b • (1 : H₀ →L[ℝ] H₀)).comp Ra)) := by
          ext v; simp only [comp_apply, one_apply_eq_self]; congr 1
          have h1 := (ContinuousLinearMap.posAddSmulEquiv T hTp hb).symm_apply_apply (Ra v)
          rw [ContinuousLinearMap.posAddSmulEquiv_apply] at h1
          exact h1.symm
        have hlt := (hfac ▸ ContinuousLinearMap.nuclearENorm_comp_comp_le
          (1 : H₀ →L[ℝ] H₀) (T.comp Rb) ((T + b • (1 : H₀ →L[ℝ] H₀)).comp Ra)).trans_lt
          (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top (lt_top_iff_ne_top.mpr hfin))
            eNorm_lt_top)
        exact absurd (htop ▸ hlt) (lt_irrefl ⊤)
      rw [htop, htop_b]
    · refine ENNReal.toReal_mono htop ?_
      rw [ContinuousLinearMap.nuclearENorm_eq_iSup_kyFanGauge,
        ContinuousLinearMap.nuclearENorm_eq_iSup_kyFanGauge]
      refine iSup_le fun k ↦ le_iSup_of_le k ?_
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [ContinuousLinearMap.IsPositive.kyFanGauge_le_iff hTRb]; intro m hm v hv
      have h1 := (ContinuousLinearMap.IsPositive.kyFanGauge_le_iff hTRa
        (c := ((T.comp Ra).kyFanGauge k : ℝ))).mp le_rfl m hm v hv
      simp only [RCLike.re_to_real] at h1 ⊢
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans h1
      have hdiff_i := hpos_diff.inner_nonneg_left (v i)
      simp only [sub_apply, inner_sub_right, real_inner_comm (v i)] at hdiff_i; linarith
  exact div_le_div₀ (ContinuousLinearMap.effectiveDim_nonneg T hTp ha) heff_le ha hab

/-- For `0 < n` and `0 < λ_* ≤ ‖T‖` solving `effectiveDim T hTp hlam_star / λ_* = n`,
necessarily `1 / 2 ≤ n * λ_*`. -/
theorem half_le_nat_mul_lamStar_of_effectiveDim_div_eq {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [CompleteSpace H₀] (T : H₀ →L[ℝ] H₀) (hTp : T.IsPositive)
    {n : ℕ} (hn : 0 < n) {lam_star : ℝ} (hlam_star : 0 < lam_star) (hlam_T : lam_star ≤ ‖T‖)
    (hstar_eq : ContinuousLinearMap.effectiveDim T hTp hlam_star / lam_star = (n : ℝ)) :
    1 / 2 ≤ (n : ℝ) * lam_star := by
  have hT0 : 0 ≤ T := nonneg_iff_isPositive.mpr hTp
  have hT_pos : 0 < ‖T‖ := hlam_star.trans_le hlam_T
  have hnt : Nontrivial H₀ := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have h0 : T = 0 := Subsingleton.elim T 0
    rw [h0, norm_zero] at hT_pos
    exact lt_irrefl 0 hT_pos
  have : Nontrivial H₀ := hnt
  have : Nontrivial (H₀ →L[ℝ] H₀) := nontrivial_of_ne 1 0 fun h ↦
    let ⟨x, hx⟩ := exists_ne (0 : H₀); hx (by simpa using DFunLike.congr_fun h x)
  have : Nontrivial (WithLp 2 (TauCeti.Complexification H₀)) := by
    obtain ⟨a, b, hab⟩ := hnt
    refine ⟨⟨WithLp.toLp 2 (TauCeti.Complexification.ofReal a),
      WithLp.toLp 2 (TauCeti.Complexification.ofReal b), fun h ↦ hab ?_⟩⟩
    have h1 := congrArg (fun z : WithLp 2 (TauCeti.Complexification H₀) ↦ (WithLp.ofLp z).re) h
    simpa using h1
  have hTc : 0 ≤ T.complexifyL2 := by
    simpa only [complexifyL2StarAlgHom_apply] using map_nonneg (complexifyL2StarAlgHom H₀) hT0
  have hnorm_mem : ‖T‖ ∈ spectrum ℝ T := by
    rw [← spectrum_complexifyL2 hT0.isSelfAdjoint, ← norm_complexifyL2 T]
    exact CStarAlgebra.norm_mem_spectrum_of_nonneg T.complexifyL2 hTc
  let R_star := (ContinuousLinearMap.posAddSmulEquiv T hTp hlam_star).symm.toContinuousLinearMap
  let M : H₀ →L[ℝ] H₀ := T.comp R_star
  let f : ℝ → ℝ := fun t ↦ t * (lam_star + t)⁻¹
  have hspec_T : spectrum ℝ T ⊆ Set.Icc 0 ‖T‖ := spectrum_subset_Icc_norm_of_nonneg hT0
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (lam_star + t)⁻¹) (Set.Icc 0 ‖T‖) :=
    (continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦ by
      simp only [Pi.add_apply, id_eq]; linarith [ht.1, hlam_star]
  have hM_cfc : M = cfc f T := by
    dsimp [M, R_star, f]
    rw [← cfc_inv_add_smul_eq_posAddSmulEquiv_symm hTp hlam_star le_rfl,
      ← ContinuousLinearMap.mul_def]
    conv_lhs => arg 1; rw [← cfc_id' ℝ T]
    rw [← cfc_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ (lam_star + t)⁻¹) T
      continuousOn_id (hcont_inv.mono hspec_T)]
  have hcont_f : ContinuousOn f (spectrum ℝ T) := (continuousOn_id.mul hcont_inv).mono hspec_T
  have hmem_M : f ‖T‖ ∈ spectrum ℝ M := by
    rw [hM_cfc, cfc_map_spectrum f T hT0.isSelfAdjoint hcont_f]
    exact Set.mem_image_of_mem f hnorm_mem
  have hM_ge : f ‖T‖ ≤ ‖M‖ := by
    have hnorm := spectrum.norm_le_norm_of_mem hmem_M
    rwa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg T) (inv_nonneg.mpr (by linarith)))] at hnorm
  have hhalf_le_f : 1 / 2 ≤ f ‖T‖ := by
    dsimp [f]
    have hden : 0 < lam_star + ‖T‖ := by linarith
    rw [← div_eq_mul_inv, le_div_iff₀ hden]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have heff_eq : ContinuousLinearMap.effectiveDim T hTp hlam_star = (n : ℝ) * lam_star :=
    (div_eq_iff hlam_star.ne').mp hstar_eq
  have hM_ne_top : M.nuclearENorm ≠ ⊤ := by
    intro htop
    have hpos : (0 : ℝ) < (n : ℝ) * lam_star := mul_pos hn_pos hlam_star
    have he0 : ContinuousLinearMap.effectiveDim T hTp hlam_star = 0 := by
      rw [ContinuousLinearMap.effectiveDim_def]
      change M.nuclearENorm.toReal = 0
      rw [htop, ENNReal.toReal_top]
    linarith
  have hnorm_le_eff : ‖M‖ ≤ ContinuousLinearMap.effectiveDim T hTp hlam_star := by
    have hky : (M.kyFanGauge 1 : ℝ≥0∞) ≤ M.nuclearENorm := M.kyFanGauge_le_nuclearENorm 1
    rw [ContinuousLinearMap.kyFanGauge_one] at hky
    have hto := ENNReal.toReal_mono hM_ne_top hky
    simpa [ContinuousLinearMap.effectiveDim_def, M, R_star] using hto
  linarith [hhalf_le_f.trans (hM_ge.trans hnorm_le_eff)]

/-- **Lemma 4.4, Part 1 (`lem4.6`, `sec_4_error_es.tex:97`)**:
existence of `λ_* > 0` solving `N(λ_*) / λ_* = n` by the intermediate value theorem. -/
theorem exists_effectiveDim_div_eq_nat
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {p : Measure X} [IsProbabilityMeasure p]
    (hTp : (popCovOp H p).IsPositive) {κ₀ : ℝ}
    (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1))
    {n : ℕ} (hn : 0 < n) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hge : (n : ℝ) ≤ ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam₀ / lam₀) :
    ∃ (lam_star : ℝ) (hlam_star : 0 < lam_star),
      ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam_star / lam_star = (n : ℝ) := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure p
  have hκ₀ : 0 ≤ κ₀ := (norm_nonneg _).trans (hκ x₀)
  let lam₁ : ℝ := max lam₀ (κ₀ + 1)
  have hlam₀_le : lam₀ ≤ lam₁ := le_max_left _ _
  have hlam₁ : 0 < lam₁ := lt_of_lt_of_le hlam₀ hlam₀_le
  have h_upper : ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam₁ / lam₁ ≤ (n : ℝ) := by
    have h2 := effectiveDim_le_div_lam H hTp hlam₁ hκ hker_meas
    have h3 : ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam₁ / lam₁ ≤
        κ₀ ^ 2 / lam₁ ^ 2 :=
      (div_le_div_of_nonneg_right h2 hlam₁.le).trans_eq (by ring)
    have h4 : κ₀ ^ 2 / lam₁ ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hlam₁)).mpr
      (pow_le_pow_left₀ hκ₀ (lt_of_lt_of_le (by linarith) (le_max_right _ _)).le 2)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hR₀_ne : ((popCovOp H p).comp
      (ContinuousLinearMap.posAddSmulEquiv
        (popCovOp H p) hTp hlam₀).symm.toContinuousLinearMap).nuclearENorm ≠ ⊤ := by
    intro htop
    have hpos : (0 : ℝ) < (n : ℝ) * lam₀ := mul_pos (Nat.cast_pos.mpr hn) hlam₀
    have hle := hpos.trans_le ((le_div_iff₀ hlam₀).mp hge)
    rw [ContinuousLinearMap.effectiveDim_def, htop, ENNReal.toReal_top] at hle
    exact lt_irrefl 0 hle
  have h_nuc_ne : ∀ (u : ℝ) (hu : 0 < u), ((popCovOp H p).comp
      (ContinuousLinearMap.posAddSmulEquiv
        (popCovOp H p) hTp hu).symm.toContinuousLinearMap).nuclearENorm ≠ ⊤ := by
    intro u hu
    set T := popCovOp H p
    set R₀ := (ContinuousLinearMap.posAddSmulEquiv T hTp hlam₀).symm.toContinuousLinearMap
    set Ru := (ContinuousLinearMap.posAddSmulEquiv T hTp hu).symm.toContinuousLinearMap
    change (T.comp R₀).nuclearENorm ≠ ⊤ at hR₀_ne
    have hdiff : T.comp R₀ - T.comp Ru = (u - lam₀) • ((T.comp R₀).comp Ru) :=
      resolvent_comp_sub_resolvent_comp T hTp hlam₀ hu
    have hsplit : T.comp Ru =
        T.comp R₀ + (lam₀ - u) • ((1 : H →L[ℝ] H).comp ((T.comp R₀).comp Ru)) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hv := congrArg (fun f : H →L[ℝ] H ↦ f v) hdiff
      simp only [sub_apply, comp_apply, smul_apply, sub_smul] at hv
      simp only [add_apply, comp_apply, sub_smul]
      change T (Ru v) = T (R₀ v) + ((lam₀ • (1 : H →L[ℝ] H) (T (R₀ (Ru v)))) -
        (u • (1 : H →L[ℝ] H) (T (R₀ (Ru v)))))
      simp only [one_apply_eq_self]
      calc T (Ru v) = T (R₀ v) - (T (R₀ v) - T (Ru v)) := by abel
        _ = T (R₀ v) + (lam₀ • T (R₀ (Ru v)) - u • T (R₀ (Ru v))) := by rw [hv]; abel
    change (T.comp Ru).nuclearENorm ≠ ⊤
    rw [hsplit]
    have hterm : ((lam₀ - u) • ((1 : H →L[ℝ] H).comp ((T.comp R₀).comp Ru))).nuclearENorm ≠ ⊤ := by
      rw [ContinuousLinearMap.nuclearENorm_smul]
      exact ENNReal.mul_ne_top eNorm_ne_top (ne_top_of_le_ne_top
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top hR₀_ne) eNorm_ne_top)
        (ContinuousLinearMap.nuclearENorm_comp_comp_le
          (1 : H →L[ℝ] H) (T.comp R₀) Ru))
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hR₀_ne, hterm⟩)
      (ContinuousLinearMap.nuclearENorm_add_le _ _)
  let f : ℝ → ℝ := fun t ↦ if ht : 0 < t then
    ContinuousLinearMap.effectiveDim (popCovOp H p) hTp ht / t else 0
  have hf_cont : ContinuousOn f (Set.Icc lam₀ lam₁) := by
    have hnum_cont : ContinuousOn (fun t : ℝ ↦ if ht : 0 < t then
        ContinuousLinearMap.effectiveDim (popCovOp H p) hTp ht else 0) (Set.Icc lam₀ lam₁) := by
      refine Metric.continuousOn_iff.mpr fun a ha ε hε ↦ ?_
      have ha_pos : 0 < a := lt_of_lt_of_le hlam₀ ha.1
      let L : ℝ := (κ₀ ^ 2 / lam₀) * lam₀⁻¹ + 1
      refine ⟨ε / L, div_pos hε (by positivity), fun b hb hdist ↦ ?_⟩
      have hb_pos : 0 < b := lt_of_lt_of_le hlam₀ hb.1
      simp only [ha_pos, hb_pos, ↓reduceDIte, Real.dist_eq] at hdist ⊢
      have hstep : ∀ (u w : ℝ) (hu : 0 < u) (hw : 0 < w) (hu_mem : u ∈ Set.Icc lam₀ lam₁)
          (hw_mem : w ∈ Set.Icc lam₀ lam₁),
          ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hu -
            ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hw ≤ |u - w| * L := by
        intro u w hu hw hu_mem hw_mem
        set T := popCovOp H p
        set Ru := (ContinuousLinearMap.posAddSmulEquiv T hTp hu).symm.toContinuousLinearMap
        set Rw := (ContinuousLinearMap.posAddSmulEquiv T hTp hw).symm.toContinuousLinearMap
        have hsplit : T.comp Ru = T.comp Rw + (w - u) • ((T.comp Ru).comp Rw) := by
          rw [← resolvent_comp_sub_resolvent_comp T hTp hu hw]; abel
        have hTRu_le : (T.comp Ru).nuclearENorm ≤ ENNReal.ofReal (κ₀ ^ 2 / lam₀) := by
          have heff_u := (effectiveDim_le_div_lam H hTp hu hκ hker_meas).trans
            (div_le_div_of_nonneg_left (sq_nonneg κ₀) hlam₀ hu_mem.1)
          rw [ContinuousLinearMap.effectiveDim_def] at heff_u
          exact (ENNReal.ofReal_toReal (h_nuc_ne u hu)).symm.trans_le
            (ENNReal.ofReal_le_ofReal heff_u)
        have h1_le : ‖(1 : H →L[ℝ] H)‖ₑ ≤ 1 := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_one.mpr (opNorm_le_bound _ zero_le_one fun _ ↦ by simp)
        have hRw_le : ‖Rw‖ₑ ≤ ENNReal.ofReal lam₀⁻¹ := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal
            ((ContinuousLinearMap.opNorm_posAddSmulEquiv_symm_le T hTp hw).trans
              (inv_anti₀ hlam₀ hw_mem.1))
        have hcomp : ((T.comp Ru).comp Rw).nuclearENorm ≤
            ‖(1 : H →L[ℝ] H)‖ₑ * (T.comp Ru).nuclearENorm * ‖Rw‖ₑ := by
          have h1 := ContinuousLinearMap.nuclearENorm_comp_comp_le
            (1 : H →L[ℝ] H) (T.comp Ru) Rw
          rwa [show (1 : H →L[ℝ] H).comp ((T.comp Ru).comp Rw) = (T.comp Ru).comp Rw by
            ext v; simp] at h1
        have hnuc : (T.comp Ru).nuclearENorm ≤
            (T.comp Rw).nuclearENorm + ENNReal.ofReal (|u - w| * ((κ₀ ^ 2 / lam₀) * lam₀⁻¹)) := by
          rw [hsplit]
          refine (ContinuousLinearMap.nuclearENorm_add_le _ _).trans (add_le_add_right ?_ _)
          rw [ContinuousLinearMap.nuclearENorm_smul, ← ofReal_norm, Real.norm_eq_abs,
            abs_sub_comm]
          calc ENNReal.ofReal |u - w| * ((T.comp Ru).comp Rw).nuclearENorm
              ≤ ENNReal.ofReal |u - w| * (1 * (T.comp Ru).nuclearENorm * ‖Rw‖ₑ) :=
                mul_le_mul_of_nonneg_left (hcomp.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h1_le zero_le) zero_le)) zero_le
            _ ≤ ENNReal.ofReal |u - w| *
                  (1 * ENNReal.ofReal (κ₀ ^ 2 / lam₀) * ENNReal.ofReal lam₀⁻¹) := by gcongr
            _ = ENNReal.ofReal (|u - w| * ((κ₀ ^ 2 / lam₀) * lam₀⁻¹)) := by
                  rw [one_mul, ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg κ₀) hlam₀.le),
                    ← ENNReal.ofReal_mul (abs_nonneg _)]
        rw [ContinuousLinearMap.effectiveDim_def, ContinuousLinearMap.effectiveDim_def]
        have htoReal := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨h_nuc_ne w hw, ENNReal.ofReal_ne_top⟩) hnuc
        rw [ENNReal.toReal_add (h_nuc_ne w hw) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by positivity)] at htoReal
        dsimp [L]; nlinarith [abs_nonneg (u - w)]
      have h1 := hstep b a hb_pos ha_pos hb ha; have h2 := hstep a b ha_pos hb_pos ha hb
      rw [abs_sub_comm] at h2
      rw [abs_lt]; constructor <;> nlinarith [(lt_div_iff₀ (by positivity : 0 < L)).mp hdist]
    refine (hnum_cont.div continuousOn_id fun t ht ↦
      (lt_of_lt_of_le hlam₀ ht.1).ne').congr fun t ht ↦ ?_
    simp [f, lt_of_lt_of_le hlam₀ ht.1]
  obtain ⟨lam_star, hlam_mem, hlam_eq⟩ := intermediate_value_Icc' hlam₀_le hf_cont
    (by simp only [f, hlam₀, hlam₁, ↓reduceDIte, Set.mem_Icc]; exact ⟨h_upper, hge⟩)
  have hlam_star : 0 < lam_star := lt_of_lt_of_le hlam₀ hlam_mem.1
  exact ⟨lam_star, hlam_star, by simpa [f, hlam_star] using hlam_eq⟩

private lemma inv_sqrt_mul_le_sqrt_two {n : ℕ} {lam_star lam : ℝ}
    (hn : 0 < n) (hlam_star : 0 < lam_star) (hlam_ge : lam_star ≤ lam)
    (hn_lam : 1 / 2 ≤ (n : ℝ) * lam_star) :
    (Real.sqrt ((n : ℝ) * lam))⁻¹ ≤ Real.sqrt 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlam : 0 < lam := lt_of_lt_of_le hlam_star hlam_ge
  have hnl : 1 / 2 ≤ (n : ℝ) * lam := hn_lam.trans (mul_le_mul_of_nonneg_left hlam_ge hn_pos.le)
  have hsqrt_ge : (Real.sqrt 2)⁻¹ ≤ Real.sqrt ((n : ℝ) * lam) := by
    rw [← sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]; linarith
  exact (inv_anti₀ (by positivity) hsqrt_ge).trans_eq (inv_inv _)

/-- **Lemma 4.4, Part 2 (`lem4.6`, `sec_4_error_es.tex:99`)**:
upper bound on `B_{n,λ}` for `λ_* ≤ λ` with `1 / 2 ≤ n λ_*`. -/
theorem bnAux_le_of_ge_lamStar {κ₀ lam_star lam effDim : ℝ} {n : ℕ}
    (hκ₀ : 0 ≤ κ₀) (hn : 0 < n) (hlam_star : 0 < lam_star) (hlam_ge : lam_star ≤ lam)
    (hn_lam : 1 / 2 ≤ (n : ℝ) * lam_star) :
    bnAux κ₀ n lam effDim ≤
      (2 * κ₀ / Real.sqrt (n : ℝ)) * (Real.sqrt 2 * κ₀ + Real.sqrt effDim) := by
  have hinv_le := inv_sqrt_mul_le_sqrt_two hn hlam_star hlam_ge hn_lam
  rw [bnAux_def, div_eq_mul_inv (κ₀ : ℝ), mul_comm (Real.sqrt 2) κ₀]; gcongr

/-- **Lemma 4.4, Part 3 (`lem4.6`, `sec_4_error_es.tex:103`)**:
uniform constant upper bound `Υ(λ) ≤ 1 + (4 κ_0^2 + 2 κ_0)^2` for `λ_* ≤ λ` and `N(λ) ≤ n λ`. -/
theorem upsilonAux_le_of_ge_lamStar {κ₀ lam_star lam effDim : ℝ} {n : ℕ}
    (hκ₀ : 0 ≤ κ₀) (hn : 0 < n) (hlam_star : 0 < lam_star) (hlam_ge : lam_star ≤ lam)
    (hn_lam : 1 / 2 ≤ (n : ℝ) * lam_star) (heff_le : effDim ≤ (n : ℝ) * lam) :
    upsilonAux κ₀ n lam effDim ≤ 1 + (4 * κ₀ ^ 2 + 2 * κ₀) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlam : 0 < lam := lt_of_lt_of_le hlam_star hlam_ge
  have hbn := bnAux_le_of_ge_lamStar (effDim := effDim) hκ₀ hn hlam_star hlam_ge hn_lam
  have hinv_le := inv_sqrt_mul_le_sqrt_two hn hlam_star hlam_ge hn_lam
  have hratio : bnAux κ₀ n lam effDim / Real.sqrt lam ≤ 4 * κ₀ ^ 2 + 2 * κ₀ := by
    calc bnAux κ₀ n lam effDim / Real.sqrt lam
        ≤ ((2 * κ₀ / Real.sqrt (n : ℝ)) * (Real.sqrt 2 * κ₀ + Real.sqrt effDim)) / Real.sqrt lam :=
          div_le_div_of_nonneg_right hbn (Real.sqrt_nonneg _)
      _ = 2 * κ₀ * (Real.sqrt 2 * κ₀ * (Real.sqrt ((n : ℝ) * lam))⁻¹ +
            Real.sqrt effDim / Real.sqrt ((n : ℝ) * lam)) := by
          rw [Real.sqrt_mul hn_pos.le lam]; field_simp [hn_pos.ne', hlam.ne']
      _ ≤ 2 * κ₀ * (Real.sqrt 2 * κ₀ * Real.sqrt 2 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hinv_le (by positivity))
            ((div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr (Real.sqrt_le_sqrt heff_le)))
            (by positivity)
      _ = 4 * κ₀ ^ 2 + 2 * κ₀ := by
          have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
          calc 2 * κ₀ * (Real.sqrt 2 * κ₀ * Real.sqrt 2 + 1)
              = 2 * κ₀ * ((Real.sqrt 2 * Real.sqrt 2) * κ₀ + 1) := by ring
            _ = 4 * κ₀ ^ 2 + 2 * κ₀ := by rw [hs2]; ring
  have hbn_nn : 0 ≤ bnAux κ₀ n lam effDim := by rw [bnAux_def]; positivity
  have hsq := pow_le_pow_left₀ (div_nonneg hbn_nn (Real.sqrt_nonneg _)) hratio 2
  rw [upsilonAux_def]; linarith

/-- **Lemma 4.4, Part 4 (`lem4.6`, `sec_4_error_es.tex:107`)**:
bound on `B_{n,λ} (B_{n,λ} + √λ)` in terms of `min λ √(κ_0 / n)` for `λ_* ≤ λ ≤ κ_0`. -/
theorem bnAux_mul_add_sqrt_le_of_ge_lamStar {κ₀ lam_star lam effDim : ℝ} {n : ℕ}
    (hκ₀ : 0 ≤ κ₀) (hn : 0 < n) (hlam_star : 0 < lam_star) (hlam_ge : lam_star ≤ lam)
    (hlam_κ₀ : lam ≤ κ₀) (hn_lam : 1 / 2 ≤ (n : ℝ) * lam_star)
    (heff_nl : effDim ≤ (n : ℝ) * lam) (heff_le : effDim ≤ κ₀ ^ 2 / lam) :
    bnAux κ₀ n lam effDim * (bnAux κ₀ n lam effDim + Real.sqrt lam) ≤
      (1 + 4 * κ₀) ^ 4 * min lam (Real.sqrt (κ₀ / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlam : 0 < lam := lt_of_lt_of_le hlam_star hlam_ge
  have hups := upsilonAux_le_of_ge_lamStar hκ₀ hn hlam_star hlam_ge hn_lam heff_nl
  rw [upsilonAux_def] at hups
  have hbn_nn : 0 ≤ bnAux κ₀ n lam effDim := by rw [bnAux_def]; positivity
  have hbn_le_sqrt : bnAux κ₀ n lam effDim ≤ (4 * κ₀ ^ 2 + 2 * κ₀) * Real.sqrt lam := by
    have h1 : (bnAux κ₀ n lam effDim / Real.sqrt lam) ^ 2 ≤ (4 * κ₀ ^ 2 + 2 * κ₀) ^ 2 := by linarith
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hlam)).mp ((abs_le_of_sq_le_sq' h1 (by positivity)).2)
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ (1 + 4 * κ₀) ^ 4)]
  refine le_min ?_ ?_
  · calc bnAux κ₀ n lam effDim * (bnAux κ₀ n lam effDim + Real.sqrt lam)
        ≤ ((4 * κ₀ ^ 2 + 2 * κ₀) * Real.sqrt lam) *
            ((4 * κ₀ ^ 2 + 2 * κ₀) * Real.sqrt lam + Real.sqrt lam) := by gcongr
      _ = (4 * κ₀ ^ 2 + 2 * κ₀) * (4 * κ₀ ^ 2 + 2 * κ₀ + 1) *
            (Real.sqrt lam * Real.sqrt lam) := by ring
      _ = (4 * κ₀ ^ 2 + 2 * κ₀) * (4 * κ₀ ^ 2 + 2 * κ₀ + 1) * lam := by
          rw [Real.mul_self_sqrt hlam.le]
      _ ≤ (1 + 4 * κ₀) ^ 4 * lam :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg κ₀, sq_nonneg (κ₀ ^ 2)]) hlam.le
  · have hs2 : Real.sqrt 2 ≤ 2 := by
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
    have hsqrt_eff : Real.sqrt effDim ≤ κ₀ / Real.sqrt lam :=
      (Real.sqrt_le_sqrt heff_le).trans_eq (by rw [Real.sqrt_div (sq_nonneg κ₀), Real.sqrt_sq hκ₀])
    have hbn1 := (bnAux_le_of_ge_lamStar (effDim := effDim) hκ₀ hn hlam_star hlam_ge hn_lam).trans
      (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right hs2 hκ₀) hsqrt_eff) (by positivity))
    have hsqrt_κ₀ : Real.sqrt κ₀ ≤ 1 + κ₀ := by
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt hκ₀]; nlinarith
    have hsqrt_lam : Real.sqrt lam ≤ Real.sqrt κ₀ := Real.sqrt_le_sqrt hlam_κ₀
    calc bnAux κ₀ n lam effDim * (bnAux κ₀ n lam effDim + Real.sqrt lam)
        ≤ ((2 * κ₀ / Real.sqrt (n : ℝ)) * (2 * κ₀ + κ₀ / Real.sqrt lam)) *
            ((4 * κ₀ ^ 2 + 2 * κ₀ + 1) * Real.sqrt lam) :=
          mul_le_mul hbn1 (by linarith : bnAux κ₀ n lam effDim + Real.sqrt lam ≤
            (4 * κ₀ ^ 2 + 2 * κ₀ + 1) * Real.sqrt lam) (by positivity) (by positivity)
      _ = 2 * (4 * κ₀ ^ 2 + 2 * κ₀ + 1) *
            (κ₀ ^ 2 * (2 * Real.sqrt lam + 1)) * (Real.sqrt (n : ℝ))⁻¹ := by
          field_simp [hn_pos.ne', hlam.ne']
      _ ≤ 2 * (4 * κ₀ ^ 2 + 2 * κ₀ + 1) *
            (κ₀ ^ 2 * (2 * Real.sqrt κ₀ + 1)) * (Real.sqrt (n : ℝ))⁻¹ := by gcongr
      _ = (2 * (4 * κ₀ ^ 2 + 2 * κ₀ + 1) * (2 * κ₀ ^ 2 + κ₀ * Real.sqrt κ₀)) *
            Real.sqrt (κ₀ / (n : ℝ)) := by
          rw [Real.sqrt_div hκ₀, div_eq_mul_inv]
          have hsqκ : Real.sqrt κ₀ * Real.sqrt κ₀ = κ₀ := Real.mul_self_sqrt hκ₀
          calc 2 * (4 * κ₀ ^ 2 + 2 * κ₀ + 1) * (κ₀ ^ 2 * (2 * Real.sqrt κ₀ + 1)) *
                  (Real.sqrt (n : ℝ))⁻¹
              = 2 * (4 * κ₀ ^ 2 + 2 * κ₀ + 1) *
                  (2 * κ₀ ^ 2 * Real.sqrt κ₀ + κ₀ * (Real.sqrt κ₀ * Real.sqrt κ₀)) *
                  (Real.sqrt (n : ℝ))⁻¹ := by rw [hsqκ]; ring
            _ = (2 * (4 * κ₀ ^ 2 + 2 * κ₀ + 1) * (2 * κ₀ ^ 2 + κ₀ * Real.sqrt κ₀)) *
                  (Real.sqrt κ₀ * (Real.sqrt (n : ℝ))⁻¹) := by ring
      _ ≤ (1 + 4 * κ₀) ^ 4 * Real.sqrt (κ₀ / (n : ℝ)) := by
          gcongr
          have hpoly : 2 * (4 * κ₀ ^ 2 + 2 * κ₀ + 1) * (2 * κ₀ ^ 2 + κ₀ * Real.sqrt κ₀) ≤
              2 * (4 * κ₀ ^ 2 + 2 * κ₀ + 1) * (2 * κ₀ ^ 2 + κ₀ * (1 + κ₀)) := by gcongr
          nlinarith [sq_nonneg κ₀, sq_nonneg (κ₀ ^ 2)]

end EffectiveDimCalibration

/-! ### 3. Convergence Rates & Power-Law Specialization (`Theorem 4.5` & `Remark 4.6`) -/

section ConvergenceRates

private lemma one_le_mul_xi_div_of_le_norm {X : Type*} [MeasurableSpace X]
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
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
  have heq : ((lam / ‖T‖) * ξ ‖T‖) * ‖T‖ = ξ ‖T‖ * lam := by field_simp [hT_pos.ne']
  linarith [mul_comm (ξ lam) ‖T‖]

variable {X : Type*} [MeasurableSpace X]
variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- **Theorem 4.5, Part 1 (`thm4.5`, `sec_4_error_es.tex:114-117`)**:
RKHS convergence rate for `λ_* ≤ λ ≤ ‖T_p‖` (`0 < δ ≤ 1`) under `Assumption 3.2`
(`K(·, x) = ξ(T_p) v_x`) and either source-smoothness regime of `Proposition 4.3`
(operator-monotone `φ` with qualification `s = 1`, or `φ = ϑ ψ ∈ F(0, c)`), deriving
`1 / 2 ≤ n λ_*` internally from `effectiveDim / λ_* = n`. -/
theorem rkhs_error_rate_of_ge_lamStar
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {p q : Measure X} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hTp : (popCovOp H p).IsPositive)
    {c c_ker L_ϑ γ₀ γ_half γ_neg1 γ₁ s γ_s b₀ κ₀ : ℝ}
    {g : ℝ → ℝ → ℝ} {φ ϑ ψ ξ : ℝ → ℝ} {β ν_q : H}
    (hsrc : KernelSourceCondition H p c_ker ξ)
    (hξ_mono : MonotoneOn ξ (Set.Icc 0 ‖popCovOp H p‖))
    (hβ_src : β = cfc φ (popCovOp H p) ν_q)
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hg_cont : ∀ {lam : ℝ}, 0 < lam → ContinuousOn (g lam) (Set.Icc 0 c))
    (hφ_smooth :
      (IsOperatorMonotoneOn.{u} c φ ∧ φ 0 = 0 ∧ CoversIndexFun c 1 φ ∧
        HasQualification c 1 γ₁ g) ∨
      (ClassFIndexFun.{u} c L_ϑ φ ϑ ψ ∧ HasQualification c s γ_s g ∧
        CoversIndexFun c s (fun t ↦ ϑ t * t ^ (3 / 2 : ℝ)) ∧
        CoversIndexFun c 1 ψ))
    (hq_dens : q = p.withDensity (fun x ↦ ENNReal.ofReal (β x)))
    (hβ_nonneg : ∀ x, 0 ≤ β x) (hb₀ : 0 < b₀) (hβ_le : ∀ x, |β x| ≤ b₀)
    (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀) (hκ₀_c : κ₀ ^ 2 ≤ c)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1)) :
    ∃ C > 0, ∀ {n m : ℕ}, 0 < n → 0 < m →
      ∀ {lam_star lam δ : ℝ} (hlam_star : 0 < lam_star),
        lam_star ≤ lam → lam ≤ ‖popCovOp H p‖ →
        ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam_star / lam_star = (n : ℝ) →
        0 < δ → δ ≤ 1 →
        (Measure.pi (Sum.elim (fun _ : Fin n ↦ p) (fun _ : Fin m ↦ q))).real
            {z | C * (φ lam + ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
                  (ξ lam / lam)) * (Real.log (2 / δ)) ^ 2 <
                ‖β - genRegEstimator H (fun i ↦ z (Sum.inl i))
                  (fun j ↦ z (Sum.inr j)) g lam‖} ≤ δ := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure p
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure p
  have hκ₀ : 0 ≤ κ₀ := (norm_nonneg _).trans (hκ x₀)
  have hTp_κ₀ : ‖popCovOp H p‖ ≤ κ₀ ^ 2 := opNorm_popCovOp_le_sq p hκ₀ hκ hker_meas
  have hTp_c : ‖popCovOp H p‖ ≤ c := hTp_κ₀.trans hκ₀_c
  have hγ₀_pos : 0 < γ₀ := hg.constants_pos.1
  have hγh_pos : 0 < γ_half := hg.constants_pos.2.1
  have hγn1_pos : 0 < γ_neg1 := hg.constants_pos.2.2
  have hcker_nn : 0 ≤ c_ker := hsrc.c_nonneg
  set U_max : ℝ := 1 + (4 * κ₀ ^ 2 + 2 * κ₀) ^ 2
  have hU_ge1 : 1 ≤ U_max := by dsimp [U_max]; linarith [sq_nonneg (4 * κ₀ ^ 2 + 2 * κ₀)]
  rcases hφ_smooth with ⟨hφ, hφ0, hcov, hq_qual⟩ |
      ⟨hφ_F, hq_s, hcov32, hcov_psi⟩
  · have hγ₁_pos : 0 < γ₁ := ((hasQualification_iff c 1 γ₁ g).mp hq_qual).2.1
    set C₀ : ℝ := 36 * max 1 (max γ₀ γ₁) * ‖ν_q‖ +
      10 * ((4 / 3 + Real.sqrt 2) * max b₀ 1) * Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2)
    have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
    set C : ℝ := C₀ * U_max * max 1 c_ker
    refine ⟨C, by positivity, ?_⟩
    intro n m hn hm lam_star lam δ hlam_star hlam_ge hlam_Tp hstar_eq hδ₀ hδ₁
    have hn_lam : 1 / 2 ≤ (n : ℝ) * lam_star :=
      half_le_nat_mul_lamStar_of_effectiveDim_div_eq (popCovOp H p) hTp hn hlam_star
        (hlam_ge.trans hlam_Tp) hstar_eq
    let μ : Fin n ⊕ Fin m → Measure X := Sum.elim (fun _ ↦ p) (fun _ ↦ q)
    have : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ by cases k <;> dsimp [μ] <;> infer_instance
    have hlam : 0 < lam := lt_of_lt_of_le hlam_star hlam_ge
    have hlam_c : lam ≤ c := hlam_Tp.trans hTp_c
    set effDim := ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam
    have heff_le : effDim ≤ (n : ℝ) * lam := (div_le_iff₀ hlam).mp
      ((effectiveDim_div_antitone (popCovOp H p) hTp hlam_star hlam hlam_ge).trans_eq hstar_eq)
    have hups_le : upsilonAux κ₀ n lam effDim ≤ U_max :=
      upsilonAux_le_of_ge_lamStar hκ₀ hn hlam_star hlam_ge hn_lam heff_le
    have hsqrt_ups : Real.sqrt (upsilonAux κ₀ n lam effDim) ≤ U_max :=
      (Real.sqrt_le_sqrt hups_le).trans ((sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp
        (by rw [Real.sq_sqrt (by linarith)]; nlinarith))
    have hNinf := supChristoffelFun_le_of_kernelSourceCondition H p hTp hsrc hξ_mono ⟨hlam, hlam_Tp⟩
    have hξlam_nn : 0 ≤ ξ lam := hsrc.xi_nonneg lam ⟨hlam.le, hlam_Tp⟩
    have hsqrt_Ninf : (1 / Real.sqrt lam) * Real.sqrt (supChristoffelFun H p hTp hlam) ≤
        c_ker * (ξ lam / lam) := by
      have h1 : Real.sqrt (supChristoffelFun H p hTp hlam) ≤ c_ker * (ξ lam / Real.sqrt lam) :=
        (Real.sqrt_le_sqrt hNinf).trans_eq (by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsrc.c_nonneg,
            Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hξlam_nn])
      calc (1 / Real.sqrt lam) * Real.sqrt (supChristoffelFun H p hTp hlam)
          ≤ (1 / Real.sqrt lam) * (c_ker * (ξ lam / Real.sqrt lam)) := by gcongr
        _ = c_ker * (ξ lam / (Real.sqrt lam * Real.sqrt lam)) := by ring
        _ = c_ker * (ξ lam / lam) := by rw [Real.mul_self_sqrt hlam.le]
    have hcomb := rkhs_error_combined_of_opMonotone H hTp hβ_src hφ hφ0 hcov hg (hg_cont hlam)
      hq_qual hq_dens hβ_nonneg hb₀ hβ_le hκ hκ₀_c hker_meas hn hm hlam hlam_c hδ₀ hδ₁
    have hφ_nn : 0 ≤ φ lam :=
      hφ0 ▸ hφ.monotoneOn ⟨le_rfl, hlam.le.trans hlam_c⟩ ⟨hlam.le, hlam_c⟩ hlam.le
    have hcker_le : c_ker ≤ max 1 c_ker := le_max_right _ _
    have h1_le : 1 ≤ max 1 c_ker := le_max_left _ _
    change (Measure.pi μ).real _ ≤ δ
    refine (measureReal_mono (fun z hz ↦ ?_) (measure_ne_top _ _)).trans hcomb
    simp only [Set.mem_ofPred_eq] at hz ⊢
    refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans_lt hz
    have h1 : C₀ * (upsilonAux κ₀ n lam effDim * φ lam +
        (1 / Real.sqrt lam) * Real.sqrt (upsilonAux κ₀ n lam effDim) *
          ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
          Real.sqrt (supChristoffelFun H p hTp hlam)) ≤
        C₀ * (U_max * φ lam + U_max * ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
          (c_ker * (ξ lam / lam))) := by
      refine mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right hups_le hφ_nn) ?_) hC₀_pos.le
      calc (1 / Real.sqrt lam) * Real.sqrt (upsilonAux κ₀ n lam effDim) *
            ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            Real.sqrt (supChristoffelFun H p hTp hlam)
          = Real.sqrt (upsilonAux κ₀ n lam effDim) *
              ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
              ((1 / Real.sqrt lam) * Real.sqrt (supChristoffelFun H p hTp hlam)) := by ring
        _ ≤ U_max * ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
              (c_ker * (ξ lam / lam)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hsqrt_ups (by positivity))
              hsqrt_Ninf (by positivity) (by positivity)
    refine h1.trans ?_; dsimp [C]
    calc C₀ * (U_max * φ lam + U_max * ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
          (c_ker * (ξ lam / lam)))
        ≤ C₀ * (U_max * max 1 c_ker * φ lam +
            U_max * max 1 c_ker * (((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
              (ξ lam / lam))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC₀_pos.le
          · calc U_max * φ lam = U_max * 1 * φ lam := by ring
              _ ≤ U_max * max 1 c_ker * φ lam := by gcongr
          · calc U_max * ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
                    (c_ker * (ξ lam / lam))
                = U_max * c_ker * (((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
                    (ξ lam / lam)) := by ring
              _ ≤ U_max * max 1 c_ker * (((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
                    (ξ lam / lam)) := by gcongr
      _ = C₀ * U_max * max 1 c_ker *
            (φ lam + ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) * (ξ lam / lam)) := by
          ring
  · have hγs_pos : 0 < γ_s := ((hasQualification_iff c s γ_s g).mp hq_s).2.1
    have hLϑ_nn : 0 ≤ L_ϑ := ((isOperatorLipschitzOn_iff.{u} c L_ϑ ϑ).mp hφ_F.theta_opLip).1
    have hψ_mono : MonotoneOn ψ (Set.Icc 0 c) := hφ_F.psi_opMono.monotoneOn
    have h0_c : (0 : ℝ) ∈ Set.Icc 0 c := ⟨le_rfl, (sq_nonneg κ₀).trans hκ₀_c⟩
    have hψκ₀_nn : 0 ≤ ψ (κ₀ ^ 2) :=
      hφ_F.psi_zero ▸ hψ_mono h0_c ⟨sq_nonneg κ₀, hκ₀_c⟩ (sq_nonneg κ₀)
    set T := popCovOp H p
    set K_src : ℝ := if 0 < ξ ‖T‖ then ‖T‖ / ξ ‖T‖ else 1
    have hK_src_nn : 0 ≤ K_src := by
      dsimp [K_src]; split_ifs with hpos
      · exact div_nonneg (norm_nonneg T) hpos.le
      · exact zero_le_one
    set C₀ : ℝ := 36 * max γ₀ γ_s * ‖ν_q‖ + 20 * L_ϑ * ψ (κ₀ ^ 2) * γ₀ * κ₀ ^ 2 * ‖ν_q‖ +
      10 * ((4 / 3 + Real.sqrt 2) * max b₀ 1) * Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2)
    have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
    set M_k : ℝ := max 1 (max c_ker K_src)
    have hM_ge1 : 1 ≤ M_k := le_max_left _ _
    have hcker_le : c_ker ≤ M_k := (le_max_left _ _).trans (le_max_right _ _)
    have hK_le : K_src ≤ M_k := (le_max_right _ _).trans (le_max_right _ _)
    set C : ℝ := 2 * C₀ * U_max * M_k
    refine ⟨C, by positivity, ?_⟩
    intro n m hn hm lam_star lam δ hlam_star hlam_ge hlam_Tp hstar_eq hδ₀ hδ₁
    have hn_lam : 1 / 2 ≤ (n : ℝ) * lam_star :=
      half_le_nat_mul_lamStar_of_effectiveDim_div_eq T hTp hn hlam_star
        (hlam_ge.trans hlam_Tp) hstar_eq
    let μ : Fin n ⊕ Fin m → Measure X := Sum.elim (fun _ ↦ p) (fun _ ↦ q)
    have : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ by cases k <;> dsimp [μ] <;> infer_instance
    have hlam : 0 < lam := lt_of_lt_of_le hlam_star hlam_ge
    have hlam_c : lam ≤ c := hlam_Tp.trans hTp_c
    obtain ⟨hξT_pos, hone_le_xi⟩ := one_le_mul_xi_div_of_le_norm H hsrc hlam hlam_Tp
    have hK_eq : K_src = ‖T‖ / ξ ‖T‖ := ite_eq_left_iff.mpr fun hnot ↦ absurd hξT_pos hnot
    set effDim := ContinuousLinearMap.effectiveDim T hTp hlam
    have heff_le : effDim ≤ (n : ℝ) * lam := (div_le_iff₀ hlam).mp
      ((effectiveDim_div_antitone T hTp hlam_star hlam hlam_ge).trans_eq hstar_eq)
    have hups_le : upsilonAux κ₀ n lam effDim ≤ U_max :=
      upsilonAux_le_of_ge_lamStar hκ₀ hn hlam_star hlam_ge hn_lam heff_le
    have hsqrt_ups : Real.sqrt (upsilonAux κ₀ n lam effDim) ≤ U_max :=
      (Real.sqrt_le_sqrt hups_le).trans ((sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mp
        (by rw [Real.sq_sqrt (by linarith)]; nlinarith))
    have hNinf := supChristoffelFun_le_of_kernelSourceCondition H p hTp hsrc hξ_mono ⟨hlam, hlam_Tp⟩
    have hξlam_nn : 0 ≤ ξ lam := hsrc.xi_nonneg lam ⟨hlam.le, hlam_Tp⟩
    have hsqrt_Ninf : (1 / Real.sqrt lam) * Real.sqrt (supChristoffelFun H p hTp hlam) ≤
        c_ker * (ξ lam / lam) := by
      have h1 : Real.sqrt (supChristoffelFun H p hTp hlam) ≤ c_ker * (ξ lam / Real.sqrt lam) :=
        (Real.sqrt_le_sqrt hNinf).trans_eq (by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsrc.c_nonneg,
            Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hξlam_nn])
      calc (1 / Real.sqrt lam) * Real.sqrt (supChristoffelFun H p hTp hlam)
          ≤ (1 / Real.sqrt lam) * (c_ker * (ξ lam / Real.sqrt lam)) := by gcongr
        _ = c_ker * (ξ lam / (Real.sqrt lam * Real.sqrt lam)) := by ring
        _ = c_ker * (ξ lam / lam) := by rw [Real.mul_self_sqrt hlam.le]
    have hcomb := rkhs_error_combined_of_classF H hTp hβ_src hφ_F hg (hg_cont hlam) hq_s
      hcov32 hcov_psi hq_dens hβ_nonneg hb₀ hβ_le hκ hκ₀_c hker_meas hn hm
      hlam hlam_c hδ₀ hδ₁
    have hφ_nn : 0 ≤ φ lam := by
      rw [hφ_F.split_eq lam]
      exact mul_nonneg (hφ_F.theta_zero ▸ hφ_F.theta_mono h0_c ⟨hlam.le, hlam_c⟩ hlam.le)
        (hφ_F.psi_zero ▸ hψ_mono h0_c ⟨hlam.le, hlam_c⟩ hlam.le)
    set Rmn : ℝ := (m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))
    have hRmn_nn : 0 ≤ Rmn := by dsimp [Rmn]; positivity
    have hn_le_Rmn : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Rmn := le_add_of_nonneg_left (by positivity)
    have h1_le_Kxi : 1 ≤ K_src * (ξ lam / lam) := by rw [hK_eq]; exact hone_le_xi
    change (Measure.pi μ).real _ ≤ δ
    refine (measureReal_mono (fun z hz ↦ ?_) (measure_ne_top _ _)).trans hcomb
    simp only [Set.mem_ofPred_eq] at hz ⊢
    refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans_lt hz
    have ht1 : upsilonAux κ₀ n lam effDim * φ lam ≤ U_max * M_k * φ lam := by
      calc upsilonAux κ₀ n lam effDim * φ lam ≤ U_max * 1 * φ lam := by gcongr; linarith
        _ ≤ U_max * M_k * φ lam := by gcongr
    have ht2 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ U_max * M_k * (Rmn * (ξ lam / lam)) := by
      calc (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 * (Rmn * 1) := by linarith
        _ ≤ U_max * (Rmn * (K_src * (ξ lam / lam))) := by gcongr
        _ = U_max * K_src * (Rmn * (ξ lam / lam)) := by ring
        _ ≤ U_max * M_k * (Rmn * (ξ lam / lam)) := by gcongr
    have ht3 : (1 / Real.sqrt lam) * Real.sqrt (upsilonAux κ₀ n lam effDim) * Rmn *
          Real.sqrt (supChristoffelFun H p hTp hlam) ≤ U_max * M_k * (Rmn * (ξ lam / lam)) := by
      calc (1 / Real.sqrt lam) * Real.sqrt (upsilonAux κ₀ n lam effDim) * Rmn *
            Real.sqrt (supChristoffelFun H p hTp hlam)
          = Real.sqrt (upsilonAux κ₀ n lam effDim) * Rmn *
              ((1 / Real.sqrt lam) * Real.sqrt (supChristoffelFun H p hTp hlam)) := by ring
        _ ≤ U_max * Rmn * (c_ker * (ξ lam / lam)) := by gcongr
        _ = U_max * c_ker * (Rmn * (ξ lam / lam)) := by ring
        _ ≤ U_max * M_k * (Rmn * (ξ lam / lam)) := by gcongr
    have hsum : upsilonAux κ₀ n lam effDim * φ lam + (n : ℝ) ^ (-(1 / 2 : ℝ)) +
        (1 / Real.sqrt lam) * Real.sqrt (upsilonAux κ₀ n lam effDim) * Rmn *
          Real.sqrt (supChristoffelFun H p hTp hlam) ≤
        2 * U_max * M_k * (φ lam + Rmn * (ξ lam / lam)) := by
      have hUM_φ : 0 ≤ U_max * M_k * φ lam := by positivity
      linarith
    calc C₀ * (upsilonAux κ₀ n lam effDim * φ lam + (n : ℝ) ^ (-(1 / 2 : ℝ)) +
          (1 / Real.sqrt lam) * Real.sqrt (upsilonAux κ₀ n lam effDim) * Rmn *
            Real.sqrt (supChristoffelFun H p hTp hlam))
        ≤ C₀ * (2 * U_max * M_k * (φ lam + Rmn * (ξ lam / lam))) :=
          mul_le_mul_of_nonneg_left hsum hC₀_pos.le
      _ = C * (φ lam + Rmn * (ξ lam / lam)) := by dsimp [C]; ring

/-- **Theorem 4.5, Part 2 (`thm4.5`, `sec_4_error_es.tex:118-119`)**:
optimal RKHS rate `O(φ(θ_{φ,ξ}^{-1}(m^{-1/2} + n^{-1/2})) log^2(1/δ))` at the balanced
regularization parameter `λ = λ_{m,n}` satisfying `φ(λ) λ / ξ(λ) = m^{-1/2} + n^{-1/2}`. -/
theorem rkhs_error_optimal_rate
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {p q : Measure X} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hTp : (popCovOp H p).IsPositive)
    {c c_ker L_ϑ γ₀ γ_half γ_neg1 γ₁ s γ_s b₀ κ₀ : ℝ}
    {g : ℝ → ℝ → ℝ} {φ ϑ ψ ξ : ℝ → ℝ} {β ν_q : H}
    (hsrc : KernelSourceCondition H p c_ker ξ)
    (hξ_mono : MonotoneOn ξ (Set.Icc 0 ‖popCovOp H p‖))
    (hβ_src : β = cfc φ (popCovOp H p) ν_q)
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hg_cont : ∀ {lam : ℝ}, 0 < lam → ContinuousOn (g lam) (Set.Icc 0 c))
    (hφ_smooth :
      (IsOperatorMonotoneOn.{u} c φ ∧ φ 0 = 0 ∧ CoversIndexFun c 1 φ ∧
        HasQualification c 1 γ₁ g) ∨
      (ClassFIndexFun.{u} c L_ϑ φ ϑ ψ ∧ HasQualification c s γ_s g ∧
        CoversIndexFun c s (fun t ↦ ϑ t * t ^ (3 / 2 : ℝ)) ∧
        CoversIndexFun c 1 ψ))
    (hq_dens : q = p.withDensity (fun x ↦ ENNReal.ofReal (β x)))
    (hβ_nonneg : ∀ x, 0 ≤ β x) (hb₀ : 0 < b₀) (hβ_le : ∀ x, |β x| ≤ b₀)
    (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀) (hκ₀_c : κ₀ ^ 2 ≤ c)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1)) :
    ∃ C > 0, ∀ {n m : ℕ}, 0 < n → 0 < m →
      ∀ {lam_star lam δ : ℝ} (hlam_star : 0 < lam_star),
        lam_star ≤ lam → lam ≤ ‖popCovOp H p‖ →
        0 < ξ lam →
        φ lam * lam / ξ lam = (m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ)) →
        ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam_star / lam_star = (n : ℝ) →
        0 < δ → δ ≤ 1 / 2 →
        (Measure.pi (Sum.elim (fun _ : Fin n ↦ p) (fun _ : Fin m ↦ q))).real
            {z | 8 * C * φ lam * (Real.log (1 / δ)) ^ 2 <
                ‖β - genRegEstimator H (fun i ↦ z (Sum.inl i))
                  (fun j ↦ z (Sum.inr j)) g lam‖} ≤ δ := by
  obtain ⟨C, hC_pos, hrate_gen⟩ := rkhs_error_rate_of_ge_lamStar H hTp hsrc hξ_mono hβ_src hg
    hg_cont hφ_smooth hq_dens hβ_nonneg hb₀ hβ_le hκ hκ₀_c hker_meas
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure p
  have hκ₀ : 0 ≤ κ₀ := (norm_nonneg _).trans (hκ x₀)
  have hTp_c : ‖popCovOp H p‖ ≤ c := (opNorm_popCovOp_le_sq p hκ₀ hκ hker_meas).trans hκ₀_c
  refine ⟨C, hC_pos, ?_⟩
  intro n m hn hm lam_star lam δ hlam_star hlam_ge hlam_Tp hξlam hbal hstar_eq hδ₀ hδ_half
  let μ : Fin n ⊕ Fin m → Measure X := Sum.elim (fun _ ↦ p) (fun _ ↦ q)
  have : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ by cases k <;> dsimp [μ] <;> infer_instance
  have hδ₁ : δ ≤ 1 := by linarith
  have hrate := hrate_gen hn hm hlam_star hlam_ge hlam_Tp hstar_eq hδ₀ hδ₁
  have hlam : 0 < lam := lt_of_lt_of_le hlam_star hlam_ge
  have hlam_c : lam ≤ c := hlam_Tp.trans hTp_c
  have hbal_term : φ lam + ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
      (ξ lam / lam) = 2 * φ lam := by
    rw [← hbal]; field_simp [hξlam.ne', hlam.ne']; ring
  have hlog_sq : (Real.log (2 / δ)) ^ 2 ≤ 4 * (Real.log (1 / δ)) ^ 2 := by
    have h1 : 2 ≤ 1 / δ := (le_div_iff₀ hδ₀).mpr (by linarith)
    have h2 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by linarith)
    have h3 : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
      rw [show (2 / δ : ℝ) = 2 * (1 / δ) by ring,
        Real.log_mul (by norm_num) (one_div_pos.mpr hδ₀).ne']
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) h1]
    have h4 : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ₀).mpr (by linarith))
    nlinarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 c := ⟨le_rfl, hlam.le.trans hlam_c⟩
  have hφ_nn : 0 ≤ φ lam := by
    rcases hφ_smooth with ⟨hφ, hφ0, _, _⟩ | ⟨hφ_F, _, _, _⟩
    · exact hφ0 ▸ hφ.monotoneOn h0_mem ⟨hlam.le, hlam_c⟩ hlam.le
    · rw [hφ_F.split_eq lam]
      exact mul_nonneg (hφ_F.theta_zero ▸ hφ_F.theta_mono h0_mem ⟨hlam.le, hlam_c⟩ hlam.le)
        (hφ_F.psi_zero ▸ hφ_F.psi_opMono.monotoneOn h0_mem ⟨hlam.le, hlam_c⟩ hlam.le)
  change (Measure.pi μ).real _ ≤ δ
  refine (measureReal_mono (fun z hz ↦ ?_) (measure_ne_top _ _)).trans hrate
  simp only [Set.mem_ofPred_eq] at hz ⊢; rw [hbal_term]
  calc C * (2 * φ lam) * (Real.log (2 / δ)) ^ 2
      ≤ C * (2 * φ lam) * (4 * (Real.log (1 / δ)) ^ 2) := by gcongr
    _ = 8 * C * φ lam * (Real.log (1 / δ)) ^ 2 := by ring
    _ < _ := hz

/-- **Remark 4.6, Part 1 (`rem_sec4`, `sec_4_error_es.tex:130-141`)**:
power-law specialization `φ(t) = t^η`, `ξ(t) = t^ς`, and `λ = s^{1/(η + 1 - ς)}` yields
`φ(λ) λ / ξ(λ) = s` and `φ(λ) = s^{η / (η + 1 - ς)}`. -/
theorem power_law_rkhs_rate_exponent {s η ς : ℝ} (hs : 0 < s) (hς : ς < η + 1) :
    let lam := s ^ (1 / (η + 1 - ς))
    lam ^ η * lam / lam ^ ς = s ∧ lam ^ η = s ^ (η / (η + 1 - ς)) := by
  intro lam
  have hden : 0 < η + 1 - ς := by linarith
  have hlam : 0 < lam := Real.rpow_pos_of_pos hs _
  refine ⟨?_, ?_⟩
  · calc lam ^ η * lam / lam ^ ς = lam ^ (η + 1 - ς) := by
          rw [Real.rpow_sub hlam, Real.rpow_add hlam, Real.rpow_one]
      _ = s ^ ((1 / (η + 1 - ς)) * (η + 1 - ς)) := by dsimp [lam]; rw [← Real.rpow_mul hs.le]
      _ = s := by rw [one_div_mul_cancel hden.ne', Real.rpow_one]
  · dsimp [lam]; rw [← Real.rpow_mul hs.le, one_div_mul_eq_div]

/-- **Remark 4.6, Part 2 (`rem_sec4` & Figure 1 `\label{fig_lam}`, `sec_4_error_es.tex:143-146`)**:
for sufficiently large sample size (`c_ker φ(λ_*) ≤ 1`), the balanced regularization parameter
`λ_{m,n}` satisfies `λ_* ≤ λ_{m,n}`. -/
theorem optimal_lam_ge_lamStar_of_large_sample
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {p : Measure X} [IsProbabilityMeasure p]
    (hTp : (popCovOp H p).IsPositive)
    {κ₀ c_ker lam_star lam : ℝ} {φ ξ : ℝ → ℝ} {n m : ℕ}
    (hsrc : KernelSourceCondition H p c_ker ξ)
    (hξ_mono : MonotoneOn ξ (Set.Icc 0 ‖popCovOp H p‖))
    (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1))
    (hn : 0 < n) (hm : 0 < m)
    (hlam_star : 0 < lam_star) (hlam_star_Tp : lam_star ≤ ‖popCovOp H p‖)
    (hlam : 0 < lam)
    (hstar_eq : ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam_star / lam_star = (n : ℝ))
    (hξ_star : 0 < ξ lam_star) (hsmall : c_ker * φ lam_star ≤ 1)
    (hθ_mono : StrictMonoOn (fun t ↦ φ t * t / ξ t) (Set.Ioi 0))
    (hbal : φ lam * lam / ξ lam = (m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) :
    lam_star ≤ lam := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure p
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hc_pos : 0 < c_ker := by
    by_contra hc_le; push Not at hc_le
    have hc0 : c_ker = 0 := le_antisymm hc_le hsrc.c_nonneg
    have h1 := effectiveDim_le_supChristoffelFun H hTp hlam_star hκ hker_meas
    have h2 := supChristoffelFun_le_of_kernelSourceCondition H p hTp hsrc hξ_mono
      ⟨hlam_star, hlam_star_Tp⟩
    rw [hc0, zero_pow two_ne_zero, zero_mul] at h2
    have h3 : (n : ℝ) ≤ 0 := hstar_eq ▸ div_nonpos_of_nonpos_of_nonneg (h1.trans h2) hlam_star.le
    linarith
  have hn_le : (n : ℝ) ≤ c_ker ^ 2 * (ξ lam_star ^ 2 / lam_star ^ 2) := by
    have h1 := div_le_div_of_nonneg_right
      ((effectiveDim_le_supChristoffelFun H hTp hlam_star hκ hker_meas).trans
        (supChristoffelFun_le_of_kernelSourceCondition H p hTp hsrc hξ_mono
          ⟨hlam_star, hlam_star_Tp⟩)) hlam_star.le
    rw [hstar_eq] at h1; exact h1.trans_eq (by ring)
  have hsqrt_n : Real.sqrt (n : ℝ) ≤ c_ker * (ξ lam_star / lam_star) :=
    (Real.sqrt_le_sqrt hn_le).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsrc.c_nonneg,
        Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hξ_star.le, Real.sqrt_sq hlam_star.le])
  have hinv_n : lam_star / (c_ker * ξ lam_star) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 : (c_ker * (ξ lam_star / lam_star))⁻¹ ≤ (Real.sqrt (n : ℝ))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hn_pos) hsqrt_n
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le] at h1; norm_num at h1
    refine (le_of_eq ?_).trans h1; field_simp [hc_pos.ne', hξ_star.ne', hlam_star.ne']
  have hθ_le : φ lam_star * lam_star / ξ lam_star ≤ φ lam * lam / ξ lam := by
    have h1 : φ lam_star * lam_star / ξ lam_star ≤ lam_star / (c_ker * ξ lam_star) := by
      rw [div_le_div_iff₀ hξ_star (mul_pos hc_pos hξ_star)]
      calc φ lam_star * lam_star * (c_ker * ξ lam_star)
          = (c_ker * φ lam_star) * (lam_star * ξ lam_star) := by ring
        _ ≤ 1 * (lam_star * ξ lam_star) :=
            mul_le_mul_of_nonneg_right hsmall (mul_nonneg hlam_star.le hξ_star.le)
        _ = lam_star * ξ lam_star := one_mul _
    rw [hbal]; linarith [Real.rpow_nonneg hm_pos.le (-(1 / 2 : ℝ))]
  by_contra hlt; push Not at hlt
  exact not_lt_of_ge hθ_le (hθ_mono hlam hlam_star hlt)

end ConvergenceRates

end Papers.arxiv_2308_07887

end
