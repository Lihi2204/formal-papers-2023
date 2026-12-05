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

public import Papers.arxiv_2308_07887.RkhsRates

import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Normed.Module.Complexification
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive

/-!
# Symmetric Covariance Concentration and Linear Resolvent Ratio Bounds

Auxiliary concentration and spectral-perturbation bounds supporting Theorem 5.3 (`thrm5.3`) of
`arXiv:2308.07887v1` (*On regularized Radon-Nikodym differentiation*, Nguyen, Zellinger, and
Pereverzyev), proved under standard Lean axioms:

1. **Normalized population covariance properties**: `normalized_popCovOp_props` establishes the
   factorization `Q = W ∘L T ∘L W`, operator-norm bounds `1 / 2 ≤ ‖Q‖ ≤ 1`, trace-class finiteness,
   `1 / 2 ≤ N(λ) ≤ supChristoffelFun`, and Bochner-integral representation for `0 < λ ≤ ‖T_p‖`.
2. **Symmetric normalized covariance concentration**: `normalized_empCovOp_quad_concentration`
   bounds `P(‖W ∘L (T_p - T_{X_p}) ∘L W‖ > 1 / 2) ≤ δ / 4` in the well-conditioned regime
   `M * log(64 N(λ) / δ) / n ≤ 1 / 10` via intrinsic-dimension matrix Bernstein concentration on
   exhausting finite-rank Hilbert-basis compressions.
3. **Linear resolvent ratio bounds**: `xiRatioOpNorm_le_of_quad_half_and_weighted_diff` and
   `xiRatioOpNorm_linear_of_ge_lamStar` upgrade `Ξ = ‖(T_p + λ I)(T_{X_p} + λ I)^{-1}‖` from
   quadratic to linear in `log(2 / δ)` whenever `‖W ∘L (T_p - T_{X_p}) ∘L W‖ ≤ 1 / 2`.

## Main declarations

* `Papers.arxiv_2308_07887.normalized_popCovOp_props`
* `Papers.arxiv_2308_07887.normalized_empCovOp_quad_concentration`
* `Papers.arxiv_2308_07887.xiRatioOpNorm_le_of_quad_half_and_weighted_diff`
* `Papers.arxiv_2308_07887.xiRatioOpNorm_linear_of_ge_lamStar`

## Source correspondence

`sec_5_pointwise.tex` (`arXiv:2308.07887v1`):
* Lines 138–145 (`\label{thrm5.3}`, `Theorem 5.3`): supporting concentration and resolvent-ratio
  bounds yielding the exact `(log(2 / δ))^2` logarithmic factor.

## Formalization notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace NNReal CStarAlgebra Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2308_07887

/-! ### Normalized Covariance Concentration and Linear Resolvent Ratio Bounds -/

section SymmCovConcentration

private lemma opNorm_le_of_isSelfAdjoint_abs_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {M : ℝ} (hM : 0 ≤ M) (hle : ∀ u : H, |⟪u, A u⟫_ℝ| ≤ M * ‖u‖ ^ 2) : ‖A‖ ≤ M := by
  refine opNorm_le_bound A hM fun u ↦ ?_
  by_cases hAu : A u = 0
  · rw [hAu, norm_zero]; exact mul_nonneg hM (norm_nonneg u)
  have hAu_pos : 0 < ‖A u‖ := norm_pos_iff.mpr hAu
  let v : H := (‖u‖ / ‖A u‖) • A u
  have hv_norm : ‖v‖ = ‖u‖ := by
    dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg u) hAu_pos.le),
      div_mul_cancel₀ _ hAu_pos.ne']
  have hv_inner : ⟪v, A u⟫_ℝ = ‖u‖ * ‖A u‖ := by
    dsimp [v]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      div_mul_cancel₀ _ hAu_pos.ne']
  have hsym : ⟪u, A v⟫_ℝ = ⟪v, A u⟫_ℝ := by
    rw [← adjoint_inner_left, hA.adjoint_eq, real_inner_comm]
  have hpol : 4 * ⟪v, A u⟫_ℝ = ⟪u + v, A (u + v)⟫_ℝ - ⟪u - v, A (u - v)⟫_ℝ := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      hsym]
    ring
  have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have h1 := parallelogram_law_with_norm ℝ u v
    linarith [sq ‖u + v‖, sq ‖u - v‖, sq ‖u‖, sq ‖v‖]
  have h4 : 4 * (‖u‖ * ‖A u‖) ≤ 4 * (M * ‖u‖ ^ 2) := by
    calc 4 * (‖u‖ * ‖A u‖) = ⟪u + v, A (u + v)⟫_ℝ - ⟪u - v, A (u - v)⟫_ℝ := by
            rw [← hv_inner, hpol]
      _ ≤ |⟪u + v, A (u + v)⟫_ℝ| + |⟪u - v, A (u - v)⟫_ℝ| := by
            linarith [le_abs_self ⟪u + v, A (u + v)⟫_ℝ, neg_le_abs ⟪u - v, A (u - v)⟫_ℝ]
      _ ≤ M * ‖u + v‖ ^ 2 + M * ‖u - v‖ ^ 2 := add_le_add (hle (u + v)) (hle (u - v))
      _ = M * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) := by ring
      _ = M * (2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) := by rw [hpar]
      _ = 4 * (M * ‖u‖ ^ 2) := by rw [hv_norm]; ring
  by_cases hu : ‖u‖ = 0
  · rw [norm_eq_zero.mp hu, map_zero] at hAu; exact absurd rfl hAu
  have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
  nlinarith

/-- Structural, spectral, and Bochner-integral properties of the normalized population covariance
operator `Q = T_p (T_p + λ I)^{-1} = (T_p + λ I)^{-1/2} T_p (T_p + λ I)^{-1/2}` for
`0 < λ ≤ ‖T_p‖`. -/
theorem normalized_popCovOp_props {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [RKHS ℝ H X ℝ]
    {p : Measure X} [IsProbabilityMeasure p]
    (hTp : (popCovOp H p).IsPositive) {κ₀ lam : ℝ}
    (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1))
    (hlam : 0 < lam) (hlam_T : lam ≤ ‖popCovOp H p‖) :
    let T := popCovOp H p
    let R_lam := (ContinuousLinearMap.posAddSmulEquiv T hTp hlam).symm.toContinuousLinearMap
    let Q := T.comp R_lam
    let W := (T + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))
    let P : X → H →L[ℝ] H := fun y ↦
      (innerSL ℝ (W (RKHS.kerFun H y 1))).smulRight (W (RKHS.kerFun H y 1))
    Q = W ∘L (T ∘L W) ∧
    (1 / 2 ≤ ‖Q‖ ∧ ‖Q‖ ≤ 1) ∧
    Q.nuclearENorm < ⊤ ∧
    (1 / 2 ≤ ContinuousLinearMap.effectiveDim T hTp hlam ∧
      ContinuousLinearMap.effectiveDim T hTp hlam ≤ supChristoffelFun H p hTp hlam) ∧
    (Q = ∫ y, P y ∂p ∧ Integrable P p) := by
  intro T R_lam Q W P
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure p
  have hT0 : 0 ≤ T := nonneg_iff_isPositive.mpr hTp
  have hT_pos : 0 < ‖T‖ := hlam.trans_le hlam_T
  have hA_sp := isStrictlyPositive_add_smul_one hT0 hlam
  have hW_sa : IsSelfAdjoint W := (CFC.rpow_nonneg (y := -(1 / 2 : ℝ))).isSelfAdjoint
  have hWW : W * W = R_lam := by
    dsimp [W, R_lam]
    rw [← CFC.rpow_add hA_sp.isUnit, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num]
    exact rpow_neg_one_eq_posAddSmulEquiv_symm hTp hlam
  have hcomm_W : Commute T W := by
    have hcommA : Commute T (T + lam • (1 : H →L[ℝ] H)) :=
      (Commute.refl T).add_right ((Commute.one_right T).smul_right lam)
    have hstar : Commute (star (T + lam • (1 : H →L[ℝ] H))) T := by
      rw [ContinuousLinearMap.star_eq_adjoint, map_add, hTp.isSelfAdjoint.adjoint_eq,
        map_smul, adjoint_one]
      exact hcommA.symm
    dsimp [W]
    rw [CFC.rpow_eq_cfc_real hA_sp.nonneg]
    exact (hcommA.symm.cfc hstar (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)))).symm
  have hQ_factor : Q = W ∘L (T ∘L W) := by
    change T * R_lam = W * (T * W)
    conv_lhs => rw [← hWW, ← mul_assoc, hcomm_W.eq, mul_assoc]
  have hP_eq : ∀ y : X, W ∘L (((RKHS.kerFun H y).comp (RKHS.eval H y)) ∘L W) = P y := fun y ↦ by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    simp only [comp_apply, RKHS.eval_apply, P, smulRight_apply, innerSL_apply_apply]
    have hev : (W u) y = ⟪W (RKHS.kerFun H y 1), u⟫_ℝ := by
      calc (W u) y = ⟪RKHS.kerFun H y 1, W u⟫_ℝ := by
            rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
        _ = ⟪adjoint W (RKHS.kerFun H y 1), u⟫_ℝ := (adjoint_inner_left W _ _).symm
        _ = ⟪W (RKHS.kerFun H y 1), u⟫_ℝ := by rw [hW_sa.adjoint_eq]
    have hker_sm : RKHS.kerFun H y ((W u) y) = ((W u) y) • RKHS.kerFun H y 1 := by
      have hsm := (RKHS.kerFun H y).map_smul ((W u) y) (1 : ℝ)
      simpa [smul_eq_mul, mul_one] using hsm
    rw [hker_sm, map_smul, hev]
  let Φ : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
    ((ContinuousLinearMap.compL ℝ H H H) W).comp
      (((ContinuousLinearMap.compL ℝ H H H).flip) W)
  have hint_p := integrable_rankOne_kerFun_eval p hker_meas hκ
  have hP_int : Integrable P p :=
    (Φ.integrable_comp hint_p).congr (Eventually.of_forall fun y ↦ hP_eq y)
  have hQ_int : Q = ∫ y, P y ∂p := by
    calc Q = Φ T := hQ_factor
      _ = Φ (∫ y, (RKHS.kerFun H y).comp (RKHS.eval H y) ∂p) := by
            dsimp [T]; rw [popCovOp_def, RKHS.covOp_def]
      _ = ∫ y, Φ ((RKHS.kerFun H y).comp (RKHS.eval H y)) ∂p := (Φ.integral_comp_comm hint_p).symm
      _ = ∫ y, P y ∂p := integral_congr_ae (Eventually.of_forall fun y ↦ hP_eq y)
  have hQ_pos : Q.IsPositive := ContinuousLinearMap.isPositive_comp_posAddSmulEquiv_symm T hTp hlam
  have hQ_tr : Q.nuclearENorm < ⊤ := by
    have hle : Q.nuclearENorm ≤ ENNReal.ofReal (supChristoffelFun H p hTp hlam) := by
      rw [ContinuousLinearMap.nuclearENorm_eq_iSup_kyFanGauge]; refine iSup_le fun k ↦ ?_
      rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
      rw [ContinuousLinearMap.IsPositive.kyFanGauge_le_iff hQ_pos]; intro m _ v hv
      simp only [RCLike.re_to_real]
      have hquad : ∀ u : H, ⟪u, Q u⟫_ℝ = ∫ y, ⟪u, W (RKHS.kerFun H y 1)⟫_ℝ ^ 2 ∂p := fun u ↦ by
        let ev : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ H u)
        have hev_Q : ⟪u, Q u⟫_ℝ = ev (∫ y, P y ∂p) := by rw [← hQ_int]; rfl
        rw [hev_Q, ← ev.integral_comp_comm hP_int]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        change ⟪u, P y u⟫_ℝ = _
        simp only [P, smulRight_apply, innerSL_apply_apply, real_inner_smul_right,
          real_inner_comm u, sq]
      have h_inn_int : ∀ i : Fin m, Integrable (fun y ↦ ⟪v i, W (RKHS.kerFun H y 1)⟫_ℝ ^ 2) p :=
        fun i ↦ by
          refine Integrable.of_bound
            ((continuous_const.inner W.continuous).measurable.comp hker_meas
              |>.pow_const 2 |>.aestronglyMeasurable) (κ₀ ^ 2 / lam)
            (Eventually.of_forall fun y ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          have hcs : |⟪v i, W (RKHS.kerFun H y 1)⟫_ℝ| ≤ ‖W (RKHS.kerFun H y 1)‖ := by
            simpa [hv.1 i] using abs_real_inner_le_norm (v i) (W (RKHS.kerFun H y 1))
          exact (pow_le_pow_left₀ (abs_nonneg _) hcs 2).trans
            ((christoffelFun_eq_norm_rpow_sq H p hTp hlam y).symm.trans_le
              (christoffelFun_le_sq_div_lam p hTp hlam hκ y))
      have hsum_int : ∀ s : Finset (Fin m),
          Integrable (fun y ↦ ∑ i ∈ s, ⟪v i, W (RKHS.kerFun H y 1)⟫_ℝ ^ 2) p ∧
          ∑ i ∈ s, ∫ y, ⟪v i, W (RKHS.kerFun H y 1)⟫_ℝ ^ 2 ∂p =
            ∫ y, ∑ i ∈ s, ⟪v i, W (RKHS.kerFun H y 1)⟫_ℝ ^ 2 ∂p := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact ⟨(h_inn_int a).add ih.1, by rw [integral_add (h_inn_int a) ih.1, ih.2]⟩
      change ∑ i : Fin m, ⟪v i, Q (v i)⟫_ℝ ≤ _
      simp_rw [hquad]; rw [(hsum_int Finset.univ).2]
      calc ∫ y, ∑ i : Fin m, ⟪v i, W (RKHS.kerFun H y 1)⟫_ℝ ^ 2 ∂p
          ≤ ∫ _ : X, supChristoffelFun H p hTp hlam ∂p := by
            refine integral_mono (hsum_int Finset.univ).1 (integrable_const _) fun y ↦ ?_
            calc ∑ i : Fin m, ⟪v i, W (RKHS.kerFun H y 1)⟫_ℝ ^ 2
                ≤ ‖W (RKHS.kerFun H y 1)‖ ^ 2 := by
                  simpa only [Real.norm_eq_abs, sq_abs] using
                    hv.sum_inner_products_le (W (RKHS.kerFun H y 1))
              _ = christoffelFun H p hTp hlam y :=
                  (christoffelFun_eq_norm_rpow_sq H p hTp hlam y).symm
              _ ≤ supChristoffelFun H p hTp hlam :=
                  christoffelFun_le_supChristoffelFun p hTp hlam hκ y
        _ = supChristoffelFun H p hTp hlam := by simp
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hnt : Nontrivial H := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    rw [Subsingleton.elim T 0, norm_zero] at hT_pos
    exact lt_irrefl 0 hT_pos
  have : Nontrivial H := hnt
  have : Nontrivial (H →L[ℝ] H) := nontrivial_of_ne 1 0 fun h ↦
    let ⟨x, hx⟩ := exists_ne (0 : H); hx (by simpa using DFunLike.congr_fun h x)
  have : Nontrivial (WithLp 2 (TauCeti.Complexification H)) := by
    obtain ⟨a, b, hab⟩ := hnt
    refine ⟨⟨WithLp.toLp 2 (TauCeti.Complexification.ofReal a),
      WithLp.toLp 2 (TauCeti.Complexification.ofReal b), fun h ↦ hab ?_⟩⟩
    have h1 := congrArg (fun z : WithLp 2 (TauCeti.Complexification H) ↦ (WithLp.ofLp z).re) h
    simpa using h1
  have hTc : 0 ≤ T.complexifyL2 := by
    simpa only [complexifyL2StarAlgHom_apply] using map_nonneg (complexifyL2StarAlgHom H) hT0
  have hnorm_mem : ‖T‖ ∈ spectrum ℝ T := by
    rw [← spectrum_complexifyL2 hT0.isSelfAdjoint, ← norm_complexifyL2 T]
    exact CStarAlgebra.norm_mem_spectrum_of_nonneg T.complexifyL2 hTc
  let f : ℝ → ℝ := fun t ↦ t * (lam + t)⁻¹
  have hspec_T : spectrum ℝ T ⊆ Set.Icc 0 ‖T‖ := spectrum_subset_Icc_norm_of_nonneg hT0
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (lam + t)⁻¹) (Set.Icc 0 ‖T‖) :=
    (continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦ by
      simp only [Pi.add_apply, id_eq]; linarith [ht.1, hlam]
  have hQ_cfc : Q = cfc f T := by
    dsimp [Q, R_lam, f]
    rw [← cfc_inv_add_smul_eq_posAddSmulEquiv_symm hTp hlam le_rfl,
      ← ContinuousLinearMap.mul_def]
    conv_lhs => arg 1; rw [← cfc_id' ℝ T]
    rw [← cfc_mul (fun t : ℝ ↦ t) (fun t : ℝ ↦ (lam + t)⁻¹) T
      continuousOn_id (hcont_inv.mono hspec_T)]
  have hQ_ge : 1 / 2 ≤ ‖Q‖ := by
    have hcont_f : ContinuousOn f (spectrum ℝ T) := (continuousOn_id.mul hcont_inv).mono hspec_T
    have hmem_Q : f ‖T‖ ∈ spectrum ℝ Q := by
      rw [hQ_cfc, cfc_map_spectrum f T hT0.isSelfAdjoint hcont_f]
      exact Set.mem_image_of_mem f hnorm_mem
    have hf_le : f ‖T‖ ≤ ‖Q‖ := by
      have hnorm := spectrum.norm_le_norm_of_mem hmem_Q
      rwa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg T) (inv_nonneg.mpr (by linarith)))] at hnorm
    have hhalf_le : 1 / 2 ≤ f ‖T‖ := by
      dsimp [f]; rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]; linarith
    exact hhalf_le.trans hf_le
  have hQ_le_one : ‖Q‖ ≤ 1 := by
    rw [hQ_cfc]
    refine opNorm_cfc_le_of_nonneg hT0 le_rfl zero_le_one (continuousOn_id.mul hcont_inv)
      fun t ht ↦ ?_
    dsimp [f]
    have hden : 0 < lam + t := by linarith [ht.1]
    rw [abs_of_nonneg (mul_nonneg ht.1 (inv_nonneg.mpr hden.le)), ← div_eq_mul_inv,
      div_le_one hden]
    linarith
  have hnorm_le_eff : ‖Q‖ ≤ ContinuousLinearMap.effectiveDim T hTp hlam := by
    have hky : (Q.kyFanGauge 1 : ℝ≥0∞) ≤ Q.nuclearENorm := Q.kyFanGauge_le_nuclearENorm 1
    rw [ContinuousLinearMap.kyFanGauge_one] at hky
    have hto := ENNReal.toReal_mono hQ_tr.ne hky
    simpa [ContinuousLinearMap.effectiveDim_def, Q, R_lam] using hto
  exact ⟨hQ_factor, ⟨hQ_ge, hQ_le_one⟩, hQ_tr,
    ⟨hQ_ge.trans hnorm_le_eff, effectiveDim_le_supChristoffelFun H hTp hlam hκ hker_meas⟩,
    ⟨hQ_int, hP_int⟩⟩

private def compMat {w : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis w ℝ H) (s : Finset w) (A : H →L[ℝ] H) : Matrix s s ℝ :=
  fun j k ↦ ⟪b j.1, A (b k.1)⟫_ℝ

private lemma compMat_props {w : Type*} [DecidableEq w] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis w ℝ H) (s : Finset w)
    (A : H →L[ℝ] H) :
    ‖compMat b s A‖ ≤ ‖A‖ ∧
    (∀ (s' : Finset w), s ⊆ s' → ‖compMat b s A‖ ≤ ‖compMat b s' A‖) ∧
    (∀ (u : s → ℝ), star u ⬝ᵥ (compMat b s A) *ᵥ u =
      ⟪∑ j : s, u j • b j.1, A (∑ k : s, u k • b k.1)⟫_ℝ) ∧
    (IsSelfAdjoint A → ∀ (u : s → ℝ),
      star u ⬝ᵥ (compMat b s A ^ 2) *ᵥ u ≤ ‖A (∑ k : s, u k • b k.1)‖ ^ 2) := by
  have hnorm_sum : ∀ (t : Finset w) (v : EuclideanSpace ℝ t),
      ‖∑ j : t, v.ofLp j • b j.1‖ = ‖v‖ := fun t v ↦ by
    have hton : Orthonormal ℝ (fun j : t ↦ b j.1) :=
      b.orthonormal.comp Subtype.val Subtype.val_injective
    have hsq : ‖∑ j : t, v.ofLp j • b j.1‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hton.1 j]
        simp [sq]
      · intro k _ hkj
        rw [real_inner_smul_left, real_inner_smul_right, hton.2 hkj.symm, mul_zero, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have htoEuc : ∀ (t : Finset w) (v : EuclideanSpace ℝ t) (j : t),
      ((compMat b t A).toEuclideanLin v) j = ⟪b j.1, A (∑ k : t, v.ofLp k • b k.1)⟫_ℝ :=
    fun t v j ↦ by
      rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply]
      simp only [compMat, map_sum, map_smul, inner_sum, real_inner_smul_right]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have htoEuc_norm_le : ∀ (t : Finset w) (v : EuclideanSpace ℝ t),
      ‖(compMat b t A).toEuclideanLin v‖ ≤ ‖A (∑ k : t, v.ofLp k • b k.1)‖ := fun t v ↦ by
    have hton : Orthonormal ℝ (fun j : t ↦ b j.1) :=
      b.orthonormal.comp Subtype.val Subtype.val_injective
    have hsq : ‖(compMat b t A).toEuclideanLin v‖ ^ 2 ≤ ‖A (∑ k : t, v.ofLp k • b k.1)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [htoEuc t v, Real.norm_eq_abs, sq_abs]
      simpa only [Real.norm_eq_abs, sq_abs] using
        hton.sum_inner_products_le (A (∑ k : t, v.ofLp k • b k.1))
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hle_op : ∀ (t : Finset w) (v : EuclideanSpace ℝ t),
      ‖(compMat b t A).toEuclideanLin v‖ ≤ ‖compMat b t A‖ * ‖v‖ := fun t v ↦ by
    let L : EuclideanSpace ℝ t →L[ℝ] EuclideanSpace ℝ t :=
      ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := t) (n := t)).trans
        LinearMap.toContinuousLinearMap) (compMat b t A)
    rw [Matrix.l2_opNorm_def]
    exact L.le_opNorm v
  have hnorm_le : ‖compMat b s A‖ ≤ ‖A‖ := by
    rw [Matrix.l2_opNorm_def]
    refine opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
    calc ‖(compMat b s A).toEuclideanLin v‖
        ≤ ‖A (∑ k : s, v.ofLp k • b k.1)‖ := htoEuc_norm_le s v
      _ ≤ ‖A‖ * ‖∑ k : s, v.ofLp k • b k.1‖ := le_opNorm A _
      _ = ‖A‖ * ‖v‖ := by rw [hnorm_sum s v]
  have hmono : ∀ s' : Finset w, s ⊆ s' → ‖compMat b s A‖ ≤ ‖compMat b s' A‖ := fun s' hss' ↦ by
    rw [Matrix.l2_opNorm_def]
    refine opNorm_le_bound _ (norm_nonneg (compMat b s' A)) fun v ↦ ?_
    let v' : EuclideanSpace ℝ s' :=
      WithLp.toLp 2 fun j : s' ↦ if hj : j.1 ∈ s then v.ofLp ⟨j.1, hj⟩ else 0
    have hv'_norm : ‖v'‖ = ‖v‖ := by
      have hsq : ‖v'‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        let g : w → ℝ := fun x ↦ if hx : x ∈ s then ‖v.ofLp ⟨x, hx⟩‖ ^ 2 else 0
        calc ∑ j : s', ‖v' j‖ ^ 2
            = ∑ j : s', g j.1 := Finset.sum_congr rfl fun j _ ↦ by
                dsimp [v', g]; split_ifs <;> simp
          _ = ∑ x ∈ s', g x := Finset.sum_coe_sort s' g
          _ = ∑ x ∈ s, g x := (Finset.sum_subset hss' fun x _ hxs ↦ by
                dsimp [g]; simp [hxs]).symm
          _ = ∑ j : s, g j.1 := (Finset.sum_coe_sort s g).symm
          _ = ∑ j : s, ‖v j‖ ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
                dsimp [g]; simp [j.2]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hv'_sum : ∑ k : s', v'.ofLp k • b k.1 = ∑ k : s, v.ofLp k • b k.1 := by
      let g : w → H := fun x ↦ if hx : x ∈ s then v.ofLp ⟨x, hx⟩ • b x else 0
      calc ∑ k : s', v'.ofLp k • b k.1
          = ∑ k : s', g k.1 := Finset.sum_congr rfl fun k _ ↦ by
              dsimp [v', g]; split_ifs <;> simp
        _ = ∑ x ∈ s', g x := Finset.sum_coe_sort s' g
        _ = ∑ x ∈ s, g x := (Finset.sum_subset hss' fun x _ hxs ↦ by
              dsimp [g]; simp [hxs]).symm
        _ = ∑ k : s, g k.1 := (Finset.sum_coe_sort s g).symm
        _ = ∑ k : s, v.ofLp k • b k.1 := Finset.sum_congr rfl fun k _ ↦ by
              dsimp [g]; simp [k.2]
    have hnorm_apply : ‖(compMat b s A).toEuclideanLin v‖ ≤
        ‖(compMat b s' A).toEuclideanLin v'‖ := by
      have hsq : ‖(compMat b s A).toEuclideanLin v‖ ^ 2 ≤
          ‖(compMat b s' A).toEuclideanLin v'‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp_rw [htoEuc s v, htoEuc s' v', hv'_sum]
        let g : w → ℝ := fun x ↦ ‖⟪b x, A (∑ k : s, v.ofLp k • b k.1)⟫_ℝ‖ ^ 2
        rw [Finset.sum_coe_sort s g, Finset.sum_coe_sort s' g]
        exact Finset.sum_le_sum_of_subset_of_nonneg hss' (fun _ _ _ ↦ sq_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    calc ‖(compMat b s A).toEuclideanLin v‖
        ≤ ‖(compMat b s' A).toEuclideanLin v'‖ := hnorm_apply
      _ ≤ ‖compMat b s' A‖ * ‖v'‖ := hle_op s' v'
      _ = ‖compMat b s' A‖ * ‖v‖ := by rw [hv'_norm]
  have hquad : ∀ u : s → ℝ, star u ⬝ᵥ (compMat b s A) *ᵥ u =
      ⟪∑ j : s, u j • b j.1, A (∑ k : s, u k • b k.1)⟫_ℝ := fun u ↦ by
    rw [map_sum, sum_inner]
    simp only [dotProduct, Pi.star_apply, star_trivial, Matrix.mulVec, compMat, map_smul,
      inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hsq_le : IsSelfAdjoint A → ∀ u : s → ℝ,
      star u ⬝ᵥ (compMat b s A ^ 2) *ᵥ u ≤ ‖A (∑ k : s, u k • b k.1)‖ ^ 2 := fun hAs u ↦ by
    have hsym : (compMat b s A).IsSymm := by
      ext j k; simp only [Matrix.transpose_apply, compMat]
      rw [← adjoint_inner_left, hAs.adjoint_eq, real_inner_comm]
    have hdot_eq : star u ⬝ᵥ (compMat b s A ^ 2) *ᵥ u =
        ‖(compMat b s A).toEuclideanLin (WithLp.toLp 2 u)‖ ^ 2 := by
      rw [sq, ← Matrix.mulVec_mulVec, EuclideanSpace.norm_sq_eq]
      have h2 : ∀ k : s, ((compMat b s A).toEuclideanLin (WithLp.toLp 2 u)) k =
          (compMat b s A *ᵥ u) k := fun k ↦ by
        rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply]
        rfl
      simp_rw [h2, Real.norm_eq_abs, sq_abs]
      simp only [dotProduct, Pi.star_apply, star_trivial]
      have h1 : ∀ j : s, (compMat b s A *ᵥ (compMat b s A *ᵥ u)) j =
          ∑ k : s, compMat b s A k j * (compMat b s A *ᵥ u) k := fun j ↦ by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hjk : compMat b s A j k = compMat b s A k j := Matrix.IsSymm.apply hsym k j
        rw [hjk]
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, sq]
      congr 1
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hdot_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (htoEuc_norm_le s (WithLp.toLp 2 u)) 2
  exact ⟨hnorm_le, hmono, hquad, hsq_le⟩

private lemma exists_compMat_gt_of_lt_opNorm {w : Type*} [DecidableEq w] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis w ℝ H) (F : ℕ → Finset w) (hF_mono : Monotone F)
    (hF_cov : ∀ i : w, ∃ k : ℕ, i ∈ F k) (A : H →L[ℝ] H) {t : ℝ} (ht : t < ‖A‖) :
    ∃ k : ℕ, t < ‖compMat b (F k) A‖ := by
  by_cases ht0 : 0 ≤ t
  · have ht_lt_ex : ∃ x : H, t * ‖x‖ < ‖A x‖ := by
      by_contra hnot
      push Not at hnot
      exact absurd (opNorm_le_bound A ht0 hnot) (not_le_of_gt ht)
    obtain ⟨x, hx⟩ := ht_lt_ex
    have hF_top : Tendsto F atTop atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun s ↦ ?_
      induction s using Finset.induction_on with
      | empty => exact ⟨0, fun _ _ ↦ Finset.empty_subset _⟩
      | @insert a s' _ ih =>
        obtain ⟨k₁, hk₁⟩ := ih
        obtain ⟨k₂, hk₂⟩ := hF_cov a
        refine ⟨max k₁ k₂, fun k hk ↦ Finset.insert_subset ?_ ?_⟩
        · exact hF_mono (le_trans (le_max_right k₁ k₂) hk) hk₂
        · exact hk₁ k (le_trans (le_max_left k₁ k₂) hk)
    let P : ℕ → H → H := fun k y ↦ ∑ j ∈ F k, ⟪b j, y⟫_ℝ • b j
    have hP_tendsto : ∀ y : H, Tendsto (fun k ↦ P k y) atTop (𝓝 y) := fun y ↦ by
      have hsum : HasSum (fun j : w ↦ ⟪b j, y⟫_ℝ • b j) y := by
        simpa only [HilbertBasis.repr_apply_apply] using b.hasSum_repr y
      exact hsum.comp hF_top
    have hP_norm_sq : ∀ k y, ‖P k y‖ ^ 2 = ∑ j ∈ F k, ⟪b j, y⟫_ℝ ^ 2 := fun k y ↦ by
      have hton : Orthonormal ℝ (fun j : F k ↦ b j.1) :=
        b.orthonormal.comp Subtype.val Subtype.val_injective
      dsimp [P]
      rw [← Finset.sum_coe_sort (F k) (fun j ↦ ⟪b j, y⟫_ℝ • b j),
        ← real_inner_self_eq_norm_sq, sum_inner, ← Finset.sum_coe_sort (F k)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hton.1 j]
        ring
      · intro l _ hlj
        rw [real_inner_smul_left, real_inner_smul_right, hton.2 hlj.symm, mul_zero, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hP_norm_le : ∀ k y, ‖P k y‖ ≤ ‖y‖ := fun k y ↦ by
      have hton : Orthonormal ℝ (fun j : F k ↦ b j.1) :=
        b.orthonormal.comp Subtype.val Subtype.val_injective
      have hsq : ‖P k y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [hP_norm_sq k y, ← Finset.sum_coe_sort (F k)]
        simpa only [Real.norm_eq_abs, sq_abs] using hton.sum_inner_products_le y
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hP_sub : ∀ k y₁ y₂, P k (y₁ - y₂) = P k y₁ - P k y₂ := fun k y₁ y₂ ↦ by
      simp only [P, inner_sub_right, sub_smul, Finset.sum_sub_distrib]
    have hPAP_tendsto : Tendsto (fun k ↦ P k (A (P k x))) atTop (𝓝 (A x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun k ↦ ‖A‖ * ‖P k x - x‖ + ‖P k (A x) - A x‖)
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
      · calc ‖P k (A (P k x)) - A x‖
            = ‖P k (A (P k x) - A x) + (P k (A x) - A x)‖ := by
                congr 1; rw [hP_sub]; abel
          _ ≤ ‖P k (A (P k x) - A x)‖ + ‖P k (A x) - A x‖ := norm_add_le _ _
          _ ≤ ‖A (P k x) - A x‖ + ‖P k (A x) - A x‖ := by gcongr; exact hP_norm_le k _
          _ ≤ ‖A‖ * ‖P k x - x‖ + ‖P k (A x) - A x‖ := by
              rw [← map_sub]; gcongr; exact le_opNorm A _
      · have h1 : Tendsto (fun k ↦ ‖P k x - x‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp (hP_tendsto x)
        have h2 : Tendsto (fun k ↦ ‖P k (A x) - A x‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp (hP_tendsto (A x))
        simpa only [mul_zero, add_zero] using (h1.const_mul ‖A‖).add h2
    have hdiff_tendsto : Tendsto (fun k ↦ ‖P k (A (P k x))‖ - t * ‖P k x‖) atTop
        (𝓝 (‖A x‖ - t * ‖x‖)) :=
      hPAP_tendsto.norm.sub ((hP_tendsto x).norm.const_mul t)
    have hev : ∀ᶠ k in atTop, 0 < ‖P k (A (P k x))‖ - t * ‖P k x‖ :=
      hdiff_tendsto.eventually (Ioi_mem_nhds (sub_pos.mpr hx))
    obtain ⟨k, hk⟩ := hev.exists
    refine ⟨k, ?_⟩
    let v : EuclideanSpace ℝ (F k) := WithLp.toLp 2 fun j : F k ↦ ⟪b j.1, x⟫_ℝ
    have hv_norm : ‖v‖ = ‖P k x‖ := by
      have hsq : ‖v‖ ^ 2 = ‖P k x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, hP_norm_sq k x, ← Finset.sum_coe_sort (F k)]
        simp only [v, Real.norm_eq_abs, sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hAv_norm : ‖(compMat b (F k) A).toEuclideanLin v‖ = ‖P k (A (P k x))‖ := by
      have hsq : ‖(compMat b (F k) A).toEuclideanLin v‖ ^ 2 = ‖P k (A (P k x))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, hP_norm_sq k (A (P k x)), ← Finset.sum_coe_sort (F k)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hent : ((compMat b (F k) A).toEuclideanLin v) j = ⟪b j.1, A (P k x)⟫_ℝ := by
          rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply]
          simp only [compMat, v, P, ← Finset.sum_coe_sort (F k), map_sum, map_smul, inner_sum,
            real_inner_smul_right]
          refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
        rw [hent, Real.norm_eq_abs, sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hle_op : ‖(compMat b (F k) A).toEuclideanLin v‖ ≤ ‖compMat b (F k) A‖ * ‖v‖ := by
      let L : EuclideanSpace ℝ (F k) →L[ℝ] EuclideanSpace ℝ (F k) :=
        ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := F k) (n := F k)).trans
          LinearMap.toContinuousLinearMap) (compMat b (F k) A)
      rw [Matrix.l2_opNorm_def]
      exact L.le_opNorm v
    have h1 : ‖P k (A (P k x))‖ ≤ ‖compMat b (F k) A‖ * ‖P k x‖ := by
      rw [← hAv_norm, ← hv_norm]; exact hle_op
    have hv_lt : t * ‖v‖ < ‖compMat b (F k) A‖ * ‖v‖ := by
      rw [hv_norm]; linarith
    have hv_pos : 0 < ‖v‖ := by
      by_contra h0
      have hv0 : ‖v‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg v)
      rw [hv0, mul_zero, mul_zero] at hv_lt
      exact lt_irrefl 0 hv_lt
    exact lt_of_mul_lt_mul_right hv_lt hv_pos.le
  · exact ⟨0, lt_of_lt_of_le (not_le.mp ht0) (norm_nonneg _)⟩

private lemma countable_of_orthonormal {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] {v : ι → E}
    (hv : Orthonormal ℝ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (1 / 2))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun _ ↦ Metric.isOpen_ball)
    (fun i ↦ Metric.nonempty_ball.mpr (by norm_num))
  rw [dist_eq_norm]
  have hsq : ‖v i - v j‖ ^ 2 = 2 := by rw [norm_sub_sq_real, hv.1 i, hv.1 j, hv.2 hij]; norm_num
  have h1 : (1 : ℝ) ≤ ‖v i - v j‖ := by nlinarith [norm_nonneg (v i - v j)]
  linarith

/-- **Symmetric normalized empirical covariance concentration**: in the regime
`M * log(64 N(λ) / δ) / n ≤ 1 / 10` (for `0 < λ ≤ ‖T_p‖` and `0 < δ ≤ 1`),
`P(‖(T_p + λ I)^{-1/2} (T_p - T_{X_p}) (T_p + λ I)^{-1/2}‖ > 1 / 2) ≤ δ / 4`. -/
theorem normalized_empCovOp_quad_concentration {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [RKHS ℝ H X ℝ]
    {p : Measure X} [IsProbabilityMeasure p]
    (hTp : (popCovOp H p).IsPositive) {κ₀ lam δ : ℝ}
    (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1))
    {n : ℕ} (hn : 0 < n) (hlam : 0 < lam) (hlam_T : lam ≤ ‖popCovOp H p‖)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hreg : supChristoffelFun H p hTp hlam *
      Real.log (64 * ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam / δ) / (n : ℝ) ≤
      1 / 10) :
    let T := popCovOp H p
    let W := (T + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))
    (Measure.pi (fun _ : Fin n ↦ p)).real
      {x : Fin n → X | (1 / 2 : ℝ) < ‖W ∘L (T - empCovOp H x) ∘L W‖} ≤ δ / 4 := by
  intro T W
  classical
  set R_lam := (ContinuousLinearMap.posAddSmulEquiv T hTp hlam).symm.toContinuousLinearMap
  set Q := T.comp R_lam
  set M := supChristoffelFun H p hTp hlam
  set effDim := ContinuousLinearMap.effectiveDim T hTp hlam
  set ψ : X → H := fun y ↦ W (RKHS.kerFun H y 1)
  set P : X → H →L[ℝ] H := fun y ↦ (innerSL ℝ (ψ y)).smulRight (ψ y)
  set Fop : X → H →L[ℝ] H := fun y ↦ P y - Q
  set π : Measure (Fin n → X) := Measure.pi (fun _ : Fin n ↦ p)
  obtain ⟨hQ_factor, ⟨hQ_ge, hQ_le_one⟩, hQ_tr, ⟨heff_ge, heff_le_M⟩, ⟨hQ_int, hP_int⟩⟩ :=
    normalized_popCovOp_props hTp hκ hker_meas hlam hlam_T
  have hQ_pos : Q.IsPositive := ContinuousLinearMap.isPositive_comp_posAddSmulEquiv_symm T hTp hlam
  have hM_pos : 0 < M := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨w, b_hb, -⟩ := exists_hilbertBasis ℝ H
  have : Countable w := countable_of_orthonormal b_hb.orthonormal
  have hw_ne : Nonempty w := by
    by_contra hnot
    rw [not_nonempty_iff] at hnot
    have hH0 : ∀ x : H, x = 0 := fun x ↦ by
      have h0 : b_hb.repr x = 0 := by ext i; exact isEmptyElim i
      exact b_hb.repr.injective (h0.trans (map_zero _).symm)
    have hQ0 : Q = 0 := ContinuousLinearMap.ext fun x ↦ hH0 (Q x)
    change 1 / 2 ≤ ‖Q‖ at hQ_ge
    rw [hQ0, norm_zero] at hQ_ge; linarith
  obtain ⟨g_enum, hg_surj⟩ := exists_surjective_nat w
  let F : ℕ → Finset w := fun k ↦ (Finset.range (k + 1)).image g_enum
  have hF_mono : Monotone F := fun k₁ k₂ hk ↦
    Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hk 1))
  have hF_cov : ∀ i : w, ∃ k : ℕ, i ∈ F k := fun i ↦ by
    obtain ⟨k, rfl⟩ := hg_surj i
    exact ⟨k, Finset.mem_image_of_mem g_enum (Finset.mem_range.mpr (Nat.lt_succ_self k))⟩
  obtain ⟨k₀, hk₀⟩ := exists_compMat_gt_of_lt_opNorm b_hb F hF_mono hF_cov Q
    (show (1 / 4 : ℝ) < ‖Q‖ by linarith)
  have hψ_sq : ∀ y : X, ‖ψ y‖ ^ 2 ≤ M := fun y ↦ by
    rw [← christoffelFun_eq_norm_rpow_sq H p hTp hlam y]
    exact christoffelFun_le_supChristoffelFun p hTp hlam hκ y
  have hP_sa : ∀ y : X, IsSelfAdjoint (P y) := fun y ↦
    isSelfAdjoint_iff_isSymmetric.mpr fun u v ↦ by
      simp only [ContinuousLinearMap.coe_coe, P, smulRight_apply, innerSL_apply_apply,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm u (ψ y)]
      ring
  have hF_sa : ∀ y : X, IsSelfAdjoint (Fop y) := fun y ↦ (hP_sa y).sub hQ_pos.isSelfAdjoint
  have hQ_le_eff : ‖Q‖ ≤ effDim := by
    have hky : (Q.kyFanGauge 1 : ℝ≥0∞) ≤ Q.nuclearENorm := Q.kyFanGauge_le_nuclearENorm 1
    rw [ContinuousLinearMap.kyFanGauge_one] at hky
    simpa [effDim, ContinuousLinearMap.effectiveDim_def, Q, R_lam] using
      ENNReal.toReal_mono hQ_tr.ne hky
  have hF_norm : ∀ y : X, ‖Fop y‖ ≤ M := fun y ↦ by
    refine opNorm_le_of_isSelfAdjoint_abs_inner_le (hF_sa y) hM_pos.le fun u ↦ ?_
    have hP_nn : 0 ≤ ⟪u, P y u⟫_ℝ := by
      simp only [P, smulRight_apply, innerSL_apply_apply, real_inner_smul_right,
        real_inner_comm u (ψ y)]
      exact mul_self_nonneg _
    have hP_le : ⟪u, P y u⟫_ℝ ≤ M * ‖u‖ ^ 2 := by
      have h1 : ⟪u, P y u⟫_ℝ = ⟪ψ y, u⟫_ℝ ^ 2 := by
        simp only [P, smulRight_apply, innerSL_apply_apply, real_inner_smul_right,
          real_inner_comm u (ψ y), sq]
      rw [h1, ← sq_abs]
      calc |⟪ψ y, u⟫_ℝ| ^ 2 ≤ (‖ψ y‖ * ‖u‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        _ = ‖ψ y‖ ^ 2 * ‖u‖ ^ 2 := by ring
        _ ≤ M * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right (hψ_sq y) (sq_nonneg _)
    have hQ_nn : 0 ≤ ⟪u, Q u⟫_ℝ := by
      simpa [real_inner_comm] using hQ_pos.inner_nonneg_left u
    have hQ_le : ⟪u, Q u⟫_ℝ ≤ M * ‖u‖ ^ 2 := by
      have h1 : ⟪u, Q u⟫_ℝ ≤ ‖u‖ * ‖Q u‖ := le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
      have h2 : ‖Q u‖ ≤ ‖Q‖ * ‖u‖ := le_opNorm Q u
      have hQM : ‖Q‖ ≤ M := hQ_le_eff.trans heff_le_M
      calc ⟪u, Q u⟫_ℝ ≤ ‖u‖ * (‖Q‖ * ‖u‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg u))
        _ = ‖Q‖ * ‖u‖ ^ 2 := by ring
        _ ≤ M * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hQM (sq_nonneg _)
    have hsub : ⟪u, Fop y u⟫_ℝ = ⟪u, P y u⟫_ℝ - ⟪u, Q u⟫_ℝ := by simp [Fop, inner_sub_right]
    rw [hsub, abs_le]; constructor <;> linarith
  have hP_sm : StronglyMeasurable P :=
    continuous_smulRight_self.comp_stronglyMeasurable
      (W.continuous.measurable.comp hker_meas).stronglyMeasurable
  have hvar_scalar : ∀ h : H, ∫ y, ‖Fop y h‖ ^ 2 ∂p ≤ M * ⟪h, Q h⟫_ℝ := fun h ↦ by
    have hsq_eq : ∀ y, ‖Fop y h‖ ^ 2 = ‖P y h‖ ^ 2 - 2 * ⟪P y h, Q h⟫_ℝ + ‖Q h‖ ^ 2 := fun y ↦ by
      change ‖P y h - Q h‖ ^ 2 = _; exact norm_sub_sq_real (P y h) (Q h)
    have hPh_sm : StronglyMeasurable (fun y ↦ P y h) :=
      (ContinuousLinearMap.apply ℝ H h).continuous.comp_stronglyMeasurable hP_sm
    have hP_norm_le : ∀ y, ‖P y h‖ ≤ M * ‖h‖ := fun y ↦ by
      simp only [P, smulRight_apply, innerSL_apply_apply, norm_smul, Real.norm_eq_abs]
      calc |⟪ψ y, h⟫_ℝ| * ‖ψ y‖ ≤ (‖ψ y‖ * ‖h‖) * ‖ψ y‖ :=
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
        _ = ‖ψ y‖ ^ 2 * ‖h‖ := by ring
        _ ≤ M * ‖h‖ := mul_le_mul_of_nonneg_right (hψ_sq y) (norm_nonneg h)
    have hPh_sq_int : Integrable (fun y ↦ ‖P y h‖ ^ 2) p :=
      Integrable.of_bound ((continuous_norm.pow 2).comp_stronglyMeasurable
        hPh_sm).aestronglyMeasurable ((M * ‖h‖) ^ 2)
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hP_norm_le y) 2)
    have hPh_inn_int : Integrable (fun y ↦ ⟪P y h, Q h⟫_ℝ) p :=
      ((innerSL ℝ (Q h)).comp (ContinuousLinearMap.apply ℝ H h)).integrable_comp hP_int
        |>.congr (Eventually.of_forall fun y ↦ by
          dsimp only [comp_apply, innerSL_apply_apply, apply_apply]
          exact real_inner_comm (P y h) (Q h))
    have hint_cross : ∫ y, ⟪P y h, Q h⟫_ℝ ∂p = ‖Q h‖ ^ 2 := by
      let Lq : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ (Q h)).comp (ContinuousLinearMap.apply ℝ H h)
      calc ∫ y, ⟪P y h, Q h⟫_ℝ ∂p = ∫ y, Lq (P y) ∂p :=
            integral_congr_ae (Eventually.of_forall fun y ↦ by
              dsimp only [Lq, comp_apply, innerSL_apply_apply, apply_apply]
              exact real_inner_comm (Q h) (P y h))
        _ = Lq (∫ y, P y ∂p) := Lq.integral_comp_comm hP_int
        _ = ⟪Q h, Q h⟫_ℝ := by rw [← hQ_int]; rfl
        _ = ‖Q h‖ ^ 2 := real_inner_self_eq_norm_sq (Q h)
    have hPh_le_M : ∀ y, ‖P y h‖ ^ 2 ≤ M * ⟪h, P y h⟫_ℝ := fun y ↦ by
      have h1 : ‖P y h‖ ^ 2 = (|⟪ψ y, h⟫_ℝ| * ‖ψ y‖) ^ 2 := by
        simp only [P, smulRight_apply, innerSL_apply_apply, norm_smul, Real.norm_eq_abs]
      have h2 : ⟪h, P y h⟫_ℝ = ⟪ψ y, h⟫_ℝ * ⟪ψ y, h⟫_ℝ := by
        simp only [P, smulRight_apply, innerSL_apply_apply, real_inner_smul_right]
        rw [real_inner_comm h (ψ y)]
      rw [h1, h2]
      calc (|⟪ψ y, h⟫_ℝ| * ‖ψ y‖) ^ 2 = ‖ψ y‖ ^ 2 * (⟪ψ y, h⟫_ℝ * ⟪ψ y, h⟫_ℝ) := by
            rw [mul_pow, sq_abs, sq]; ring
        _ ≤ M * (⟪ψ y, h⟫_ℝ * ⟪ψ y, h⟫_ℝ) :=
            mul_le_mul_of_nonneg_right (hψ_sq y) (mul_self_nonneg _)
    let ev : (H →L[ℝ] H) →L[ℝ] ℝ := (innerSL ℝ h).comp (ContinuousLinearMap.apply ℝ H h)
    have hint_P_quad : ∫ y, ⟪h, P y h⟫_ℝ ∂p = ⟪h, Q h⟫_ℝ := by
      calc ∫ y, ⟪h, P y h⟫_ℝ ∂p = ev (∫ y, P y ∂p) := ev.integral_comp_comm hP_int
        _ = ⟪h, Q h⟫_ℝ := by rw [← hQ_int]; rfl
    have hsub_int : Integrable (fun y ↦ ‖P y h‖ ^ 2 - 2 * ⟪P y h, Q h⟫_ℝ) p :=
      hPh_sq_int.sub (hPh_inn_int.const_mul 2)
    calc ∫ y, ‖Fop y h‖ ^ 2 ∂p
        = ∫ y, (‖P y h‖ ^ 2 - 2 * ⟪P y h, Q h⟫_ℝ + ‖Q h‖ ^ 2) ∂p :=
          integral_congr_ae (Eventually.of_forall hsq_eq)
      _ = (∫ y, ‖P y h‖ ^ 2 ∂p) - 2 * (∫ y, ⟪P y h, Q h⟫_ℝ ∂p) + ‖Q h‖ ^ 2 := by
          rw [integral_add hsub_int (integrable_const _),
            integral_sub hPh_sq_int (hPh_inn_int.const_mul 2), integral_const_mul,
            integral_const, probReal_univ, one_smul]
      _ = (∫ y, ‖P y h‖ ^ 2 ∂p) - ‖Q h‖ ^ 2 := by rw [hint_cross]; ring
      _ ≤ ∫ y, ‖P y h‖ ^ 2 ∂p := by linarith [sq_nonneg ‖Q h‖]
      _ ≤ ∫ y, M * ⟪h, P y h⟫_ℝ ∂p :=
          integral_mono hPh_sq_int ((ev.integrable_comp hP_int).const_mul M) hPh_le_M
      _ = M * ⟪h, Q h⟫_ℝ := by rw [integral_const_mul, hint_P_quad]
  have hP_eq : ∀ y : X, W ∘L (((RKHS.kerFun H y).comp (RKHS.eval H y)) ∘L W) = P y := fun y ↦ by
    have hW_sa : IsSelfAdjoint W := (CFC.rpow_nonneg (y := -(1 / 2 : ℝ))).isSelfAdjoint
    refine ContinuousLinearMap.ext fun u ↦ ?_
    simp only [comp_apply, RKHS.eval_apply, P, smulRight_apply, innerSL_apply_apply]
    have hev : (W u) y = ⟪ψ y, u⟫_ℝ := by
      calc (W u) y = ⟪RKHS.kerFun H y 1, W u⟫_ℝ := by
            rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
        _ = ⟪adjoint W (RKHS.kerFun H y 1), u⟫_ℝ := (adjoint_inner_left W _ _).symm
        _ = ⟪ψ y, u⟫_ℝ := by rw [hW_sa.adjoint_eq]
    have hker_sm : RKHS.kerFun H y ((W u) y) = ((W u) y) • RKHS.kerFun H y 1 := by
      have hsm := (RKHS.kerFun H y).map_smul ((W u) y) (1 : ℝ)
      simpa [smul_eq_mul, mul_one] using hsm
    rw [hker_sm, map_smul, hev]
  have hsum_Fop : ∀ x : Fin n → X,
      ∑ i : Fin n, Fop (x i) = -((n : ℝ) • (W ∘L (T - empCovOp H x) ∘L W)) := fun x ↦ by
    have hsum_P : (n : ℝ)⁻¹ • ∑ i : Fin n, P (x i) = W ∘L (empCovOp H x ∘L W) := by
      refine ContinuousLinearMap.ext fun u ↦ ?_
      rw [empCovOp_def, RKHS.empiricalCovOp_def]
      simp only [smul_apply, sum_apply, comp_apply, map_smul, map_sum, ← hP_eq]
    have havg : (n : ℝ)⁻¹ • ∑ i : Fin n, Fop (x i) = -(W ∘L (T - empCovOp H x) ∘L W) := by
      simp only [Fop, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul,
        hsum_P]
      dsimp only [Q]
      rw [hQ_factor]
      refine ContinuousLinearMap.ext fun u ↦ ?_
      simp only [sub_apply, neg_apply, comp_apply, map_sub]
      abel
    calc ∑ i : Fin n, Fop (x i) = (n : ℝ) • ((n : ℝ)⁻¹ • ∑ i : Fin n, Fop (x i)) := by
          rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
      _ = -((n : ℝ) • (W ∘L (T - empCovOp H x) ∘L W)) := by rw [havg, smul_neg]
  have hlevel : ∀ k : ℕ,
      π.real {x : Fin n → X | (1 / 2 : ℝ) <
        ‖compMat b_hb (F (k + k₀)) (W ∘L (T - empCovOp H x) ∘L W)‖} ≤ δ / 4 := fun k ↦ by
    set s := F (k + k₀)
    let Z0 : X → Matrix s s ℝ := fun y ↦ compMat b_hb s (Fop y)
    let Z : Fin n → (Fin n → X) → Matrix s s ℝ := fun i x ↦ Z0 (x i)
    have hZ0_meas : Measurable Z0 := by
      refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun l ↦ ?_
      have heq : (fun y : X ↦ Z0 y j l) =
          fun y ↦ ⟪b_hb j.1, ψ y⟫_ℝ * ⟪ψ y, b_hb l.1⟫_ℝ - ⟪b_hb j.1, Q (b_hb l.1)⟫_ℝ := by
        ext y
        simp only [Z0, compMat, Fop, sub_apply, P, smulRight_apply, innerSL_apply_apply,
          inner_sub_right, real_inner_smul_right, mul_comm]
      rw [heq]
      have hψ_meas : Measurable ψ := W.continuous.measurable.comp hker_meas
      exact (((continuous_const.inner continuous_id).measurable.comp hψ_meas).mul
        ((continuous_id.inner continuous_const).measurable.comp hψ_meas)).sub measurable_const
    have hZ_ind : iIndepFun Z π := ProbabilityTheory.iIndepFun_pi fun _ ↦ hZ0_meas.aemeasurable
    have hZ_meas : ∀ i : Fin n, AEMeasurable (Z i) π :=
      fun i ↦ (hZ0_meas.comp (measurable_pi_apply i)).aemeasurable
    have hZ0_symm : ∀ y, (Z0 y).IsSymm := fun y ↦ by
      ext j l; simp only [Matrix.transpose_apply, Z0, compMat]
      rw [← adjoint_inner_left, (hF_sa y).adjoint_eq, real_inner_comm]
    have hZ0_bdd : ∀ y, ‖Z0 y‖ ≤ M := fun y ↦
      (compMat_props b_hb s (Fop y)).1.trans (hF_norm y)
    have hZ0_int : Integrable Z0 p :=
      Integrable.of_bound hZ0_meas.aestronglyMeasurable M (Eventually.of_forall hZ0_bdd)
    have hZ0_sq_int : Integrable (fun y ↦ Z0 y ^ 2) p :=
      Integrable.of_bound ((continuous_pow 2).measurable.comp hZ0_meas).aestronglyMeasurable
        (M ^ 2) (Eventually.of_forall fun y ↦
          (norm_pow_le' (Z0 y) (by norm_num)).trans
            (pow_le_pow_left₀ (norm_nonneg _) (hZ0_bdd y) 2))
    have hZ0_mean : ∫ y, Z0 y ∂p = 0 := by
      ext j l
      let ejl : Matrix s s ℝ →L[ℝ] ℝ :=
        ({ toFun := fun B ↦ B j l
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : Matrix s s ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
      have h1 : (∫ y, Z0 y ∂p) j l = ∫ y, Z0 y j l ∂p :=
        (ejl.integral_comp_comm hZ0_int).symm
      rw [h1, Matrix.zero_apply]
      let Ljl : (H →L[ℝ] H) →L[ℝ] ℝ :=
        (innerSL ℝ (b_hb j.1)).comp (ContinuousLinearMap.apply ℝ H (b_hb l.1))
      have h2 : (fun y ↦ Z0 y j l) = fun y ↦ Ljl (P y) - Ljl Q := by
        ext y; simp [Z0, compMat, Fop, Ljl, inner_sub_right]
      rw [h2, integral_sub (Ljl.integrable_comp hP_int) (integrable_const _),
        Ljl.integral_comp_comm hP_int, ← hQ_int, integral_const, probReal_univ, one_smul, sub_self]
    have hZ_mean : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∫ x, Z i x ∂π = 0 := fun i _ ↦ by
      have hmp := (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ p) i).map_eq
      change ∫ x, Z0 (x i) ∂π = 0
      rw [← hZ0_mean, ← hmp, integral_map (measurable_pi_apply i).aemeasurable
        (by rw [hmp]; exact hZ0_meas.aestronglyMeasurable)]
    let Qs : Matrix s s ℝ := compMat b_hb s Q
    let Vk : Matrix s s ℝ := ((n : ℝ) * M) • Qs
    have hQs_psd : Qs.PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun u ↦ ?_⟩
      · ext j l; simp only [Matrix.conjTranspose_apply, star_trivial, Qs, compMat]
        rw [← adjoint_inner_left, hQ_pos.isSelfAdjoint.adjoint_eq, real_inner_comm]
      · rw [(compMat_props b_hb s Q).2.2.1 u]
        simpa [real_inner_comm] using hQ_pos.inner_nonneg_left (∑ j : s, u j • b_hb j.1)
    have hVk_psd : Vk.PosSemidef := hQs_psd.smul (by positivity)
    have hV_le_one : ∫ y, Z0 y ^ 2 ∂p ≤ M • Qs := by
      rw [Matrix.le_iff]
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun u ↦ ?_⟩
      · have hint_herm : (∫ y, Z0 y ^ 2 ∂p).IsHermitian := by
          ext j l
          let ejl : Matrix s s ℝ →L[ℝ] ℝ :=
            ({ toFun := fun B ↦ B j l
               map_add' := fun _ _ ↦ rfl
               map_smul' := fun _ _ ↦ rfl } : Matrix s s ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
          let elj : Matrix s s ℝ →L[ℝ] ℝ :=
            ({ toFun := fun B ↦ B l j
               map_add' := fun _ _ ↦ rfl
               map_smul' := fun _ _ ↦ rfl } : Matrix s s ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
          rw [Matrix.conjTranspose_apply, star_trivial]
          change elj (∫ y, Z0 y ^ 2 ∂p) = ejl (∫ y, Z0 y ^ 2 ∂p)
          rw [← elj.integral_comp_comm hZ0_sq_int, ← ejl.integral_comp_comm hZ0_sq_int]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          have hs : (Z0 y ^ 2).IsSymm := by
            rw [sq, Matrix.IsSymm, Matrix.transpose_mul, hZ0_symm y]
          exact congrFun (congrFun hs j) l
        exact (hQs_psd.smul hM_pos.le).isHermitian.sub hint_herm
      · let qf : Matrix s s ℝ →L[ℝ] ℝ :=
          ({ toFun := fun B ↦ star u ⬝ᵥ (B *ᵥ u)
             map_add' := fun B₁ B₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
             map_smul' := fun r B ↦ by
               rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] } :
            Matrix s s ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
        have hqf_int : qf (∫ y, Z0 y ^ 2 ∂p) = ∫ y, star u ⬝ᵥ (Z0 y ^ 2) *ᵥ u ∂p :=
          (qf.integral_comp_comm hZ0_sq_int).symm
        have hF_sq_int : Integrable (fun y ↦ ‖Fop y (∑ j : s, u j • b_hb j.1)‖ ^ 2) p := by
          let h_vec : H := ∑ j : s, u j • b_hb j.1
          have hFh_sm : StronglyMeasurable (fun y ↦ Fop y h_vec) :=
            (ContinuousLinearMap.apply ℝ H h_vec).continuous.comp_stronglyMeasurable
              (hP_sm.sub stronglyMeasurable_const)
          exact Integrable.of_bound ((continuous_norm.pow 2).comp_stronglyMeasurable
            hFh_sm).aestronglyMeasurable ((M * ‖h_vec‖) ^ 2)
            (Eventually.of_forall fun y ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (norm_nonneg _)
                ((le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hF_norm y) (norm_nonneg _))) 2)
        have hsub : star u ⬝ᵥ (M • Qs - ∫ y, Z0 y ^ 2 ∂p) *ᵥ u =
            M * (star u ⬝ᵥ Qs *ᵥ u) - qf (∫ y, Z0 y ^ 2 ∂p) := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
          rfl
        rw [hsub, hqf_int, (compMat_props b_hb s Q).2.2.1 u, sub_nonneg]
        calc ∫ y, star u ⬝ᵥ (Z0 y ^ 2) *ᵥ u ∂p
            ≤ ∫ y, ‖Fop y (∑ j : s, u j • b_hb j.1)‖ ^ 2 ∂p :=
              integral_mono (qf.integrable_comp hZ0_sq_int) hF_sq_int
                fun y ↦ (compMat_props b_hb s (Fop y)).2.2.2 (hF_sa y) u
          _ ≤ M * ⟪∑ j : s, u j • b_hb j.1, Q (∑ j : s, u j • b_hb j.1)⟫_ℝ :=
              hvar_scalar (∑ j : s, u j • b_hb j.1)
    have hV_le : ∑ i : Fin n, ∫ x, Z i x ^ 2 ∂π ≤ Vk := by
      have hterm : ∀ i : Fin n, ∫ x, Z i x ^ 2 ∂π ≤ M • Qs := fun i ↦ by
        have hmp := (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ p) i).map_eq
        have heq : ∫ x, Z i x ^ 2 ∂π = ∫ y, Z0 y ^ 2 ∂p := by
          change ∫ x, Z0 (x i) ^ 2 ∂π = _
          rw [← hmp, integral_map (measurable_pi_apply i).aemeasurable
            (by rw [hmp]; exact ((continuous_pow 2).measurable.comp hZ0_meas).aestronglyMeasurable)]
        rw [heq]; exact hV_le_one
      calc ∑ i : Fin n, ∫ x, Z i x ^ 2 ∂π
          ≤ ∑ _ : Fin n, (M • Qs) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = Vk := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Vk]
    have hQs_ge : 1 / 4 ≤ ‖Qs‖ :=
      hk₀.le.trans ((compMat_props b_hb (F k₀) Q).2.1 s (hF_mono (Nat.le_add_left k₀ k)))
    have hQs_le_one : ‖Qs‖ ≤ 1 := (compMat_props b_hb s Q).1.trans hQ_le_one
    have hVk_norm_le : ‖Vk‖ ≤ (n : ℝ) * M := by
      dsimp [Vk]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hQs_le_one
    have hQs_trace_le : Qs.trace ≤ effDim := by
      let e : s ≃ Fin s.card := s.equivFin
      let v : Fin s.card → H := fun j ↦ b_hb (e.symm j).1
      have hv : Orthonormal ℝ v :=
        b_hb.orthonormal.comp (fun j ↦ (e.symm j).1) (Subtype.val_injective.comp e.symm.injective)
      have htr_eq : Qs.trace = ∑ j : Fin s.card, ⟪v j, Q (v j)⟫_ℝ := by
        simp only [Matrix.trace, Matrix.diag_apply, Qs, compMat]
        exact (e.symm.sum_comp (fun j : s ↦ ⟪b_hb j.1, Q (b_hb j.1)⟫_ℝ)).symm
      have hky_le : ∑ j : Fin s.card, ⟪v j, Q (v j)⟫_ℝ ≤ (Q.kyFanGauge s.card : ℝ) := by
        simpa only [RCLike.re_to_real] using
          (ContinuousLinearMap.IsPositive.kyFanGauge_le_iff hQ_pos
            (c := (Q.kyFanGauge s.card : ℝ))).mp le_rfl s.card le_rfl v hv
      have hky_eff : (Q.kyFanGauge s.card : ℝ) ≤ effDim := by
        have h1 : (Q.kyFanGauge s.card : ℝ≥0∞) ≤ Q.nuclearENorm :=
          Q.kyFanGauge_le_nuclearENorm s.card
        have h2 := ENNReal.toReal_mono hQ_tr.ne h1
        simpa [effDim, ContinuousLinearMap.effectiveDim_def, Q, R_lam] using h2
      rw [htr_eq]; exact hky_le.trans hky_eff
    have hVk_idim_le : Vk.intrinsicDim ≤ 4 * effDim := by
      rw [show Vk = ((n : ℝ) * M) • Qs from rfl,
        Matrix.intrinsicDim_smul_of_pos Qs (by positivity), Matrix.intrinsicDim_def]
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hbern := Matrix.intrinsic_matrix_bernstein_norm hZ_ind hZ_meas (s_idx := Finset.univ)
      hM_pos.le (fun i _ ↦ Eventually.of_forall fun x ↦ hZ0_symm (x i)) hZ_mean
      (fun i _ ↦ Eventually.of_forall fun x ↦ hZ0_bdd (x i)) hVk_psd hV_le
      (s := (n : ℝ) / 2) (by positivity) (Or.inl (by positivity))
    have hsub_ev : {x : Fin n → X | (1 / 2 : ℝ) <
        ‖compMat b_hb s (W ∘L (T - empCovOp H x) ∘L W)‖} ⊆
        {x : Fin n → X | (n : ℝ) / 2 ≤ ‖∑ i : Fin n, Z i x‖} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have hsum_eq : ∑ i : Fin n, Z i x =
          -((n : ℝ) • compMat b_hb s (W ∘L (T - empCovOp H x) ∘L W)) := by
        ext j l
        simp only [Matrix.sum_apply, Z, Z0, compMat, Matrix.neg_apply, Matrix.smul_apply,
          smul_eq_mul]
        have h1 : ∑ i : Fin n, ⟪b_hb j.1, Fop (x i) (b_hb l.1)⟫_ℝ =
            ⟪b_hb j.1, (∑ i : Fin n, Fop (x i)) (b_hb l.1)⟫_ℝ := by
          rw [sum_apply, inner_sum]
        rw [h1, hsum_Fop x, neg_apply, smul_apply, inner_neg_right, real_inner_smul_right]
      rw [hsum_eq, norm_neg, norm_smul, Real.norm_of_nonneg hn_pos.le]
      nlinarith
    have hexp_le : -(((n : ℝ) / 2) ^ 2 / 2) / (‖Vk‖ + M * ((n : ℝ) / 2) / 3) ≤
        -Real.log (64 * effDim / δ) := by
      have hden_pos : 0 < ‖Vk‖ + M * ((n : ℝ) / 2) / 3 := by
        have : 0 ≤ ‖Vk‖ := norm_nonneg Vk; positivity
      have hden_le : ‖Vk‖ + M * ((n : ℝ) / 2) / 3 ≤ (7 / 6 : ℝ) * ((n : ℝ) * M) := by linarith
      have hstep1 : -(((n : ℝ) / 2) ^ 2 / 2) / (‖Vk‖ + M * ((n : ℝ) / 2) / 3) ≤
          -(3 / 28 : ℝ) * ((n : ℝ) / M) := by
        rw [div_le_iff₀ hden_pos]
        have h1 : -(3 / 28 : ℝ) * ((n : ℝ) / M) * ((7 / 6 : ℝ) * ((n : ℝ) * M)) =
            -(((n : ℝ) / 2) ^ 2 / 2) := by field_simp [hM_pos.ne']; ring
        have hnonpos : -(3 / 28 : ℝ) * ((n : ℝ) / M) ≤ 0 := by
          have : 0 ≤ (3 / 28 : ℝ) * ((n : ℝ) / M) := by positivity
          linarith
        have h2 : -(3 / 28 : ℝ) * ((n : ℝ) / M) * ((7 / 6 : ℝ) * ((n : ℝ) * M)) ≤
            -(3 / 28 : ℝ) * ((n : ℝ) / M) * (‖Vk‖ + M * ((n : ℝ) / 2) / 3) :=
          mul_le_mul_of_nonpos_left hden_le hnonpos
        linarith
      have hβ_pos : 0 < Real.log (64 * effDim / δ) :=
        Real.log_pos (by rw [one_lt_div hδ₀]; linarith)
      have h10 : 10 * Real.log (64 * effDim / δ) ≤ (n : ℝ) / M := by
        rw [le_div_iff₀ hM_pos]
        have h1 : M * Real.log (64 * effDim / δ) ≤ (1 / 10 : ℝ) * (n : ℝ) :=
          (div_le_iff₀ hn_pos).mp hreg
        linarith
      nlinarith
    calc π.real {x : Fin n → X | (1 / 2 : ℝ) <
            ‖compMat b_hb s (W ∘L (T - empCovOp H x) ∘L W)‖}
        ≤ π.real {x : Fin n → X | (n : ℝ) / 2 ≤ ‖∑ i : Fin n, Z i x‖} :=
          measureReal_mono hsub_ev
      _ ≤ 4 * Vk.intrinsicDim *
            Real.exp (-(((n : ℝ) / 2) ^ 2 / 2) / (‖Vk‖ + M * ((n : ℝ) / 2) / 3)) := hbern
      _ ≤ 4 * (4 * effDim) * Real.exp (-Real.log (64 * effDim / δ)) := by
          gcongr
      _ = 16 * effDim * (64 * effDim / δ)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; ring
      _ = δ / 4 := by field_simp [hδ₀.ne', (show 0 < effDim by linarith).ne']; ring
  let S : ℕ → Set (Fin n → X) := fun k ↦
    {x : Fin n → X | (1 / 2 : ℝ) < ‖compMat b_hb (F (k + k₀)) (W ∘L (T - empCovOp H x) ∘L W)‖}
  have hS_mono : Monotone S := fun k₁ k₂ hk x hx ↦
    lt_of_lt_of_le hx ((compMat_props b_hb (F (k₁ + k₀)) _).2.1 (F (k₂ + k₀))
      (hF_mono (Nat.add_le_add_right hk k₀)))
  have hS_union : {x : Fin n → X | (1 / 2 : ℝ) < ‖W ∘L (T - empCovOp H x) ∘L W‖} =
      ⋃ k : ℕ, S k := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := exists_compMat_gt_of_lt_opNorm b_hb F hF_mono hF_cov
        (W ∘L (T - empCovOp H x) ∘L W) hx
      exact ⟨k, lt_of_lt_of_le hk ((compMat_props b_hb (F k) _).2.1 (F (k + k₀))
        (hF_mono (Nat.le_add_right k k₀)))⟩
    · rintro ⟨k, hk⟩
      exact lt_of_lt_of_le hk (compMat_props b_hb (F (k + k₀)) _).1
  rw [hS_union, Measure.real, hS_mono.measure_iUnion]
  have hle_enn : (⨆ k : ℕ, π (S k)) ≤ ENNReal.ofReal (δ / 4) := by
    refine iSup_le fun k ↦ ?_
    have hk := hlevel k
    rw [Measure.real] at hk
    exact (ENNReal.ofReal_toReal (measure_ne_top π (S k))).symm.trans_le
      (ENNReal.ofReal_le_ofReal hk)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Deterministic resolvent-ratio bound: when `‖W ∘L (T_p - T_{X_p}) ∘L W‖ ≤ 1 / 2` and
`‖W ∘L (T_p - T_{X_p})‖ ≤ α`, `xiRatioOpNorm H p x hlam ≤ 1 + √2 * (α / √λ)`. -/
theorem xiRatioOpNorm_le_of_quad_half_and_weighted_diff {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] {n : ℕ} (p : Measure X) (hTp : (popCovOp H p).IsPositive)
    (x : Fin n → X) {lam α : ℝ} (hlam : 0 < lam)
    (hquad : ‖((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))) ∘L
        (popCovOp H p - empCovOp H x) ∘L
        ((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ)))‖ ≤ 1 / 2)
    (hα : ‖((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))) ∘L
        (popCovOp H p - empCovOp H x)‖ ≤ α) :
    xiRatioOpNorm H p x hlam ≤ 1 + Real.sqrt 2 * (α / Real.sqrt lam) := by
  set T := popCovOp H p
  set Tx := empCovOp H x
  set A := T + lam • (1 : H →L[ℝ] H)
  set B₀ := Tx + lam • (1 : H →L[ℝ] H)
  set W := A ^ (-(1 / 2 : ℝ))
  have hA_sp := isStrictlyPositive_add_smul_one (nonneg_iff_isPositive.mpr hTp) hlam
  have hB₀_sp := isStrictlyPositive_add_smul_one (nonneg_empCovOp H x) hlam
  have hW_sa : IsSelfAdjoint W := (CFC.rpow_nonneg (a := A) (y := -(1 / 2 : ℝ))).isSelfAdjoint
  have hAh_sa : IsSelfAdjoint (A ^ (1 / 2 : ℝ)) :=
    (CFC.rpow_nonneg (a := A) (y := (1 / 2 : ℝ))).isSelfAdjoint
  have hBnh_sa : IsSelfAdjoint (B₀ ^ (-(1 / 2 : ℝ))) :=
    (CFC.rpow_nonneg (a := B₀) (y := -(1 / 2 : ℝ))).isSelfAdjoint
  have hWAW : W ∘L (A ∘L W) = 1 := by
    change A ^ (-(1 / 2 : ℝ)) * (A * A ^ (-(1 / 2 : ℝ))) = 1
    conv_lhs => arg 2; arg 1; rw [← CFC.rpow_one A]
    rw [← mul_assoc, ← CFC.rpow_add hA_sp.isUnit, ← CFC.rpow_add hA_sp.isUnit,
      show -(1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ) = 0 by norm_num, CFC.rpow_zero A hA_sp.nonneg]
  have hBB : (B₀ ^ (-(1 / 2 : ℝ))) ∘L (B₀ ∘L (B₀ ^ (-(1 / 2 : ℝ)))) = 1 := by
    change B₀ ^ (-(1 / 2 : ℝ)) * (B₀ * B₀ ^ (-(1 / 2 : ℝ))) = 1
    conv_lhs => arg 2; arg 1; rw [← CFC.rpow_one B₀]
    rw [← mul_assoc, ← CFC.rpow_add hB₀_sp.isUnit, ← CFC.rpow_add hB₀_sp.isUnit,
      show -(1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ) = 0 by norm_num, CFC.rpow_zero B₀ hB₀_sp.nonneg]
  have hAB_norm : ‖(A ^ (1 / 2 : ℝ)) ∘L (B₀ ^ (-(1 / 2 : ℝ)))‖ ≤ Real.sqrt 2 := by
    refine opNorm_le_bound _ (Real.sqrt_nonneg 2) fun w ↦ ?_
    set u : H := (A ^ (1 / 2 : ℝ)) ((B₀ ^ (-(1 / 2 : ℝ))) w)
    have hWu : W u = (B₀ ^ (-(1 / 2 : ℝ))) w := rpow_neg_half_rpow_half_apply hTp hlam _
    have hdiff_op : W ∘L ((T - Tx) ∘L W) = 1 - W ∘L (B₀ ∘L W) := by
      have hAB_eq : T - Tx = A - B₀ := by dsimp [A, B₀]; abel
      rw [hAB_eq, sub_comp, comp_sub, hWAW]
    have hBw : ⟪u, (W ∘L (B₀ ∘L W)) u⟫_ℝ = ‖w‖ ^ 2 := by
      calc ⟪u, (W ∘L (B₀ ∘L W)) u⟫_ℝ
          = ⟪W u, B₀ (W u)⟫_ℝ := by
              rw [comp_apply, comp_apply, ← adjoint_inner_left, hW_sa.adjoint_eq]
        _ = ⟪(B₀ ^ (-(1 / 2 : ℝ))) w, B₀ ((B₀ ^ (-(1 / 2 : ℝ))) w)⟫_ℝ := by rw [hWu]
        _ = ⟪w, ((B₀ ^ (-(1 / 2 : ℝ))) ∘L (B₀ ∘L (B₀ ^ (-(1 / 2 : ℝ))))) w⟫_ℝ := by
              rw [comp_apply, comp_apply, ← adjoint_inner_right, hBnh_sa.adjoint_eq]
        _ = ‖w‖ ^ 2 := by rw [hBB, one_apply_eq_self, real_inner_self_eq_norm_sq]
    have hinner_eq : ⟪u, (W ∘L ((T - Tx) ∘L W)) u⟫_ℝ = ‖u‖ ^ 2 - ‖w‖ ^ 2 := by
      rw [hdiff_op, sub_apply, one_apply_eq_self, inner_sub_right, real_inner_self_eq_norm_sq, hBw]
    have hinner_le : ⟪u, (W ∘L ((T - Tx) ∘L W)) u⟫_ℝ ≤ (1 / 2) * ‖u‖ ^ 2 := by
      have h1 := le_trans (le_abs_self _) (abs_real_inner_le_norm u ((W ∘L ((T - Tx) ∘L W)) u))
      have h2 : ‖(W ∘L ((T - Tx) ∘L W)) u‖ ≤ (1 / 2) * ‖u‖ :=
        (le_opNorm _ u).trans (mul_le_mul_of_nonneg_right hquad (norm_nonneg u))
      calc ⟪u, (W ∘L ((T - Tx) ∘L W)) u⟫_ℝ ≤ ‖u‖ * ((1 / 2) * ‖u‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg u))
        _ = (1 / 2) * ‖u‖ ^ 2 := by ring
    have hu_sq : ‖u‖ ^ 2 ≤ (Real.sqrt 2 * ‖w‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
    exact (sq_le_sq₀ (norm_nonneg u) (by positivity)).mp hu_sq
  have hBA_norm : ‖(B₀ ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ))‖ ≤ Real.sqrt 2 := by
    have hadj : adjoint ((A ^ (1 / 2 : ℝ)) ∘L (B₀ ^ (-(1 / 2 : ℝ)))) =
        (B₀ ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ)) := by
      rw [adjoint_comp, hAh_sa.adjoint_eq, hBnh_sa.adjoint_eq]
    rw [← hadj, ContinuousLinearMap.adjoint.norm_map]
    exact hAB_norm
  set R_B : H →L[ℝ] H := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
  have hR_B_eq : R_B = B₀ ^ (-1 : ℝ) := (rpow_neg_one_eq_empiricalResolvent_symm x hlam).symm
  have hB_half_sq : (B₀ ^ (-(1 / 2 : ℝ))) ∘L (B₀ ^ (-(1 / 2 : ℝ))) = R_B := by
    rw [hR_B_eq, ← mul_def, ← CFC.rpow_add hB₀_sp.isUnit]; congr 1; norm_num
  have hA_half_sq : (A ^ (1 / 2 : ℝ)) ∘L (A ^ (-(1 / 2 : ℝ))) = 1 :=
    rpow_half_comp_rpow_neg_half hA_sp
  have hB₀_inv : R_B ∘L B₀ = 1 := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [comp_apply, one_apply_eq_self]
    have hB₀v : B₀ v = RKHS.empiricalResolvent H x hlam v := by
      simp [B₀, Tx, empCovOp_def, RKHS.empiricalCovOp_def, RKHS.empiricalResolvent_apply]
    rw [hB₀v]
    exact (RKHS.empiricalResolvent H x hlam).symm_apply_apply v
  have hident : R_B ∘L A =
      1 + (B₀ ^ (-(1 / 2 : ℝ))) ∘L
        (((B₀ ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ))) ∘L (W ∘L (T - Tx))) := by
    have hA_split : A = B₀ + (T - Tx) := by dsimp [A, B₀]; abel
    have h1 : R_B ∘L (T - Tx) = R_B ∘L ((1 : H →L[ℝ] H) ∘L (T - Tx)) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_; simp
    calc R_B ∘L A = R_B ∘L (B₀ + (T - Tx)) := by rw [hA_split]
      _ = R_B ∘L B₀ + R_B ∘L (T - Tx) := comp_add _ _ _
      _ = 1 + R_B ∘L ((1 : H →L[ℝ] H) ∘L (T - Tx)) := by rw [hB₀_inv, h1]
      _ = 1 + ((B₀ ^ (-(1 / 2 : ℝ))) ∘L (B₀ ^ (-(1 / 2 : ℝ)))) ∘L
            (((A ^ (1 / 2 : ℝ)) ∘L W) ∘L (T - Tx)) := by rw [hB_half_sq, hA_half_sq]
      _ = 1 + (B₀ ^ (-(1 / 2 : ℝ))) ∘L
            (((B₀ ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ))) ∘L (W ∘L (T - Tx))) := by
          simp only [comp_assoc]
  have hB_half_norm : ‖B₀ ^ (-(1 / 2 : ℝ))‖ ≤ (Real.sqrt lam)⁻¹ := by
    by_cases hH : Nontrivial H
    · have := hH
      have h1 : B₀ ^ (-(1 / 2 : ℝ)) = (B₀ ^ (-1 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [CFC.rpow_rpow B₀ (-1) (1 / 2 : ℝ) hB₀_sp]; congr 1; norm_num
      have hB1_nn : 0 ≤ B₀ ^ (-1 : ℝ) := CFC.rpow_nonneg
      have hR_norm : ‖B₀ ^ (-1 : ℝ)‖ ≤ lam⁻¹ := by
        rw [← hR_B_eq]; exact RKHS.opNorm_empiricalResolvent_symm_le H x hlam
      rw [h1, CFC.rpow_eq_cfc_real hB1_nn]
      refine norm_cfc_le (inv_nonneg.mpr (Real.sqrt_nonneg lam)) fun r hr ↦ ?_
      have hr_nn : 0 ≤ r := spectrum_nonneg_of_nonneg (x := r) hB1_nn hr
      have hr_le : r ≤ lam⁻¹ := by
        have hle := spectrum.norm_le_norm_of_mem hr
        rw [Real.norm_of_nonneg hr_nn] at hle; exact hle.trans hR_norm
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr_nn _), ← Real.sqrt_eq_rpow,
        ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt hr_le
    · rw [not_nontrivial_iff_subsingleton] at hH
      rw [Subsingleton.elim (B₀ ^ (-(1 / 2 : ℝ))) 0, norm_zero]; positivity
  have hone_le : ‖(1 : H →L[ℝ] H)‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v ↦ by simp
  rw [← opNorm_empiricalResolvent_symm_comp_pop_eq_xi p hTp x hlam]
  change ‖R_B ∘L A‖ ≤ _
  rw [hident]
  calc ‖1 + (B₀ ^ (-(1 / 2 : ℝ))) ∘L
          (((B₀ ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ))) ∘L (W ∘L (T - Tx)))‖
      ≤ ‖(1 : H →L[ℝ] H)‖ +
          ‖(B₀ ^ (-(1 / 2 : ℝ))) ∘L
            (((B₀ ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ))) ∘L (W ∘L (T - Tx)))‖ :=
        norm_add_le _ _
    _ ≤ 1 + (Real.sqrt lam)⁻¹ * (Real.sqrt 2 * α) :=
        add_le_add hone_le
          (((opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))).trans
            (mul_le_mul hB_half_norm
              (mul_le_mul hBA_norm hα (norm_nonneg _) (Real.sqrt_nonneg 2))
              (by positivity) (inv_nonneg.mpr (Real.sqrt_nonneg _))))
    _ = 1 + Real.sqrt 2 * (α / Real.sqrt lam) := by ring

/-- Linear-in-`log(2 / δ)` resolvent ratio bound for `λ_* ≤ λ ≤ ‖T_p‖` on the good symmetric and
weighted covariance events. -/
theorem xiRatioOpNorm_linear_of_ge_lamStar {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] (p : Measure X) (hTp : (popCovOp H p).IsPositive)
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) {κ₀ lam_star lam δ : ℝ}
    (hκ₀ : 0 ≤ κ₀) (hlam_star : 0 < lam_star) (hlam_ge : lam_star ≤ lam)
    (hlam_T : lam ≤ ‖popCovOp H p‖)
    (hstar_eq : ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam_star / lam_star =
      (n : ℝ))
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hquad : ‖((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))) ∘L
        (popCovOp H p - empCovOp H x) ∘L
        ((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ)))‖ ≤ 1 / 2)
    (hw_diff : ‖((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))) ∘L
        (popCovOp H p - empCovOp H x)‖ ≤
      bnAux κ₀ n lam (ContinuousLinearMap.effectiveDim (popCovOp H p) hTp
        (lt_of_lt_of_le hlam_star hlam_ge)) * (3 * Real.log (2 / δ))) :
    xiRatioOpNorm H p x (lt_of_lt_of_le hlam_star hlam_ge) ≤
      (2 + 2 * (12 * κ₀ ^ 2 + 6 * κ₀)) * Real.log (2 / δ) := by
  have hlam : 0 < lam := lt_of_lt_of_le hlam_star hlam_ge
  set L := Real.log (2 / δ)
  have hL58 : (5 / 8 : ℝ) < L :=
    five_eighths_lt_log_two.trans_le
      (Real.log_le_log two_pos ((le_div_iff₀ hδ₀).mpr (by nlinarith)))
  set effDim := ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnl_pos : 0 < (n : ℝ) * lam := mul_pos hn_pos hlam
  have hn_lam : 1 / 2 ≤ (n : ℝ) * lam_star :=
    half_le_nat_mul_lamStar_of_effectiveDim_div_eq (popCovOp H p) hTp hn hlam_star
      (hlam_ge.trans hlam_T) hstar_eq
  have hnl_half : 1 / 2 ≤ (n : ℝ) * lam :=
    hn_lam.trans (mul_le_mul_of_nonneg_left hlam_ge hn_pos.le)
  have heff_le : effDim ≤ (n : ℝ) * lam := (div_le_iff₀ hlam).mp
    ((effectiveDim_div_antitone (popCovOp H p) hTp hlam_star hlam hlam_ge).trans_eq hstar_eq)
  have hbn_div : bnAux κ₀ n lam effDim * (3 * L) / Real.sqrt lam ≤ (12 * κ₀ ^ 2 + 6 * κ₀) * L := by
    rw [bnAux_def, Real.sqrt_mul hn_pos.le lam]
    have hterm1 : κ₀ ^ 2 * L / ((n : ℝ) * lam) ≤ 2 * κ₀ ^ 2 * L := by
      rw [div_le_iff₀ hnl_pos]
      calc κ₀ ^ 2 * L = 2 * κ₀ ^ 2 * L * (1 / 2) := by ring
        _ ≤ 2 * κ₀ ^ 2 * L * ((n : ℝ) * lam) := mul_le_mul_of_nonneg_left hnl_half (by positivity)
    have hterm2 : κ₀ * Real.sqrt effDim * L / (Real.sqrt (n : ℝ) * Real.sqrt lam) ≤ κ₀ * L := by
      have hsqrt_le : Real.sqrt effDim ≤ Real.sqrt (n : ℝ) * Real.sqrt lam := by
        rw [← Real.sqrt_mul hn_pos.le]
        exact Real.sqrt_le_sqrt heff_le
      rw [div_le_iff₀ (by positivity)]
      calc κ₀ * Real.sqrt effDim * L ≤ κ₀ * (Real.sqrt (n : ℝ) * Real.sqrt lam) * L := by gcongr
        _ = κ₀ * L * (Real.sqrt (n : ℝ) * Real.sqrt lam) := by ring
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt lam * (Real.sqrt (n : ℝ) * Real.sqrt lam) =
        (n : ℝ) * lam := by
      calc Real.sqrt (n : ℝ) * Real.sqrt lam * (Real.sqrt (n : ℝ) * Real.sqrt lam)
          = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (Real.sqrt lam * Real.sqrt lam) := by ring
        _ = (n : ℝ) * lam := by rw [Real.mul_self_sqrt hn_pos.le, Real.mul_self_sqrt hlam.le]
    have hexp_id : (2 * κ₀ / Real.sqrt (n : ℝ)) *
        (κ₀ / (Real.sqrt (n : ℝ) * Real.sqrt lam) + Real.sqrt effDim) * (3 * L) / Real.sqrt lam =
        6 * (κ₀ ^ 2 * L / ((n : ℝ) * lam)) +
          6 * (κ₀ * Real.sqrt effDim * L / (Real.sqrt (n : ℝ) * Real.sqrt lam)) := by
      field_simp [(Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr hlam).ne']
      linear_combination -6 * κ₀ ^ 2 * hsq
    rw [hexp_id]; linarith
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hxi_le := xiRatioOpNorm_le_of_quad_half_and_weighted_diff p hTp x hlam hquad hw_diff
  calc xiRatioOpNorm H p x hlam
      ≤ 1 + Real.sqrt 2 * (bnAux κ₀ n lam effDim * (3 * L) / Real.sqrt lam) := hxi_le
    _ ≤ 2 * L + 2 * ((12 * κ₀ ^ 2 + 6 * κ₀) * L) := by
        have h1 : 1 ≤ 2 * L := by linarith
        have h2 : Real.sqrt 2 * (bnAux κ₀ n lam effDim * (3 * L) / Real.sqrt lam) ≤
            2 * ((12 * κ₀ ^ 2 + 6 * κ₀) * L) :=
          mul_le_mul hsqrt2 hbn_div (by rw [bnAux_def]; positivity) (by norm_num)
        linarith
    _ = (2 + 2 * (12 * κ₀ ^ 2 + 6 * κ₀)) * L := by ring

end SymmCovConcentration

end Papers.arxiv_2308_07887

end
