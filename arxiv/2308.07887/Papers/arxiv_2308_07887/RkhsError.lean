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

public import Papers.arxiv_2308_07887.Concentration

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# RKHS-Norm Approximation and Noise Propagation Bounds

Formalization of Section 4.1–4.3 (`sec_4_error_es.tex:1-93`) of `arXiv:2308.07887v1`
(*On regularized Radon-Nikodym differentiation*, Nguyen, Zellinger, and Pereverzyev);
effective-dimension calibration and convergence rates (`Lemma 4.4`, `Theorem 4.5`, `Remark 4.6`)
continue in `Papers.arxiv_2308_07887.RkhsRates`:

1. **Error decomposition (`eq:decom_bound`)**: `norm_sub_genRegEstimator_le_add`.
2. **Approximation error bounds (`Proposition 4.1`)**:
   `approxBar_error_of_opMonotone` and `approxBar_error_of_classF`.
3. **Noise propagation error bounds (`Proposition 4.2`)**:
   `propagation_error_bound_deterministic` and `propagation_error_concentration`.
4. **Combined RKHS error bounds (`Proposition 4.3`)**:
   `rkhs_error_combined_of_opMonotone` and `rkhs_error_combined_of_classF`.

## Main declarations

* `Papers.arxiv_2308_07887.norm_sub_genRegEstimator_le_add`
* `Papers.arxiv_2308_07887.approxBar_error_of_opMonotone`,
  `Papers.arxiv_2308_07887.approxBar_error_of_classF`
* `Papers.arxiv_2308_07887.propagation_error_bound_deterministic`,
  `Papers.arxiv_2308_07887.propagation_error_concentration`
* `Papers.arxiv_2308_07887.rkhs_error_combined_of_opMonotone`,
  `Papers.arxiv_2308_07887.rkhs_error_combined_of_classF`

## Source correspondence

`sec_4_error_es.tex` (`arXiv:2308.07887v1`):
* Equation `(4.2)` (`\label{eq:decom_bound}`, line 8): `norm_sub_genRegEstimator_le_add`.
* Proposition 4.1 (`\label{prop:appro_bound}`, lines 30–39): `approxBar_error_of_opMonotone`,
  `approxBar_error_of_classF`.
* Proposition 4.2 (`\label{prop:propa_bound}`, lines 44–47):
  `propagation_error_bound_deterministic`, `propagation_error_concentration`.
* Proposition 4.3 (`\label{prop:combine_app_propa_bound}`, lines 69–79):
  `rkhs_error_combined_of_opMonotone`, `rkhs_error_combined_of_classF`.

## Formalization Notes

* `Lemma 2.1` (`sec_2_assum.tex:80` vs. line 97 and Proposition 4.2 line 61):
  `propagation_error_concentration` uses the repaired `b_0^2 / n + 1 / m` variance term
  (`Papers.arxiv_2308_07887.resolvent_empirical_residual_concentration`).
* `Proposition 4.1(1)` / `Proposition 4.3(1)` (`sec_4_error_es.tex:34-35, 70-73`):
  `approxBar_error_of_opMonotone` and `rkhs_error_combined_of_opMonotone` explicitly include
  the omitted qualification `s = 1` (`HasQualification c 1 γ₁ g`, constant
  `max 1 (max γ_0 γ_1)`) and `CoversIndexFun c 1 φ` (counterexamples in
  `Papers/arxiv_2308_07887/Errata.lean`).
* `Proposition 4.1(2)` / `Proposition 4.3(2)` (`sec_4_error_es.tex:36-38, 75-78`):
  `approxBar_error_of_classF` and `rkhs_error_combined_of_classF` use `ClassFIndexFun`
  (`IsOperatorLipschitzOn`, `ϑ 0 = 0`) and `‖T_p‖ ≤ κ_0^2 ≤ c` with `ψ (κ_0^2)`
  (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace NNReal

universe u v

namespace Papers.arxiv_2308_07887

/-! ### 1. Error Decomposition (`eq:decom_bound`) -/

section ErrorDecomposition

variable {X : Type*}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- **Error decomposition (`eq:decom_bound`, `sec_4_error_es.tex:8`)**:
`‖β - β_X^λ‖_H ≤ ‖β - β̄^λ‖_H + ‖β̄^λ - β_X^λ‖_H`. -/
theorem norm_sub_genRegEstimator_le_add {n m : ℕ} (x : Fin n → X) (y : Fin m → X)
    (g : ℝ → ℝ → ℝ) (lam : ℝ) (β : H) :
    ‖β - genRegEstimator H x y g lam‖ ≤
      ‖β - approxBar H x g lam β‖ + ‖approxBar H x g lam β - genRegEstimator H x y g lam‖ :=
  norm_sub_le_norm_sub_add_norm_sub β (approxBar H x g lam β) (genRegEstimator H x y g lam)

end ErrorDecomposition

/-! ### 2. Internal Spectral and Resolvent-Bridge Helpers -/

section InternalHelpers

private lemma beta_sub_approxBar_eq_cfc {X : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ} (x : Fin n → X)
    {c lam : ℝ} {g : ℝ → ℝ → ℝ} (hTxc : ‖empCovOp H x‖ ≤ c)
    (hg_cont : ContinuousOn (g lam) (Set.Icc 0 c)) (β : H) :
    β - approxBar H x g lam β = cfc (regResidual g lam) (empCovOp H x) β := by
  set Tx := empCovOp H x; have hTx_sa : IsSelfAdjoint Tx := isSelfAdjoint_empCovOp H x
  have hspec : spectrum ℝ Tx ⊆ Set.Icc 0 c :=
    (spectrum_subset_Icc_norm_of_nonneg (nonneg_empCovOp H x)).trans
      (Set.Icc_subset_Icc_right hTxc)
  have hg_spec : ContinuousOn (g lam) (spectrum ℝ Tx) := hg_cont.mono hspec
  have hmul_id : Tx * cfc (g lam) Tx = cfc (fun t : ℝ ↦ t * g lam t) Tx := by
    conv_lhs => arg 1; rw [← cfc_id' ℝ Tx]
    rw [← cfc_mul (fun t : ℝ ↦ t) (g lam) Tx continuousOn_id hg_spec]
  have hsum : cfc (regResidual g lam) Tx + Tx * cfc (g lam) Tx = 1 := by
    rw [hmul_id, ← cfc_add Tx (regResidual g lam) (fun t : ℝ ↦ t * g lam t)
      ((continuousOn_regResidual hg_cont).mono hspec) (continuousOn_id.mul hg_spec),
      show cfc (fun t : ℝ ↦ regResidual g lam t + t * g lam t) Tx =
        cfc (fun _ : ℝ ↦ (1 : ℝ)) Tx from cfc_congr fun t _ ↦ by simp [regResidual_apply],
      cfc_const (1 : ℝ) Tx hTx_sa, Algebra.algebraMap_eq_smul_one, one_smul]
  have hcomm : Commute (cfc (g lam) Tx) Tx :=
    (Commute.refl Tx).cfc (by
      rw [ContinuousLinearMap.star_eq_adjoint, hTx_sa.adjoint_eq]; exact Commute.refl Tx) (g lam)
  rw [eq_sub_of_add_eq hsum, sub_apply, one_apply_eq_self, hcomm.eq.symm, mul_def, comp_apply,
    approxBar_def]

private lemma cfc_inv_add_smul_eq_empiricalResolvent_symm {X : Type*} (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {n : ℕ} (x : Fin n → X) {c lam : ℝ} (hlam : 0 < lam) (hTxc : ‖empCovOp H x‖ ≤ c) :
    cfc (fun t : ℝ ↦ (lam + t)⁻¹) (empCovOp H x) =
      (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  apply (RKHS.empiricalResolvent H x hlam).injective
  rw [ContinuousLinearEquiv.coe_coe, (RKHS.empiricalResolvent H x hlam).apply_symm_apply,
    RKHS.empiricalResolvent_apply, ← empCovOp_def]
  change (empCovOp H x + lam • (1 : H →L[ℝ] H))
    (cfc (fun t : ℝ ↦ (lam + t)⁻¹) (empCovOp H x) v) = v
  rw [← comp_apply, ← mul_def, cfc_inv_add_smul_mul_self (nonneg_empCovOp H x) hlam hTxc,
    one_apply_eq_self]

private lemma resolvent_bridge_factor {X : Type*} [MeasurableSpace X]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (p : Measure X) (hTp : (popCovOp H p).IsPositive) {n : ℕ} (x : Fin n → X)
    {c lam : ℝ} (hlam : 0 < lam) (hTxc : ‖empCovOp H x‖ ≤ c) (L R : H →L[ℝ] H) :
    L ∘L R =
      (L ∘L (empCovOp H x + lam • (1 : H →L[ℝ] H))) ∘L
        (((RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap.comp
          (popCovOp H p + lam • (1 : H →L[ℝ] H))) ∘L
          ((ContinuousLinearMap.posAddSmulEquiv (popCovOp H p) hTp hlam).symm.toContinuousLinearMap
            |>.comp R)) := by
  set Tx := empCovOp H x
  set R_B := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
  set A := popCovOp H p + lam • (1 : H →L[ℝ] H)
  set R_A :=
    (ContinuousLinearMap.posAddSmulEquiv (popCovOp H p) hTp hlam).symm.toContinuousLinearMap
  have hR_B_inv : R_B.comp (Tx + lam • (1 : H →L[ℝ] H)) = 1 := ContinuousLinearMap.ext fun v ↦ by
    have hv : (Tx + lam • (1 : H →L[ℝ] H)) v = RKHS.empiricalResolvent H x hlam v := by
      simp [Tx, empCovOp_def, RKHS.empiricalCovOp_def, RKHS.empiricalResolvent_apply]
    simp only [comp_apply, one_apply_eq_self, hv, R_B]
    exact (RKHS.empiricalResolvent H x hlam).symm_apply_apply v
  have hR_A_inv : A.comp R_A = 1 := ContinuousLinearMap.ext fun v ↦ by
    rw [comp_apply, one_apply_eq_self]
    have happ := ContinuousLinearMap.posAddSmulEquiv_apply (popCovOp H p) hTp hlam
      ((ContinuousLinearMap.posAddSmulEquiv (popCovOp H p) hTp hlam).symm v)
    rw [(ContinuousLinearMap.posAddSmulEquiv (popCovOp H p) hTp hlam).apply_symm_apply] at happ
    exact happ.symm
  have hcomm_R : Commute R_B (Tx + lam • (1 : H →L[ℝ] H)) := by
    dsimp only [R_B]; rw [← cfc_inv_add_smul_eq_empiricalResolvent_symm H x hlam hTxc]
    exact ((Commute.refl Tx).cfc (by
      rw [ContinuousLinearMap.star_eq_adjoint, (isSelfAdjoint_empCovOp H x).adjoint_eq]
      exact Commute.refl Tx) _).add_right (Commute.smul_right (Commute.one_right _) lam)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  calc L (R v)
      = L ((R_B.comp (Tx + lam • (1 : H →L[ℝ] H))) ((A.comp R_A) (R v))) := by
        rw [hR_B_inv, hR_A_inv, one_apply_eq_self, one_apply_eq_self]
    _ = L ((Tx + lam • (1 : H →L[ℝ] H)) (R_B (A (R_A (R v))))) :=
        congrArg L (congrArg (fun op : H →L[ℝ] H ↦ op (A (R_A (R v)))) hcomm_R.eq)
    _ = _ := rfl

private lemma opNorm_inv_add_comp_cfc_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {T : H →L[ℝ] H} (hT : T.IsPositive)
    {c lam : ℝ} {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Icc 0 c))
    (hψ_mono : MonotoneOn ψ (Set.Icc 0 c)) (hψ0 : ψ 0 = 0)
    (hcov : CoversIndexFun c 1 ψ) (hTc : ‖T‖ ≤ c) (hlam : lam ∈ Set.Ioc 0 c) :
    ‖(ContinuousLinearMap.posAddSmulEquiv T hT hlam.1).symm.toContinuousLinearMap.comp
        (cfc ψ T)‖ ≤ ψ lam / lam := by
  have hT0 : 0 ≤ T := nonneg_iff_isPositive.mpr hT
  have hspec : spectrum ℝ T ⊆ Set.Icc 0 c :=
    (spectrum_subset_Icc_norm_of_nonneg hT0).trans (Set.Icc_subset_Icc_right hTc)
  have hcont1 : ContinuousOn (fun t : ℝ ↦ (lam + t)⁻¹) (Set.Icc 0 c) :=
    (continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦ by
      simp only [Pi.add_apply, id_eq]; linarith [ht.1, hlam.1]
  rw [← cfc_inv_add_smul_eq_posAddSmulEquiv_symm hT hlam.1 hTc, ← mul_def,
    ← cfc_mul (fun t : ℝ ↦ (lam + t)⁻¹) ψ T (hcont1.mono hspec) (hψ_cont.mono hspec)]
  have hψlam_nn : 0 ≤ ψ lam := hψ0 ▸ hψ_mono ⟨le_rfl, hlam.1.le.trans hlam.2⟩
    ⟨hlam.1.le, hlam.2⟩ hlam.1.le
  have hres := sup_regResidual_mul_le (isRegularizationFilter_lavrentievFilter (c := c))
    (hasQualification_lavrentievFilter (c := c)) hψ_mono hψ0 hcov hlam
  refine opNorm_cfc_le_of_nonneg hT0 hTc (div_nonneg hψlam_nn hlam.1.le) (hcont1.mul hψ_cont)
    fun t ht ↦ ?_
  have hlt_pos : 0 < lam + t := by linarith [hlam.1, ht.1]
  have hres_t := hres t ht
  rw [show regResidual lavrentievFilter lam t = lam * (lam + t)⁻¹ by
    simp only [regResidual_apply, lavrentievFilter_apply]; field_simp [hlt_pos.ne']; ring,
    abs_mul, abs_of_nonneg (mul_nonneg hlam.1.le (inv_nonneg.mpr hlt_pos.le)),
    max_self, one_mul] at hres_t
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hlt_pos.le), le_div_iff₀ hlam.1]; linarith

end InternalHelpers

/-! ### 3. Approximation Error Bounds (`Proposition 4.1`) -/

section ApproximationBounds

variable {X : Type v} [MeasurableSpace X]
variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- **Proposition 4.1, Part 1 (`prop:appro_bound`, `sec_4_error_es.tex:34-35`)**:
when `β = φ(T_p) ν_q` for an operator-monotone index function `φ` covered by qualification `s = 1`,
`‖β - β̄^λ‖_H ≤ max 1 (max γ_0 γ_1) * (2 Ξ) φ(λ) ‖ν_q‖_H`. -/
theorem approxBar_error_of_opMonotone {p : Measure X} (hTp : (popCovOp H p).IsPositive)
    {n : ℕ} (x : Fin n → X) {c γ₀ γ_half γ_neg1 γ₁ lam : ℝ}
    {g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {β ν_q : H}
    (hβ : β = cfc φ (popCovOp H p) ν_q)
    (hφ : IsOperatorMonotoneOn.{u} c φ) (hφ0 : φ 0 = 0)
    (hcov : CoversIndexFun c 1 φ)
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hg_cont : ContinuousOn (g lam) (Set.Icc 0 c))
    (hq : HasQualification c 1 γ₁ g)
    (hTc : ‖popCovOp H p‖ ≤ c) (hTxc : ‖empCovOp H x‖ ≤ c)
    (hlam : 0 < lam) (hlam_c : lam ≤ c) :
    ‖β - approxBar H x g lam β‖ ≤
      max 1 (max γ₀ γ₁) * (2 * xiRatioOpNorm H p x hlam) * φ lam * ‖ν_q‖ := by
  set T := popCovOp H p; set Tx := empCovOp H x
  set R_B := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
  set A := T + lam • (1 : H →L[ℝ] H)
  set R_A := (ContinuousLinearMap.posAddSmulEquiv T hTp hlam).symm.toContinuousLinearMap
  have hTx0 : 0 ≤ Tx := nonneg_empCovOp H x
  have hspec_Tx : spectrum ℝ Tx ⊆ Set.Icc 0 c :=
    (spectrum_subset_Icc_norm_of_nonneg hTx0).trans (Set.Icc_subset_Icc_right hTxc)
  have hφ_mono := hφ.monotoneOn
  have hφ_cont : ContinuousOn φ (Set.Icc 0 c) := ((isOperatorMonotoneOn_iff.{u} c φ).mp hφ).1
  have hfac := resolvent_bridge_factor H p hTp x hlam hTxc (cfc (regResidual g lam) Tx) (cfc φ T)
  have h1_bound : ‖cfc (regResidual g lam) Tx ∘L (Tx + lam • (1 : H →L[ℝ] H))‖ ≤
      2 * max 1 (max γ₀ γ₁) * lam := by
    have hres_cont := continuousOn_regResidual hg_cont
    rw [add_smul_one_eq_cfc (isSelfAdjoint_empCovOp H x) lam, ← mul_def,
      ← cfc_mul (regResidual g lam) (fun t : ℝ ↦ lam + t) Tx
        (hres_cont.mono hspec_Tx) ((continuousOn_const.add continuousOn_id).mono hspec_Tx)]
    have hM1 : 1 ≤ max 1 (max γ₀ γ₁) := le_max_left _ _
    have hMγ₀ : γ₀ ≤ max 1 (max γ₀ γ₁) := (le_max_left _ _).trans (le_max_right _ _)
    have hMγ₁ : γ₁ ≤ max 1 (max γ₀ γ₁) := (le_max_right _ _).trans (le_max_right _ _)
    refine opNorm_cfc_le_of_nonneg hTx0 hTxc (by positivity)
      (hres_cont.mul (continuousOn_const.add continuousOn_id)) fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [regResidual_apply]; simp only [zero_mul, sub_zero, add_zero, one_mul,
        abs_of_nonneg hlam.le]; nlinarith
    · have ht_mem : t ∈ Set.Ioc 0 c := ⟨ht_pos, ht.2⟩
      have hqual := (hasQualification_iff c 1 γ₁ g).mp hq |>.2.2 hlam ht_mem
      rw [Real.rpow_one, Real.rpow_one] at hqual
      rw [show regResidual g lam t * (lam + t) =
        (1 - t * g lam t) * lam + t * (1 - t * g lam t) by rw [regResidual_apply]; ring]
      calc |(1 - t * g lam t) * lam + t * (1 - t * g lam t)|
          ≤ |1 - t * g lam t| * lam + t * |1 - t * g lam t| := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_of_nonneg hlam.le, abs_mul, abs_of_nonneg ht_pos.le]
        _ ≤ γ₀ * lam + γ₁ * lam :=
            add_le_add (mul_le_mul_of_nonneg_right (hg.residual_bound hlam ht_mem) hlam.le) hqual
        _ ≤ 2 * max 1 (max γ₀ γ₁) * lam := by nlinarith
  have h3_bound : ‖R_A ∘L cfc φ T‖ ≤ φ lam / lam :=
    opNorm_inv_add_comp_cfc_le hTp hφ_cont hφ_mono hφ0 hcov hTc ⟨hlam, hlam_c⟩
  have hφlam_nn : 0 ≤ φ lam :=
    hφ0 ▸ hφ_mono ⟨le_rfl, hlam.le.trans hlam_c⟩ ⟨hlam.le, hlam_c⟩ hlam.le
  rw [beta_sub_approxBar_eq_cfc H x hTxc hg_cont β, hβ, ← comp_apply, hfac]
  calc ‖((cfc (regResidual g lam) Tx ∘L (Tx + lam • (1 : H →L[ℝ] H))) ∘L
          ((R_B ∘L A) ∘L (R_A ∘L cfc φ T))) ν_q‖
      ≤ ‖(cfc (regResidual g lam) Tx ∘L (Tx + lam • (1 : H →L[ℝ] H))) ∘L
          ((R_B ∘L A) ∘L (R_A ∘L cfc φ T))‖ * ‖ν_q‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ((2 * max 1 (max γ₀ γ₁) * lam) * (xiRatioOpNorm H p x hlam * (φ lam / lam))) * ‖ν_q‖ := by
        refine mul_le_mul_of_nonneg_right ((opNorm_comp_le _ _).trans
          (mul_le_mul h1_bound ?_ (norm_nonneg _) (by positivity))) (norm_nonneg _)
        rw [← opNorm_empiricalResolvent_symm_comp_pop_eq_xi p hTp x hlam]
        exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left h3_bound (norm_nonneg _))
    _ = max 1 (max γ₀ γ₁) * (2 * xiRatioOpNorm H p x hlam) * φ lam * ‖ν_q‖ := by
        field_simp [hlam.ne']

/-- **Proposition 4.1, Part 2 (`prop:appro_bound`, `sec_4_error_es.tex:36-37`)**:
when `β = φ(T_p) ν_q` for a split index function `φ = ϑ ψ ∈ F(0, c)` and qualification `s` covers
`ϑ(t) t^{3/2}`,
`‖β - β̄^λ‖_H ≤ (2 max γ_0 γ_s ‖ν_q‖) Ξ φ(λ) + L_ϑ ψ(κ_0^2) γ_0 ‖T_p - T_x‖ ‖ν_q‖`. -/
theorem approxBar_error_of_classF {p : Measure X} (hTp : (popCovOp H p).IsPositive)
    {n : ℕ} (x : Fin n → X) {c L_ϑ γ₀ γ_half γ_neg1 s γ_s κ₀ lam : ℝ}
    {g : ℝ → ℝ → ℝ} {φ ϑ ψ : ℝ → ℝ} {β ν_q : H}
    (hβ : β = cfc φ (popCovOp H p) ν_q)
    (hφ : ClassFIndexFun.{u} c L_ϑ φ ϑ ψ)
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hg_cont : ContinuousOn (g lam) (Set.Icc 0 c))
    (hq : HasQualification c s γ_s g)
    (hcov_three_halves : CoversIndexFun c s (fun t ↦ ϑ t * t ^ (3 / 2 : ℝ)))
    (hcov_psi : CoversIndexFun c 1 ψ)
    (hTp_κ₀ : ‖popCovOp H p‖ ≤ κ₀ ^ 2) (hκ₀_c : κ₀ ^ 2 ≤ c)
    (hTxc : ‖empCovOp H x‖ ≤ c)
    (hlam : 0 < lam) (hlam_c : lam ≤ c) :
    ‖β - approxBar H x g lam β‖ ≤
      (2 * max γ₀ γ_s * ‖ν_q‖) * xiRatioOpNorm H p x hlam * φ lam +
        L_ϑ * ψ (κ₀ ^ 2) * γ₀ * ‖popCovOp H p - empCovOp H x‖ * ‖ν_q‖ := by
  set T := popCovOp H p; set Tx := empCovOp H x
  have hT0 : 0 ≤ T := nonneg_iff_isPositive.mpr hTp; have hTx0 : 0 ≤ Tx := nonneg_empCovOp H x
  have hTc : ‖T‖ ≤ c := hTp_κ₀.trans hκ₀_c
  have hcov_theta : CoversIndexFun c s ϑ := coversIndexFun_of_three_halves hcov_three_halves
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 c) := hφ.psi_opMono.monotoneOn
  have hspec_T : spectrum ℝ T ⊆ Set.Icc 0 c :=
    (spectrum_subset_Icc_norm_of_nonneg hT0).trans (Set.Icc_subset_Icc_right hTc)
  have hspec_Tx : spectrum ℝ Tx ⊆ Set.Icc 0 c :=
    (spectrum_subset_Icc_norm_of_nonneg hTx0).trans (Set.Icc_subset_Icc_right hTxc)
  have hLip_spec := (isOperatorLipschitzOn_iff.{u} c L_ϑ ϑ).mp hφ.theta_opLip
  have hϑ_cont : ContinuousOn ϑ (Set.Icc 0 c) := hLip_spec.2.1
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 c) :=
    ((isOperatorMonotoneOn_iff.{u} c ψ).mp hφ.psi_opMono).1
  have hφ_cfc : cfc φ T = cfc ϑ T * cfc ψ T := by
    rw [show φ = fun t ↦ ϑ t * ψ t from funext hφ.split_eq,
      cfc_mul ϑ ψ T (hϑ_cont.mono hspec_T) (hψ_cont.mono hspec_T)]
  have hsplit : cfc (regResidual g lam) Tx (cfc φ T ν_q) =
      cfc (regResidual g lam) Tx (cfc ϑ Tx (cfc ψ T ν_q)) +
        cfc (regResidual g lam) Tx ((cfc ϑ T - cfc ϑ Tx) (cfc ψ T ν_q)) := by
    rw [hφ_cfc, ← map_add]; congr 1; simp only [mul_apply_eq_comp, sub_apply]; abel
  rw [beta_sub_approxBar_eq_cfc H x hTxc hg_cont β, hβ, hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · set R_B := (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap
    set A := T + lam • (1 : H →L[ℝ] H)
    set R_A := (ContinuousLinearMap.posAddSmulEquiv T hTp hlam).symm.toContinuousLinearMap
    have hres_theta := sup_regResidual_mul_le hg hq hφ.theta_mono hφ.theta_zero
      hcov_theta ⟨hlam, hlam_c⟩
    have htheta_id_mono : MonotoneOn (fun t ↦ ϑ t * t) (Set.Icc 0 c) := fun a ha b hb hab ↦ by
      have ha_nn : 0 ≤ ϑ a := hφ.theta_zero ▸ hφ.theta_mono ⟨le_rfl, ha.1.trans ha.2⟩ ha ha.1
      exact mul_le_mul (hφ.theta_mono ha hb hab) hab ha.1 (ha_nn.trans (hφ.theta_mono ha hb hab))
    have hres_theta_id := sup_regResidual_mul_le hg hq htheta_id_mono
      (by simp [hφ.theta_zero]) (coversIndexFun_mul_id_of_three_halves hcov_three_halves)
      ⟨hlam, hlam_c⟩
    have hϑlam_nn : 0 ≤ ϑ lam := hφ.theta_zero ▸ hφ.theta_mono
      ⟨le_rfl, hlam.le.trans hlam_c⟩ ⟨hlam.le, hlam_c⟩ hlam.le
    have hmax_pos : 0 < max γ₀ γ_s := lt_of_lt_of_le hg.constants_pos.1 (le_max_left _ _)
    have h1_op : ‖(cfc (regResidual g lam) Tx ∘L cfc ϑ Tx) ∘L (Tx + lam • (1 : H →L[ℝ] H))‖ ≤
        2 * max γ₀ γ_s * (ϑ lam * lam) := by
      have hres_cont := continuousOn_regResidual hg_cont
      rw [add_smul_one_eq_cfc (isSelfAdjoint_empCovOp H x) lam, ← mul_def, ← mul_def,
        ← cfc_mul (regResidual g lam) ϑ Tx (hres_cont.mono hspec_Tx) (hϑ_cont.mono hspec_Tx),
        ← cfc_mul (fun t : ℝ ↦ regResidual g lam t * ϑ t) (fun t : ℝ ↦ lam + t) Tx
          ((hres_cont.mul hϑ_cont).mono hspec_Tx)
          ((continuousOn_const.add continuousOn_id).mono hspec_Tx)]
      refine opNorm_cfc_le_of_nonneg hTx0 hTxc (by positivity)
        ((hres_cont.mul hϑ_cont).mul (continuousOn_const.add continuousOn_id)) fun t ht ↦ ?_
      rw [show regResidual g lam t * ϑ t * (lam + t) =
        regResidual g lam t * ϑ t * lam + regResidual g lam t * (ϑ t * t) by ring]
      calc |regResidual g lam t * ϑ t * lam + regResidual g lam t * (ϑ t * t)|
          ≤ |regResidual g lam t * ϑ t| * lam + |regResidual g lam t * (ϑ t * t)| := by
            refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul, abs_of_nonneg hlam.le]
        _ ≤ (max γ₀ γ_s * ϑ lam) * lam + max γ₀ γ_s * (ϑ lam * lam) :=
            add_le_add (mul_le_mul_of_nonneg_right (hres_theta t ht) hlam.le) (hres_theta_id t ht)
        _ = 2 * max γ₀ γ_s * (ϑ lam * lam) := by ring
    have h3_op : ‖R_A ∘L cfc ψ T‖ ≤ ψ lam / lam :=
      opNorm_inv_add_comp_cfc_le hTp hψ_cont hψ_mono hφ.psi_zero hcov_psi hTc ⟨hlam, hlam_c⟩
    have hψlam_nn : 0 ≤ ψ lam := hφ.psi_zero ▸ hψ_mono
      ⟨le_rfl, hlam.le.trans hlam_c⟩ ⟨hlam.le, hlam_c⟩ hlam.le
    change ‖((cfc (regResidual g lam) Tx ∘L cfc ϑ Tx) ∘L cfc ψ T) ν_q‖ ≤ _
    rw [resolvent_bridge_factor H p hTp x hlam hTxc (cfc (regResidual g lam) Tx ∘L cfc ϑ Tx)
      (cfc ψ T)]
    calc ‖(((cfc (regResidual g lam) Tx ∘L cfc ϑ Tx) ∘L (Tx + lam • (1 : H →L[ℝ] H))) ∘L
            ((R_B ∘L A) ∘L (R_A ∘L cfc ψ T))) ν_q‖
        ≤ ‖((cfc (regResidual g lam) Tx ∘L cfc ϑ Tx) ∘L (Tx + lam • (1 : H →L[ℝ] H))) ∘L
            ((R_B ∘L A) ∘L (R_A ∘L cfc ψ T))‖ * ‖ν_q‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((2 * max γ₀ γ_s * (ϑ lam * lam)) *
            (xiRatioOpNorm H p x hlam * (ψ lam / lam))) * ‖ν_q‖ := by
          refine mul_le_mul_of_nonneg_right ((opNorm_comp_le _ _).trans
            (mul_le_mul h1_op ?_ (norm_nonneg _) (by positivity))) (norm_nonneg _)
          rw [← opNorm_empiricalResolvent_symm_comp_pop_eq_xi p hTp x hlam]
          exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left h3_op (norm_nonneg _))
      _ = (2 * max γ₀ γ_s * ‖ν_q‖) * xiRatioOpNorm H p x hlam * φ lam := by
          rw [hφ.split_eq lam]; field_simp [hlam.ne']
  · have hc_pos : 0 < c := hlam.trans_le hlam_c
    have hres_op : ‖cfc (regResidual g lam) Tx‖ ≤ γ₀ := by
      refine opNorm_cfc_le_of_nonneg hTx0 hTxc hg.constants_pos.1.le
        (continuousOn_regResidual hg_cont) fun t ht ↦ ?_
      rw [regResidual_apply]; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simpa using (filter_zero_bounds_of_continuousOn hg hg_cont hlam hc_pos).1
      · exact hg.residual_bound hlam ⟨ht_pos, ht.2⟩
    have hlip_op : ‖cfc ϑ T - cfc ϑ Tx‖ ≤ L_ϑ * ‖T - Tx‖ :=
      hLip_spec.2.2 H T Tx hTp.isSelfAdjoint (isSelfAdjoint_empCovOp H x) hspec_T hspec_Tx
    have hψκ₀_nn : 0 ≤ ψ (κ₀ ^ 2) :=
      hφ.psi_zero ▸ hψ_mono ⟨le_rfl, hc_pos.le⟩ ⟨sq_nonneg κ₀, hκ₀_c⟩ (sq_nonneg κ₀)
    have hψ_op : ‖cfc ψ T‖ ≤ ψ (κ₀ ^ 2) := by
      refine opNorm_cfc_le_of_nonneg hT0 hTp_κ₀ hψκ₀_nn
        (hψ_cont.mono (Set.Icc_subset_Icc_right hκ₀_c)) fun t ht ↦ ?_
      rw [abs_of_nonneg (hφ.psi_zero ▸ hψ_mono ⟨le_rfl, hc_pos.le⟩ ⟨ht.1, ht.2.trans hκ₀_c⟩ ht.1)]
      exact hψ_mono ⟨ht.1, ht.2.trans hκ₀_c⟩ ⟨sq_nonneg κ₀, hκ₀_c⟩ ht.2
    have hLϑ_nn : 0 ≤ L_ϑ := hLip_spec.1
    calc ‖cfc (regResidual g lam) Tx ((cfc ϑ T - cfc ϑ Tx) (cfc ψ T ν_q))‖
        ≤ ‖cfc (regResidual g lam) Tx‖ * ‖(cfc ϑ T - cfc ϑ Tx) (cfc ψ T ν_q)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ γ₀ * ((L_ϑ * ‖T - Tx‖) * (ψ (κ₀ ^ 2) * ‖ν_q‖)) :=
          mul_le_mul hres_op (((cfc ϑ T - cfc ϑ Tx).le_opNorm _).trans
            (mul_le_mul hlip_op (((cfc ψ T).le_opNorm ν_q).trans
              (mul_le_mul_of_nonneg_right hψ_op (norm_nonneg _)))
              (norm_nonneg _) (by positivity))) (norm_nonneg _) hg.constants_pos.1.le
      _ = L_ϑ * ψ (κ₀ ^ 2) * γ₀ * ‖T - Tx‖ * ‖ν_q‖ := by ring

end ApproximationBounds

/-! ### 4. Noise Propagation Error Bounds (`Proposition 4.2`) -/

section PropagationBounds

private lemma opNorm_cfc_mul_add_smul_rpow_half_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Tx : H →L[ℝ] H} (hTx0 : 0 ≤ Tx)
    {c γ₀ γ_half γ_neg1 lam : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hg_cont : ContinuousOn (g lam) (Set.Icc 0 c))
    (hTxc : ‖Tx‖ ≤ c) (hlam : 0 < lam) (hc : 0 < c) :
    ‖cfc (g lam) Tx ∘L ((Tx + lam • (1 : H →L[ℝ] H)) ^ (1 / 2 : ℝ))‖ ≤
      Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2) * (1 / Real.sqrt lam) := by
  have hspec_Tx : spectrum ℝ Tx ⊆ Set.Icc 0 c :=
    (spectrum_subset_Icc_norm_of_nonneg hTx0).trans (Set.Icc_subset_Icc_right hTxc)
  have hcont_rpow : ContinuousOn (fun t : ℝ ↦ (lam + t) ^ (1 / 2 : ℝ)) (Set.Icc 0 c) :=
    (continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦
      Or.inl (by simp only [Pi.add_apply, id_eq]; linarith [ht.1, hlam])
  rw [add_smul_one_rpow_eq_cfc hTx0 hlam (1 / 2 : ℝ), ← mul_def,
    ← cfc_mul (g lam) (fun t : ℝ ↦ (lam + t) ^ (1 / 2 : ℝ)) Tx
      (hg_cont.mono hspec_Tx) (hcont_rpow.mono hspec_Tx)]
  have hg0 := (filter_zero_bounds_of_continuousOn hg hg_cont hlam hc).2
  refine opNorm_cfc_le_of_nonneg hTx0 hTxc (by positivity) (hg_cont.mul hcont_rpow) fun t ht ↦ ?_
  have hlt_pos : 0 < lam + t := by linarith [hlam, ht.1]
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, mul_pow,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), div_pow, one_pow, Real.sq_sqrt hlam.le,
    show ((lam + t) ^ (1 / 2 : ℝ)) ^ 2 = lam + t by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlt_pos.le]; norm_num]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [add_zero]
    have hsq0 : g lam 0 ^ 2 ≤ (γ_neg1 / lam) ^ 2 :=
      sq_abs (g lam 0) ▸ pow_le_pow_left₀ (abs_nonneg _) hg0 2
    calc g lam 0 ^ 2 * lam ≤ (γ_neg1 / lam) ^ 2 * lam := mul_le_mul_of_nonneg_right hsq0 hlam.le
      _ = γ_neg1 ^ 2 * (1 / lam) := by field_simp [hlam.ne']
      _ ≤ (γ_half ^ 2 + γ_neg1 ^ 2) * (1 / lam) := by gcongr; linarith [sq_nonneg γ_half]
  · have ht_mem : t ∈ Set.Ioc 0 c := ⟨ht_pos, ht.2⟩
    have hf1 : g lam t ^ 2 ≤ (γ_neg1 / lam) ^ 2 :=
      sq_abs (g lam t) ▸ pow_le_pow_left₀ (abs_nonneg _) (hg.filter_bound hlam ht_mem) 2
    have hf2 : t * g lam t ^ 2 ≤ γ_half ^ 2 / lam := by
      have hsq := pow_le_pow_left₀ (by positivity) (hg.sqrt_filter_bound hlam ht_mem) 2
      rwa [mul_pow, Real.sq_sqrt ht_pos.le, sq_abs, div_pow, Real.sq_sqrt hlam.le] at hsq
    calc g lam t ^ 2 * (lam + t) = g lam t ^ 2 * lam + t * g lam t ^ 2 := by ring
      _ ≤ (γ_neg1 / lam) ^ 2 * lam + γ_half ^ 2 / lam :=
          add_le_add (mul_le_mul_of_nonneg_right hf1 hlam.le) hf2
      _ = (γ_half ^ 2 + γ_neg1 ^ 2) * (1 / lam) := by field_simp [hlam.ne']; ring

private lemma propagation_error_op_bound_abstract {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T Tx : H →L[ℝ] H) (hT0 : 0 ≤ T) (hTx0 : 0 ≤ Tx)
    {c γ₀ γ_half γ_neg1 lam : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hg_cont : ContinuousOn (g lam) (Set.Icc 0 c))
    (hTxc : ‖Tx‖ ≤ c) (hlam : 0 < lam) (hc : 0 < c) (w : H) :
    ‖cfc (g lam) Tx w‖ ≤
      Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2) *
        ‖((Tx + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))) ∘L
          ((T + lam • (1 : H →L[ℝ] H)) ^ (1 / 2 : ℝ))‖ *
        (1 / Real.sqrt lam) *
        ‖((T + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))) w‖ := by
  let A := T + lam • (1 : H →L[ℝ] H); let B₀ := Tx + lam • (1 : H →L[ℝ] H)
  have hfac : cfc (g lam) Tx =
      (cfc (g lam) Tx ∘L (B₀ ^ (1 / 2 : ℝ))) ∘L
        (((B₀ ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ))) ∘L (A ^ (-(1 / 2 : ℝ)))) := by
    calc cfc (g lam) Tx = (cfc (g lam) Tx ∘L 1) ∘L 1 := ContinuousLinearMap.ext fun _ ↦ rfl
      _ = (cfc (g lam) Tx ∘L ((B₀ ^ (1 / 2 : ℝ)) ∘L (B₀ ^ (-(1 / 2 : ℝ))))) ∘L
            ((A ^ (1 / 2 : ℝ)) ∘L (A ^ (-(1 / 2 : ℝ)))) := by
          rw [rpow_half_comp_rpow_neg_half (isStrictlyPositive_add_smul_one hTx0 hlam),
            rpow_half_comp_rpow_neg_half (isStrictlyPositive_add_smul_one hT0 hlam)]
      _ = _ := by simp only [comp_assoc]
  rw [hfac, comp_apply, comp_apply, comp_apply]
  calc ‖cfc (g lam) Tx ((B₀ ^ (1 / 2 : ℝ))
          ((B₀ ^ (-(1 / 2 : ℝ))) ((A ^ (1 / 2 : ℝ)) ((A ^ (-(1 / 2 : ℝ))) w))))‖
      ≤ (Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2) * (1 / Real.sqrt lam)) *
          (‖(B₀ ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ))‖ * ‖(A ^ (-(1 / 2 : ℝ))) w‖) :=
        ((cfc (g lam) Tx ∘L (B₀ ^ (1 / 2 : ℝ))).le_opNorm _).trans
          (mul_le_mul (opNorm_cfc_mul_add_smul_rpow_half_le hTx0 hg hg_cont hTxc hlam hc)
            (((B₀ ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ))).le_opNorm _) (norm_nonneg _)
            (by positivity))
    _ = Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2) * ‖(B₀ ^ (-(1 / 2 : ℝ))) ∘L (A ^ (1 / 2 : ℝ))‖ *
          (1 / Real.sqrt lam) * ‖(A ^ (-(1 / 2 : ℝ))) w‖ := by ring

variable {X : Type*} [MeasurableSpace X]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- **Proposition 4.2, deterministic operator factorization (`prop:propa_bound`,
`sec_4_error_es.tex:55-60`)**:
`‖β̄^λ - β_X^λ‖_H ≤ √(γ_{-1/2}^2 + γ_{-1}^2) Ξ^{1/2} λ^{-1/2}`
`‖(λ I + T_p)^{-1/2} (T_x β - S_{X_q}^* S_{X_q} 1)‖_H`. -/
theorem propagation_error_bound_deterministic {p : Measure X}
    (hTp : (popCovOp H p).IsPositive) {n m : ℕ} (x : Fin n → X) (y : Fin m → X)
    {c γ₀ γ_half γ_neg1 lam : ℝ} {g : ℝ → ℝ → ℝ} {β : H}
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hg_cont : ContinuousOn (g lam) (Set.Icc 0 c))
    (hTxc : ‖empCovOp H x‖ ≤ c) (hlam : 0 < lam) (hc : 0 < c) :
    ‖approxBar H x g lam β - genRegEstimator H x y g lam‖ ≤
      Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2) *
        Real.sqrt (xiRatioOpNorm H p x hlam) * (1 / Real.sqrt lam) *
        ‖((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ)))
          (empCovOp H x β - empRHS H y)‖ := by
  rw [approxBar_def, genRegEstimator_def, ← map_sub]
  refine (propagation_error_op_bound_abstract (popCovOp H p) (empCovOp H x)
    (nonneg_iff_isPositive.mpr hTp) (nonneg_empCovOp H x) hg hg_cont hTxc hlam hc _).trans ?_
  gcongr; exact opNorm_half_empiricalResolvent_comp_pop_le_sqrt_xi p hTp x hlam

/-- **Proposition 4.2 (`prop:propa_bound`, `sec_4_error_es.tex:44-47`)**:
high-probability bound on the noise propagation error `‖β̄^λ - β_X^λ‖_H` combining
`propagation_error_bound_deterministic` with `Lemma 2.1`
(`resolvent_empirical_residual_concentration`). -/
theorem propagation_error_concentration
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {p q : Measure X} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hTp : (popCovOp H p).IsPositive)
    {c γ₀ γ_half γ_neg1 b₀ κ₀ lam δ : ℝ} {g : ℝ → ℝ → ℝ} {β : H}
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hg_cont : ContinuousOn (g lam) (Set.Icc 0 c))
    (hq : q = p.withDensity (fun x ↦ ENNReal.ofReal (β x)))
    (hβ_nonneg : ∀ x, 0 ≤ β x) (hb₀ : 0 < b₀) (hβ_le : ∀ x, |β x| ≤ b₀)
    (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀) (hκ₀_c : κ₀ ^ 2 ≤ c)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hlam : 0 < lam) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let c_prop := (4 / 3 + Real.sqrt 2) * max b₀ 1
    (Measure.pi (Sum.elim (fun _ : Fin n ↦ p) (fun _ : Fin m ↦ q))).real
        {z | c_prop * Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2) *
            Real.sqrt (xiRatioOpNorm H p (fun i ↦ z (Sum.inl i)) hlam) *
            (1 / Real.sqrt lam) *
            ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            Real.sqrt (supChristoffelFun H p hTp hlam) *
            Real.sqrt (Real.log (2 / δ)) <
          ‖approxBar H (fun i ↦ z (Sum.inl i)) g lam β -
            genRegEstimator H (fun i ↦ z (Sum.inl i))
              (fun j ↦ z (Sum.inr j)) g lam‖} ≤ δ := by
  intro c_prop
  let μ : Fin n ⊕ Fin m → Measure X := Sum.elim (fun _ ↦ p) (fun _ ↦ q)
  have : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ by cases k <;> dsimp [μ] <;> infer_instance
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure p
  have hκ₀ : 0 ≤ κ₀ := (norm_nonneg _).trans (hκ x₀)
  have hc_pos : 0 < c := by
    by_contra hc_le; push Not at hc_le
    have hκ0 : κ₀ = 0 := le_antisymm (by nlinarith) hκ₀
    have hβ0 : ∀ y, β y = 0 := fun y ↦ by
      have h0 : RKHS.kerFun H y 1 = 0 :=
        norm_le_zero_iff.mp (hκ0 ▸ hκ y : ‖RKHS.kerFun H y 1‖ ≤ 0)
      have h1 := RKHS.kerFun_inner y (1 : ℝ) β
      simp only [h0, inner_zero_left, RCLike.inner_apply, conj_trivial, mul_one] at h1
      exact h1.symm
    have hq_zero : q = 0 := by
      rw [hq, show (fun y ↦ ENNReal.ofReal (β y)) = 0 from funext fun y ↦ by simp [hβ0 y],
        withDensity_zero]
    exact one_ne_zero (measure_univ.symm.trans (by simp [hq_zero] : q Set.univ = 0))
  have hL_gt : 5 / 8 < Real.log (2 / δ) :=
    five_eighths_lt_log_two.trans_le
      (Real.log_le_log two_pos ((le_div_iff₀ hδ₀).mpr (by nlinarith)))
  have hconc := resolvent_empirical_residual_concentration (H := H) hTp hlam hq hβ_nonneg
    hb₀ hβ_le hκ hker_meas hn hm hδ₀ (hδ₁.trans one_le_two)
  have hsub : {z : Fin n ⊕ Fin m → X |
        c_prop * Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2) *
          Real.sqrt (xiRatioOpNorm H p (fun i ↦ z (Sum.inl i)) hlam) *
          (1 / Real.sqrt lam) *
          ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
          Real.sqrt (supChristoffelFun H p hTp hlam) *
          Real.sqrt (Real.log (2 / δ)) <
        ‖approxBar H (fun i ↦ z (Sum.inl i)) g lam β -
          genRegEstimator H (fun i ↦ z (Sum.inl i))
            (fun j ↦ z (Sum.inr j)) g lam‖} ⊆
      {z : Fin n ⊕ Fin m → X |
        (1 + Real.sqrt (2 * Real.log (2 / δ))) *
          Real.sqrt (supChristoffelFun H p hTp hlam) *
          Real.sqrt (b₀ ^ 2 / (n : ℝ) + 1 / (m : ℝ)) <
        ‖((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ)))
          (empCovOp H (fun i ↦ z (Sum.inl i)) β -
            empRHS H (fun j ↦ z (Sum.inr j)))‖} := by
    intro z hz; simp only [Set.mem_ofPred_eq] at hz ⊢
    set x := fun i : Fin n ↦ z (Sum.inl i); set y := fun j : Fin m ↦ z (Sum.inr j)
    have hdet := propagation_error_bound_deterministic H hTp x y (β := β) hg hg_cont
      ((opNorm_empCovOp_le_sq x hκ₀ hκ).trans hκ₀_c) hlam hc_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hlog_fac : 1 + Real.sqrt (2 * Real.log (2 / δ)) ≤
        (4 / 3 + Real.sqrt 2) * Real.sqrt (Real.log (2 / δ)) := by
      have h1 : 1 ≤ 4 / 3 * Real.sqrt (Real.log (2 / δ)) := by
        rw [← sq_le_sq₀ zero_le_one (by positivity), one_pow, mul_pow, Real.sq_sqrt (by linarith)]
        linarith
      rw [Real.sqrt_mul (by norm_num) (Real.log (2 / δ))]; linarith
    have hsample_fac : Real.sqrt (b₀ ^ 2 / (n : ℝ) + 1 / (m : ℝ)) ≤
        max b₀ 1 * ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
      have hM : 1 ≤ max b₀ 1 := le_max_right _ _; have hbM : b₀ ≤ max b₀ 1 := le_max_left _ _
      rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt (by positivity), mul_pow]
      have hm_sq : ((m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / (m : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num [Real.rpow_neg_one]
      have hn_sq : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num [Real.rpow_neg_one]
      have hsum_le : b₀ ^ 2 / (n : ℝ) + 1 / (m : ℝ) ≤
          (max b₀ 1) ^ 2 * (1 / (n : ℝ) + 1 / (m : ℝ)) := by
        have hb2 : b₀ ^ 2 ≤ (max b₀ 1) ^ 2 := pow_le_pow_left₀ hb₀.le hbM 2
        have h1_le : (1 : ℝ) ≤ (max b₀ 1) ^ 2 := by nlinarith
        calc b₀ ^ 2 / (n : ℝ) + 1 / (m : ℝ)
            ≤ (max b₀ 1) ^ 2 / (n : ℝ) + (max b₀ 1) ^ 2 / (m : ℝ) := by gcongr
          _ = (max b₀ 1) ^ 2 * (1 / (n : ℝ) + 1 / (m : ℝ)) := by ring
      have hcross : 1 / (n : ℝ) + 1 / (m : ℝ) ≤
          ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
        rw [add_sq, hm_sq, hn_sq]; linarith [mul_nonneg
          (Real.rpow_nonneg hm_pos.le (-(1 / 2 : ℝ))) (Real.rpow_nonneg hn_pos.le (-(1 / 2 : ℝ)))]
      exact hsum_le.trans (mul_le_mul_of_nonneg_left hcross (sq_nonneg _))
    set A_fac := Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2) *
      Real.sqrt (xiRatioOpNorm H p x hlam) * (1 / Real.sqrt lam)
    have hA_nn : 0 ≤ A_fac := by positivity
    set U_res := (1 + Real.sqrt (2 * Real.log (2 / δ))) *
      Real.sqrt (supChristoffelFun H p hTp hlam) * Real.sqrt (b₀ ^ 2 / (n : ℝ) + 1 / (m : ℝ))
    have hU_le : U_res ≤ c_prop * ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
        Real.sqrt (supChristoffelFun H p hTp hlam) * Real.sqrt (Real.log (2 / δ)) := by
      dsimp only [U_res, c_prop]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hlog_fac (Real.sqrt_nonneg _)) hsample_fac
        (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
    have hAU_le : A_fac * U_res ≤ c_prop * Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2) *
        Real.sqrt (xiRatioOpNorm H p x hlam) * (1 / Real.sqrt lam) *
        ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
        Real.sqrt (supChristoffelFun H p hTp hlam) * Real.sqrt (Real.log (2 / δ)) :=
      (mul_le_mul_of_nonneg_left hU_le hA_nn).trans_eq (by dsimp [A_fac]; ring)
    exact lt_of_mul_lt_mul_left ((hAU_le.trans_lt hz).trans_le hdet) hA_nn
  change (Measure.pi μ).real _ ≤ δ
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans hconc

end PropagationBounds

/-! ### 5. Combined RKHS Error Bounds (`Proposition 4.3`) -/

section CombinedBounds


private lemma measureReal_pi_inl_le {X : Type*} [MeasurableSpace X]
    {p q : Measure X} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {n m : ℕ} (E : Set (Fin n → X)) :
    (Measure.pi (Sum.elim (fun _ : Fin n ↦ p) (fun _ : Fin m ↦ q))).real
        {z | (fun i : Fin n ↦ z (Sum.inl i)) ∈ E} ≤
      (Measure.pi (fun _ : Fin n ↦ p)).real E := by
  let μ : Fin n ⊕ Fin m → Measure X := Sum.elim (fun _ ↦ p) (fun _ ↦ q)
  have : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ by cases k <;> dsimp [μ] <;> infer_instance
  let eL : Fin n ≃ {k : Fin n ⊕ Fin m // Sum.isLeft k} :=
    { toFun := fun i ↦ ⟨Sum.inl i, rfl⟩
      invFun := fun | ⟨Sum.inl i, _⟩ => i | ⟨Sum.inr _, h⟩ => by simp at h
      left_inv := fun _ ↦ rfl
      right_inv := fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, h⟩ => by simp at h }
  let eR : Fin m ≃ {k : Fin n ⊕ Fin m // ¬ Sum.isLeft k} :=
    { toFun := fun j ↦ ⟨Sum.inr j, by simp⟩
      invFun := fun | ⟨Sum.inl _, h⟩ => by simp at h | ⟨Sum.inr j, _⟩ => j
      left_inv := fun _ ↦ rfl
      right_inv := fun | ⟨Sum.inl _, h⟩ => by simp at h | ⟨Sum.inr _, _⟩ => rfl }
  let Φ : (Fin n ⊕ Fin m → X) ≃ᵐ (Fin n → X) × (Fin m → X) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ⊕ Fin m ↦ X) (fun k ↦ Sum.isLeft k)).trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ : {k // Sum.isLeft k} ↦ X) eL).symm
        (MeasurableEquiv.piCongrLeft (fun _ : {k // ¬ Sum.isLeft k} ↦ X) eR).symm)
  have hmp : MeasurePreserving Φ (Measure.pi μ)
      ((Measure.pi (fun _ : Fin n ↦ p)).prod (Measure.pi (fun _ : Fin m ↦ q))) :=
    ((measurePreserving_piCongrLeft (α := fun _ ↦ X)
        (fun k : {k : Fin n ⊕ Fin m // Sum.isLeft k} ↦ μ k.1) eL).symm.prod
      (measurePreserving_piCongrLeft (α := fun _ ↦ X)
        (fun k : {k : Fin n ⊕ Fin m // ¬ Sum.isLeft k} ↦ μ k.1) eR).symm).comp
      (measurePreserving_piEquivPiSubtypeProd (α := fun _ : Fin n ⊕ Fin m ↦ X) μ
        (fun k ↦ Sum.isLeft k))
  have hpre : Φ ⁻¹' (E ×ˢ Set.univ) = {z | (fun i : Fin n ↦ z (Sum.inl i)) ∈ E} := by
    ext z; simp [Φ, MeasurableEquiv.piCongrLeft, eL]; rfl
  rw [← hpre, measureReal_def, hmp.measure_preimage_emb Φ.measurableEmbedding (E ×ˢ Set.univ),
    Measure.prod_prod, measure_univ, mul_one, measureReal_def]

private lemma xiRatioOpNorm_le_of_log_six_div {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (p : Measure X) (hTp : (popCovOp H p).IsPositive) {n : ℕ} (x : Fin n → X)
    {κ₀ lam effDim δ : ℝ} (hlam : 0 < lam) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hw : ‖((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))) ∘L
        (popCovOp H p - empCovOp H x)‖ ≤ bnAux κ₀ n lam effDim * Real.log (6 / δ)) :
    xiRatioOpNorm H p x hlam ≤ 18 * upsilonAux κ₀ n lam effDim * (Real.log (2 / δ)) ^ 2 := by
  have hL_gt : 5 / 8 < Real.log (2 / δ) :=
    five_eighths_lt_log_two.trans_le
      (Real.log_le_log two_pos ((le_div_iff₀ hδ₀).mpr (by nlinarith)))
  have hL6 : Real.log (6 / δ) ≤ 3 * Real.log (2 / δ) := log_six_div_le_three_mul hδ₀ hδ₁
  have hL6_pos : 0 < Real.log (6 / δ) := by
    have hle := Real.log_le_log (div_pos two_pos hδ₀)
      (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 6) hδ₀.le)
    linarith
  have hbn0 : 0 ≤ bnAux κ₀ n lam effDim :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hw) hL6_pos
  have h1 := xiRatioOpNorm_le_of_weighted_diff_le p hTp x hlam hw
  have hq : bnAux κ₀ n lam effDim * Real.log (6 / δ) / Real.sqrt lam ≤
      3 * (bnAux κ₀ n lam effDim / Real.sqrt lam) * Real.log (2 / δ) :=
    (mul_div_right_comm _ _ _).le.trans
      ((mul_le_mul_of_nonneg_left hL6 (div_nonneg hbn0 (Real.sqrt_nonneg _))).trans_eq (by ring))
  have hsq := pow_le_pow_left₀ (div_nonneg ((norm_nonneg _).trans hw) (Real.sqrt_nonneg _)) hq 2
  have h1_le : (1 : ℝ) ≤ 9 * (Real.log (2 / δ)) ^ 2 := by nlinarith
  rw [upsilonAux_def]; nlinarith

private lemma rkhs_error_combined_union_template {X : Type*} [MeasurableSpace X]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [RKHS ℝ H X ℝ]
    {p q : Measure X} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hTp : (popCovOp H p).IsPositive)
    {c γ₀ γ_half γ_neg1 b₀ κ₀ lam δ A_term B_rhs : ℝ} {g : ℝ → ℝ → ℝ} {β : H}
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hg_cont : ContinuousOn (g lam) (Set.Icc 0 c))
    (hq_dens : q = p.withDensity (fun x ↦ ENNReal.ofReal (β x)))
    (hβ_nonneg : ∀ x, 0 ≤ β x) (hb₀ : 0 < b₀) (hβ_le : ∀ x, |β x| ≤ b₀)
    (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀) (hκ₀_c : κ₀ ^ 2 ≤ c)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hlam : 0 < lam) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hB_ge : A_term +
      10 * ((4 / 3 + Real.sqrt 2) * max b₀ 1) * Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2) *
      ((1 / Real.sqrt lam) *
        Real.sqrt (upsilonAux κ₀ n lam (ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam)) *
        ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
        Real.sqrt (supChristoffelFun H p hTp hlam)) ≤ B_rhs)
    (E₀ : Set (Fin n → X)) (hE₀ : (Measure.pi (fun _ : Fin n ↦ p)).real E₀ ≤ δ / 3)
    (happ_event : ∀ x ∉ E₀,
      xiRatioOpNorm H p x hlam ≤
        18 * upsilonAux κ₀ n lam (ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam) *
          (Real.log (2 / δ)) ^ 2 →
      ‖β - approxBar H x g lam β‖ ≤ A_term * (Real.log (2 / δ)) ^ 2) :
    (Measure.pi (Sum.elim (fun _ : Fin n ↦ p) (fun _ : Fin m ↦ q))).real
        {z | B_rhs * (Real.log (2 / δ)) ^ 2 <
          ‖β - genRegEstimator H (fun i ↦ z (Sum.inl i)) (fun j ↦ z (Sum.inr j)) g lam‖} ≤ δ := by
  set effDim := ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam
  let μ : Fin n ⊕ Fin m → Measure X := Sum.elim (fun _ ↦ p) (fun _ ↦ q)
  have : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ by cases k <;> dsimp [μ] <;> infer_instance
  have hw_conc := weighted_empCovOp_concentration (H := H) hTp hlam hκ hker_meas hn
    (by linarith : 0 < δ / 3) (by linarith : δ / 3 ≤ 1)
  have hp_conc := propagation_error_concentration (H := H) hTp hg hg_cont hq_dens hβ_nonneg hb₀
    hβ_le hκ hκ₀_c hker_meas hn hm hlam (by linarith : 0 < δ / 3)
    (by linarith : δ / 3 ≤ 1)
  rw [show (2 / (δ / 3) : ℝ) = 6 / δ by ring] at hw_conc hp_conc
  let F₀ : Set (Fin n ⊕ Fin m → X) := {z | (fun i ↦ z (Sum.inl i)) ∈ E₀}
  let F₁ : Set (Fin n ⊕ Fin m → X) :=
    {z | bnAux κ₀ n lam effDim * Real.log (6 / δ) <
      ‖((popCovOp H p + lam • (1 : H →L[ℝ] H)) ^ (-(1 / 2 : ℝ))) ∘L
        (popCovOp H p - empCovOp H (fun i ↦ z (Sum.inl i)))‖}
  let F₂ : Set (Fin n ⊕ Fin m → X) :=
    {z | ((4 / 3 + Real.sqrt 2) * max b₀ 1) * Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2) *
        Real.sqrt (xiRatioOpNorm H p (fun i ↦ z (Sum.inl i)) hlam) * (1 / Real.sqrt lam) *
        ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
        Real.sqrt (supChristoffelFun H p hTp hlam) * Real.sqrt (Real.log (6 / δ)) <
      ‖approxBar H (fun i ↦ z (Sum.inl i)) g lam β -
        genRegEstimator H (fun i ↦ z (Sum.inl i)) (fun j ↦ z (Sum.inr j)) g lam‖}
  have hsub : {z : Fin n ⊕ Fin m → X | B_rhs * (Real.log (2 / δ)) ^ 2 <
      ‖β - genRegEstimator H (fun i ↦ z (Sum.inl i)) (fun j ↦ z (Sum.inr j)) g lam‖} ⊆
      F₀ ∪ (F₁ ∪ F₂) := by
    intro z hz; by_contra hnot; rw [Set.mem_union, Set.mem_union, not_or, not_or] at hnot
    simp only [F₀, F₁, F₂, Set.mem_ofPred_eq, not_lt] at hnot hz
    set x := fun i : Fin n ↦ z (Sum.inl i); set y := fun j : Fin m ↦ z (Sum.inr j)
    have hxi := xiRatioOpNorm_le_of_log_six_div p hTp x hlam hδ₀ hδ₁ hnot.2.1
    have happ := happ_event x hnot.1 hxi
    have hL_gt : 5 / 8 < Real.log (2 / δ) :=
      five_eighths_lt_log_two.trans_le
      (Real.log_le_log two_pos ((le_div_iff₀ hδ₀).mpr (by nlinarith)))
    have hL6 := log_six_div_le_three_mul hδ₀ hδ₁
    have hups_nn : 0 ≤ upsilonAux κ₀ n lam effDim := by rw [upsilonAux_def]; positivity
    have hxi_log : Real.sqrt (xiRatioOpNorm H p x hlam) * Real.sqrt (Real.log (6 / δ)) ≤
        10 * Real.sqrt (upsilonAux κ₀ n lam effDim) * (Real.log (2 / δ)) ^ 2 := by
      have hxi_nn : 0 ≤ xiRatioOpNorm H p x hlam := by rw [xiRatioOpNorm_def]; exact norm_nonneg _
      rw [← Real.sqrt_mul hxi_nn]
      have hL6_nn : 0 ≤ Real.log (6 / δ) :=
        Real.log_nonneg ((one_le_div hδ₀).mpr (by linarith))
      have hmul : xiRatioOpNorm H p x hlam * Real.log (6 / δ) ≤
          54 * upsilonAux κ₀ n lam effDim * (Real.log (2 / δ)) ^ 3 :=
        (mul_le_mul hxi hL6 hL6_nn (by positivity)).trans_eq (by ring)
      have h54 : (54 : ℝ) * (Real.log (2 / δ)) ^ 3 ≤ 100 * (Real.log (2 / δ)) ^ 4 := by
        have hL3 : 0 ≤ (Real.log (2 / δ)) ^ 3 := pow_nonneg (by linarith) 3
        have h1 : (54 : ℝ) ≤ 100 * Real.log (2 / δ) := by linarith
        calc (54 : ℝ) * (Real.log (2 / δ)) ^ 3
            ≤ (100 * Real.log (2 / δ)) * (Real.log (2 / δ)) ^ 3 :=
              mul_le_mul_of_nonneg_right h1 hL3
          _ = 100 * (Real.log (2 / δ)) ^ 4 := by ring
      have hle : xiRatioOpNorm H p x hlam * Real.log (6 / δ) ≤
          (10 * Real.sqrt (upsilonAux κ₀ n lam effDim) * (Real.log (2 / δ)) ^ 2) ^ 2 := by
        refine hmul.trans ?_
        calc 54 * upsilonAux κ₀ n lam effDim * (Real.log (2 / δ)) ^ 3
            = upsilonAux κ₀ n lam effDim * ((54 : ℝ) * (Real.log (2 / δ)) ^ 3) := by ring
          _ ≤ upsilonAux κ₀ n lam effDim * (100 * (Real.log (2 / δ)) ^ 4) :=
              mul_le_mul_of_nonneg_left h54 hups_nn
          _ = (10 * Real.sqrt (upsilonAux κ₀ n lam effDim) * (Real.log (2 / δ)) ^ 2) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hups_nn]; ring
      exact (Real.sqrt_le_sqrt hle).trans_eq
        (Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (sq_nonneg _)))
    set P_fac := ((4 / 3 + Real.sqrt 2) * max b₀ 1) * Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2)
    set R_fac := (1 / Real.sqrt lam) * ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
      Real.sqrt (supChristoffelFun H p hTp hlam)
    have hP_nn : 0 ≤ P_fac := by dsimp [P_fac]; positivity
    have hR_nn : 0 ≤ R_fac := by dsimp [R_fac]; positivity
    have hprop : ‖approxBar H x g lam β - genRegEstimator H x y g lam‖ ≤
        10 * P_fac * (Real.sqrt (upsilonAux κ₀ n lam effDim) * R_fac) * (Real.log (2 / δ)) ^ 2 :=
      calc ‖approxBar H x g lam β - genRegEstimator H x y g lam‖
          ≤ P_fac * (Real.sqrt (xiRatioOpNorm H p x hlam) * Real.sqrt (Real.log (6 / δ))) *
              R_fac := hnot.2.2.trans_eq (by dsimp [P_fac, R_fac]; ring)
        _ ≤ P_fac * (10 * Real.sqrt (upsilonAux κ₀ n lam effDim) * (Real.log (2 / δ)) ^ 2) *
              R_fac := by gcongr
        _ = 10 * P_fac * (Real.sqrt (upsilonAux κ₀ n lam effDim) * R_fac) *
              (Real.log (2 / δ)) ^ 2 := by ring
    have htot : ‖β - genRegEstimator H x y g lam‖ ≤
        (A_term + 10 * P_fac * (Real.sqrt (upsilonAux κ₀ n lam effDim) * R_fac)) *
          (Real.log (2 / δ)) ^ 2 := by
      calc ‖β - genRegEstimator H x y g lam‖
          ≤ ‖β - approxBar H x g lam β‖ +
              ‖approxBar H x g lam β - genRegEstimator H x y g lam‖ :=
            norm_sub_genRegEstimator_le_add H x y g lam β
        _ ≤ A_term * (Real.log (2 / δ)) ^ 2 +
              10 * P_fac * (Real.sqrt (upsilonAux κ₀ n lam effDim) * R_fac) *
                (Real.log (2 / δ)) ^ 2 := add_le_add happ hprop
        _ = (A_term + 10 * P_fac * (Real.sqrt (upsilonAux κ₀ n lam effDim) * R_fac)) *
              (Real.log (2 / δ)) ^ 2 := by ring
    have hB_mul := mul_le_mul_of_nonneg_right hB_ge (sq_nonneg (Real.log (2 / δ)))
    have h_eq : A_term + 10 * P_fac * (Real.sqrt (upsilonAux κ₀ n lam effDim) * R_fac) =
        A_term +
          10 * ((4 / 3 + Real.sqrt 2) * max b₀ 1) * Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2) *
          ((1 / Real.sqrt lam) * Real.sqrt (upsilonAux κ₀ n lam effDim) *
            ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            Real.sqrt (supChristoffelFun H p hTp hlam)) := by dsimp [P_fac, R_fac]; ring
    rw [h_eq] at htot
    exact not_lt_of_ge (htot.trans hB_mul) hz
  change (Measure.pi μ).real _ ≤ δ
  calc (Measure.pi μ).real _
      ≤ (Measure.pi μ).real (F₀ ∪ (F₁ ∪ F₂)) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (Measure.pi μ).real F₀ + ((Measure.pi μ).real F₁ + (Measure.pi μ).real F₂) :=
        (measureReal_union_le F₀ _).trans (add_le_add_right (measureReal_union_le F₁ F₂) _)
    _ ≤ δ / 3 + (δ / 3 + δ / 3) := add_le_add ((measureReal_pi_inl_le _).trans hE₀)
        (add_le_add ((measureReal_pi_inl_le _).trans hw_conc) hp_conc)
    _ = δ := by ring

variable {X : Type*} [MeasurableSpace X]
variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- **Proposition 4.3, Part 1 (`prop:combine_app_propa_bound`, `sec_4_error_es.tex:70-73`)**:
combined RKHS error bound for operator-monotone source index functions `φ`. -/
theorem rkhs_error_combined_of_opMonotone
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {p q : Measure X} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hTp : (popCovOp H p).IsPositive)
    {c γ₀ γ_half γ_neg1 γ₁ b₀ κ₀ lam δ : ℝ} {g : ℝ → ℝ → ℝ} {φ : ℝ → ℝ} {β ν_q : H}
    (hβ_src : β = cfc φ (popCovOp H p) ν_q)
    (hφ : IsOperatorMonotoneOn.{u} c φ) (hφ0 : φ 0 = 0) (hcov : CoversIndexFun c 1 φ)
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hg_cont : ContinuousOn (g lam) (Set.Icc 0 c))
    (hq_qual : HasQualification c 1 γ₁ g)
    (hq_dens : q = p.withDensity (fun x ↦ ENNReal.ofReal (β x)))
    (hβ_nonneg : ∀ x, 0 ≤ β x) (hb₀ : 0 < b₀) (hβ_le : ∀ x, |β x| ≤ b₀)
    (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀) (hκ₀_c : κ₀ ^ 2 ≤ c)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hlam : 0 < lam) (hlam_c : lam ≤ c)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let effDim := ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam
    let C := 36 * max 1 (max γ₀ γ₁) * ‖ν_q‖ +
      10 * ((4 / 3 + Real.sqrt 2) * max b₀ 1) * Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2)
    (Measure.pi (Sum.elim (fun _ : Fin n ↦ p) (fun _ : Fin m ↦ q))).real
        {z | C * (upsilonAux κ₀ n lam effDim * φ lam +
              (1 / Real.sqrt lam) * Real.sqrt (upsilonAux κ₀ n lam effDim) *
                ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
                Real.sqrt (supChristoffelFun H p hTp hlam)) *
              (Real.log (2 / δ)) ^ 2 <
            ‖β - genRegEstimator H (fun i ↦ z (Sum.inl i))
              (fun j ↦ z (Sum.inr j)) g lam‖} ≤ δ := by
  intro effDim C
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure p
  have hκ₀ : 0 ≤ κ₀ := (norm_nonneg _).trans (hκ x₀)
  have hTp_c : ‖popCovOp H p‖ ≤ c := (opNorm_popCovOp_le_sq p hκ₀ hκ hker_meas).trans hκ₀_c
  have hφ_nn : 0 ≤ φ lam :=
    hφ0 ▸ hφ.monotoneOn ⟨le_rfl, hlam.le.trans hlam_c⟩ ⟨hlam.le, hlam_c⟩ hlam.le
  have hM_nn : 0 ≤ max 1 (max γ₀ γ₁) := zero_le_one.trans (le_max_left _ _)
  let A_term := 36 * max 1 (max γ₀ γ₁) * ‖ν_q‖ * upsilonAux κ₀ n lam effDim * φ lam
  have hB_ge : A_term +
      10 * ((4 / 3 + Real.sqrt 2) * max b₀ 1) * Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2) *
      ((1 / Real.sqrt lam) *
        Real.sqrt (upsilonAux κ₀ n lam (ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam)) *
        ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
        Real.sqrt (supChristoffelFun H p hTp hlam)) ≤
      C * (upsilonAux κ₀ n lam effDim * φ lam +
        (1 / Real.sqrt lam) * Real.sqrt (upsilonAux κ₀ n lam effDim) *
          ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
          Real.sqrt (supChristoffelFun H p hTp hlam)) := by
    have hups_nn : 0 ≤ upsilonAux κ₀ n lam effDim := by rw [upsilonAux_def]; positivity
    have h1 : 0 ≤ 36 * max 1 (max γ₀ γ₁) * ‖ν_q‖ *
        ((1 / Real.sqrt lam) * Real.sqrt (upsilonAux κ₀ n lam effDim) *
          ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
          Real.sqrt (supChristoffelFun H p hTp hlam)) := by positivity
    have h2 : 0 ≤ 10 * ((4 / 3 + Real.sqrt 2) * max b₀ 1) * Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2) *
        (upsilonAux κ₀ n lam effDim * φ lam) := by positivity
    dsimp [C, A_term, effDim] at h1 h2 ⊢; linarith
  refine rkhs_error_combined_union_template H hTp hg hg_cont hq_dens hβ_nonneg hb₀ hβ_le
    hκ hκ₀_c hker_meas hn hm hlam hδ₀ hδ₁
    hB_ge ∅ (by simp; linarith) fun x _ hxi ↦ ?_
  have happ := approxBar_error_of_opMonotone H hTp x hβ_src hφ hφ0 hcov hg hg_cont hq_qual
    hTp_c ((opNorm_empCovOp_le_sq x hκ₀ hκ).trans hκ₀_c) hlam hlam_c
  calc ‖β - approxBar H x g lam β‖
      ≤ max 1 (max γ₀ γ₁) * (2 * xiRatioOpNorm H p x hlam) * φ lam * ‖ν_q‖ := happ
    _ ≤ max 1 (max γ₀ γ₁) *
          (2 * (18 * upsilonAux κ₀ n lam effDim * (Real.log (2 / δ)) ^ 2)) *
          φ lam * ‖ν_q‖ := by gcongr
    _ = A_term * (Real.log (2 / δ)) ^ 2 := by dsimp [A_term]; ring

/-- **Proposition 4.3, Part 2 (`prop:combine_app_propa_bound`, `sec_4_error_es.tex:75-78`)**:
combined RKHS error bound for split index functions `φ = ϑ ψ ∈ F(0, c)`. -/
theorem rkhs_error_combined_of_classF
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {p q : Measure X} [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hTp : (popCovOp H p).IsPositive)
    {c L_ϑ γ₀ γ_half γ_neg1 s γ_s b₀ κ₀ lam δ : ℝ} {g : ℝ → ℝ → ℝ} {φ ϑ ψ : ℝ → ℝ} {β ν_q : H}
    (hβ_src : β = cfc φ (popCovOp H p) ν_q)
    (hφ : ClassFIndexFun.{u} c L_ϑ φ ϑ ψ)
    (hg : IsRegularizationFilter c γ₀ γ_half γ_neg1 g)
    (hg_cont : ContinuousOn (g lam) (Set.Icc 0 c))
    (hq_qual : HasQualification c s γ_s g)
    (hcov_three_halves : CoversIndexFun c s (fun t ↦ ϑ t * t ^ (3 / 2 : ℝ)))
    (hcov_psi : CoversIndexFun c 1 ψ)
    (hq_dens : q = p.withDensity (fun x ↦ ENNReal.ofReal (β x)))
    (hβ_nonneg : ∀ x, 0 ≤ β x) (hb₀ : 0 < b₀) (hβ_le : ∀ x, |β x| ≤ b₀)
    (hκ : ∀ x, ‖RKHS.kerFun H x 1‖ ≤ κ₀) (hκ₀_c : κ₀ ^ 2 ≤ c)
    (hker_meas : Measurable (fun x : X ↦ RKHS.kerFun H x 1))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hlam : 0 < lam) (hlam_c : lam ≤ c)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let effDim := ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam
    let C := 36 * max γ₀ γ_s * ‖ν_q‖ + 20 * L_ϑ * ψ (κ₀ ^ 2) * γ₀ * κ₀ ^ 2 * ‖ν_q‖ +
      10 * ((4 / 3 + Real.sqrt 2) * max b₀ 1) * Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2)
    (Measure.pi (Sum.elim (fun _ : Fin n ↦ p) (fun _ : Fin m ↦ q))).real
        {z | C * (upsilonAux κ₀ n lam effDim * φ lam + (n : ℝ) ^ (-(1 / 2 : ℝ)) +
              (1 / Real.sqrt lam) * Real.sqrt (upsilonAux κ₀ n lam effDim) *
                ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
                Real.sqrt (supChristoffelFun H p hTp hlam)) *
              (Real.log (2 / δ)) ^ 2 <
            ‖β - genRegEstimator H (fun i ↦ z (Sum.inl i))
              (fun j ↦ z (Sum.inr j)) g lam‖} ≤ δ := by
  intro effDim C
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure p
  have hκ₀ : 0 ≤ κ₀ := (norm_nonneg _).trans (hκ x₀)
  have hTp_κ₀ : ‖popCovOp H p‖ ≤ κ₀ ^ 2 := opNorm_popCovOp_le_sq p hκ₀ hκ hker_meas
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 c) := hφ.psi_opMono.monotoneOn
  have he_conc := empCovOp_concentration (p := p) (H := H) hκ hker_meas hn
    (by linarith : 0 < δ / 3) (by linarith : δ / 3 ≤ 1)
  rw [show (2 / (δ / 3) : ℝ) = 6 / δ by ring] at he_conc
  have hφ_nn : 0 ≤ φ lam := by
    rw [hφ.split_eq]
    exact mul_nonneg (hφ.theta_zero ▸ hφ.theta_mono ⟨le_rfl, hlam.le.trans hlam_c⟩
      ⟨hlam.le, hlam_c⟩ hlam.le) (hφ.psi_zero ▸ hψ_mono ⟨le_rfl, hlam.le.trans hlam_c⟩
      ⟨hlam.le, hlam_c⟩ hlam.le)
  have hψκ₀_nn : 0 ≤ ψ (κ₀ ^ 2) :=
    hφ.psi_zero ▸ hψ_mono ⟨le_rfl, (hlam.trans_le hlam_c).le⟩ ⟨sq_nonneg κ₀, hκ₀_c⟩ (sq_nonneg κ₀)
  have hLϑ_nn : 0 ≤ L_ϑ := ((isOperatorLipschitzOn_iff.{u} c L_ϑ ϑ).mp hφ.theta_opLip).1
  have hM_nn : 0 ≤ max γ₀ γ_s := hg.constants_pos.1.le.trans (le_max_left _ _)
  have hγ₀_nn : 0 ≤ γ₀ := hg.constants_pos.1.le
  let A_term := 36 * max γ₀ γ_s * ‖ν_q‖ * upsilonAux κ₀ n lam effDim * φ lam +
    20 * L_ϑ * ψ (κ₀ ^ 2) * γ₀ * κ₀ ^ 2 * ‖ν_q‖ * (n : ℝ) ^ (-(1 / 2 : ℝ))
  have hB_ge : A_term +
      10 * ((4 / 3 + Real.sqrt 2) * max b₀ 1) * Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2) *
      ((1 / Real.sqrt lam) *
        Real.sqrt (upsilonAux κ₀ n lam (ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam)) *
        ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
        Real.sqrt (supChristoffelFun H p hTp hlam)) ≤
      C * (upsilonAux κ₀ n lam effDim * φ lam + (n : ℝ) ^ (-(1 / 2 : ℝ)) +
        (1 / Real.sqrt lam) * Real.sqrt (upsilonAux κ₀ n lam effDim) *
          ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
          Real.sqrt (supChristoffelFun H p hTp hlam)) := by
    have hups_nn : 0 ≤ upsilonAux κ₀ n lam effDim := by rw [upsilonAux_def]; positivity
    have h1 : 0 ≤ (36 * max γ₀ γ_s * ‖ν_q‖ + 20 * L_ϑ * ψ (κ₀ ^ 2) * γ₀ * κ₀ ^ 2 * ‖ν_q‖) *
        ((1 / Real.sqrt lam) * Real.sqrt (upsilonAux κ₀ n lam effDim) *
          ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
          Real.sqrt (supChristoffelFun H p hTp hlam)) := by positivity
    have h1_extra : 0 ≤ 36 * max γ₀ γ_s * ‖ν_q‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
        20 * L_ϑ * ψ (κ₀ ^ 2) * γ₀ * κ₀ ^ 2 * ‖ν_q‖ *
          (upsilonAux κ₀ n lam effDim * φ lam) := by positivity
    have h2 : 0 ≤ 10 * ((4 / 3 + Real.sqrt 2) * max b₀ 1) * Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2) *
        (upsilonAux κ₀ n lam effDim * φ lam + (n : ℝ) ^ (-(1 / 2 : ℝ))) := by positivity
    have heq : C * (upsilonAux κ₀ n lam effDim * φ lam + (n : ℝ) ^ (-(1 / 2 : ℝ)) +
          (1 / Real.sqrt lam) * Real.sqrt (upsilonAux κ₀ n lam effDim) *
            ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            Real.sqrt (supChristoffelFun H p hTp hlam)) =
        (A_term + 10 * ((4 / 3 + Real.sqrt 2) * max b₀ 1) * Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2) *
          ((1 / Real.sqrt lam) *
            Real.sqrt (upsilonAux κ₀ n lam
              (ContinuousLinearMap.effectiveDim (popCovOp H p) hTp hlam)) *
            ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            Real.sqrt (supChristoffelFun H p hTp hlam))) +
        ((36 * max γ₀ γ_s * ‖ν_q‖ + 20 * L_ϑ * ψ (κ₀ ^ 2) * γ₀ * κ₀ ^ 2 * ‖ν_q‖) *
          ((1 / Real.sqrt lam) * Real.sqrt (upsilonAux κ₀ n lam effDim) *
            ((m : ℝ) ^ (-(1 / 2 : ℝ)) + (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            Real.sqrt (supChristoffelFun H p hTp hlam)) +
         (36 * max γ₀ γ_s * ‖ν_q‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
          20 * L_ϑ * ψ (κ₀ ^ 2) * γ₀ * κ₀ ^ 2 * ‖ν_q‖ *
            (upsilonAux κ₀ n lam effDim * φ lam)) +
         10 * ((4 / 3 + Real.sqrt 2) * max b₀ 1) * Real.sqrt (γ_half ^ 2 + γ_neg1 ^ 2) *
          (upsilonAux κ₀ n lam effDim * φ lam + (n : ℝ) ^ (-(1 / 2 : ℝ)))) := by
      dsimp [C, A_term, effDim]; ring
    linarith
  refine rkhs_error_combined_union_template H hTp hg hg_cont hq_dens hβ_nonneg hb₀ hβ_le
    hκ hκ₀_c hker_meas hn hm hlam hδ₀ hδ₁
    hB_ge _ he_conc fun x hx hxi ↦ ?_
  simp only [Set.mem_ofPred_eq, not_lt] at hx
  have happ := approxBar_error_of_classF H hTp x hβ_src hφ hg hg_cont hq_qual hcov_three_halves
    hcov_psi hTp_κ₀ hκ₀_c ((opNorm_empCovOp_le_sq x hκ₀ hκ).trans hκ₀_c) hlam hlam_c
  have hL_gt : 5 / 8 < Real.log (2 / δ) :=
    five_eighths_lt_log_two.trans_le
      (Real.log_le_log two_pos ((le_div_iff₀ hδ₀).mpr (by nlinarith)))
  have hn_rpow : (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg n)]
  have h1 : 2 * max γ₀ γ_s * ‖ν_q‖ * xiRatioOpNorm H p x hlam * φ lam ≤
      36 * max γ₀ γ_s * ‖ν_q‖ * upsilonAux κ₀ n lam effDim * φ lam * (Real.log (2 / δ)) ^ 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxi (by positivity))
      hφ_nn).trans_eq (by ring)
  have h2 : L_ϑ * ψ (κ₀ ^ 2) * γ₀ * ‖popCovOp H p - empCovOp H x‖ * ‖ν_q‖ ≤
      20 * L_ϑ * ψ (κ₀ ^ 2) * γ₀ * κ₀ ^ 2 * ‖ν_q‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (Real.log (2 / δ)) ^ 2 := by
    calc L_ϑ * ψ (κ₀ ^ 2) * γ₀ * ‖popCovOp H p - empCovOp H x‖ * ‖ν_q‖
        ≤ L_ϑ * ψ (κ₀ ^ 2) * γ₀ *
            ((4 * κ₀ ^ 2 / Real.sqrt (n : ℝ)) * Real.log (6 / δ)) * ‖ν_q‖ := by
          gcongr
      _ ≤ L_ϑ * ψ (κ₀ ^ 2) * γ₀ * ((4 * κ₀ ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            (5 * (Real.log (2 / δ)) ^ 2)) * ‖ν_q‖ := by
          rw [div_eq_mul_inv, hn_rpow]; gcongr
          exact (log_six_div_le_three_mul hδ₀ hδ₁).trans (by nlinarith)
      _ = _ := by ring
  linarith [happ, h1, h2]

end CombinedBounds

end Papers.arxiv_2308_07887

end
