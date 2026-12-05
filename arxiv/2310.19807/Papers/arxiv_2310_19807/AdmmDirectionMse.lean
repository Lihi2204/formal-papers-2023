module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangchen Lan, Han Wang, James Anderson,
   Christopher Brinton, Vaneet Aggarwal, "Improved Communication Efficiency in Federated Natural
   Policy Gradient via ADMM-based Gradient Updates", arXiv:2310.19807 (v1),
   https://arxiv.org/abs/2310.19807. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19807.FedAdmmSplitting
public import Papers.arxiv_2310_19807.DampedFisher

import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# ADMM Inner-Loop Measurability and Combined Direction MSE

Borel measurability of the closed-form ADMM agent update (`measurable_agentUpdate`) and
`T`-step consensus ADMM inner iterations (`measurable_admmInnerRun`), together with the combined
`T`-inner-round ADMM direction MSE bound (`fedEmpirical_admm_direction_mse_le`) achieving
geometric inner-loop decay and `O(1 / (N * B * (1 - γ)^4))` statistical error.

## Main declarations

- **ADMM measurability**: `measurable_agentUpdate`, `measurable_admmInnerRun`.
- **Combined inner-ADMM direction MSE**: `fedEmpirical_admm_direction_mse_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2310.19807v1`, Appendix A
`\label{lemma:sample_complexity}` and Theorem 4.3 `\label{fednpg_admm_converge_rate}`).
-/

public section

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2310_19807

/-! ### Inner-ADMM measurability and direction MSE -/

section AdmmDirectionMse

variable {d : ℕ}

/-- Borel measurability of the closed-form ADMM local agent update `agentUpdate`. -/
theorem measurable_agentUpdate {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin d) (Fin d) ℝ} (hH : Measurable H)
    {g y lam : Ω → EuclideanSpace ℝ (Fin d)}
    (hg : Measurable g) (hy : Measurable y) (hlam : Measurable lam) (ρ : ℝ) :
    Measurable (fun ω ↦ agentUpdate (H ω) (g ω) (y ω) (lam ω) ρ) := by
  simp_rw [agentUpdate_def]
  refine measurable_matVec.comp ((measurable_matrix_inv.comp (Matrix.measurable_iff.mpr fun r c ↦ by
    simp only [Matrix.add_apply]
    exact ((Matrix.measurable_apply (i := r) (j := c)).comp hH).add measurable_const)).prodMk
      ((hg.sub hlam).add (hy.const_smul ρ)))

private theorem measurable_admmInnerStep {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {H : Ω → ι → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ i, Measurable (fun ω ↦ H ω i))
    {g : Ω → ι → EuclideanSpace ℝ (Fin d)} (hg : ∀ i, Measurable (fun ω ↦ g ω i))
    {st : Ω → EuclideanSpace ℝ (Fin d) × (ι → EuclideanSpace ℝ (Fin d))} (hst : Measurable st)
    (ρ : ℝ) : Measurable (fun ω ↦ admmInnerStep (H ω) (g ω) ρ (st ω)) := by
  simp_rw [admmInnerStep_def]
  have hyi : ∀ i : ι, Measurable (fun ω ↦
      agentUpdate (H ω i) (g ω i) (st ω).1 ((st ω).2 i) ρ) := fun i ↦
    measurable_agentUpdate (hH i) (hg i) (measurable_fst.comp hst)
      ((measurable_pi_apply i).comp (measurable_snd.comp hst)) ρ
  have hy : Measurable (fun ω ↦
      serverUpdate (fun i ↦ agentUpdate (H ω i) (g ω i) (st ω).1 ((st ω).2 i) ρ)) := by
    simp_rw [serverUpdate_def]
    exact (Finset.measurable_fun_sum Finset.univ fun i _ ↦ hyi i).const_smul
      (Fintype.card ι : ℝ)⁻¹
  exact hy.prodMk (measurable_pi_iff.mpr fun i ↦ by
    simp_rw [dualUpdate_def]
    exact ((measurable_pi_apply i).comp (measurable_snd.comp hst)).add
      (((hyi i).sub hy).const_smul ρ))

/-- Borel measurability of `T`-step inner consensus ADMM execution `admmInnerRun`. -/
theorem measurable_admmInnerRun {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {H : Ω → ι → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ i, Measurable (fun ω ↦ H ω i))
    {g : Ω → ι → EuclideanSpace ℝ (Fin d)} (hg : ∀ i, Measurable (fun ω ↦ g ω i))
    (ρ : ℝ) : ∀ T : ℕ, Measurable (fun ω ↦ admmInnerRun (H ω) (g ω) ρ T)
  | 0 => by simp only [admmInnerRun_zero]; exact measurable_const
  | T + 1 => by
    simp_rw [admmInnerRun_succ]
    exact measurable_admmInnerStep hH hg (measurable_admmInnerRun hH hg ρ T) ρ

private theorem admm_yT_sub_wHat_sq_le {Ω ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ}
    (hB : 0 < B) {G R γ reg μBar : ℝ} (hG : 0 < G) (hγ1 : γ < 1) (hreg_pos : 0 < reg)
    (hreg_le : reg ≤ G ^ 2) (hμBar_pos : 0 < μBar) (hμBar_le : μBar ≤ 2 * G ^ 2)
    {advHat : Ω → ι → Fin B → ℝ} (hadv : ∀ ω i b, |advHat ω i b| ≤ R / (1 - γ))
    {sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)} (hs : ∀ ω i b, ‖sVec ω i b‖ ≤ G)
    (ω : Ω) (hAvg : ∀ v, μBar * ‖v‖ ^ 2 ≤ ⟪v, matVec (fedEmpiricalFisher reg sVec ω) v⟫) (T : ℕ) :
    let wHat := exactNpgDir (fedEmpiricalFisher reg sVec ω) (fedEmpiricalGrad γ advHat sVec ω)
    let yT := (admmInnerRun (agentEmpiricalFisher reg sVec ω) (agentEmpiricalGrad γ advHat sVec ω)
      (2 * G ^ 2) T).1
    ‖yT - wHat‖ ^ 2 ≤ (1 - μBar / (36 * G ^ 2)) ^ T *
      (1 / (2 * G ^ 2) * (R ^ 2 / (1 - γ) ^ 4) + 3 * (μBar⁻¹ * (G * R / (1 - γ) ^ 2)) ^ 2) := by
  intro wHat yT
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hN_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set G_a : ℝ := Real.sqrt 2 * G
  have hGa_pos : 0 < G_a := by positivity
  have hGa_sq : G_a ^ 2 = 2 * G ^ 2 := by
    dsimp only [G_a]; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hH_psd : ∀ i, (agentEmpiricalFisher reg sVec ω i).PosSemidef := fun i ↦
    agentEmpiricalFisher_posSemidef hreg_pos.le sVec ω i
  have hH_high : ∀ i v, ⟪v, matVec (agentEmpiricalFisher reg sVec ω i) v⟫ ≤ G_a ^ 2 * ‖v‖ ^ 2 :=
    fun i v ↦ by
      rw [hGa_sq]; linarith only [inner_agentEmpiricalFisher_le hB reg hs ω i v,
        mul_le_mul_of_nonneg_right (by linarith only [hreg_le] : G ^ 2 + reg ≤ 2 * G ^ 2)
          (sq_nonneg ‖v‖)]
  have hwHat_eq : wHat = matVec (∑ i : ι, agentEmpiricalFisher reg sVec ω i)⁻¹
      (∑ i : ι, agentEmpiricalGrad γ advHat sVec ω i) := by
    have hHsum_pos := sum_posDef_of_posSemidef_and_avg_lower hreg_pos hH_psd fun v ↦ by
      rw [← fedEmpiricalFisher_def]; exact inner_fedEmpiricalFisher_ge reg sVec ω v
    have h1 : matVec (fedEmpiricalFisher reg sVec ω) wHat = fedEmpiricalGrad γ advHat sVec ω := by
      dsimp only [wHat]; rw [exactNpgDir_def]
      exact matVec_mulVec_inv (posDef_of_quadratic_lower_bound
        (fedEmpiricalFisher_isHermitian reg sVec ω) hreg_pos
        (inner_fedEmpiricalFisher_ge reg sVec ω)) _
    rw [fedEmpiricalFisher_def, fedEmpiricalGrad_def, smul_matVec] at h1
    have h2 := congrArg ((Fintype.card ι : ℝ) • ·) h1
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hN_pos.ne', one_smul, one_smul] at h2
    exact (matVec_inv_mulVec hHsum_pos wHat).symm.trans (by rw [h2])
  have hcon := admmInnerRun_contraction_of_avg_lower hμBar_pos hGa_pos (hGa_sq ▸ hμBar_le)
    (agentEmpiricalGrad γ advHat sVec ω) hH_psd
    (fun v ↦ by rw [← fedEmpiricalFisher_def]; exact hAvg v) hH_high T
  have hynorm : ‖yT - wHat‖ ^ 2 ≤ (1 - μBar / (36 * G ^ 2)) ^ T * admmPrimalDualError G_a 0
      (fun _ ↦ 0) wHat (admmOptimalDual (agentEmpiricalFisher reg sVec ω)
        (agentEmpiricalGrad γ advHat sVec ω) wHat) := by
    rw [show 1 - μBar / (18 * G_a ^ 2) = 1 - μBar / (36 * G ^ 2) by
      rw [hGa_sq]; field_simp [hG.ne']; ring] at hcon
    dsimp only [yT]; rw [← hGa_sq, hwHat_eq]
    exact (norm_sub_sq_le_admmPrimalDualError G_a _ _ _ _).trans hcon
  have hE0_le : admmPrimalDualError G_a 0 (fun _ ↦ 0) wHat
      (admmOptimalDual (agentEmpiricalFisher reg sVec ω)
        (agentEmpiricalGrad γ advHat sVec ω) wHat) ≤
      1 / (2 * G ^ 2) * (R ^ 2 / (1 - γ) ^ 4) + 3 * (μBar⁻¹ * (G * R / (1 - γ) ^ 2)) ^ 2 := by
    have h0 := admmPrimalDualError_zero_le hGa_pos (agentEmpiricalGrad γ advHat sVec ω)
      hH_psd hH_high wHat
    have hsum_g : ∑ i : ι, ‖agentEmpiricalGrad γ advHat sVec ω i‖ ^ 2 ≤
        (Fintype.card ι : ℝ) * (G * R / (1 - γ) ^ 2) ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_agentEmpiricalGrad_le hB hγ1 hadv hs ω i) 2).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    have hterm1 : 2 / ((Fintype.card ι : ℝ) * G_a ^ 4) *
        ∑ i : ι, ‖agentEmpiricalGrad γ advHat sVec ω i‖ ^ 2 ≤
        1 / (2 * G ^ 2) * (R ^ 2 / (1 - γ) ^ 4) :=
      (mul_le_mul_of_nonneg_left hsum_g (by positivity)).trans_eq (by
        rw [show G_a ^ 4 = (G_a ^ 2) ^ 2 by ring, hGa_sq]; field_simp [hN_pos.ne', hG.ne', h1γ.ne'])
    have hwhat_sq : ‖wHat‖ ^ 2 ≤ (μBar⁻¹ * (G * R / (1 - γ) ^ 2)) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2; dsimp only [wHat]; rw [exactNpgDir_def]
      exact (norm_matVec_inv_le_of_quadratic_lower_bound (fedEmpiricalFisher_isHermitian reg sVec ω)
        hμBar_pos hAvg _).trans (mul_le_mul_of_nonneg_left
          (norm_fedEmpiricalGrad_le hB hγ1 hadv hs ω) (inv_nonneg.mpr hμBar_pos.le))
    linarith only [h0, hterm1, hwhat_sq]
  exact hynorm.trans (mul_le_mul_of_nonneg_left hE0_le (pow_nonneg (sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr (by nlinarith only [hμBar_le, sq_nonneg G]))) T))

private theorem admm_yT_sub_wHat_unif_bound {Ω ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ}
    (hB : 0 < B) {G R γ : ℝ} (hG : 0 < G) (hγ1 : γ < 1)
    {advHat : Ω → ι → Fin B → ℝ} (hadv : ∀ ω i b, |advHat ω i b| ≤ R / (1 - γ))
    {sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)} (hs : ∀ ω i b, ‖sVec ω i b‖ ≤ G)
    (T : ℕ) (ω : Ω) :
    let reg := dampedReg G (Fintype.card ι) B
    ‖(admmInnerRun (agentEmpiricalFisher reg sVec ω) (agentEmpiricalGrad γ advHat sVec ω)
        (2 * G ^ 2) T).1 -
      exactNpgDir (fedEmpiricalFisher reg sVec ω) (fedEmpiricalGrad γ advHat sVec ω)‖ ^ 2 ≤
      4 * ((Fintype.card ι : ℝ) * (B : ℝ)) * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4) := by
  intro reg
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set M : ℝ := (Fintype.card ι : ℝ) * (B : ℝ)
  have hNB_ge1 : (1 : ℝ) ≤ M :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr Fintype.card_pos) (Nat.one_le_cast.mpr hB)
  have hreg_pos : 0 < reg := dampedReg_pos hG Fintype.card_pos hB
  have hreg_le : reg ≤ G ^ 2 := dampedReg_le_sq Fintype.card_pos hB
  have hreg_sq : reg ^ 2 = G ^ 4 / M := by
    dsimp only [reg, M]; rw [dampedReg_def, div_pow, Real.sq_sqrt (by positivity)]; ring
  have hle := admm_yT_sub_wHat_sq_le hB hG hγ1 hreg_pos hreg_le hreg_pos
    (by linarith [hreg_le, sq_nonneg G]) hadv hs ω (inner_fedEmpiricalFisher_ge reg sVec ω) T
  have hpow1 : (1 - reg / (36 * G ^ 2)) ^ T ≤ 1 := pow_le_one₀
    (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [hreg_le, sq_nonneg G])))
    (by linarith only [div_pos hreg_pos (by positivity : 0 < 36 * G ^ 2)])
  have hterm1 : 1 / (2 * G ^ 2) * (R ^ 2 / (1 - γ) ^ 4) ≤ M * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4) :=
    ((by field_simp [hG.ne', h1γ.ne'] : 1 / (2 * G ^ 2) * (R ^ 2 / (1 - γ) ^ 4) =
      (1 / 2) * (R ^ 2 / (G ^ 2 * (1 - γ) ^ 4))) ▸ mul_le_mul_of_nonneg_right
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (by positivity)).trans
      ((mul_le_mul_of_nonneg_right hNB_ge1 (by positivity)).trans_eq (by ring))
  have hterm2 : (reg⁻¹ * (G * R / (1 - γ) ^ 2)) ^ 2 = M * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4) := by
    rw [mul_pow, inv_pow, div_pow, hreg_sq]; field_simp [hG.ne', h1γ.ne']
  have h1 := hle.trans (mul_le_mul_of_nonneg_right hpow1 (by positivity))
  rw [one_mul, hterm2] at h1
  linarith only [h1, hterm1, (by ring :
    M * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4) + 3 * (M * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4)) =
      4 * M * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4))]

private theorem integrable_admm_yT_sub_wHat_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ} (hB : 0 < B)
    {G R γ : ℝ} (hG : 0 < G) (hγ1 : γ < 1) {advHat : Ω → ι → Fin B → ℝ}
    (hadv_meas : ∀ i b, Measurable (fun ω ↦ advHat ω i b))
    (hadv : ∀ ω i b, |advHat ω i b| ≤ R / (1 - γ))
    {sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)}
    (hs_meas : ∀ i b, Measurable (fun ω ↦ sVec ω i b)) (hs : ∀ ω i b, ‖sVec ω i b‖ ≤ G) (T : ℕ) :
    let reg := dampedReg G (Fintype.card ι) B
    Integrable (fun ω ↦ ‖(admmInnerRun (agentEmpiricalFisher reg sVec ω)
        (agentEmpiricalGrad γ advHat sVec ω) (2 * G ^ 2) T).1 -
      exactNpgDir (fedEmpiricalFisher reg sVec ω) (fedEmpiricalGrad γ advHat sVec ω)‖ ^ 2) μ :=
  Integrable.of_bound
    ((((measurable_fst.comp (measurable_admmInnerRun
      (measurable_agentEmpiricalFisher (dampedReg G (Fintype.card ι) B) hs_meas)
      (measurable_agentEmpiricalGrad γ hadv_meas hs_meas) (2 * G ^ 2) T)).sub
      (by simp_rw [exactNpgDir_def]; exact measurable_matVec.comp ((measurable_matrix_inv.comp
        (measurable_fedEmpiricalFisher _ hs_meas)).prodMk
        (measurable_fedEmpiricalGrad γ hadv_meas hs_meas)))).norm).pow_const
      2).aestronglyMeasurable
    (4 * ((Fintype.card ι : ℝ) * (B : ℝ)) * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4))
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact admm_yT_sub_wHat_unif_bound hB hG hγ1 hadv hs T ω)

private theorem admm_yT_sub_wHat_mse_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ} (hB : 0 < B)
    {G R μF γ : ℝ} (hG : 0 < G) (hμF : 0 < μF) (hγ1 : γ < 1) (hμG : μF ≤ G ^ 2)
    {FTrue : Matrix (Fin d) (Fin d) ℝ} (hFTrue_low : ∀ v, μF * ‖v‖ ^ 2 ≤ ⟪v, matVec FTrue v⟫)
    {advHat : Ω → ι → Fin B → ℝ} (hadv_meas : ∀ i b, Measurable (fun ω ↦ advHat ω i b))
    (hadv : ∀ ω i b, |advHat ω i b| ≤ R / (1 - γ))
    {sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)}
    (hs_meas : ∀ i b, Measurable (fun ω ↦ sVec ω i b)) (hs : ∀ ω i b, ‖sVec ω i b‖ ≤ G)
    (h4th_mom : ∫ ω, (frobNormSq (fedEmpiricalFisher 0 sVec ω - FTrue)) ^ 2 ∂μ ≤
      48 * G ^ 8 / ((Fintype.card ι : ℝ) * (B : ℝ)) ^ 2)
    (T : ℕ) :
    let reg := dampedReg G (Fintype.card ι) B
    let wHat := fun ω ↦ exactNpgDir (fedEmpiricalFisher reg sVec ω)
      (fedEmpiricalGrad γ advHat sVec ω)
    let yT := fun ω ↦ (admmInnerRun (agentEmpiricalFisher reg sVec ω)
      (agentEmpiricalGrad γ advHat sVec ω) (2 * G ^ 2) T).1
    ∫ ω, ‖yT ω - wHat ω‖ ^ 2 ∂μ ≤
      13 * (1 - μF / (72 * G ^ 2)) ^ T * (G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4)) +
        3072 * G ^ 10 * R ^ 2 / (μF ^ 6 * ((Fintype.card ι : ℝ) * (B : ℝ)) * (1 - γ) ^ 4) := by
  intro reg wHat yT
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set M : ℝ := (Fintype.card ι : ℝ) * (B : ℝ)
  have hM_pos : 0 < M := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr hB)
  have hreg_pos : 0 < reg := dampedReg_pos hG Fintype.card_pos hB
  have hq0 : 0 ≤ 1 - μF / (72 * G ^ 2) := sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr (by nlinarith only [hμG, sq_nonneg G]))
  have hgood_admm : ∀ ω : Ω, frobNormSq (fedEmpiricalFisher 0 sVec ω - FTrue) ≤ μF ^ 2 / 4 →
      ‖yT ω - wHat ω‖ ^ 2 ≤
        13 * (1 - μF / (72 * G ^ 2)) ^ T * (G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4)) := by
    intro ω hgood
    have hAvg : ∀ v, (μF / 2) * ‖v‖ ^ 2 ≤
        ⟪v, matVec (fedEmpiricalFisher reg sVec ω) v⟫ := fun v ↦ by
      rw [fedEmpiricalFisher_reg_eq_add, add_matVec, smul_matVec, one_matVec, inner_add_right,
        inner_smul_right, real_inner_self_eq_norm_sq]
      linarith [inner_matVec_ge_half_of_frobNormSq_le hμF hFTrue_low hgood v,
        mul_nonneg hreg_pos.le (sq_nonneg ‖v‖)]
    have hle := admm_yT_sub_wHat_sq_le hB hG hγ1 hreg_pos (dampedReg_le_sq Fintype.card_pos hB)
      (half_pos hμF) (by linarith only [hμF, hμG]) hadv hs ω hAvg T
    have hterm1 := (mul_le_mul_of_nonneg_right (show 1 / (2 * G ^ 2) ≤ G ^ 2 / μF ^ 2 by
      rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hμF)]
      nlinarith only [hμF, hμG, sq_nonneg G])
      (by positivity : 0 ≤ R ^ 2 / (1 - γ) ^ 4)).trans_eq (div_mul_div_comm _ _ _ _)
    have hterm2 : ((μF / 2)⁻¹ * (G * R / (1 - γ) ^ 2)) ^ 2 =
        4 * G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4) := by
      rw [inv_div, mul_pow, div_pow, div_pow]; field_simp [hμF.ne', h1γ.ne']; ring
    have hsum : G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4) +
        3 * (4 * G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4)) =
        13 * (G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4)) := by ring
    rw [show 1 - (μF / 2) / (36 * G ^ 2) = 1 - μF / (72 * G ^ 2) by ring, hterm2] at hle
    have hsum_le : 1 / (2 * G ^ 2) * (R ^ 2 / (1 - γ) ^ 4) +
        3 * (4 * G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4)) ≤
        13 * (G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4)) := by linarith only [hterm1, hsum]
    exact hle.trans ((mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hq0 T)).trans_eq (by ring))
  set Cgood : ℝ := 13 * (1 - μF / (72 * G ^ 2)) ^ T * (G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4))
  have hint_4th := integrable_frobNormSq_fedEmpiricalFisher_sub_sq μ hB hs_meas hs FTrue
  let coeff : ℝ := 16 / μF ^ 4 * (4 * M * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4))
  have hpt : ∀ ω : Ω, ‖yT ω - wHat ω‖ ^ 2 ≤ Cgood +
      coeff * (frobNormSq (fedEmpiricalFisher 0 sVec ω - FTrue)) ^ 2 := fun ω ↦ by
    by_cases hcond : frobNormSq (fedEmpiricalFisher 0 sVec ω - FTrue) ≤ μF ^ 2 / 4
    · linarith only [hgood_admm ω hcond,
        (by positivity : 0 ≤ coeff * (frobNormSq (fedEmpiricalFisher 0 sVec ω - FTrue)) ^ 2)]
    · have hmarkov :
          1 ≤ (16 / μF ^ 4) * (frobNormSq (fedEmpiricalFisher 0 sVec ω - FTrue)) ^ 2 := by
        linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (lt_of_not_ge hcond).le 2) (by positivity : 0 ≤ 16 / μF ^ 4),
          (by field_simp [hμF.ne']; ring : (16 / μF ^ 4) * (μF ^ 2 / 4) ^ 2 = 1)]
      have hunif : ‖yT ω - wHat ω‖ ^ 2 ≤ 4 * M * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4) :=
        admm_yT_sub_wHat_unif_bound hB hG hγ1 hadv hs T ω
      have hbad_eq : ((16 / μF ^ 4) * (frobNormSq (fedEmpiricalFisher 0 sVec ω - FTrue)) ^ 2) *
          (4 * M * R ^ 2 / (G ^ 2 * (1 - γ) ^ 4)) =
          coeff * (frobNormSq (fedEmpiricalFisher 0 sVec ω - FTrue)) ^ 2 := by
        dsimp only [coeff]; ring
      linarith only [hunif.trans ((le_mul_of_one_le_left (by positivity) hmarkov).trans_eq hbad_eq),
        (by positivity : 0 ≤ Cgood)]
  have h_rhs : Integrable (fun ω ↦ Cgood +
      coeff * (frobNormSq (fedEmpiricalFisher 0 sVec ω - FTrue)) ^ 2) μ :=
    (integrable_const Cgood).add (hint_4th.const_mul _)
  have hmono := integral_mono
    (integrable_admm_yT_sub_wHat_sq μ hB hG hγ1 hadv_meas hadv hs_meas hs T) h_rhs hpt
  rw [integral_add (integrable_const _) (hint_4th.const_mul _),
    show (∫ _ : Ω, Cgood ∂μ) = Cgood by simp, integral_const_mul] at hmono
  have hG6_le : G ^ 6 / μF ^ 4 ≤ G ^ 10 / μF ^ 6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hμG2 : μF ^ 2 ≤ G ^ 4 := by nlinarith only [hμF, hμG]
    nlinarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hμG2 (by positivity : 0 ≤ G ^ 6)) (by positivity : 0 ≤ μF ^ 4)]
  have hbad_le : coeff * (48 * G ^ 8 / M ^ 2) ≤
      3072 * G ^ 10 * R ^ 2 / (μF ^ 6 * M * (1 - γ) ^ 4) := by
    rw [show coeff * (48 * G ^ 8 / M ^ 2) =
        3072 * (G ^ 6 / μF ^ 4) * (R ^ 2 / (M * (1 - γ) ^ 4)) from by
      dsimp only [coeff]; field_simp [hμF.ne', hG.ne', hM_pos.ne', h1γ.ne']; ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG6_le (by norm_num))
      (by positivity : 0 ≤ R ^ 2 / (M * (1 - γ) ^ 4))).trans_eq
      (by field_simp [hμF.ne', hM_pos.ne', h1γ.ne'])
  exact hmono.trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_left h4th_mom (by positivity)).trans hbad_le))

/-- Combined `T`-inner-step ADMM + damped empirical Fisher MSE bound: running `T` inner ADMM
iterations on `(agentEmpiricalFisher reg sVec ω, agentEmpiricalGrad γ advHat sVec ω)` with penalty
`ρ = 2 * G^2` and `reg = dampedReg G (Fintype.card ι) B` achieves geometric inner-loop decay
`(1 - μF / (72 * G^2))^T` plus `O(1 / (N * B * (1 - γ)^4))` statistical MSE with zero pointwise
empirical curvature assumption on any probability measure space `(Ω, μ)`. -/
theorem fedEmpirical_admm_direction_mse_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [Nonempty ι] {B : ℕ}
    (hd : 1 ≤ d) (hB : 0 < B)
    {G R μF γ : ℝ} (hG : 0 < G) (hμF : 0 < μF) (hγ1 : γ < 1)
    {FTrue : Matrix (Fin d) (Fin d) ℝ} (hFTrue_herm : FTrue.IsHermitian)
    (hFTrue_low : ∀ v : EuclideanSpace ℝ (Fin d), μF * ‖v‖ ^ 2 ≤ ⟪v, matVec FTrue v⟫)
    {gradTrue : EuclideanSpace ℝ (Fin d)} (hgrad : ‖gradTrue‖ ≤ G * R / (1 - γ) ^ 2)
    {advHat : Ω → ι → Fin B → ℝ} (hadv_meas : ∀ i b, Measurable (fun ω ↦ advHat ω i b))
    (hadv : ∀ ω i b, |advHat ω i b| ≤ R / (1 - γ))
    {sVec : Ω → ι → Fin B → EuclideanSpace ℝ (Fin d)}
    (hs_meas : ∀ i b, Measurable (fun ω ↦ sVec ω i b))
    (hs : ∀ ω i b, ‖sVec ω i b‖ ≤ G)
    (hunbiased_g : ∀ i b,
      ∫ ω, samplePolicyGrad γ (advHat ω i b) (sVec ω i b) ∂μ = gradTrue)
    (horth_g : ∀ p₁ p₂ : ι × Fin B, p₁ ≠ p₂ →
      ∫ ω, ⟪samplePolicyGrad γ (advHat ω p₁.1 p₁.2) (sVec ω p₁.1 p₁.2) - gradTrue,
        samplePolicyGrad γ (advHat ω p₂.1 p₂.2) (sVec ω p₂.1 p₂.2) - gradTrue⟫ ∂μ = 0)
    (hunbiased_F : ∀ i b r c, ∫ ω, sampleFisherMatrix (sVec ω i b) r c ∂μ = FTrue r c)
    (horth_F : ∀ p₁ p₂ : ι × Fin B, p₁ ≠ p₂ →
      ∫ ω, ⟪matVec (sampleFisherMatrix (sVec ω p₁.1 p₁.2)) (exactNpgDir FTrue gradTrue) -
          matVec FTrue (exactNpgDir FTrue gradTrue),
        matVec (sampleFisherMatrix (sVec ω p₂.1 p₂.2)) (exactNpgDir FTrue gradTrue) -
          matVec FTrue (exactNpgDir FTrue gradTrue)⟫ ∂μ = 0)
    (h4th_F : ∀ p₁ p₂ p₃ p₄ : ι × Fin B, HasIsolatedIndex p₁ p₂ p₃ p₄ →
      ∫ ω, frobInner (sampleFisherMatrix (sVec ω p₁.1 p₁.2) - FTrue)
          (sampleFisherMatrix (sVec ω p₂.1 p₂.2) - FTrue) *
        frobInner (sampleFisherMatrix (sVec ω p₃.1 p₃.2) - FTrue)
          (sampleFisherMatrix (sVec ω p₄.1 p₄.2) - FTrue) ∂μ = 0)
    (T : ℕ) :
    let reg := dampedReg G (Fintype.card ι) B
    ∫ ω, ‖(admmInnerRun (agentEmpiricalFisher reg sVec ω)
          (agentEmpiricalGrad γ advHat sVec ω) (2 * G ^ 2) T).1 -
        exactNpgDir FTrue gradTrue‖ ^ 2 ∂μ ≤
      26 * (1 - μF / (72 * G ^ 2)) ^ T * (G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4)) +
        12368 * G ^ 10 * R ^ 2 /
          (μF ^ 6 * (Fintype.card ι : ℝ) * (B : ℝ) * (1 - γ) ^ 4) := by
  classical
  intro reg
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hN_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB_pos : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hreg_pos : 0 < reg := dampedReg_pos hG Fintype.card_pos hB
  have hμG : μF ≤ G ^ 2 := muF_le_sq_of_quadratic_bounds hd hFTrue_low
    (inner_matVec_le_of_unbiased_sampleFisherMatrix μ (hs_meas (Classical.arbitrary ι) ⟨0, hB⟩)
      (fun ω ↦ hs ω _ _) (hunbiased_F (Classical.arbitrary ι) ⟨0, hB⟩))
  set wStar := exactNpgDir FTrue gradTrue
  let wHat : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    exactNpgDir (fedEmpiricalFisher reg sVec ω) (fedEmpiricalGrad γ advHat sVec ω)
  let yT : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (admmInnerRun (agentEmpiricalFisher reg sVec ω) (agentEmpiricalGrad γ advHat sVec ω)
      (2 * G ^ 2) T).1
  have hadmm_mse : ∫ ω, ‖yT ω - wHat ω‖ ^ 2 ∂μ ≤
      13 * (1 - μF / (72 * G ^ 2)) ^ T * (G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4)) +
        3072 * G ^ 10 * R ^ 2 /
          (μF ^ 6 * ((Fintype.card ι : ℝ) * (B : ℝ)) * (1 - γ) ^ 4) :=
    admm_yT_sub_wHat_mse_le μ hB hG hμF hγ1 hμG hFTrue_low hadv_meas hadv
      hs_meas hs (federated_fisher_frob_fourth_moment_le μ hB hs_meas hs hunbiased_F h4th_F) T
  have hstat_mse : ∫ ω, ‖wHat ω - wStar‖ ^ 2 ∂μ ≤ 3112 * G ^ 10 * R ^ 2 /
      (μF ^ 6 * ((Fintype.card ι : ℝ) * (B : ℝ)) * (1 - γ) ^ 4) :=
    (fedEmpirical_npg_direction_sample_complexity μ hd hB hG hμF hγ1 hFTrue_herm hFTrue_low
      hgrad hadv_meas hadv hs_meas hs hunbiased_g horth_g hunbiased_F horth_F h4th_F).1.trans_eq
      (by rw [npgDampedSampleConst_def]; field_simp [hμF.ne', hN_pos.ne', hB_pos.ne', h1γ.ne'])
  have hint_yT_wHat := integrable_admm_yT_sub_wHat_sq μ hB hG hγ1 hadv_meas hadv hs_meas hs T
  have hint_wHat_wStar := integrable_norm_exactNpgDir_sub_sq μ hreg_pos
    (measurable_fedEmpiricalFisher reg hs_meas) (fedEmpiricalFisher_isHermitian reg sVec)
    (inner_fedEmpiricalFisher_ge reg sVec) (measurable_fedEmpiricalGrad γ hadv_meas hs_meas)
    (norm_fedEmpiricalGrad_le hB hγ1 hadv hs) wStar
  have hcomb : ∀ ω : Ω, ‖yT ω - wStar‖ ^ 2 ≤ 2 * ‖yT ω - wHat ω‖ ^ 2 + 2 * ‖wHat ω - wStar‖ ^ 2 :=
    fun ω ↦ by
      have hy := norm_add_sq_le_young (yT ω - wHat ω) (wHat ω - wStar) zero_lt_one
      norm_num at hy; exact hy
  have h_sum_int : Integrable (fun ω ↦ 2 * ‖yT ω - wHat ω‖ ^ 2 + 2 * ‖wHat ω - wStar‖ ^ 2) μ :=
    (hint_yT_wHat.const_mul 2).add (hint_wHat_wStar.const_mul 2)
  have htot : ∫ ω, ‖yT ω - wStar‖ ^ 2 ∂μ ≤
      2 * ∫ ω, ‖yT ω - wHat ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖wHat ω - wStar‖ ^ 2 ∂μ :=
    (integral_mono (h_sum_int.mono'
      ((((measurable_fst.comp (measurable_admmInnerRun (measurable_agentEmpiricalFisher reg hs_meas)
        (measurable_agentEmpiricalGrad γ hadv_meas hs_meas) (2 * G ^ 2) T)).sub
        measurable_const).norm.pow_const 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg _)]; exact hcomb ω)) h_sum_int hcomb).trans_eq
      (by rw [integral_add (hint_yT_wHat.const_mul 2) (hint_wHat_wStar.const_mul 2),
        integral_const_mul, integral_const_mul])
  dsimp only [yT, wHat, reg, wStar] at htot hadmm_mse hstat_mse ⊢
  linarith only [htot, hadmm_mse, hstat_mse, (by ring :
    2 * (13 * (1 - μF / (72 * G ^ 2)) ^ T * (G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4)) +
      3072 * G ^ 10 * R ^ 2 / (μF ^ 6 * ((Fintype.card ι : ℝ) * (B : ℝ)) * (1 - γ) ^ 4)) +
      2 * (3112 * G ^ 10 * R ^ 2 / (μF ^ 6 * ((Fintype.card ι : ℝ) * (B : ℝ)) * (1 - γ) ^ 4)) =
      26 * (1 - μF / (72 * G ^ 2)) ^ T * (G ^ 2 * R ^ 2 / (μF ^ 2 * (1 - γ) ^ 4)) +
        12368 * G ^ 10 * R ^ 2 / (μF ^ 6 * (Fintype.card ι : ℝ) * (B : ℝ) * (1 - γ) ^ 4))]

end AdmmDirectionMse

end Papers.arxiv_2310_19807
