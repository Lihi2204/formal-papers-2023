module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Studying Hopfield models
   via fully lifted random duality theory", arXiv:2312.00071v1,
   https://arxiv.org/abs/2312.00071. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00071.DualQDerivatives

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exact `c_k` Derivatives of the Lifted Dual Potential `barPsiRd`

Under standard Lean axioms, this module completes the Section 3 parameter calculus of Stojnic
(*Studying Hopfield models via fully lifted random duality theory*, `arXiv:2312.00071v1`)
on top of `DualQDerivatives.lean` by establishing exact differentiability of `wBinSeq`, `phiBin`,
`barPsiRdTheta`, and `barPsiRd` with respect to every inner cascade exponent `c (j.castSucc.succ)`:

- `wBinSeqCDeriv` and `hasDerivAt_wBinSeq_c`;
- `phiBinCDeriv` and `hasDerivAt_phiBin_c`;
- `thetaSeq_update_c`, `barPsiRdCDeriv`, `hasDerivAt_barPsiRdTheta_c`, `hasDerivAt_barPsiRd_c`.

## Main declarations

- `Papers.«arxiv-2312.00071».wBinSeqCDeriv`,
  `Papers.«arxiv-2312.00071».hasDerivAt_wBinSeq_c`,
  `Papers.«arxiv-2312.00071».phiBinCDeriv`,
  `Papers.«arxiv-2312.00071».hasDerivAt_phiBin_c`,
  `Papers.«arxiv-2312.00071».thetaSeq_update_c`,
  `Papers.«arxiv-2312.00071».barPsiRdCDeriv`,
  `Papers.«arxiv-2312.00071».hasDerivAt_barPsiRdTheta_c`,
  `Papers.«arxiv-2312.00071».hasDerivAt_barPsiRd_c`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2312_00071

/-! ### 1. Recursive `c`-derivative of `wBinSeq` and uniform bounds -/

/-- Recursive `c (j.castSucc.succ)` derivative kernel of `wBinSeq d q c h`. -/
@[expose] def wBinSeqCDeriv :
    ∀ {d : ℕ}, (Fin (d + 2) → ℝ) → (Fin (d + 2) → ℝ) → Fin d → ℝ → ℝ
  | 0, _, _, j, _ => Fin.elim0 j
  | d + 1, q, c, j, h => Fin.lastCases
      ((c (Fin.last d).succ.castSucc)⁻¹ *
        (phiOpBinLevel d q c h
            (wBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)) -
          wBinSeq (d + 1) q c h))
      (fun i : Fin d ↦ phiOpBinLevel d q c h
        (wBinSeqCDeriv (fun k ↦ q k.castSucc) (fun k ↦ c k.castSucc) i))
      j

lemma wBinSeqCDeriv_last {d : ℕ} (q c : Fin (d + 3) → ℝ) (h : ℝ) :
    wBinSeqCDeriv q c (Fin.last d) h =
      (c (Fin.last d).succ.castSucc)⁻¹ *
        (phiOpBinLevel d q c h
            (wBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)) -
          wBinSeq (d + 1) q c h) := by
  rw [wBinSeqCDeriv, Fin.lastCases_last]

lemma wBinSeqCDeriv_castSucc {d : ℕ} (q c : Fin (d + 3) → ℝ) (i : Fin d) (h : ℝ) :
    wBinSeqCDeriv q c i.castSucc h =
      phiOpBinLevel d q c h
        (wBinSeqCDeriv (fun k ↦ q k.castSucc) (fun k ↦ c k.castSucc) i) := by
  rw [wBinSeqCDeriv, Fin.lastCases_castSucc]

private lemma update_castSucc_succ_castSucc {d : ℕ} (c : Fin (d + 3) → ℝ)
    (i : Fin d) (t : ℝ) :
    (fun m : Fin (d + 2) ↦ Function.update c i.castSucc.castSucc.succ t m.castSucc) =
      Function.update (fun m : Fin (d + 2) ↦ c m.castSucc) i.castSucc.succ t := by
  have hidx : i.castSucc.castSucc.succ = (i.castSucc.succ : Fin (d + 2)).castSucc :=
    Fin.ext rfl
  rw [hidx, update_castSucc_of_castSucc]

private lemma exp_mul_wBinSeq_eq_rpow' {d : ℕ} (q c : Fin (d + 2) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin d, 0 < c k.castSucc.succ) (c_num h : ℝ) :
    Real.exp (c_num * wBinSeq d q c h) =
      (zetaBinSeq d q c h) ^ (c_num / c (Fin.last d).castSucc) := by
  have hzp := (zetaBinSeq_pos_cont_bound d q c hc0 hc_in).2.1 h
  have hc_ne : c (Fin.last d).castSucc ≠ 0 := by
    cases d with
    | zero => simpa using hc0.ne'
    | succ d' => exact (hc_in (Fin.last d')).ne'
  rw [wBinSeq_def, Real.rpow_def_of_pos hzp]
  congr 1; field_simp [hc_ne]

private lemma wBinSeqCDeriv_meas_and_bound :
    ∀ (d : ℕ) (q c : Fin (d + 2) → ℝ) (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ)
      (j : Fin d) {c_lo c_hi : ℝ} (_ : 0 < c_lo) (_ : c_lo ≤ c_hi),
      (∀ t ∈ Ioo c_lo c_hi, Measurable (wBinSeqCDeriv q (Function.update c j.castSucc.succ t) j)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioo c_lo c_hi, ∀ h : ℝ,
        |wBinSeqCDeriv q (Function.update c j.castSucc.succ t) j h| ≤ M
  | 0, _, _, _, _, j, _, _, _, _ => Fin.elim0 j
  | d + 1, q, c, hc0, hc_in, j, c_lo, c_hi, hc_lo, _hc_hi => by
      let q' : Fin (d + 2) → ℝ := fun i ↦ q i.castSucc
      let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
      refine Fin.lastCases (motive := fun j : Fin (d + 1) ↦
          (∀ t ∈ Ioo c_lo c_hi,
            Measurable (wBinSeqCDeriv q (Function.update c j.castSucc.succ t) j)) ∧
          ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioo c_lo c_hi, ∀ h : ℝ,
            |wBinSeqCDeriv q (Function.update c j.castSucc.succ t) j h| ≤ M) ?_
        (fun i : Fin d ↦ ?_) j
      · let idx : Fin (d + 3) := (Fin.last d).castSucc.succ
        let a : ℝ := sflCk q (Fin.last d).castSucc
        let g : ℝ → ℝ := wBinSeq d q' c'
        have hg_cont : Continuous g := wBinSeq_continuous hc0 (fun k ↦ hc_in k.castSucc)
        have hg_lip : ∀ x y, |g x - g y| ≤ |x - y| :=
          abs_wBinSeq_sub_le hc0 (fun k ↦ hc_in k.castSucc)
        let K_inv : ℝ := (∫ w : ℝ, Real.exp (-(c_hi * |a|) * |w|) ∂(gaussianReal 0 1))⁻¹
        have hint_lo : Integrable (fun w : ℝ ↦ Real.exp (-(c_hi * |a|) * |w|))
            (gaussianReal 0 1) := integrable_exp_mul_abs_gaussianReal (-(c_hi * |a|))
        have hI_lo_pos :
            0 < ∫ w : ℝ, Real.exp (-(c_hi * |a|) * |w|) ∂(gaussianReal 0 1) := by
          rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun w ↦ (Real.exp_pos _).le)
              hint_lo,
            show Function.support (fun w ↦ Real.exp (-(c_hi * |a|) * |w|)) = Set.univ from by
              ext w; simp [(Real.exp_pos _).ne'],
            measure_univ]
          exact zero_lt_one
        have hint_hi : Integrable (fun w : ℝ ↦ Real.exp ((c_hi * |a|) * |w|))
            (gaussianReal 0 1) := integrable_exp_mul_abs_gaussianReal (c_hi * |a|)
        have hI_hi_pos :
            0 < ∫ w : ℝ, Real.exp ((c_hi * |a|) * |w|) ∂(gaussianReal 0 1) := by
          rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun w ↦ (Real.exp_pos _).le)
              hint_hi,
            show Function.support (fun w ↦ Real.exp ((c_hi * |a|) * |w|)) = Set.univ from by
              ext w; simp [(Real.exp_pos _).ne'],
            measure_univ]
          exact zero_lt_one
        let I_z : ℝ :=
          ∫ z : ℝ, (|a| * |z|) * Real.exp ((c_hi * |a|) * |z|) ∂(gaussianReal 0 1)
        let M₁ : ℝ := K_inv * I_z
        let M₂ : ℝ := c_lo⁻¹ * max
          |Real.log (∫ w : ℝ, Real.exp (-(c_hi * |a|) * |w|) ∂(gaussianReal 0 1))|
          |Real.log (∫ w : ℝ, Real.exp ((c_hi * |a|) * |w|) ∂(gaussianReal 0 1))|
        let M : ℝ := c_lo⁻¹ * (M₁ + M₂)
        have hM_nn : 0 ≤ M := by
          have hI_z_nn : 0 ≤ I_z := integral_nonneg fun z ↦ mul_nonneg
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le
          have hK_nn : 0 ≤ K_inv := inv_nonneg.mpr hI_lo_pos.le
          have hM1 : 0 ≤ M₁ := mul_nonneg hK_nn hI_z_nn
          have hM2 : 0 ≤ M₂ :=
            mul_nonneg (inv_nonneg.mpr hc_lo.le) (le_max_of_le_left (abs_nonneg _))
          exact mul_nonneg (inv_nonneg.mpr hc_lo.le) (add_nonneg hM1 hM2)
        refine ⟨fun t ht ↦ ?_, M, hM_nn, fun t ht h ↦ ?_⟩
        · let ct := Function.update c idx t
          have hct_pos : ∀ k : Fin (d + 1), 0 < ct k.castSucc.succ := fun k ↦ by
            by_cases hk : k.castSucc.succ = idx
            · rw [hk]; dsimp only [ct]; rw [Function.update_self]; exact lt_trans hc_lo ht.1
            · dsimp only [ct]; rw [Function.update_of_ne hk]; exact hc_in k
          have hct0 : ct 0 = c 0 := by
            dsimp only [ct]; rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]
          have hzc := (zetaBinSeq_pos_cont_bound d (fun i ↦ q i.castSucc)
            (fun i ↦ ct i.castSucc) (hct0 ▸ hc0) (fun k ↦ hct_pos k.castSucc)).1
          have hZc := (zetaBinSeq_pos_cont_bound (d + 1) q ct (hct0 ▸ hc0) hct_pos).1
          have hw_eq : wBinSeqCDeriv q ct (Fin.last d) = fun h ↦
              (ct idx)⁻¹ * ((∫ z : ℝ, ((zetaBinSeq d q' (fun i ↦ ct i.castSucc)
                (h + a * z)) ^ (ct idx / ct (Fin.last d).castSucc.castSucc) /
                zetaBinSeq (d + 1) q ct h) * wBinSeq d q' (fun i ↦ ct i.castSucc) (h + a * z)
                ∂(gaussianReal 0 1)) - wBinSeq (d + 1) q ct h) := by
            ext h; rw [wBinSeqCDeriv_last, phiOpBinLevel_def]; rfl
          change Measurable (wBinSeqCDeriv q ct (Fin.last d))
          rw [hw_eq]
          have hker_m : Measurable (Function.uncurry fun h z : ℝ ↦
              ((zetaBinSeq d q' (fun i ↦ ct i.castSucc) (h + a * z)) ^
                (ct idx / ct (Fin.last d).castSucc.castSucc) /
                zetaBinSeq (d + 1) q ct h) *
                wBinSeq d q' (fun i ↦ ct i.castSucc) (h + a * z)) :=
            (((hzc.measurable.comp (by fun_prop)).pow_const _).div
              (hZc.measurable.comp measurable_fst)).mul
              ((wBinSeq_continuous (q := q') (c := fun i ↦ ct i.castSucc) (hct0 ▸ hc0)
                (fun k ↦ hct_pos k.castSucc)).measurable.comp (by fun_prop))
          have hPhi_m : Measurable fun h ↦ ∫ z : ℝ,
              ((zetaBinSeq d q' (fun i ↦ ct i.castSucc) (h + a * z)) ^
                (ct idx / ct (Fin.last d).castSucc.castSucc) /
                zetaBinSeq (d + 1) q ct h) *
                wBinSeq d q' (fun i ↦ ct i.castSucc) (h + a * z)
              ∂(gaussianReal 0 1) :=
            hker_m.stronglyMeasurable.integral_prod_right.measurable
          exact measurable_const.mul (hPhi_m.sub
            (wBinSeq_continuous (hct0 ▸ hc0) hct_pos).measurable)
        · let ct := Function.update c idx t
          have ht_pos : 0 < t := lt_trans hc_lo ht.1
          have hct_pos : ∀ k : Fin (d + 1), 0 < ct k.castSucc.succ := fun k ↦ by
            by_cases hk : k.castSucc.succ = idx
            · rw [hk]; dsimp only [ct]; rw [Function.update_self]; exact ht_pos
            · dsimp only [ct]; rw [Function.update_of_ne hk]; exact hc_in k
          have hct0 : ct 0 = c 0 := by
            dsimp only [ct]; rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]
          have hct_last : ct (Fin.last d).succ.castSucc = t := by
            dsimp only [ct]
            rw [show (Fin.last d).succ.castSucc = idx from rfl, Function.update_self]
          have hct'_eq : ∀ k : Fin (d + 1), ct k.castSucc.castSucc = c' k.castSucc :=
            fun k ↦ by
              dsimp only [ct, c']
              rw [Function.update_of_ne (Fin.ext_iff.ne.mpr (by simp [idx]; omega))]
          have hg_eq : wBinSeq d q' (fun i ↦ ct i.castSucc) = g := by
            ext y; exact wBinSeq_congr_params (fun _ ↦ rfl) hct'_eq y
          have hg_z_int : Integrable (fun z : ℝ ↦
              gibbsWeightBin d q ct h z * (g (h + a * z) - g h)) (gaussianReal 0 1) := by
            have hzw := gibbsWeightBin_le_exp q ct (hct0 ▸ hc0) hct_pos
              (C_hi := c_hi) (A_hi := |a|) (by rw [hct_last]; exact ht.2.le) le_rfl h
            have hgb := (integrable_one_add_abs_exp_gaussianReal 0 (c_hi * |a|)).const_mul
              (K_inv * max |a| 1)
            refine hgb.mono' ?_ (ae_of_all _ fun z ↦ ?_)
            · have hzc := (zetaBinSeq_pos_cont_bound d q' (fun i ↦ ct i.castSucc) (hct0 ▸ hc0)
                (fun k ↦ hct_pos k.castSucc)).1
              exact ((((hzc.measurable.comp (by fun_prop)).pow_const _).div
                measurable_const).mul
                ((hg_cont.measurable.comp (by fun_prop)).sub
                  measurable_const)).aestronglyMeasurable
            · rw [Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (gibbsWeightBin_nonneg q ct (hct0 ▸ hc0) hct_pos h z)]
              have hdiff : |g (h + a * z) - g h| ≤ |a| * |z| := by
                have h1 := hg_lip (h + a * z) h; rwa [add_sub_cancel_left, abs_mul] at h1
              have h1 : |a| * |z| ≤ max |a| 1 * (1 + |z|) :=
                mul_le_mul (le_max_left _ _) (by linarith) (abs_nonneg _) (by positivity)
              have hK_nn : 0 ≤ K_inv := inv_nonneg.mpr hI_lo_pos.le
              calc gibbsWeightBin d q ct h z * |g (h + a * z) - g h|
                  ≤ (K_inv * Real.exp ((c_hi * |a|) * |z|)) * (|a| * |z|) :=
                    mul_le_mul (hzw z) hdiff (abs_nonneg _) (by positivity)
                _ ≤ (K_inv * Real.exp ((c_hi * |a|) * |z|)) * (max |a| 1 * (1 + |z|)) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = (K_inv * max |a| 1) * ((1 + |z|) * Real.exp (0 + (c_hi * |a|) * |z|)) := by
                    rw [zero_add]; ring
          have h1_int : Integrable (fun z : ℝ ↦ gibbsWeightBin d q ct h z * g h)
              (gaussianReal 0 1) := by
            have hzw := gibbsWeightBin_le_exp q ct (hct0 ▸ hc0) hct_pos
              (C_hi := c_hi) (A_hi := |a|) (by rw [hct_last]; exact ht.2.le) le_rfl h
            refine ((integrable_exp_mul_abs_gaussianReal (c_hi * |a|)).const_mul
              (K_inv * |g h|)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
            · have hzc := (zetaBinSeq_pos_cont_bound d q' (fun i ↦ ct i.castSucc) (hct0 ▸ hc0)
                (fun k ↦ hct_pos k.castSucc)).1
              exact ((((hzc.measurable.comp (by fun_prop)).pow_const _).div
                measurable_const).mul measurable_const).aestronglyMeasurable
            · rw [Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (gibbsWeightBin_nonneg q ct (hct0 ▸ hc0) hct_pos h z)]
              calc gibbsWeightBin d q ct h z * |g h|
                  ≤ (K_inv * Real.exp ((c_hi * |a|) * |z|)) * |g h| :=
                    mul_le_mul_of_nonneg_right (hzw z) (abs_nonneg _)
                _ = (K_inv * |g h|) * Real.exp ((c_hi * |a|) * |z|) := by ring
          have hphi_sub : |phiOpBinLevel d q ct h g - g h| ≤ M₁ := by
            have hrew : phiOpBinLevel d q ct h g - g h =
                ∫ z : ℝ, gibbsWeightBin d q ct h z * (g (h + a * z) - g h)
                  ∂(gaussianReal 0 1) := by
              have hsum := integral_add hg_z_int h1_int
              have hconst_g :
                  ∫ z : ℝ, gibbsWeightBin d q ct h z * g h ∂(gaussianReal 0 1) = g h := by
                rw [show (fun z ↦ gibbsWeightBin d q ct h z * g h) =
                    fun z ↦ g h * gibbsWeightBin d q ct h z from funext fun _ ↦ mul_comm _ _,
                  integral_const_mul,
                  gibbsWeightBin_integral_eq_one q ct (hct0 ▸ hc0) hct_pos h, mul_one]
              have heq_f : (fun z : ℝ ↦ gibbsWeightBin d q ct h z * (g (h + a * z) - g h) +
                  gibbsWeightBin d q ct h z * g h) =
                  fun z ↦ gibbsWeightBin d q ct h z * g (h + a * z) := by ext z; ring
              rw [heq_f] at hsum
              rw [phiOpBinLevel_def]
              change (∫ z : ℝ, gibbsWeightBin d q ct h z * g (h + a * z) ∂(gaussianReal 0 1)) -
                g h = _
              linarith [hsum, hconst_g]
            rw [hrew]
            have hzw := gibbsWeightBin_le_exp q ct (hct0 ▸ hc0) hct_pos
              (C_hi := c_hi) (A_hi := |a|) (by rw [hct_last]; exact ht.2.le) le_rfl h
            have hint_iz : Integrable (fun z : ℝ ↦ (|a| * |z|) * Real.exp ((c_hi * |a|) * |z|))
                (gaussianReal 0 1) := by
              refine ((integrable_one_add_abs_exp_gaussianReal 0 (c_hi * |a|)).const_mul
                (max |a| 1)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _)
                (abs_nonneg _)) (Real.exp_pos _).le), zero_add]
              have h1 : |a| * |z| ≤ max |a| 1 * (1 + |z|) :=
                mul_le_mul (le_max_left _ _) (by linarith) (abs_nonneg _) (by positivity)
              exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq (mul_assoc _ _ _)
            rw [← Real.norm_eq_abs]
            refine (norm_integral_le_integral_norm _).trans ?_
            calc ∫ z : ℝ, ‖gibbsWeightBin d q ct h z * (g (h + a * z) - g h)‖
                  ∂(gaussianReal 0 1)
                ≤ ∫ z : ℝ, K_inv * ((|a| * |z|) * Real.exp ((c_hi * |a|) * |z|))
                    ∂(gaussianReal 0 1) := by
                  refine integral_mono hg_z_int.norm (hint_iz.const_mul K_inv) fun z ↦ ?_
                  rw [Real.norm_eq_abs, abs_mul,
                    abs_of_nonneg (gibbsWeightBin_nonneg q ct (hct0 ▸ hc0) hct_pos h z)]
                  have hdiff : |g (h + a * z) - g h| ≤ |a| * |z| := by
                    have h1 := hg_lip (h + a * z) h; rwa [add_sub_cancel_left, abs_mul] at h1
                  calc gibbsWeightBin d q ct h z * |g (h + a * z) - g h|
                      ≤ (K_inv * Real.exp ((c_hi * |a|) * |z|)) * (|a| * |z|) :=
                        mul_le_mul (hzw z) hdiff (abs_nonneg _) (by positivity)
                    _ = K_inv * ((|a| * |z|) * Real.exp ((c_hi * |a|) * |z|)) := by ring
              _ = K_inv * I_z := integral_const_mul _ _
          have hw_sub : |wBinSeq (d + 1) q ct h - g h| ≤ M₂ := by
            have h_diff_int : Integrable (fun z : ℝ ↦ Real.exp (t * (g (h + a * z) - g h)))
                (gaussianReal 0 1) := by
              refine ((integrable_exp_mul_abs_gaussianReal (c_hi * |a|)).mono'
                (Real.continuous_exp.comp (continuous_const.mul
                  ((hg_cont.comp (by fun_prop)).sub
                    continuous_const))).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_))
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
              refine Real.exp_le_exp.mpr ?_
              have hdiff := hg_lip (h + a * z) h; rw [add_sub_cancel_left, abs_mul] at hdiff
              calc t * (g (h + a * z) - g h) ≤ t * (|a| * |z|) :=
                    mul_le_mul_of_nonneg_left (abs_le.mp hdiff).2 ht_pos.le
                _ ≤ c_hi * (|a| * |z|) := mul_le_mul_of_nonneg_right ht.2.le (by positivity)
                _ = c_hi * |a| * |z| := by ring
            have hw_eq' : wBinSeq (d + 1) q ct h - g h =
                t⁻¹ * Real.log (∫ z : ℝ, Real.exp (t * (g (h + a * z) - g h))
                  ∂(gaussianReal 0 1)) := by
              rw [wBinSeq_succ d q ct (hct0 ▸ hc0) hct_pos h, hg_eq, hct_last]
              have hpm := parisiLogMoment_add_const ht_pos.ne' h_diff_int (c := g h)
              rw [show (fun z ↦ g (h + a * z) - g h + g h) = fun z ↦ g (h + a * z) from
                funext fun _ ↦ by ring] at hpm
              linarith [parisiLogMoment_def (gaussianReal 0 1) t
                (fun z ↦ g (h + a * z) - g h)]
            rw [hw_eq', abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
            have hlo_int : ∫ w : ℝ, Real.exp (-(c_hi * |a|) * |w|) ∂(gaussianReal 0 1) ≤
                ∫ z : ℝ, Real.exp (t * (g (h + a * z) - g h)) ∂(gaussianReal 0 1) := by
              refine integral_mono hint_lo h_diff_int fun w ↦ Real.exp_le_exp.mpr ?_
              have hdiff := hg_lip (h + a * w) h; rw [add_sub_cancel_left, abs_mul] at hdiff
              calc -(c_hi * |a|) * |w| = -(c_hi * (|a| * |w|)) := by ring
                _ ≤ -(t * (|a| * |w|)) :=
                    neg_le_neg (mul_le_mul_of_nonneg_right ht.2.le (by positivity))
                _ = t * (-(|a| * |w|)) := by ring
                _ ≤ t * (g (h + a * w) - g h) :=
                    mul_le_mul_of_nonneg_left (abs_le.mp hdiff).1 ht_pos.le
            have hhi_int : ∫ z : ℝ, Real.exp (t * (g (h + a * z) - g h)) ∂(gaussianReal 0 1) ≤
                ∫ w : ℝ, Real.exp ((c_hi * |a|) * |w|) ∂(gaussianReal 0 1) := by
              refine integral_mono h_diff_int hint_hi fun w ↦ Real.exp_le_exp.mpr ?_
              have hdiff := hg_lip (h + a * w) h; rw [add_sub_cancel_left, abs_mul] at hdiff
              calc t * (g (h + a * w) - g h) ≤ t * (|a| * |w|) :=
                    mul_le_mul_of_nonneg_left (abs_le.mp hdiff).2 ht_pos.le
                _ ≤ c_hi * (|a| * |w|) := mul_le_mul_of_nonneg_right ht.2.le (by positivity)
                _ = c_hi * |a| * |w| := by ring
            let L₁ : ℝ := Real.log (∫ w : ℝ, Real.exp (-(c_hi * |a|) * |w|) ∂(gaussianReal 0 1))
            let L₂ : ℝ := Real.log (∫ w : ℝ, Real.exp ((c_hi * |a|) * |w|) ∂(gaussianReal 0 1))
            have hlog_bd : |Real.log (∫ z : ℝ, Real.exp (t * (g (h + a * z) - g h))
                ∂(gaussianReal 0 1))| ≤ max |L₁| |L₂| := by
              have hl_lo : L₁ ≤ Real.log (∫ z : ℝ, Real.exp (t * (g (h + a * z) - g h))
                  ∂(gaussianReal 0 1)) := Real.log_le_log hI_lo_pos hlo_int
              have hl_hi : Real.log (∫ z : ℝ, Real.exp (t * (g (h + a * z) - g h))
                  ∂(gaussianReal 0 1)) ≤ L₂ :=
                Real.log_le_log (lt_of_lt_of_le hI_lo_pos hlo_int) hhi_int
              rw [abs_le]
              exact ⟨by linarith [neg_abs_le L₁, le_max_left |L₁| |L₂|],
                by linarith [le_abs_self L₂, le_max_right |L₁| |L₂|]⟩
            exact mul_le_mul (inv_anti₀ hc_lo ht.1.le) hlog_bd (abs_nonneg _) (by positivity)
          change |wBinSeqCDeriv q ct (Fin.last d) h| ≤ M
          rw [wBinSeqCDeriv_last, hct_last, hg_eq, abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
          have hsub_le : |phiOpBinLevel d q ct h g - wBinSeq (d + 1) q ct h| ≤ M₁ + M₂ := by
            rw [show phiOpBinLevel d q ct h g - wBinSeq (d + 1) q ct h =
                (phiOpBinLevel d q ct h g - g h) - (wBinSeq (d + 1) q ct h - g h) by ring]
            exact (abs_sub _ _).trans (add_le_add hphi_sub hw_sub)
          exact mul_le_mul (inv_anti₀ hc_lo ht.1.le) hsub_le (abs_nonneg _) (by positivity)
      · let idx_i : Fin (d + 3) := i.castSucc.castSucc.succ
        obtain ⟨ih_m, M, hM_nn, ih_bd⟩ := wBinSeqCDeriv_meas_and_bound d q' c' hc0
          (fun k ↦ hc_in k.castSucc) i hc_lo _hc_hi
        have hstep_res (t : ℝ) (ht : t ∈ Ioo c_lo c_hi) :
            let ct := Function.update c idx_i t
            Measurable (wBinSeqCDeriv q ct i.castSucc) ∧
              ∀ h : ℝ, -M ≤ wBinSeqCDeriv q ct i.castSucc h ∧
                wBinSeqCDeriv q ct i.castSucc h ≤ M := by
          let ct := Function.update c idx_i t
          have hct_pos : ∀ k : Fin (d + 1), 0 < ct k.castSucc.succ := fun k ↦ by
            by_cases hk : k.castSucc.succ = idx_i
            · rw [hk]; dsimp only [ct]; rw [Function.update_self]; exact lt_trans hc_lo ht.1
            · dsimp only [ct]; rw [Function.update_of_ne hk]; exact hc_in k
          have hct0 : ct 0 = c 0 := by
            dsimp only [ct]; rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]
          have hfun : wBinSeqCDeriv q ct i.castSucc = fun h ↦ phiOpBinLevel d q ct h
              (wBinSeqCDeriv q' (Function.update c' i.castSucc.succ t) i) := by
            ext h; rw [wBinSeqCDeriv_castSucc, update_castSucc_succ_castSucc]
          change Measurable (wBinSeqCDeriv q ct i.castSucc) ∧
            ∀ h : ℝ, -M ≤ wBinSeqCDeriv q ct i.castSucc h ∧ wBinSeqCDeriv q ct i.castSucc h ≤ M
          rw [hfun]
          exact phiOpBin_step_meas_bounds q ct (hct0 ▸ hc0) hct_pos (ih_m t ht)
            (fun y ↦ abs_le.mp (ih_bd t ht y))
        refine ⟨fun t ht ↦ (hstep_res t ht).1, M, hM_nn, fun t ht h ↦ ?_⟩
        exact abs_le.mpr ((hstep_res t ht).2 h)

/-! ### 2. Exact `c`-derivatives of `wBinSeq` and `phiBin` -/

/-- Exact interior derivative of `wBinSeq d q (Function.update c j.castSucc.succ t) h` at any
`t₀ > 0`. -/
theorem hasDerivAt_wBinSeq_c :
    ∀ (d : ℕ) (q c : Fin (d + 2) → ℝ) (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ)
      (j : Fin d) {t₀ : ℝ} (_ : 0 < t₀) (h : ℝ),
      HasDerivAt (fun t ↦ wBinSeq d q (Function.update c j.castSucc.succ t) h)
        (wBinSeqCDeriv q (Function.update c j.castSucc.succ t₀) j h) t₀
  | 0, _, _, _, _, j, _, _, _ => Fin.elim0 j
  | d + 1, q, c, hc0, hc_in, j, t₀, ht₀, h => by
      let q' : Fin (d + 2) → ℝ := fun i ↦ q i.castSucc
      let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
      let c_lo : ℝ := t₀ / 2
      let c_hi : ℝ := t₀ + 1
      have hc_lo : 0 < c_lo := by dsimp only [c_lo]; linarith
      have hc_hi : c_lo ≤ c_hi := by dsimp only [c_lo, c_hi]; linarith
      let s : Set ℝ := Ioo c_lo c_hi
      have hs : s ∈ 𝓝 t₀ := Ioo_mem_nhds (by dsimp only [c_lo]; linarith)
        (by dsimp only [c_hi]; linarith)
      refine Fin.lastCases (motive := fun j : Fin (d + 1) ↦
          HasDerivAt (fun t ↦ wBinSeq (d + 1) q (Function.update c j.castSucc.succ t) h)
            (wBinSeqCDeriv q (Function.update c j.castSucc.succ t₀) j h) t₀)
        ?_ (fun i : Fin d ↦ ?_) j
      · let idx : Fin (d + 3) := (Fin.last d).castSucc.succ
        let a : ℝ := sflCk q (Fin.last d).castSucc
        let g : ℝ → ℝ := wBinSeq d q' c'
        have hg_cont : Continuous g := wBinSeq_continuous hc0 (fun k ↦ hc_in k.castSucc)
        have hg_lip : ∀ x y, |g x - g y| ≤ |x - y| :=
          abs_wBinSeq_sub_le hc0 (fun k ↦ hc_in k.castSucc)
        have hg_nn : ∀ y, 0 ≤ g y := wBinSeq_nonneg hc0 (fun k ↦ hc_in k.castSucc)
        let F : ℝ → ℝ → ℝ := fun t z ↦ Real.exp (t * g (h + a * z))
        let F' : ℝ → ℝ → ℝ := fun t z ↦ g (h + a * z) * Real.exp (t * g (h + a * z))
        have hg_lin (z : ℝ) : |g (h + a * z)| ≤ |g h| + |a| * |z| := by
          have h1 := hg_lip (h + a * z) h; rw [add_sub_cancel_left, abs_mul] at h1
          have htri := abs_add_le (g h) (g (h + a * z) - g h)
          rw [add_sub_cancel] at htri
          linarith
        have hF_meas (t : ℝ) : AEStronglyMeasurable (F t) (gaussianReal 0 1) :=
          (Real.continuous_exp.comp (continuous_const.mul (hg_cont.comp
            (by fun_prop)))).aestronglyMeasurable
        have hF_int0 : Integrable (F t₀) (gaussianReal 0 1) := by
          refine ((integrable_exp_mul_abs_gaussianReal (t₀ * |a|)).const_mul
            (Real.exp (t₀ * |g h|))).mono' (hF_meas t₀) (ae_of_all _ fun z ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h2 := hg_lin z
          nlinarith [le_abs_self (g (h + a * z)), ht₀.le]
        have hF'_meas : AEStronglyMeasurable (F' t₀) (gaussianReal 0 1) :=
          ((hg_cont.comp (by fun_prop)).mul (Real.continuous_exp.comp (continuous_const.mul
            (hg_cont.comp (by fun_prop))))).aestronglyMeasurable
        let C_bd : ℝ := max |g h| |a|
        have hF'_bd : ∀ᵐ z ∂(gaussianReal 0 1), ∀ t ∈ s, ‖F' t z‖ ≤
            C_bd * ((1 + |z|) * Real.exp (c_hi * |g h| + (c_hi * |a|) * |z|)) := by
          refine ae_of_all _ fun z t ht ↦ ?_
          dsimp only [F']
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (hg_nn (h + a * z))]
          have h_g_le : g (h + a * z) ≤ C_bd * (1 + |z|) := by
            have h1 := hg_lin z
            rw [abs_of_nonneg (hg_nn _)] at h1
            have h_le1 : |g h| ≤ C_bd := le_max_left _ _
            have h_le2 : |a| ≤ C_bd := le_max_right _ _
            nlinarith [abs_nonneg z]
          have h_exp_le : Real.exp (t * g (h + a * z)) ≤
              Real.exp (c_hi * |g h| + (c_hi * |a|) * |z|) := by
            refine Real.exp_le_exp.mpr ?_
            have h1 := hg_lin z
            rw [abs_of_nonneg (hg_nn _)] at h1
            nlinarith [hg_nn (h + a * z), ht.2.le]
          rw [← mul_assoc]
          exact mul_le_mul h_g_le h_exp_le (Real.exp_pos _).le
            (mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (by positivity))
        have hZ_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ)
          (μ := gaussianReal 0 1) hs (F := F) (F' := F')
          (bound := fun z ↦ C_bd * ((1 + |z|) * Real.exp (c_hi * |g h| + (c_hi * |a|) * |z|)))
          (Eventually.of_forall hF_meas) hF_int0 hF'_meas hF'_bd
          ((integrable_one_add_abs_exp_gaussianReal (c_hi * |g h|) (c_hi * |a|)).const_mul C_bd)
          (ae_of_all _ fun z t _ ↦ by
            have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (x * g (h + a * z)))
                (Real.exp (t * g (h + a * z)) * g (h + a * z)) t := by
              simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const (g (h + a * z))).exp
            exact hd.congr_deriv (by dsimp only [F']; ring))).2
        let Z : ℝ → ℝ := fun t ↦ ∫ z : ℝ, F t z ∂(gaussianReal 0 1)
        have hZ_pos : 0 < Z t₀ := by
          rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun z ↦ (Real.exp_pos _).le)
              hF_int0,
            show Function.support (F t₀) = Set.univ from by
              ext z; simp [F, (Real.exp_pos _).ne'],
            measure_univ]
          exact zero_lt_one
        have h_logZ : HasDerivAt (fun t ↦ t⁻¹ * Real.log (Z t))
            (-t₀ ^ (-2 : ℤ) * Real.log (Z t₀) +
              t₀⁻¹ * ((∫ z : ℝ, F' t₀ z ∂(gaussianReal 0 1)) / Z t₀)) t₀ :=
          (hasDerivAt_inv ht₀.ne').mul (hZ_deriv.log hZ_pos.ne')
        have hev : (fun t ↦ wBinSeq (d + 1) q (Function.update c idx t) h) =ᶠ[𝓝 t₀]
            fun t ↦ t⁻¹ * Real.log (Z t) := by
          filter_upwards [hs] with t ht
          let ct := Function.update c idx t
          have ht_pos : 0 < t := lt_trans hc_lo ht.1
          have hct_pos : ∀ k : Fin (d + 1), 0 < ct k.castSucc.succ := fun k ↦ by
            by_cases hk : k.castSucc.succ = idx
            · rw [hk]; dsimp only [ct]; rw [Function.update_self]; exact ht_pos
            · dsimp only [ct]; rw [Function.update_of_ne hk]; exact hc_in k
          have hct0 : ct 0 = c 0 := by
            dsimp only [ct, idx]; rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]
          have hct'_eq : ∀ k : Fin (d + 1), ct k.castSucc.castSucc = c' k.castSucc :=
            fun k ↦ by
              dsimp only [ct, c']
              rw [Function.update_of_ne (Fin.ext_iff.ne.mpr (by simp [idx]; omega))]
          have hg_eq : wBinSeq d q' (fun i ↦ ct i.castSucc) = g := by
            ext y; exact wBinSeq_congr_params (fun _ ↦ rfl) hct'_eq y
          rw [wBinSeq_succ d q ct (hct0 ▸ hc0) hct_pos h, parisiLogMoment_def,
            show ct (Fin.last d).succ.castSucc = t from by
              dsimp only [ct]; rw [show (Fin.last d).succ.castSucc = idx from rfl,
                Function.update_self],
            hg_eq]
        refine (h_logZ.congr_of_eventuallyEq hev).congr_deriv ?_
        let ct₀ := Function.update c idx t₀
        have hct₀_pos : ∀ k : Fin (d + 1), 0 < ct₀ k.castSucc.succ := fun k ↦ by
          by_cases hk : k.castSucc.succ = idx
          · rw [hk]; dsimp only [ct₀]; rw [Function.update_self]; exact ht₀
          · dsimp only [ct₀]; rw [Function.update_of_ne hk]; exact hc_in k
        have hct₀0 : ct₀ 0 = c 0 := by
          dsimp only [ct₀, idx]; rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]
        have hct₀_last : ct₀ (Fin.last d).succ.castSucc = t₀ := by
          dsimp only [ct₀]
          rw [show (Fin.last d).succ.castSucc = idx from rfl, Function.update_self]
        have hct₀'_eq : ∀ k : Fin (d + 1), ct₀ k.castSucc.castSucc = c' k.castSucc :=
          fun k ↦ by
            dsimp only [ct₀, c']
            rw [Function.update_of_ne (Fin.ext_iff.ne.mpr (by simp [idx]; omega))]
        have hg_eq₀ : wBinSeq d q' (fun i ↦ ct₀ i.castSucc) = g := by
          ext y; exact wBinSeq_congr_params (fun _ ↦ rfl) hct₀'_eq y
        have hZ_eq : Z t₀ = zetaBinSeq (d + 1) q ct₀ h := by
          dsimp only [Z, F]; rw [zetaBinSeq_succ]
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only [a]
          rw [← hct₀_last, ← hg_eq₀,
            exp_mul_wBinSeq_eq_rpow' q' (fun i ↦ ct₀ i.castSucc) (hct₀0 ▸ hc0)
              (fun k ↦ hct₀_pos k.castSucc)]
        have hZ'_eq : (∫ z : ℝ, F' t₀ z ∂(gaussianReal 0 1)) / Z t₀ =
            phiOpBinLevel d q ct₀ h (wBinSeq d q' (fun i ↦ ct₀ i.castSucc)) := by
          rw [hZ_eq, ← integral_div, phiOpBinLevel_def]
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only [F', a]
          rw [← hg_eq₀, ← hct₀_last,
            exp_mul_wBinSeq_eq_rpow' q' (fun i ↦ ct₀ i.castSucc) (hct₀0 ▸ hc0)
              (fun k ↦ hct₀_pos k.castSucc)]
          dsimp only [q']
          ring
        have hw_eq : t₀⁻¹ * Real.log (Z t₀) = wBinSeq (d + 1) q ct₀ h := by
          have := hev.self_of_nhds
          exact this.symm
        rw [wBinSeqCDeriv_last]
        have hupd_eq : Function.update c (Fin.last d).castSucc.succ t₀ = ct₀ := rfl
        rw [hupd_eq, hct₀_last, ← hZ'_eq, ← hw_eq, show (-t₀ ^ (-2 : ℤ) : ℝ) =
          -(t₀⁻¹ * t₀⁻¹) by rw [zpow_neg, zpow_two]; field_simp [ht₀.ne']]
        ring
      · let idx_i : Fin (d + 3) := i.castSucc.castSucc.succ
        let a : ℝ := sflCk q (Fin.last d).castSucc
        let c_out : ℝ := c (Fin.last d).succ.castSucc
        have hc_out : 0 < c_out := hc_in (Fin.last d)
        let U : ℝ → ℝ → ℝ := fun t y ↦ wBinSeq d q' (Function.update c' i.castSucc.succ t) y
        let U' : ℝ → ℝ → ℝ :=
          fun t y ↦ wBinSeqCDeriv q' (Function.update c' i.castSucc.succ t) i y
        obtain ⟨hU'_meas_all, M, hM_nn, hU'_bd_all⟩ := wBinSeqCDeriv_meas_and_bound d q' c' hc0
          (fun k ↦ hc_in k.castSucc) i hc_lo hc_hi
        have hU_cont (t : ℝ) (ht : t ∈ s) : Continuous (U t) := by
          have ht_pos : 0 < t := lt_trans hc_lo ht.1
          have hc'_in_t : ∀ k : Fin d, 0 < Function.update c' i.castSucc.succ t k.castSucc.succ :=
            fun k ↦ by
              by_cases hk : k.castSucc.succ = i.castSucc.succ
              · rw [hk, Function.update_self]; exact ht_pos
              · rw [Function.update_of_ne hk]; exact hc_in k.castSucc
          have h0 : Function.update c' i.castSucc.succ t 0 = c' 0 := by
            rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]
          exact wBinSeq_continuous (h0 ▸ hc0) hc'_in_t
        have hU_lip (t : ℝ) (ht : t ∈ s) (y : ℝ) : |U t y - U t 0| ≤ |y| := by
          have ht_pos : 0 < t := lt_trans hc_lo ht.1
          have hc'_in_t : ∀ k : Fin d, 0 < Function.update c' i.castSucc.succ t k.castSucc.succ :=
            fun k ↦ by
              by_cases hk : k.castSucc.succ = i.castSucc.succ
              · rw [hk, Function.update_self]; exact ht_pos
              · rw [Function.update_of_ne hk]; exact hc_in k.castSucc
          have h0 : Function.update c' i.castSucc.succ t 0 = c' 0 := by
            rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]
          simpa only [sub_zero] using abs_wBinSeq_sub_le (h0 ▸ hc0) hc'_in_t y 0
        let C_hi : ℝ := c_hi + ∑ k : Fin d, c' k.castSucc.succ
        let A_hi : ℝ := ∑ k : Fin d, |sflCk q' k.castSucc|
        have hC_pos : 0 < C_hi := by
          have hsum_nn : 0 ≤ ∑ k : Fin d, c' k.castSucc.succ :=
            Finset.sum_nonneg fun k _ ↦ (hc_in k.castSucc).le
          dsimp only [C_hi]; linarith
        have hA_nn : 0 ≤ A_hi := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        let B₀ : ℝ :=
          (d : ℝ) * parisiLogMoment (gaussianReal 0 1) C_hi (fun z ↦ A_hi * |z|)
        have hU_bd (t : ℝ) (ht : t ∈ s) : |U t 0| ≤ B₀ := by
          have ht_pos : 0 < t := lt_trans hc_lo ht.1
          have hc'_in_t : ∀ k : Fin d, 0 < Function.update c' i.castSucc.succ t k.castSucc.succ :=
            fun k ↦ by
              by_cases hk : k.castSucc.succ = i.castSucc.succ
              · rw [hk, Function.update_self]; exact ht_pos
              · rw [Function.update_of_ne hk]; exact hc_in k.castSucc
          have h0 : Function.update c' i.castSucc.succ t 0 = c' 0 := by
            rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]
          have hnn := wBinSeq_nonneg (q := q') (h0 ▸ hc0) hc'_in_t 0
          have hc_le (k : Fin d) : Function.update c' i.castSucc.succ t k.castSucc.succ ≤ C_hi := by
            by_cases hk : k.castSucc.succ = i.castSucc.succ
            · rw [hk, Function.update_self]
              have hsum_nn : 0 ≤ ∑ m : Fin d, c' m.castSucc.succ :=
                Finset.sum_nonneg fun m _ ↦ (hc_in m.castSucc).le
              dsimp only [C_hi]; linarith [ht.2]
            · rw [Function.update_of_ne hk]
              have hle_sum : c' k.castSucc.succ ≤ ∑ m : Fin d, c' m.castSucc.succ :=
                Finset.single_le_sum (fun m _ ↦ (hc_in m.castSucc).le) (Finset.mem_univ k)
              dsimp only [C_hi]; linarith
          have ha_le (k : Fin d) : |sflCk q' k.castSucc| ≤ A_hi :=
            Finset.single_le_sum (fun m _ ↦ abs_nonneg (sflCk q' m.castSucc)) (Finset.mem_univ k)
          have hle := wBinSeq_le_add_abs d q' (Function.update c' i.castSucc.succ t) (h0 ▸ hc0)
            hc'_in_t hC_pos hA_nn hc_le ha_le 0
          rw [abs_zero, add_zero] at hle
          rwa [abs_of_nonneg hnn]
        have hU_deriv (y : ℝ) (t : ℝ) (ht : t ∈ s) : HasDerivAt (fun u ↦ U u y) (U' t y) t :=
          hasDerivAt_wBinSeq_c d q' c' hc0 (fun k ↦ hc_in k.castSucc) i (lt_trans hc_lo ht.1) y
        have hpm := (hasDerivAt_parisiLogMoment_uniform_t (a := a) (h := h) hs hc_out hM_nn
          hU_cont hU_lip hU_bd hU'_meas_all hU'_bd_all hU_deriv).1
        have hev : (fun t ↦ wBinSeq (d + 1) q (Function.update c idx_i t) h) =ᶠ[𝓝 t₀]
            fun t ↦ parisiLogMoment (gaussianReal 0 1) c_out (fun z ↦ U t (h + a * z)) := by
          filter_upwards [hs] with t ht
          let ct := Function.update c idx_i t
          have ht_pos : 0 < t := lt_trans hc_lo ht.1
          have hct_pos : ∀ k : Fin (d + 1), 0 < ct k.castSucc.succ := fun k ↦ by
            by_cases hk : k.castSucc.succ = idx_i
            · rw [hk]; dsimp only [ct]; rw [Function.update_self]; exact ht_pos
            · dsimp only [ct]; rw [Function.update_of_ne hk]; exact hc_in k
          have hct0 : ct 0 = c 0 := by
            dsimp only [ct]; rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]
          have hcout_eq : ct (Fin.last d).succ.castSucc = c_out := by
            dsimp only [ct, c_out]
            rw [Function.update_of_ne (Fin.ext_iff.ne.mpr (by simp [idx_i]; omega))]
          rw [wBinSeq_succ d q ct (hct0 ▸ hc0) hct_pos h, hcout_eq]
          congr 1; ext z; dsimp only [U, a]; rw [update_castSucc_succ_castSucc]
        refine (hpm.congr_of_eventuallyEq hev).congr_deriv ?_
        let ct₀ := Function.update c idx_i t₀
        have hct₀_pos : ∀ k : Fin (d + 1), 0 < ct₀ k.castSucc.succ := fun k ↦ by
          by_cases hk : k.castSucc.succ = idx_i
          · rw [hk]; dsimp only [ct₀]; rw [Function.update_self]; exact ht₀
          · dsimp only [ct₀]; rw [Function.update_of_ne hk]; exact hc_in k
        have hct₀0 : ct₀ 0 = c 0 := by
          dsimp only [ct₀]; rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]
        have hcout_eq₀ : ct₀ (Fin.last d).succ.castSucc = c_out := by
          dsimp only [ct₀, c_out]
          rw [Function.update_of_ne (Fin.ext_iff.ne.mpr (by simp [idx_i]; omega))]
        have hZ_eq : (∫ z : ℝ, Real.exp (c_out * U t₀ (h + a * z)) ∂(gaussianReal 0 1)) =
            zetaBinSeq (d + 1) q ct₀ h := by
          rw [zetaBinSeq_succ]
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only [U, a]
          rw [← update_castSucc_succ_castSucc c i t₀, ← hcout_eq₀,
            exp_mul_wBinSeq_eq_rpow' q' (fun m ↦ ct₀ m.castSucc) (hct₀0 ▸ hc0)
              (fun k ↦ hct₀_pos k.castSucc)]
        dsimp only
        rw [hZ_eq, wBinSeqCDeriv_castSucc, phiOpBinLevel_def, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only [U, U', a]
        rw [← update_castSucc_succ_castSucc c i t₀, ← hcout_eq₀,
          exp_mul_wBinSeq_eq_rpow' q' (fun m ↦ ct₀ m.castSucc) (hct₀0 ▸ hc0)
            (fun k ↦ hct₀_pos k.castSucc)]
        change (zetaBinSeq (d + 1) q ct₀ h)⁻¹ *
            ((zetaBinSeq d q' (fun m ↦ ct₀ m.castSucc) (h + sflCk q (Fin.last d).castSucc * z)) ^
              (ct₀ (Fin.last d).succ.castSucc / ct₀ (Fin.last d).castSucc.castSucc) *
              wBinSeqCDeriv q' (fun m ↦ ct₀ m.castSucc) i
                (h + sflCk q (Fin.last d).castSucc * z)) = _
        ring

/-- Exact `c (j.castSucc.succ)` derivative of `phiBin d q c`. -/
@[expose] def phiBinCDeriv (d : ℕ) (q c : Fin (d + 2) → ℝ) (j : Fin d) : ℝ :=
  ∫ z_out : ℝ, wBinSeqCDeriv q c j (sflCk q (Fin.last d) * z_out) ∂(gaussianReal 0 1)

lemma phiBinCDeriv_def (d : ℕ) (q c : Fin (d + 2) → ℝ) (j : Fin d) :
    phiBinCDeriv d q c j =
      ∫ z_out : ℝ, wBinSeqCDeriv q c j (sflCk q (Fin.last d) * z_out) ∂(gaussianReal 0 1) := rfl

/-- Exact interior `c`-derivative of `phiBin d q c` at any `t₀ > 0`. -/
theorem hasDerivAt_phiBin_c {d : ℕ} (q c : Fin (d + 2) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin d, 0 < c k.castSucc.succ) (j : Fin d) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun t ↦ phiBin d q (Function.update c j.castSucc.succ t))
      (phiBinCDeriv d q (Function.update c j.castSucc.succ t₀) j) t₀ := by
  let idx := j.castSucc.succ
  let a_out : ℝ := sflCk q (Fin.last d)
  let c_lo : ℝ := t₀ / 2
  let c_hi : ℝ := t₀ + 1
  have hc_lo : 0 < c_lo := by dsimp only [c_lo]; linarith
  have hc_hi : c_lo ≤ c_hi := by dsimp only [c_lo, c_hi]; linarith
  let s : Set ℝ := Ioo c_lo c_hi
  have hs : s ∈ 𝓝 t₀ := Ioo_mem_nhds (by dsimp only [c_lo]; linarith)
    (by dsimp only [c_hi]; linarith)
  obtain ⟨hF'_meas_all, M, _hM_nn, hF'_bd_all⟩ :=
    wBinSeqCDeriv_meas_and_bound d q c hc0 hc_in j hc_lo hc_hi
  let F : ℝ → ℝ → ℝ := fun t z ↦ wBinSeq d q (Function.update c idx t) (a_out * z)
  let F' : ℝ → ℝ → ℝ := fun t z ↦ wBinSeqCDeriv q (Function.update c idx t) j (a_out * z)
  have hct_in (t : ℝ) (ht_pos : 0 < t) :
      ∀ k : Fin d, 0 < Function.update c idx t k.castSucc.succ := fun k ↦ by
    by_cases hk : k.castSucc.succ = idx
    · rw [hk, Function.update_self]; exact ht_pos
    · rw [Function.update_of_ne hk]; exact hc_in k
  have hct0 (t : ℝ) : Function.update c idx t 0 = c 0 := by
    dsimp only [idx]; rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]
  have ht₀_mem : t₀ ∈ s := mem_of_mem_nhds hs
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) (gaussianReal 0 1) := by
    filter_upwards [hs] with t ht
    exact ((wBinSeq_continuous (hct0 t ▸ hc0) (hct_in t (lt_trans hc_lo ht.1))).comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hF_int0 : Integrable (F t₀) (gaussianReal 0 1) := by
    refine (integrable_mul_abs_gaussianReal
      |wBinSeq d q (Function.update c idx t₀) 0| |a_out|).mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · exact ((wBinSeq_continuous (hct0 t₀ ▸ hc0) (hct_in t₀ ht₀)).comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      have h1 := abs_wBinSeq_sub_le (q := q) (hct0 t₀ ▸ hc0) (hct_in t₀ ht₀) (a_out * z) 0
      rw [sub_zero, abs_mul] at h1
      have htri := abs_add_le (wBinSeq d q (Function.update c idx t₀) 0)
        (wBinSeq d q (Function.update c idx t₀) (a_out * z) -
          wBinSeq d q (Function.update c idx t₀) 0)
      rw [add_sub_cancel] at htri
      linarith
  have hF'_meas : AEStronglyMeasurable (F' t₀) (gaussianReal 0 1) :=
    ((hF'_meas_all t₀ ht₀_mem).comp (by fun_prop)).aestronglyMeasurable
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ)
    (μ := gaussianReal 0 1) hs (F := F) (F' := F') (bound := fun _ ↦ M)
    hF_meas hF_int0 hF'_meas
    (ae_of_all _ fun z t ht ↦ by rw [Real.norm_eq_abs]; exact hF'_bd_all t ht (a_out * z))
    (integrable_const M)
    (ae_of_all _ fun z t ht ↦ hasDerivAt_wBinSeq_c d q c hc0 hc_in j
      (lt_trans hc_lo ht.1) (a_out * z))).2
  have hev : (fun t ↦ phiBin d q (Function.update c idx t)) =ᶠ[𝓝 t₀]
      fun t ↦ ∫ z : ℝ, F t z ∂(gaussianReal 0 1) := by
    filter_upwards [hs] with t ht
    rw [phiBin_eq_integral_wBinSeq q (Function.update c idx t) (hct0 t ▸ hc0)
      (hct_in t (lt_trans hc_lo ht.1))]
  exact hderiv.congr_of_eventuallyEq hev

/-! ### 3. Exact `c`-derivative of `thetaSeq` and `barPsiRd` -/

/-- Exact dependence of `thetaSeq` on perturbing inner exponent `c (j.castSucc.succ)`. -/
theorem thetaSeq_update_c {d : ℕ} (θ₁ : ℝ) (p c : Fin (d + 2) → ℝ) (j : Fin d) (t : ℝ)
    (k : Fin (d + 1)) :
    thetaSeq θ₁ p (Function.update c j.castSucc.succ t) k =
      if k.1 ≤ j.1 then thetaSeq θ₁ p c k
      else thetaSeq θ₁ p c k -
        (t - c j.castSucc.succ) * (p j.castSucc.castSucc - p j.castSucc.succ) := by
  induction k using Fin.induction with
  | zero => simp [thetaSeq_zero]
  | succ m ih =>
      rw [thetaSeq_step, thetaSeq_step, ih]
      simp only [Fin.val_castSucc, Fin.val_succ]
      by_cases hm1 : m.1 < j.1
      · have h1 : m.1 ≤ j.1 := hm1.le
        have h2 : m.1 + 1 ≤ j.1 := hm1
        have hne : m.castSucc.succ ≠ j.castSucc.succ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp only [h1, h2, ↓reduceIte, Function.update_of_ne hne]
      · by_cases hm2 : m.1 = j.1
        · have hmj : m = j := Fin.ext hm2
          subst hmj
          have h1 : m.1 ≤ m.1 := le_rfl
          have h2n : ¬ m.1 + 1 ≤ m.1 := by omega
          simp only [h1, h2n, ↓reduceIte, Function.update_self]
          ring
        · have hm_gt : j.1 < m.1 := lt_of_le_of_ne (not_lt.mp hm1) (Ne.symm hm2)
          have h1n : ¬ m.1 ≤ j.1 := by omega
          have h2n : ¬ m.1 + 1 ≤ j.1 := by omega
          have hne : m.castSucc.succ ≠ j.castSucc.succ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          simp only [h1n, h2n, ↓reduceIte, Function.update_of_ne hne]
          ring

private lemma hasDerivAt_thetaSeq_update_c {d : ℕ} (θ₁ : ℝ) (p c : Fin (d + 2) → ℝ) (j : Fin d)
    (k : Fin (d + 1)) :
    HasDerivAt (fun t ↦ thetaSeq θ₁ p (Function.update c j.castSucc.succ t) k)
      (if k.1 ≤ j.1 then 0 else -(p j.castSucc.castSucc - p j.castSucc.succ))
      (c j.castSucc.succ) := by
  have hfn : (fun t ↦ thetaSeq θ₁ p (Function.update c j.castSucc.succ t) k) =
      if k.1 ≤ j.1 then fun _ ↦ thetaSeq θ₁ p c k
      else fun t ↦ thetaSeq θ₁ p c k -
        (t - c j.castSucc.succ) * (p j.castSucc.castSucc - p j.castSucc.succ) := by
    ext t; rw [thetaSeq_update_c]; split_ifs <;> rfl
  rw [hfn]
  split_ifs
  · exact hasDerivAt_const _ _
  · have hd := (((hasDerivAt_id (c j.castSucc.succ)).sub_const (c j.castSucc.succ)).mul_const
      (p j.castSucc.castSucc - p j.castSucc.succ)).const_sub (thetaSeq θ₁ p c k)
    refine hd.congr_deriv ?_; ring

/-- Explicit `c (j.castSucc.succ)` partial derivative of `barPsiRd` in the smooth `Θ_k`
region. -/
@[expose] def barPsiRdCDeriv (α : ℝ) {d : ℕ} (p q c : Fin (d + 2) → ℝ) (γSq s : ℝ)
    (j : Fin d) : ℝ :=
  let θ₁ := s * (2 * γSq)
  (1 / 2 : ℝ) *
      (p j.castSucc.castSucc * q j.castSucc.castSucc - p j.castSucc.succ * q j.castSucc.succ) -
    phiBinCDeriv d q c j -
    α * ((2 * c j.castSucc.succ ^ 2)⁻¹ *
        Real.log (thetaSeq θ₁ p c j.succ / thetaSeq θ₁ p c j.castSucc) +
      (p j.castSucc.castSucc - p j.castSucc.succ) /
        (2 * c j.castSucc.succ * thetaSeq θ₁ p c j.succ) +
      ((p j.castSucc.castSucc - p j.castSucc.succ) / 2) *
        (p (Fin.castSucc (Fin.last d)) / (thetaSeq θ₁ p c (Fin.last d)) ^ 2 +
          ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ j < m),
            (p m.castSucc.castSucc - p m.castSucc.succ) /
              (thetaSeq θ₁ p c m.castSucc * thetaSeq θ₁ p c m.succ)))

lemma barPsiRdCDeriv_def (α : ℝ) {d : ℕ} (p q c : Fin (d + 2) → ℝ) (γSq s : ℝ) (j : Fin d) :
    barPsiRdCDeriv α p q c γSq s j =
      (1 / 2 : ℝ) *
          (p j.castSucc.castSucc * q j.castSucc.castSucc -
            p j.castSucc.succ * q j.castSucc.succ) -
        phiBinCDeriv d q c j -
        α * ((2 * c j.castSucc.succ ^ 2)⁻¹ *
            Real.log (thetaSeq (s * (2 * γSq)) p c j.succ /
              thetaSeq (s * (2 * γSq)) p c j.castSucc) +
          (p j.castSucc.castSucc - p j.castSucc.succ) /
            (2 * c j.castSucc.succ * thetaSeq (s * (2 * γSq)) p c j.succ) +
          ((p j.castSucc.castSucc - p j.castSucc.succ) / 2) *
            (p (Fin.castSucc (Fin.last d)) /
                (thetaSeq (s * (2 * γSq)) p c (Fin.last d)) ^ 2 +
              ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ j < m),
                (p m.castSucc.castSucc - p m.castSucc.succ) /
                  (thetaSeq (s * (2 * γSq)) p c m.castSucc *
                    thetaSeq (s * (2 * γSq)) p c m.succ))) := rfl

/-- Exact `c (j.castSucc.succ)` derivative formula for `barPsiRdTheta`. -/
theorem hasDerivAt_barPsiRdTheta_c {d : ℕ} (α : ℝ) (p q c : Fin (d + 2) → ℝ) (γSq s : ℝ)
    (j : Fin d) (hc0 : 0 < c 0) (hc_in : ∀ k : Fin d, 0 < c k.castSucc.succ)
    (_hc_last : c (Fin.last (d + 1)) = 0)
    (htheta : ∀ k : Fin (d + 1), thetaSeq (s * (2 * γSq)) p c k ≠ 0) :
    HasDerivAt (fun t ↦ barPsiRdTheta α d p q (Function.update c j.castSucc.succ t) γSq s)
      (barPsiRdCDeriv α p q c γSq s j) (c j.castSucc.succ) := by
  let θ₁ := s * (2 * γSq)
  let idx := j.castSucc.succ
  let Δp : ℝ := p j.castSucc.castSucc - p j.castSucc.succ
  let b_deriv : ℝ :=
    (1 / 2 : ℝ) * (p j.castSucc.castSucc * q j.castSucc.castSucc - p idx * q idx)
  have hbilin : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ∑ k : Fin (d + 1),
      (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * Function.update c idx t k.succ)
      b_deriv (c idx) := by
    have hterm (k : Fin (d + 1)) : HasDerivAt (fun t ↦
        (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * Function.update c idx t k.succ)
        ((p k.castSucc * q k.castSucc - p k.succ * q k.succ) *
          (if k.succ = idx then 1 else 0)) (c idx) := by
      have hk : HasDerivAt (fun t ↦ Function.update c idx t k.succ)
          (if k.succ = idx then 1 else 0) (c idx) := by
        by_cases h : k.succ = idx
        · simp only [h, ↓reduceIte, Function.update_self]; exact hasDerivAt_id _
        · simp only [h, ↓reduceIte, Function.update_of_ne h]; exact hasDerivAt_const _ _
      exact hk.const_mul _
    have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k).const_mul (1 / 2 : ℝ)
    refine hsum.congr_deriv ?_
    have hs1 : ∑ k : Fin (d + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) *
        (if k.succ = idx then (1 : ℝ) else 0) =
        p j.castSucc.castSucc * q j.castSucc.castSucc - p idx * q idx := by
      rw [Finset.sum_eq_single j.castSucc]
      · have heq : (j.castSucc : Fin (d + 1)).succ = idx := rfl; simp [heq]
      · intro k _ hk; have hne : k.succ ≠ idx := fun h ↦ hk (Fin.ext (by
          have := congrArg Fin.val h; simpa [idx] using this))
        simp [hne]
      · simp
    rw [hs1]
  have hphi := (hasDerivAt_phiBin_c q c hc0 hc_in j (hc_in j)).congr_deriv (by
    rw [Function.update_eq_self])
  have hlog_term (k : Fin d) :
      HasDerivAt (fun t ↦ -(2 * Function.update c idx t k.castSucc.succ)⁻¹ *
          Real.log (thetaSeq θ₁ p (Function.update c idx t) k.succ /
            thetaSeq θ₁ p (Function.update c idx t) k.castSucc))
        (if k.1 < j.1 then 0
          else if k.1 = j.1 then
            (2 * c idx ^ 2)⁻¹ * Real.log (thetaSeq θ₁ p c j.succ / thetaSeq θ₁ p c j.castSucc) +
              Δp / (2 * c idx * thetaSeq θ₁ p c j.succ)
          else (Δp / 2) * ((p k.castSucc.castSucc - p k.castSucc.succ) /
            (thetaSeq θ₁ p c k.castSucc * thetaSeq θ₁ p c k.succ)))
        (c idx) := by
    have hc_deriv : HasDerivAt (fun t ↦ Function.update c idx t k.castSucc.succ)
        (if k = j then 1 else 0) (c idx) := by
      by_cases hkj : k = j
      · subst hkj
        dsimp only [idx]
        simp only [↓reduceIte, Function.update_self]
        exact hasDerivAt_id _
      · have hne : k.castSucc.succ ≠ idx := fun h ↦ hkj (Fin.ext (by
          have := congrArg Fin.val h; simpa [idx] using this))
        simp only [hkj, ↓reduceIte, Function.update_of_ne hne]; exact hasDerivAt_const _ _
    have hc_val : Function.update c idx (c idx) k.castSucc.succ = c k.castSucc.succ := by
      simp [Function.update_eq_self]
    have hc_pos : c k.castSucc.succ ≠ 0 := (hc_in k).ne'
    have hpre : HasDerivAt (fun t ↦ -(2 * Function.update c idx t k.castSucc.succ)⁻¹)
        ((if k = j then 1 else 0) * (2 * c k.castSucc.succ ^ 2)⁻¹) (c idx) := by
      have h2 := hc_deriv.const_mul (2 : ℝ)
      have hinv := h2.inv (by rw [hc_val]; exact mul_ne_zero two_ne_zero hc_pos)
      refine hinv.neg.congr_deriv ?_
      rw [hc_val]; split_ifs <;> field_simp [hc_pos]
    have hnum := hasDerivAt_thetaSeq_update_c θ₁ p c j k.succ
    have hden := hasDerivAt_thetaSeq_update_c θ₁ p c j k.castSucc
    have hnum_val : thetaSeq θ₁ p (Function.update c idx (c idx)) k.succ = thetaSeq θ₁ p c k.succ :=
      by simp [Function.update_eq_self]
    have hden_val : thetaSeq θ₁ p (Function.update c idx (c idx)) k.castSucc =
        thetaSeq θ₁ p c k.castSucc := by simp [Function.update_eq_self]
    have hdiv_ne : thetaSeq θ₁ p (Function.update c idx (c idx)) k.succ /
        thetaSeq θ₁ p (Function.update c idx (c idx)) k.castSucc ≠ 0 := by
      rw [hnum_val, hden_val]; exact div_ne_zero (htheta _) (htheta _)
    have hlog := (hnum.div hden (by rw [hden_val]; exact htheta _)).log hdiv_ne
    have hmul := hpre.mul hlog
    refine hmul.congr_deriv ?_
    dsimp only [idx, Pi.div_apply]
    simp only [Function.update_eq_self]
    have hks : (k.succ : Fin (d + 1)).1 = k.1 + 1 := rfl
    have hkc : (k.castSucc : Fin (d + 1)).1 = k.1 := rfl
    rw [hks, hkc]
    by_cases hlt : k.1 < j.1
    · have hkj : k ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
      have h1 : k.1 + 1 ≤ j.1 := hlt
      have h2 : k.1 ≤ j.1 := hlt.le
      simp [hlt, hkj, h1, h2]
    · by_cases heq : k.1 = j.1
      · have hkj : k = j := Fin.ext heq; subst hkj
        have h1n : ¬ k.1 + 1 ≤ k.1 := by omega
        have h2 : k.1 ≤ k.1 := le_rfl
        simp only [lt_irrefl, ↓reduceIte, h1n, h2]
        have htk1 : thetaSeq θ₁ p c k.succ ≠ 0 := htheta k.succ
        have htk0 : thetaSeq θ₁ p c k.castSucc ≠ 0 := htheta k.castSucc
        dsimp only [Δp]
        field_simp [hc_pos, htk1, htk0]
        ring
      · have hgt : j.1 < k.1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        have hkj : k ≠ j := fun h ↦ by subst h; exact heq rfl
        have h1n : ¬ k.1 + 1 ≤ j.1 := by omega
        have h2n : ¬ k.1 ≤ j.1 := by omega
        simp only [hlt, heq, hkj, h1n, h2n, ↓reduceIte]
        have hstep := thetaSeq_step θ₁ p c k
        have hp_sub : p k.castSucc.castSucc - p k.castSucc.succ =
            (thetaSeq θ₁ p c k.castSucc - thetaSeq θ₁ p c k.succ) / c k.castSucc.succ := by
          field_simp [hc_pos]; linarith
        rw [hp_sub]
        have htk1 : thetaSeq θ₁ p c k.succ ≠ 0 := htheta k.succ
        have htk0 : thetaSeq θ₁ p c k.castSucc ≠ 0 := htheta k.castSucc
        dsimp only [Δp]
        field_simp [hc_pos, htk0, htk1]
        ring
  have hlast : HasDerivAt
      (fun t ↦ p (Fin.castSucc (Fin.last d)) /
        (2 * thetaSeq θ₁ p (Function.update c idx t) (Fin.last d)))
      ((Δp / 2) * (p (Fin.castSucc (Fin.last d)) / thetaSeq θ₁ p c (Fin.last d) ^ 2)) (c idx) := by
    have hth_d := hasDerivAt_thetaSeq_update_c θ₁ p c j (Fin.last d)
    have hnot_le : ¬ (Fin.last d : Fin (d + 1)).1 ≤ j.1 := by
      change ¬ d ≤ j.1; omega
    simp only [hnot_le, ↓reduceIte] at hth_d
    have hth_val : thetaSeq θ₁ p (Function.update c idx (c idx)) (Fin.last d) =
        thetaSeq θ₁ p c (Fin.last d) := by simp [Function.update_eq_self]
    have hq_div := (hasDerivAt_const (c idx) (p (Fin.castSucc (Fin.last d)))).div
      (hth_d.const_mul (2 : ℝ)) (by rw [hth_val]; exact mul_ne_zero two_ne_zero (htheta _))
    refine hq_div.congr_deriv ?_
    rw [hth_val]
    have htd := htheta (Fin.last d)
    dsimp only [Δp]
    field_simp [htd]
    ring
  have hsphere := ((HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hlog_term k).add
    hlast).const_mul α
  have hfull := ((hbilin.sub hphi).sub (hasDerivAt_const _ (s * γSq))).sub hsphere
  have hfn_eq : (fun t ↦ barPsiRdTheta α d p q (Function.update c idx t) γSq s) =
      fun t ↦ (1 / 2 : ℝ) * ∑ k : Fin (d + 1),
          (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * Function.update c idx t k.succ -
        phiBin d q (Function.update c idx t) - s * γSq -
        α * ((∑ k : Fin d, -(2 * Function.update c idx t k.castSucc.succ)⁻¹ *
            Real.log (thetaSeq θ₁ p (Function.update c idx t) k.succ /
              thetaSeq θ₁ p (Function.update c idx t) k.castSucc)) +
          p (Fin.castSucc (Fin.last d)) /
            (2 * thetaSeq θ₁ p (Function.update c idx t) (Fin.last d))) := by
    ext t
    rw [barPsiRdTheta_def]
  rw [hfn_eq]
  refine hfull.congr_deriv ?_
  have hsum_split : (∑ k : Fin d,
      if k.1 < j.1 then (0 : ℝ)
      else if k.1 = j.1 then
        (2 * c idx ^ 2)⁻¹ * Real.log (thetaSeq θ₁ p c j.succ / thetaSeq θ₁ p c j.castSucc) +
          Δp / (2 * c idx * thetaSeq θ₁ p c j.succ)
      else (Δp / 2) * ((p k.castSucc.castSucc - p k.castSucc.succ) /
        (thetaSeq θ₁ p c k.castSucc * thetaSeq θ₁ p c k.succ))) =
      ((2 * c idx ^ 2)⁻¹ * Real.log (thetaSeq θ₁ p c j.succ / thetaSeq θ₁ p c j.castSucc) +
        Δp / (2 * c idx * thetaSeq θ₁ p c j.succ)) +
      (Δp / 2) * ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ j < m),
        (p m.castSucc.castSucc - p m.castSucc.succ) /
          (thetaSeq θ₁ p c m.castSucc * thetaSeq θ₁ p c m.succ) := by
    let valJ : ℝ :=
      (2 * c idx ^ 2)⁻¹ * Real.log (thetaSeq θ₁ p c j.succ / thetaSeq θ₁ p c j.castSucc) +
        Δp / (2 * c idx * thetaSeq θ₁ p c j.succ)
    have hsum_j :
        (∑ k : Fin d, if k = j then valJ else 0) =
          (2 * c idx ^ 2)⁻¹ * Real.log (thetaSeq θ₁ p c j.succ / thetaSeq θ₁ p c j.castSucc) +
            Δp / (2 * c idx * thetaSeq θ₁ p c j.succ) := by simp [valJ]
    rw [Finset.mul_sum, Finset.sum_filter, ← hsum_j, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hlt : k.1 < j.1
    · have hkj : k ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
      have hnot : ¬ j < k := fun h ↦ lt_asymm h hlt
      simp [hlt, hkj, hnot]
    · by_cases heq : k.1 = j.1
      · have hkj : k = j := Fin.ext heq; subst hkj
        simp [valJ]
      · have hgt : j < k := Fin.lt_def.mpr (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq))
        have hkj : k ≠ j := fun h ↦ by subst h; exact heq rfl
        simp [hlt, heq, hkj, hgt]
  rw [hsum_split, barPsiRdCDeriv_def]
  dsimp only [b_deriv, Δp, θ₁, idx]
  ring

/-- Exact interior `c`-derivative of `barPsiRd` at any admissible `(p, q, c)` where `thetaSeq`
is everywhere nonzero. -/
theorem hasDerivAt_barPsiRd_c {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) (γSq s : ℝ) (j : Fin d)
    (htheta : ∀ k : Fin (d + 1), thetaSeq (s * (2 * γSq)) p c k ≠ 0) :
    HasDerivAt (fun t ↦ barPsiRd α d p q (Function.update c j.castSucc.succ t) γSq s)
      (barPsiRdCDeriv α p q c γSq s j) (c j.castSucc.succ) := by
  have hc0 : 0 < c 0 := by rw [h.2.2.2.2.2.2.1]; exact zero_lt_one
  have hfn : (fun t ↦ barPsiRd α d p q (Function.update c j.castSucc.succ t) γSq s) =
      fun t ↦ barPsiRdTheta α d p q (Function.update c j.castSucc.succ t) γSq s := by
    ext t; exact barPsiRd_eq_thetaSeq α h.2.2.1 γSq s
  rw [hfn]
  exact hasDerivAt_barPsiRdTheta_c α p q c γSq s j hc0 h.c_inner_pos h.2.2.2.2.2.2.2.1 htheta

end Papers.arxiv_2312_00071
