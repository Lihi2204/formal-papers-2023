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

public import Papers.arxiv_2312_00071.GaussianHeatConvolution

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Binary Cascade–Gaussian Heat Bridge (`wBinSeq`, IBP, and Two-Step `q` Derivatives)

Under standard Lean axioms, this module links the binary cascade `wBinSeq` / `zetaBinSeq` to the
1D Gaussian heat-equation convolution `gaussConvW` of Stojnic (*Studying Hopfield models via fully
lifted random duality theory*, `arXiv:2312.00071v1`), proving:

- congruence and degenerate zero-variance reductions for `zetaBinSeq`, `wBinSeq`, `phiOpBin`, and
  `ovlpPKernel`;
- `hasDerivAt_wBinSeq_h`: exact spatial derivative of `wBinSeq d q c` at every `h ≠ 0`;
- `hasDerivAt_phiBin_last_step_q` and `hasDerivAt_gaussConvW_two_step_q`: heat-equation
  integration-by-parts identities for varying an overlap boundary `q_k` in a 1-step or 2-step
  Gaussian Parisi log-moment;
- `hasDerivAt_parisiLogMoment_uniform_t`: uniform parametric differentiation through outer
  `parisiLogMoment` levels.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2312_00071

/-! ### 1. Congruence, zero-variance reduction, and `h`-derivative of `wBinSeq` -/

private lemma sflCk_last_congr {d : ℕ} {q₁ q₂ : Fin (d + 3) → ℝ}
    (hq : ∀ i : Fin (d + 2), q₁ i.castSucc = q₂ i.castSucc) :
    sflCk q₁ (Fin.last d).castSucc = sflCk q₂ (Fin.last d).castSucc := by
  rw [show sflCk q₁ (Fin.last d).castSucc =
        √(q₁ (Fin.last d).castSucc.castSucc - q₁ (Fin.last d).castSucc.succ) from
        ProbabilityTheory.sflRdtC_def q₁ _,
    show sflCk q₂ (Fin.last d).castSucc =
        √(q₂ (Fin.last d).castSucc.castSucc - q₂ (Fin.last d).castSucc.succ) from
        ProbabilityTheory.sflRdtC_def q₂ _,
    hq (Fin.last d).castSucc,
    show q₁ (Fin.last d).castSucc.succ = q₂ (Fin.last d).castSucc.succ from
      hq (Fin.last d).succ]

lemma zetaBinSeq_congr_params :
    ∀ (d : ℕ) {q₁ q₂ c₁ c₂ : Fin (d + 2) → ℝ},
      (∀ i : Fin (d + 1), q₁ i.castSucc = q₂ i.castSucc) →
      (∀ i : Fin (d + 1), c₁ i.castSucc = c₂ i.castSucc) →
      ∀ h : ℝ, zetaBinSeq d q₁ c₁ h = zetaBinSeq d q₂ c₂ h
  | 0, _, _, c₁, c₂, _, hc, h => by
      simp only [zetaBinSeq_zero]
      have hc0 : c₁ 0 = c₂ 0 := hc 0
      rw [hc0]
  | d + 1, q₁, q₂, c₁, c₂, hq, hc, h => by
      rw [zetaBinSeq_succ, zetaBinSeq_succ]
      have hsfl := sflCk_last_congr hq
      have hce1 : c₁ (Fin.last d).succ.castSucc = c₂ (Fin.last d).succ.castSucc :=
        hc (Fin.last d).succ
      have hce0 : c₁ (Fin.last d).castSucc.castSucc = c₂ (Fin.last d).castSucc.castSucc :=
        hc (Fin.last d).castSucc
      have ih := zetaBinSeq_congr_params d (q₁ := fun i ↦ q₁ i.castSucc)
        (q₂ := fun i ↦ q₂ i.castSucc) (c₁ := fun i ↦ c₁ i.castSucc) (c₂ := fun i ↦ c₂ i.castSucc)
        (fun i ↦ hq i.castSucc) (fun i ↦ hc i.castSucc)
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp_rw [hsfl, hce1, hce0, ih]

lemma wBinSeq_congr_params {d : ℕ} {q₁ q₂ c₁ c₂ : Fin (d + 2) → ℝ}
    (hq : ∀ i : Fin (d + 1), q₁ i.castSucc = q₂ i.castSucc)
    (hc : ∀ i : Fin (d + 1), c₁ i.castSucc = c₂ i.castSucc) (h : ℝ) :
    wBinSeq d q₁ c₁ h = wBinSeq d q₂ c₂ h := by
  rw [wBinSeq_def, wBinSeq_def, hc (Fin.last d), zetaBinSeq_congr_params d hq hc h]

lemma phiOpBin_congr_params :
    ∀ (d : ℕ) {q₁ q₂ c₁ c₂ : Fin (d + 2) → ℝ},
      (∀ i : Fin (d + 1), q₁ i.castSucc = q₂ i.castSucc) →
      (∀ i : Fin (d + 1), c₁ i.castSucc = c₂ i.castSucc) →
      ∀ (h : ℝ) (F : ℝ → ℝ), phiOpBin d q₁ c₁ h F = phiOpBin d q₂ c₂ h F
  | 0, _, _, _, _, _, _, _, _ => rfl
  | d + 1, q₁, q₂, c₁, c₂, hq, hc, h, F => by
      rw [phiOpBin_succ, phiOpBin_succ]
      have hsfl := sflCk_last_congr hq
      have hce1 : c₁ (Fin.last d).succ.castSucc = c₂ (Fin.last d).succ.castSucc :=
        hc (Fin.last d).succ
      have hce0 : c₁ (Fin.last d).castSucc.castSucc = c₂ (Fin.last d).castSucc.castSucc :=
        hc (Fin.last d).castSucc
      have hz := zetaBinSeq_congr_params d (q₁ := fun i ↦ q₁ i.castSucc)
        (q₂ := fun i ↦ q₂ i.castSucc) (c₁ := fun i ↦ c₁ i.castSucc) (c₂ := fun i ↦ c₂ i.castSucc)
        (fun i ↦ hq i.castSucc) (fun i ↦ hc i.castSucc)
      have hZ := zetaBinSeq_congr_params (d + 1) hq hc h
      have ih := phiOpBin_congr_params d (q₁ := fun i ↦ q₁ i.castSucc)
        (q₂ := fun i ↦ q₂ i.castSucc) (c₁ := fun i ↦ c₁ i.castSucc) (c₂ := fun i ↦ c₂ i.castSucc)
        (fun i ↦ hq i.castSucc) (fun i ↦ hc i.castSucc)
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp_rw [hsfl, hce1, hce0, hz, hZ, ih]

lemma ovlpPKernel_congr_params :
    ∀ {d : ℕ} {q₁ q₂ c₁ c₂ : Fin (d + 2) → ℝ},
      (∀ i : Fin (d + 1), q₁ i.castSucc = q₂ i.castSucc) →
      (∀ i : Fin (d + 1), c₁ i.castSucc = c₂ i.castSucc) →
      ∀ (j : Fin d) (h : ℝ), ovlpPKernel q₁ c₁ j h = ovlpPKernel q₂ c₂ j h
  | 0, _, _, _, _, _, _, j, _ => Fin.elim0 j
  | d + 1, q₁, q₂, c₁, c₂, hq, hc, j, h => by
      refine Fin.lastCases ?_ (fun i : Fin d ↦ ?_) j
      · rw [ovlpPKernel_last, ovlpPKernel_last, phiOpBin_congr_params (d + 1) hq hc h]
      · rw [ovlpPKernel_castSucc_eq_level, ovlpPKernel_castSucc_eq_level,
          phiOpBinLevel_def, phiOpBinLevel_def]
        have hsfl := sflCk_last_congr hq
        have hce1 : c₁ (Fin.last d).succ.castSucc = c₂ (Fin.last d).succ.castSucc :=
          hc (Fin.last d).succ
        have hce0 : c₁ (Fin.last d).castSucc.castSucc = c₂ (Fin.last d).castSucc.castSucc :=
          hc (Fin.last d).castSucc
        have hz := zetaBinSeq_congr_params d (q₁ := fun i ↦ q₁ i.castSucc)
          (q₂ := fun i ↦ q₂ i.castSucc) (c₁ := fun i ↦ c₁ i.castSucc)
          (c₂ := fun i ↦ c₂ i.castSucc) (fun i ↦ hq i.castSucc) (fun i ↦ hc i.castSucc)
        have hZ := zetaBinSeq_congr_params (d + 1) hq hc h
        have ih := ovlpPKernel_congr_params (d := d) (q₁ := fun k ↦ q₁ k.castSucc)
          (q₂ := fun k ↦ q₂ k.castSucc) (c₁ := fun k ↦ c₁ k.castSucc)
          (c₂ := fun k ↦ c₂ k.castSucc) (fun k ↦ hq k.castSucc) (fun k ↦ hc k.castSucc) i
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        simp_rw [hsfl, hce1, hce0, hz, hZ, ih]

lemma wBinSeq_step_zero_var {d : ℕ} (q c : Fin (d + 3) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin (d + 1), 0 < c k.castSucc.succ)
    (hvar0 : sflCk q (Fin.last d).castSucc = 0) (h : ℝ) :
    wBinSeq (d + 1) q c h =
      wBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc) h := by
  rw [wBinSeq_succ d q c hc0 hc_in h]
  simp only [hvar0, zero_mul, add_zero]
  exact parisiLogMoment_const (hc_in (Fin.last d)).ne' _

lemma phiOpBin_step_zero_var {d : ℕ} (q c : Fin (d + 3) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin (d + 1), 0 < c k.castSucc.succ)
    (hvar0 : sflCk q (Fin.last d).castSucc = 0) (h : ℝ) (F : ℝ → ℝ) :
    phiOpBin (d + 1) q c h F =
      phiOpBin d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc) h F := by
  rw [phiOpBin_succ]
  simp only [hvar0, zero_mul, add_zero]
  have hz_succ := zetaBinSeq_succ d q c h
  simp only [hvar0, zero_mul, add_zero, integral_const, probReal_univ, one_smul] at hz_succ
  have hwt : (zetaBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc) h) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
        zetaBinSeq (d + 1) q c h = 1 := by
    rw [← hz_succ]
    exact div_self ((zetaBinSeq_pos_cont_bound (d + 1) q c hc0 hc_in).2.1 h).ne'
  simp_rw [hwt, one_mul, integral_const, probReal_univ, one_smul]

lemma gaussConvW_eq_wBinSeq_succ {d : ℕ} (q c : Fin (d + 3) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin (d + 1), 0 < c k.castSucc.succ) (h : ℝ)
    (ha : 0 < sflCk q (Fin.last d).castSucc) :
    gaussConvW (wBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc))
        (c (Fin.last d).succ.castSucc) (sflCk q (Fin.last d).castSucc ^ 2) h =
      wBinSeq (d + 1) q c h := by
  have hcont := wBinSeq_continuous (q := fun i : Fin (d + 2) ↦ q i.castSucc)
    (c := fun i : Fin (d + 2) ↦ c i.castSucc) hc0 (fun k ↦ hc_in k.castSucc)
  rw [gaussConvW_eq_parisiLogMoment hcont _ (sq_pos_of_pos ha) h, Real.sqrt_sq ha.le,
    wBinSeq_succ d q c hc0 hc_in h]

lemma gaussConvZ_eq_zetaBinSeq_succ {d : ℕ} (q c : Fin (d + 3) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin (d + 1), 0 < c k.castSucc.succ) (h : ℝ)
    (ha : 0 < sflCk q (Fin.last d).castSucc) :
    gaussConvZ (wBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc))
        (c (Fin.last d).succ.castSucc) (sflCk q (Fin.last d).castSucc ^ 2) h =
      zetaBinSeq (d + 1) q c h := by
  let q' : Fin (d + 2) → ℝ := fun i ↦ q i.castSucc
  let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
  have hcont := wBinSeq_continuous (q := q') (c := c') hc0 (fun k ↦ hc_in k.castSucc)
  have hzp := (zetaBinSeq_pos_cont_bound d q' c' hc0 (fun k ↦ hc_in k.castSucc)).2.1
  have hc_in_ne : c (Fin.last d).castSucc.castSucc ≠ 0 := by
    cases d with | zero => simpa using hc0.ne' | succ d' => exact (hc_in (Fin.last d').castSucc).ne'
  rw [gaussConvZ_eq_integral_gaussianReal hcont _ (sq_pos_of_pos ha) h, Real.sqrt_sq ha.le,
    zetaBinSeq_succ]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [wBinSeq_def, show c' (Fin.last d).castSucc = c (Fin.last d).castSucc.castSucc from rfl,
    Real.rpow_def_of_pos (hzp _)]
  congr 1; field_simp [hc_in_ne]

/-- Exact `h`-derivative of `wBinSeq d q c`:
`HasDerivAt (wBinSeq d q c) (phiOpBin d q c h barXOpt) h` for every `h ≠ 0`. -/
theorem hasDerivAt_wBinSeq_h :
    ∀ (d : ℕ) (q c : Fin (d + 2) → ℝ) (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ)
      {h : ℝ}, h ≠ 0 → HasDerivAt (wBinSeq d q c) (phiOpBin d q c h barXOpt) h
  | 0, q, c, hc0, _, h, hh => by
      have heq : wBinSeq 0 q c = abs := funext (wBinSeq_zero q c hc0.ne')
      rw [heq, phiOpBin_zero]
      exact hasDerivAt_abs_barXOpt hh
  | d + 1, q, c, hc0, hc_in, h, hh => by
      let q' : Fin (d + 2) → ℝ := fun i ↦ q i.castSucc
      let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
      have ih : ∀ y ≠ 0, HasDerivAt (wBinSeq d q' c') (phiOpBin d q' c' y barXOpt) y :=
        fun _ hy ↦ hasDerivAt_wBinSeq_h d q' c' hc0 (fun k ↦ hc_in k.castSucc) hy
      have ha_nn : 0 ≤ sflCk q (Fin.last d).castSucc := Real.sqrt_nonneg _
      rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
      · have heq : wBinSeq (d + 1) q c = wBinSeq d q' c' :=
          funext fun y ↦ wBinSeq_step_zero_var q c hc0 hc_in ha0.symm y
        rw [heq, phiOpBin_step_zero_var q c hc0 hc_in ha0.symm h barXOpt]
        exact ih h hh
      · have hcont := wBinSeq_continuous (q := q') (c := c') hc0 (fun k ↦ hc_in k.castSucc)
        have hlip := abs_wBinSeq_sub_le (q := q') (c := c') hc0 (fun k ↦ hc_in k.castSucc)
        obtain ⟨hm, hbd⟩ := phiOpBin_meas_bounds d q' c' hc0 (fun k ↦ hc_in k.castSucc)
          measurable_barXOpt (fun y ↦ abs_le.mp (abs_barXOpt_le_one y))
        have hc_eq : c (Fin.last d).succ.castSucc = c (Fin.last d).castSucc.succ := rfl
        have hd := hasDerivAt_gaussConvW_x hcont hlip (hc_eq ▸ hc_in (Fin.last d))
          (sq_pos_of_pos ha_pos) h
        have heq : gaussConvW (wBinSeq d q' c') (c (Fin.last d).succ.castSucc)
            (sflCk q (Fin.last d).castSucc ^ 2) = wBinSeq (d + 1) q c :=
          funext fun y ↦ gaussConvW_eq_wBinSeq_succ q c hc0 hc_in y ha_pos
        have hval : gaussConvWx (wBinSeq d q' c') (c (Fin.last d).succ.castSucc)
            (sflCk q (Fin.last d).castSucc ^ 2) h = phiOpBin (d + 1) q c h barXOpt := by
          rw [gaussConvWx_eq_integral_gaussianReal hcont hlip hm (fun y ↦ abs_le.mpr (hbd y)) ih
            (hc_eq ▸ hc_in (Fin.last d)) (sq_pos_of_pos ha_pos) h, Real.sqrt_sq ha_pos.le,
            gaussConvZ_eq_zetaBinSeq_succ q c hc0 hc_in h ha_pos, phiOpBin_succ]
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          have hzp := (zetaBinSeq_pos_cont_bound d q' c' hc0 (fun k ↦ hc_in k.castSucc)).2.1
          have hc_in_ne : c (Fin.last d).castSucc.castSucc ≠ 0 := by
            cases d with
            | zero => simpa using hc0.ne'
            | succ d' => exact (hc_in (Fin.last d').castSucc).ne'
          rw [wBinSeq_def,
            show c' (Fin.last d).castSucc = c (Fin.last d).castSucc.castSucc from rfl,
            Real.rpow_def_of_pos (hzp _)]
          congr 2; congr 1; field_simp [hc_in_ne]
        rw [hc_eq] at heq hval
        rw [heq, hval] at hd
        exact hd

lemma abs_gaussConvW_sub_le {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) {c v : ℝ} (hc : 0 < c) (hv : 0 < v) (x y : ℝ) :
    |gaussConvW f c v x - gaussConvW f c v y| ≤ |x - y| := by
  have h1 := hasDerivAt_gaussConvW_x hf_cont hf_lip hc hv
  have hbd : ∀ z ∈ Set.univ, ‖gaussConvWx f c v z‖ ≤ 1 := fun z _ ↦ by
    rw [Real.norm_eq_abs]
    have h_int (u : ℝ) : Integrable (fun z' : ℝ ↦ Real.exp (c * f (u + √v * z')))
        (gaussianReal 0 1) := by
      refine ((integrable_exp_mul_abs_gaussianReal (c * √v)).const_mul
        (Real.exp (c * |f u|))).mono' (Real.continuous_exp.comp (continuous_const.mul
        (hf_cont.comp (by fun_prop)))).aestronglyMeasurable (ae_of_all _ fun z' ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsub := hf_lip (u + √v * z') u
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hsub
      nlinarith [(abs_le.mp hsub).2, le_abs_self (f u), hc.le]
    have hW_lip : ∀ u w, |gaussConvW f c v u - gaussConvW f c v w| ≤ |u - w| := by
      have hpt : ∀ u w, gaussConvW f c v u ≤ gaussConvW f c v w + |u - w| := fun u w ↦ by
        have hint_rhs : Integrable (fun k : ℝ ↦ Real.exp (c * (f (w + √v * k) + |u - w|)))
            (gaussianReal 0 1) :=
          ((h_int w).mul_const (Real.exp (c * |u - w|))).congr
            (ae_of_all _ fun k ↦ by dsimp only; rw [← Real.exp_add, mul_add])
        have hmono := parisiLogMoment_mono_ae (μ := gaussianReal 0 1) hc
          (ae_of_all _ fun k ↦ by
            have hl := hf_lip (u + √v * k) (w + √v * k)
            rw [show (u + √v * k) - (w + √v * k) = u - w by ring] at hl
            linarith [(abs_le.mp hl).2])
          (h_int u) hint_rhs
        rw [parisiLogMoment_add_const hc.ne' (h_int w)] at hmono
        simpa only [← gaussConvW_eq_parisiLogMoment hf_cont c hv] using hmono
      intro u w
      exact abs_le.mpr ⟨by linarith [hpt w u, abs_sub_comm w u], by linarith [hpt u w]⟩
    have hslope : ∀ t ≠ z, |slope (gaussConvW f c v) z t| ≤ 1 := fun t ht ↦ by
      rw [slope_def_field, abs_div, div_le_one (abs_pos.mpr (sub_ne_zero.mpr ht))]
      exact hW_lip t z
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
      (hasDerivAt_iff_tendsto_slope.mp (h1 z)))
      (eventually_nhdsWithin_of_forall fun t ht ↦ hslope t ht)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (h1 z).hasDerivWithinAt) hbd convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs, one_mul] using hmv

/-! ### 2. Heat-equation integration by parts and two-step `q`-derivatives -/

lemma integrable_mul_abs_gaussianReal (A B : ℝ) :
    Integrable (fun z : ℝ ↦ A + B * |z|) (gaussianReal 0 1) :=
  (integrable_const A).add ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul B)

lemma integrable_one_add_abs_exp_gaussianReal (C D : ℝ) :
    Integrable (fun z : ℝ ↦ (1 + |z|) * Real.exp (C + D * |z|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_abs_gaussianReal (D + 1)).const_mul (Real.exp C)).mono'
    (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (by positivity) (Real.exp_pos _))]
  have h1 : 1 + |z| ≤ Real.exp |z| := by linarith [Real.add_one_le_exp |z|]
  calc (1 + |z|) * Real.exp (C + D * |z|)
      ≤ Real.exp |z| * (Real.exp C * Real.exp (D * |z|)) := by
        rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Real.exp C * Real.exp ((D + 1) * |z|) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma continuous_gaussConvWv_x {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) {c v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    Continuous (fun x : ℝ ↦ gaussConvWv f c v x) :=
  continuous_iff_continuousAt.mpr fun x ↦
    ((continuousOn_gaussConvWv hf_cont hf_lip hc).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds (Set.mk_mem_prod hv (Set.mem_univ x)))).comp
      (continuousAt_const.prodMk continuousAt_id)

lemma hasDerivAt_phiBin_last_step_q {f f' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) (hf'_m : Measurable f') (hf'_bd : ∀ y, |f' y| ≤ 1)
    (hf_deriv : ∀ y ≠ 0, HasDerivAt f (f' y) y) {c₁ q_lo q_hi t₀ : ℝ} (hc₁ : 0 < c₁)
    (ht₀_lo : q_lo < t₀) (ht₀_hi : t₀ < q_hi) :
    HasDerivAt (fun t : ℝ ↦ ∫ z : ℝ, gaussConvW f c₁ (q_hi - t) (√(t - q_lo) * z)
        ∂(gaussianReal 0 1))
      (-(c₁ / 2) * ∫ z : ℝ, (gaussConvWx f c₁ (q_hi - t₀) (√(t₀ - q_lo) * z)) ^ 2
        ∂(gaussianReal 0 1)) t₀ := by
  let δ : ℝ := min (t₀ - q_lo) (q_hi - t₀) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr ht₀_lo) (sub_pos.mpr ht₀_hi))
  let s : Set ℝ := Ioo (t₀ - δ) (t₀ + δ)
  have hs : s ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  let v₁_lo : ℝ := (q_hi - t₀) / 2
  let v₁_hi : ℝ := q_hi - q_lo
  let v₂_lo : ℝ := (t₀ - q_lo) / 2
  have hv₁_lo : 0 < v₁_lo := half_pos (sub_pos.mpr ht₀_hi)
  have hv₂_lo : 0 < v₂_lo := half_pos (sub_pos.mpr ht₀_lo)
  have hv₁_le : v₁_lo ≤ v₁_hi := by dsimp [v₁_lo, v₁_hi]; linarith
  have hs_v₁ (t : ℝ) (ht : t ∈ s) : q_hi - t ∈ Icc v₁_lo v₁_hi := by
    have hmin1 := min_le_left (t₀ - q_lo) (q_hi - t₀)
    have hmin2 := min_le_right (t₀ - q_lo) (q_hi - t₀)
    dsimp [s, δ] at ht
    exact ⟨by dsimp [v₁_lo]; linarith [ht.2], by dsimp [v₁_hi]; linarith [ht.1]⟩
  have hs_v₂ (t : ℝ) (ht : t ∈ s) : t - q_lo ∈ Icc v₂_lo v₁_hi := by
    have hmin1 := min_le_left (t₀ - q_lo) (q_hi - t₀)
    have hmin2 := min_le_right (t₀ - q_lo) (q_hi - t₀)
    dsimp [s, δ] at ht
    exact ⟨by dsimp [v₂_lo]; linarith [ht.1], by dsimp [v₁_hi]; linarith [ht.2]⟩
  obtain ⟨M_v, _, hbd_v⟩ := exists_bound_gaussConvWv hf_cont hf_lip hf'_m hf'_bd hf_deriv
    hc₁ hv₁_lo hv₁_le
  obtain ⟨M_xx, _, hbd_xx⟩ := exists_bound_gaussConvWxx hf_cont hf_lip hf'_m hf'_bd hf_deriv
    hc₁ hv₁_lo hv₁_le
  let F : ℝ → ℝ → ℝ := fun t z ↦ gaussConvW f c₁ (q_hi - t) (√(t - q_lo) * z)
  let F' : ℝ → ℝ → ℝ := fun t z ↦
    -gaussConvWv f c₁ (q_hi - t) (√(t - q_lo) * z) +
      gaussConvWx f c₁ (q_hi - t) (√(t - q_lo) * z) * (z / (2 * √(t - q_lo)))
  have hF_cont (t : ℝ) (ht₁ : 0 < q_hi - t) : Continuous (F t) :=
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_gaussConvW_x hf_cont hf_lip hc₁ ht₁ x).continuousAt).comp
      (continuous_const.mul continuous_id)
  have hF'_meas (t : ℝ) (ht₁ : 0 < q_hi - t) : AEStronglyMeasurable (F' t) (gaussianReal 0 1) := by
    have hWv : Continuous (fun z : ℝ ↦ gaussConvWv f c₁ (q_hi - t) (√(t - q_lo) * z)) :=
      (continuous_gaussConvWv_x hf_cont hf_lip hc₁ ht₁).comp (continuous_const.mul continuous_id)
    have hWx : Continuous (fun z : ℝ ↦ gaussConvWx f c₁ (q_hi - t) (√(t - q_lo) * z)) :=
      (continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_gaussConvWx_x hf_cont hf_lip hc₁ ht₁ y).continuousAt).comp
        (continuous_const.mul continuous_id)
    exact ((hWv.neg).add (hWx.mul (continuous_id.div_const _))).aestronglyMeasurable
  have hderiv_param := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ)
    (μ := gaussianReal 0 1) hs (F := F) (F' := F')
    (bound := fun z ↦ M_v + (2 * √v₂_lo)⁻¹ * |z|) ?_ ?_ ?_ ?_ ?_ ?_).2
  · have h_eval : ∫ z : ℝ, F' t₀ z ∂(gaussianReal 0 1) =
        -(c₁ / 2) * ∫ z : ℝ, (gaussConvWx f c₁ (q_hi - t₀) (√(t₀ - q_lo) * z)) ^ 2
          ∂(gaussianReal 0 1) := by
      let v₁₀ := q_hi - t₀
      let a := √(t₀ - q_lo)
      have hv₁₀_mem : v₁₀ ∈ Icc v₁_lo v₁_hi := hs_v₁ t₀ ⟨by linarith, by linarith⟩
      have hv₁₀ : 0 < v₁₀ := lt_of_lt_of_le hv₁_lo hv₁₀_mem.1
      have ha_pos : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr ht₀_lo)
      let g : ℝ → ℝ := fun z ↦ gaussConvWx f c₁ v₁₀ (a * z)
      have hg_diff : Differentiable ℝ g := fun z ↦
        ((hasDerivAt_gaussConvWx_x hf_cont hf_lip hc₁ hv₁₀ (a * z)).comp z
          (by simpa using (hasDerivAt_id z).const_mul a)).differentiableAt
      have hg_deriv (z : ℝ) : deriv g z = a * gaussConvWxx f c₁ v₁₀ (a * z) :=
        ((hasDerivAt_gaussConvWx_x hf_cont hf_lip hc₁ hv₁₀ (a * z)).comp z
          (by simpa using (hasDerivAt_id z).const_mul a)).deriv.trans (by ring)
      have hzg_int : Integrable (fun z ↦ z * g z) (gaussianReal 0 1) := by
        refine (TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono'
          (continuous_id.mul hg_diff.continuous).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg z)
          (abs_gaussConvWx_le_one hf_cont hf_lip hf'_m hf'_bd hf_deriv hc₁ hv₁₀ _)
      have hdg_int : Integrable (deriv g) (gaussianReal 0 1) := by
        refine (integrable_const (a * M_xx)).mono' (measurable_deriv g).aestronglyMeasurable
          (ae_of_all _ fun z ↦ ?_)
        rw [hg_deriv z, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha_pos.le]
        exact mul_le_mul_of_nonneg_left (hbd_xx (a * z) v₁₀ hv₁₀_mem) ha_pos.le
      have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal g hg_diff
        hzg_int hdg_int
      have hWx_int : Integrable (fun z : ℝ ↦ gaussConvWx f c₁ v₁₀ (a * z) * (z / (2 * a)))
          (gaussianReal 0 1) := by
        rw [show (fun z : ℝ ↦ gaussConvWx f c₁ v₁₀ (a * z) * (z / (2 * a))) =
            fun z ↦ (2 * a)⁻¹ * (z * g z) from funext fun z ↦ by dsimp only [g]; ring]
        exact hzg_int.const_mul (2 * a)⁻¹
      have hWv_int : Integrable (fun z : ℝ ↦ gaussConvWv f c₁ v₁₀ (a * z))
          (gaussianReal 0 1) := by
        refine (integrable_const M_v).mono' ?_ (ae_of_all _ fun z ↦ ?_)
        · exact ((continuous_gaussConvWv_x hf_cont hf_lip hc₁ hv₁₀).comp
            (continuous_const.mul continuous_id)).aestronglyMeasurable
        · rw [Real.norm_eq_abs]; exact hbd_v (a * z) v₁₀ hv₁₀_mem
      have hWxx_int : Integrable (fun z : ℝ ↦ gaussConvWxx f c₁ v₁₀ (a * z))
          (gaussianReal 0 1) := by
        have hme : Measurable (fun z : ℝ ↦ deriv g z / a) := (measurable_deriv g).div_const a
        have heq_f : (fun z : ℝ ↦ deriv g z / a) = fun z ↦ gaussConvWxx f c₁ v₁₀ (a * z) :=
          funext fun z ↦ by rw [hg_deriv z, mul_div_cancel_left₀ _ ha_pos.ne']
        refine (integrable_const M_xx).mono' (heq_f ▸ hme).aestronglyMeasurable
          (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs]; exact hbd_xx (a * z) v₁₀ hv₁₀_mem
      have h1_ibp : ∫ z : ℝ, gaussConvWx f c₁ v₁₀ (a * z) * (z / (2 * a)) ∂(gaussianReal 0 1) =
          (1 / 2 : ℝ) * ∫ z : ℝ, gaussConvWxx f c₁ v₁₀ (a * z) ∂(gaussianReal 0 1) := by
        have hl : (fun z : ℝ ↦ gaussConvWx f c₁ v₁₀ (a * z) * (z / (2 * a))) =
            fun z ↦ (2 * a)⁻¹ * (z * g z) := by ext z; dsimp only [g]; ring
        have hr : ∫ z : ℝ, deriv g z ∂(gaussianReal 0 1) =
            a * ∫ z : ℝ, gaussConvWxx f c₁ v₁₀ (a * z) ∂(gaussianReal 0 1) := by
          simp_rw [hg_deriv, integral_const_mul]
        rw [hl, integral_const_mul, hibp, hr]
        field_simp [ha_pos.ne']
      have hWv_neg_int : Integrable (fun z : ℝ ↦ -(gaussConvWv f c₁ v₁₀ (a * z)))
          (gaussianReal 0 1) := hWv_int.neg
      have h_f'_eq : ∫ z : ℝ, F' t₀ z ∂(gaussianReal 0 1) =
          -∫ z : ℝ, gaussConvWv f c₁ v₁₀ (a * z) ∂(gaussianReal 0 1) +
            ∫ z : ℝ, gaussConvWx f c₁ v₁₀ (a * z) * (z / (2 * a)) ∂(gaussianReal 0 1) := by
        rw [show (fun z ↦ F' t₀ z) = fun z ↦ -(gaussConvWv f c₁ v₁₀ (a * z)) +
            gaussConvWx f c₁ v₁₀ (a * z) * (z / (2 * a)) from funext fun z ↦ by
              dsimp only [F', v₁₀, a],
          integral_add hWv_neg_int hWx_int, integral_neg]
      calc ∫ z : ℝ, F' t₀ z ∂(gaussianReal 0 1)
          = -∫ z : ℝ, gaussConvWv f c₁ v₁₀ (a * z) ∂(gaussianReal 0 1) +
              ∫ z : ℝ, gaussConvWx f c₁ v₁₀ (a * z) * (z / (2 * a)) ∂(gaussianReal 0 1) := h_f'_eq
        _ = ∫ z : ℝ, ((1 / 2 : ℝ) * gaussConvWxx f c₁ v₁₀ (a * z) -
              gaussConvWv f c₁ v₁₀ (a * z)) ∂(gaussianReal 0 1) := by
            rw [h1_ibp, ← integral_const_mul,
              integral_sub (hWxx_int.const_mul (1 / 2 : ℝ)) hWv_int]
            ring
        _ = -(c₁ / 2) * ∫ z : ℝ, (gaussConvWx f c₁ v₁₀ (a * z)) ^ 2 ∂(gaussianReal 0 1) := by
            rw [← integral_const_mul]
            refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
            dsimp only
            rw [gaussConvWv_eq f c₁ v₁₀ (a * z) hc₁.ne']
            ring
    exact hderiv_param.congr_deriv h_eval
  · filter_upwards [hs] with t ht
    exact (hF_cont t (lt_of_lt_of_le hv₁_lo (hs_v₁ t ht).1)).aestronglyMeasurable
  · have hv₁₀ : 0 < q_hi - t₀ := sub_pos.mpr ht₀_hi
    refine (integrable_mul_abs_gaussianReal |gaussConvW f c₁ (q_hi - t₀) 0|
      √(t₀ - q_lo)).mono' (hF_cont t₀ hv₁₀).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := abs_gaussConvW_sub_le hf_cont hf_lip hc₁ hv₁₀ (√(t₀ - q_lo) * z) 0
    rw [sub_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
    have htri := abs_add_le (gaussConvW f c₁ (q_hi - t₀) 0)
      (gaussConvW f c₁ (q_hi - t₀) (√(t₀ - q_lo) * z) - gaussConvW f c₁ (q_hi - t₀) 0)
    rw [add_sub_cancel] at htri
    linarith
  · exact hF'_meas t₀ (sub_pos.mpr ht₀_hi)
  · refine ae_of_all _ fun z t ht ↦ ?_
    have hv₁ := hs_v₁ t ht; have hv₂ := hs_v₂ t ht
    have hv₁_pos : 0 < q_hi - t := lt_of_lt_of_le hv₁_lo hv₁.1
    have hv₂_pos : 0 < t - q_lo := lt_of_lt_of_le hv₂_lo hv₂.1
    have hWv := hbd_v (√(t - q_lo) * z) (q_hi - t) hv₁
    have hWx := abs_gaussConvWx_le_one hf_cont hf_lip hf'_m hf'_bd hf_deriv hc₁ hv₁_pos
      (√(t - q_lo) * z)
    rw [Real.norm_eq_abs]
    calc |F' t z|
        ≤ |gaussConvWv f c₁ (q_hi - t) (√(t - q_lo) * z)| +
            |gaussConvWx f c₁ (q_hi - t) (√(t - q_lo) * z) * (z / (2 * √(t - q_lo)))| := by
          dsimp only [F']
          exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      _ ≤ M_v + 1 * (|z| / (2 * √(t - q_lo))) := by
          rw [abs_mul, abs_div, abs_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr hv₂_pos))]
          exact add_le_add hWv (mul_le_mul_of_nonneg_right hWx (by positivity))
      _ ≤ M_v + (2 * √v₂_lo)⁻¹ * |z| := by
          rw [one_mul, div_eq_inv_mul]
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
          exact inv_anti₀ (mul_pos two_pos (Real.sqrt_pos.mpr hv₂_lo))
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv₂.1) two_pos.le)
  · exact integrable_mul_abs_gaussianReal M_v (2 * √v₂_lo)⁻¹
  · refine ae_of_all _ fun z t ht ↦ ?_
    have hv₁_loc : ∀ᶠ u in 𝓝 t, 0 < q_hi - u :=
      (continuous_const.sub continuous_id).continuousAt.eventually (Ioi_mem_nhds
        (lt_of_lt_of_le hv₁_lo (hs_v₁ t ht).1))
    have hv_d : HasDerivAt (fun u : ℝ ↦ q_hi - u) (-1) t :=
      (hasDerivAt_id t).const_sub q_hi
    have hw_d : HasDerivAt (fun u : ℝ ↦ √(u - q_lo) * z) (z / (2 * √(t - q_lo))) t := by
      have h1 := (Real.hasDerivAt_sqrt (lt_of_lt_of_le hv₂_lo (hs_v₂ t ht).1).ne').comp t
        ((hasDerivAt_id t).sub_const q_lo)
      refine (h1.mul_const z).congr_deriv ?_
      ring
    exact (hasDerivAt_gaussConvW_comp hf_cont hf_lip hc₁ hv_d hw_d hv₁_loc).congr_deriv (by ring)

lemma hasDerivAt_gaussConvW_two_step_q {f f' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) (hf'_m : Measurable f') (hf'_bd : ∀ y, |f' y| ≤ 1)
    (hf_deriv : ∀ y ≠ 0, HasDerivAt f (f' y) y) {c₁ c₂ q_lo q_hi t₀ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (ht₀_lo : q_lo < t₀) (ht₀_hi : t₀ < q_hi) (x : ℝ) :
    let Z : ℝ → ℝ := fun t ↦ ∫ z : ℝ,
      Real.exp (c₂ * gaussConvW f c₁ (q_hi - t) (x + √(t - q_lo) * z)) ∂(gaussianReal 0 1)
    let W : ℝ → ℝ := fun t ↦ c₂⁻¹ * Real.log (Z t)
    HasDerivAt W
      (((c₂ - c₁) / 2) * ∫ z : ℝ,
        (Real.exp (c₂ * gaussConvW f c₁ (q_hi - t₀) (x + √(t₀ - q_lo) * z)) / Z t₀) *
          (gaussConvWx f c₁ (q_hi - t₀) (x + √(t₀ - q_lo) * z)) ^ 2 ∂(gaussianReal 0 1)) t₀ := by
  intro Z W
  let δ : ℝ := min (t₀ - q_lo) (q_hi - t₀) / 2
  have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr ht₀_lo) (sub_pos.mpr ht₀_hi))
  let s : Set ℝ := Ioo (t₀ - δ) (t₀ + δ)
  have hs : s ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  let v₁_lo : ℝ := (q_hi - t₀) / 2
  let v₁_hi : ℝ := q_hi - q_lo
  let v₂_lo : ℝ := (t₀ - q_lo) / 2
  let v₂_hi : ℝ := q_hi - q_lo
  have hv₁_lo : 0 < v₁_lo := half_pos (sub_pos.mpr ht₀_hi)
  have hv₂_lo : 0 < v₂_lo := half_pos (sub_pos.mpr ht₀_lo)
  have hv₁_le : v₁_lo ≤ v₁_hi := by dsimp [v₁_lo, v₁_hi]; linarith
  have hs_v₁ (t : ℝ) (ht : t ∈ s) : q_hi - t ∈ Icc v₁_lo v₁_hi := by
    have hmin1 := min_le_left (t₀ - q_lo) (q_hi - t₀)
    have hmin2 := min_le_right (t₀ - q_lo) (q_hi - t₀)
    dsimp [s, δ] at ht
    exact ⟨by dsimp [v₁_lo]; linarith [ht.2], by dsimp [v₁_hi]; linarith [ht.1]⟩
  have hs_v₂ (t : ℝ) (ht : t ∈ s) : t - q_lo ∈ Icc v₂_lo v₂_hi := by
    have hmin1 := min_le_left (t₀ - q_lo) (q_hi - t₀)
    have hmin2 := min_le_right (t₀ - q_lo) (q_hi - t₀)
    dsimp [s, δ] at ht
    exact ⟨by dsimp [v₂_lo]; linarith [ht.1], by dsimp [v₂_hi]; linarith [ht.2]⟩
  obtain ⟨M_v, hM_v, hbd_v⟩ := exists_bound_gaussConvWv hf_cont hf_lip hf'_m hf'_bd hf_deriv
    hc₁ hv₁_lo hv₁_le
  obtain ⟨M_xx, _, hbd_xx⟩ := exists_bound_gaussConvWxx hf_cont hf_lip hf'_m hf'_bd hf_deriv
    hc₁ hv₁_lo hv₁_le
  let B₀ : ℝ := |gaussConvW f c₁ v₁_lo x| + M_v * (v₁_hi - v₁_lo)
  have hB₀_bd (t : ℝ) (ht : t ∈ s) : |gaussConvW f c₁ (q_hi - t) x| ≤ B₀ := by
    have hv₁ := hs_v₁ t ht
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u ↦ gaussConvW f c₁ u x)
      (f' := fun u ↦ gaussConvWv f c₁ u x)
      (fun u (hu : u ∈ Icc v₁_lo v₁_hi) ↦ (hasDerivAt_gaussConvW_v hf_cont hf_lip hc₁
        (lt_of_lt_of_le hv₁_lo hu.1) x).hasDerivWithinAt)
      (fun u hu ↦ by rw [Real.norm_eq_abs]; exact hbd_v x u hu)
      (convex_Icc v₁_lo v₁_hi) (Set.left_mem_Icc.mpr hv₁_le) hv₁
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hdiff : |q_hi - t - v₁_lo| ≤ v₁_hi - v₁_lo := by
      rw [abs_of_nonneg (sub_nonneg.mpr hv₁.1)]; linarith [hv₁.2]
    calc |gaussConvW f c₁ (q_hi - t) x|
        = |gaussConvW f c₁ v₁_lo x + (gaussConvW f c₁ (q_hi - t) x - gaussConvW f c₁ v₁_lo x)| :=
          by ring_nf
      _ ≤ |gaussConvW f c₁ v₁_lo x| +
            |gaussConvW f c₁ (q_hi - t) x - gaussConvW f c₁ v₁_lo x| := abs_add_le _ _
      _ ≤ |gaussConvW f c₁ v₁_lo x| + M_v * (v₁_hi - v₁_lo) :=
          add_le_add le_rfl (hmv.trans (mul_le_mul_of_nonneg_left hdiff hM_v))
  let F : ℝ → ℝ → ℝ := fun t z ↦
    Real.exp (c₂ * gaussConvW f c₁ (q_hi - t) (x + √(t - q_lo) * z))
  let F' : ℝ → ℝ → ℝ := fun t z ↦
    c₂ * F t z * (-gaussConvWv f c₁ (q_hi - t) (x + √(t - q_lo) * z) +
      gaussConvWx f c₁ (q_hi - t) (x + √(t - q_lo) * z) * (z / (2 * √(t - q_lo))))
  have hF_cont (t : ℝ) (ht₁ : 0 < q_hi - t) : Continuous (F t) := by
    have hcW : Continuous (gaussConvW f c₁ (q_hi - t)) :=
      continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_gaussConvW_x hf_cont hf_lip hc₁ ht₁ y).continuousAt
    exact Real.continuous_exp.comp (continuous_const.mul (hcW.comp
      (continuous_const.add (continuous_const.mul continuous_id))))
  have hF'_meas (t : ℝ) (ht₁ : 0 < q_hi - t) : AEStronglyMeasurable (F' t) (gaussianReal 0 1) := by
    have hWv : Continuous (fun z : ℝ ↦ gaussConvWv f c₁ (q_hi - t) (x + √(t - q_lo) * z)) :=
      (continuous_gaussConvWv_x hf_cont hf_lip hc₁ ht₁).comp
        (continuous_const.add (continuous_const.mul continuous_id))
    have hWx : Continuous (fun z : ℝ ↦ gaussConvWx f c₁ (q_hi - t) (x + √(t - q_lo) * z)) :=
      (continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_gaussConvWx_x hf_cont hf_lip hc₁ ht₁ y).continuousAt).comp
        (continuous_const.add (continuous_const.mul continuous_id))
    exact ((continuous_const.mul (hF_cont t ht₁)).mul
      ((hWv.neg).add (hWx.mul (continuous_id.div_const _)))).aestronglyMeasurable
  have hF_int (t : ℝ) (ht₁ : 0 < q_hi - t) : Integrable (F t) (gaussianReal 0 1) := by
    refine ((integrable_exp_mul_abs_gaussianReal (c₂ * √(t - q_lo))).const_mul
      (Real.exp (c₂ * |gaussConvW f c₁ (q_hi - t) x|))).mono'
      (hF_cont t ht₁).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := abs_gaussConvW_sub_le hf_cont hf_lip hc₁ ht₁ (x + √(t - q_lo) * z) x
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
    nlinarith [(abs_le.mp h1).2, le_abs_self (gaussConvW f c₁ (q_hi - t) x), hc₂.le]
  let M_fac : ℝ := c₂ * max M_v (2 * √v₂_lo)⁻¹
  have hderivZ := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ)
    (μ := gaussianReal 0 1) hs (F := F) (F' := F')
    (bound := fun z ↦ M_fac * ((1 + |z|) * Real.exp (c₂ * B₀ + (c₂ * √v₂_hi) * |z|)))
    ?_ ?_ ?_ ?_ ?_ ?_).2
  · have hZ_pos : 0 < Z t₀ := by
      have hv₁₀ : 0 < q_hi - t₀ := sub_pos.mpr ht₀_hi
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun z ↦ (Real.exp_pos _).le)
          (hF_int t₀ hv₁₀),
        show Function.support (F t₀) = Set.univ from by
          ext z; simp only [Set.mem_univ, iff_true, Function.mem_support]; exact Real.exp_ne_zero _,
        measure_univ]
      exact zero_lt_one
    have hW := (hderivZ.log hZ_pos.ne').const_mul c₂⁻¹
    refine hW.congr_deriv ?_
    let v₁₀ := q_hi - t₀
    let a := √(t₀ - q_lo)
    have hv₁₀_mem : v₁₀ ∈ Icc v₁_lo v₁_hi := hs_v₁ t₀ ⟨by linarith, by linarith⟩
    have hv₁₀ : 0 < v₁₀ := lt_of_lt_of_le hv₁_lo hv₁₀_mem.1
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr ht₀_lo)
    let g : ℝ → ℝ := fun z ↦
      Real.exp (c₂ * gaussConvW f c₁ v₁₀ (x + a * z)) * gaussConvWx f c₁ v₁₀ (x + a * z)
    have hg_diff : Differentiable ℝ g := fun z ↦ by
      have hlin : HasDerivAt (fun w : ℝ ↦ x + a * w) a z :=
        (((hasDerivAt_id' z).const_mul a).const_add x).congr_deriv (mul_one a)
      have hW_d := (hasDerivAt_gaussConvW_x hf_cont hf_lip hc₁ hv₁₀ (x + a * z)).comp z hlin
      have hWx_d := (hasDerivAt_gaussConvWx_x hf_cont hf_lip hc₁ hv₁₀ (x + a * z)).comp z hlin
      exact ((hW_d.const_mul c₂).exp.mul hWx_d).differentiableAt
    have hg_deriv (z : ℝ) : deriv g z =
        a * F t₀ z * (c₂ * (gaussConvWx f c₁ v₁₀ (x + a * z)) ^ 2 +
          gaussConvWxx f c₁ v₁₀ (x + a * z)) := by
      have hlin : HasDerivAt (fun w : ℝ ↦ x + a * w) a z :=
        (((hasDerivAt_id' z).const_mul a).const_add x).congr_deriv (mul_one a)
      have hW_d := (hasDerivAt_gaussConvW_x hf_cont hf_lip hc₁ hv₁₀ (x + a * z)).comp z hlin
      have hWx_d := (hasDerivAt_gaussConvWx_x hf_cont hf_lip hc₁ hv₁₀ (x + a * z)).comp z hlin
      exact ((hW_d.const_mul c₂).exp.mul hWx_d).deriv.trans
        (by dsimp only [F, v₁₀, a, Function.comp_apply]; ring)
    have hF_bd (z : ℝ) : F t₀ z ≤ Real.exp (c₂ * |gaussConvW f c₁ v₁₀ x|) *
        Real.exp ((c₂ * a) * |z|) := by
      dsimp only [F]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h1 := abs_gaussConvW_sub_le hf_cont hf_lip hc₁ hv₁₀ (x + a * z) x
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ha_pos.le] at h1
      nlinarith [(abs_le.mp h1).2, le_abs_self (gaussConvW f c₁ v₁₀ x), hc₂.le]
    have hzg_int : Integrable (fun z ↦ z * g z) (gaussianReal 0 1) := by
      refine ((integrable_one_add_abs_exp_gaussianReal (c₂ * |gaussConvW f c₁ v₁₀ x|)
        (c₂ * a))).mono' (continuous_id.mul hg_diff.continuous).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hWx := abs_gaussConvWx_le_one hf_cont hf_lip hf'_m hf'_bd hf_deriv hc₁ hv₁₀ (x + a * z)
      calc |z| * (F t₀ z * |gaussConvWx f c₁ v₁₀ (x + a * z)|)
          ≤ (1 + |z|) * (F t₀ z * 1) := mul_le_mul (by linarith)
              (mul_le_mul_of_nonneg_left hWx (Real.exp_pos _).le) (by positivity) (by positivity)
        _ ≤ (1 + |z|) * Real.exp (c₂ * |gaussConvW f c₁ v₁₀ x| + (c₂ * a) * |z|) := by
            rw [mul_one, Real.exp_add]
            exact mul_le_mul_of_nonneg_left (hF_bd z) (by positivity)
    have hdg_int : Integrable (deriv g) (gaussianReal 0 1) := by
      refine ((integrable_exp_mul_abs_gaussianReal (c₂ * a)).const_mul
        (a * (c₂ + M_xx) * Real.exp (c₂ * |gaussConvW f c₁ v₁₀ x|))).mono'
        (measurable_deriv g).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [hg_deriv z, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ha_pos.le,
        abs_of_pos (Real.exp_pos _)]
      have hWx2 : (gaussConvWx f c₁ v₁₀ (x + a * z)) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        have h1 := abs_gaussConvWx_le_one hf_cont hf_lip hf'_m hf'_bd hf_deriv hc₁ hv₁₀ (x + a * z)
        nlinarith [abs_nonneg (gaussConvWx f c₁ v₁₀ (x + a * z))]
      have hWxx := hbd_xx (x + a * z) v₁₀ hv₁₀_mem
      have hmul2 : c₂ * (gaussConvWx f c₁ v₁₀ (x + a * z)) ^ 2 ≤ c₂ * 1 :=
        mul_le_mul_of_nonneg_left hWx2 hc₂.le
      have hsum : |c₂ * (gaussConvWx f c₁ v₁₀ (x + a * z)) ^ 2 +
          gaussConvWxx f c₁ v₁₀ (x + a * z)| ≤ c₂ + M_xx := by
        calc |c₂ * (gaussConvWx f c₁ v₁₀ (x + a * z)) ^ 2 + gaussConvWxx f c₁ v₁₀ (x + a * z)|
            ≤ |c₂ * (gaussConvWx f c₁ v₁₀ (x + a * z)) ^ 2| +
                |gaussConvWxx f c₁ v₁₀ (x + a * z)| := abs_add_le _ _
          _ = c₂ * (gaussConvWx f c₁ v₁₀ (x + a * z)) ^ 2 +
                |gaussConvWxx f c₁ v₁₀ (x + a * z)| := by
              rw [abs_mul, abs_of_pos hc₂, abs_of_nonneg (sq_nonneg _)]
          _ ≤ c₂ + M_xx := by linarith
      calc a * F t₀ z * |c₂ * (gaussConvWx f c₁ v₁₀ (x + a * z)) ^ 2 +
              gaussConvWxx f c₁ v₁₀ (x + a * z)|
          ≤ a * (Real.exp (c₂ * |gaussConvW f c₁ v₁₀ x|) * Real.exp ((c₂ * a) * |z|)) *
              (c₂ + M_xx) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hF_bd z) ha_pos.le) hsum (abs_nonneg _)
              (by positivity)
        _ = (a * (c₂ + M_xx) * Real.exp (c₂ * |gaussConvW f c₁ v₁₀ x|)) *
              Real.exp ((c₂ * a) * |z|) := by ring
    have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal g hg_diff
      hzg_int hdg_int
    have hFWv_int : Integrable (fun z ↦ F t₀ z * gaussConvWv f c₁ v₁₀ (x + a * z))
        (gaussianReal 0 1) := by
      refine ((integrable_exp_mul_abs_gaussianReal (c₂ * a)).const_mul
        (M_v * Real.exp (c₂ * |gaussConvW f c₁ v₁₀ x|))).mono' ?_ (ae_of_all _ fun z ↦ ?_)
      · have hcWv : Continuous (fun z : ℝ ↦ gaussConvWv f c₁ v₁₀ (x + a * z)) :=
          (continuous_gaussConvWv_x hf_cont hf_lip hc₁ hv₁₀).comp
            (continuous_const.add (continuous_const.mul continuous_id))
        exact ((hF_cont t₀ hv₁₀).mul hcWv).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc F t₀ z * |gaussConvWv f c₁ v₁₀ (x + a * z)|
            ≤ (Real.exp (c₂ * |gaussConvW f c₁ v₁₀ x|) * Real.exp ((c₂ * a) * |z|)) * M_v :=
              mul_le_mul (hF_bd z) (hbd_v (x + a * z) v₁₀ hv₁₀_mem) (abs_nonneg _) (by positivity)
          _ = M_v * Real.exp (c₂ * |gaussConvW f c₁ v₁₀ x|) * Real.exp ((c₂ * a) * |z|) := by ring
    have hFWx_z_int : Integrable (fun z ↦ F t₀ z * gaussConvWx f c₁ v₁₀ (x + a * z) *
        (z / (2 * a))) (gaussianReal 0 1) := by
      rw [show (fun z : ℝ ↦ F t₀ z * gaussConvWx f c₁ v₁₀ (x + a * z) * (z / (2 * a))) =
          fun z ↦ (2 * a)⁻¹ * (z * g z) from funext fun z ↦ by dsimp only [F, g]; ring]
      exact hzg_int.const_mul (2 * a)⁻¹
    have hFWxx_int : Integrable (fun z ↦ F t₀ z * gaussConvWxx f c₁ v₁₀ (x + a * z))
        (gaussianReal 0 1) := by
      have hsub_int : Integrable (fun z : ℝ ↦ F t₀ z * (c₂ * (gaussConvWx f c₁ v₁₀
          (x + a * z)) ^ 2)) (gaussianReal 0 1) := by
        refine ((integrable_exp_mul_abs_gaussianReal (c₂ * a)).const_mul
          (c₂ * Real.exp (c₂ * |gaussConvW f c₁ v₁₀ x|))).mono' ?_ (ae_of_all _ fun z ↦ ?_)
        · have hcWx : Continuous (fun z : ℝ ↦ gaussConvWx f c₁ v₁₀ (x + a * z)) :=
            continuous_iff_continuousAt.mpr fun z ↦
              ((hasDerivAt_gaussConvWx_x hf_cont hf_lip hc₁ hv₁₀ _).continuousAt).comp
                (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
          exact ((hF_cont t₀ hv₁₀).mul (continuous_const.mul (hcWx.pow 2))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hc₂,
            abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have hWx := abs_gaussConvWx_le_one hf_cont hf_lip hf'_m hf'_bd hf_deriv hc₁ hv₁₀
            (x + a * z)
          calc F t₀ z * (c₂ * |gaussConvWx f c₁ v₁₀ (x + a * z)| ^ 2)
              ≤ (Real.exp (c₂ * |gaussConvW f c₁ v₁₀ x|) * Real.exp ((c₂ * a) * |z|)) *
                  (c₂ * 1) := mul_le_mul (hF_bd z) (mul_le_mul_of_nonneg_left
                    (by nlinarith [abs_nonneg (gaussConvWx f c₁ v₁₀ (x + a * z))]) hc₂.le)
                    (by positivity) (by positivity)
            _ = c₂ * Real.exp (c₂ * |gaussConvW f c₁ v₁₀ x|) * Real.exp ((c₂ * a) * |z|) := by ring
      have hderiv_div : (fun z : ℝ ↦ F t₀ z * gaussConvWxx f c₁ v₁₀ (x + a * z)) =
          fun z ↦ a⁻¹ * deriv g z - F t₀ z * (c₂ * (gaussConvWx f c₁ v₁₀ (x + a * z)) ^ 2) := by
        ext z; rw [hg_deriv z]; field_simp [ha_pos.ne']; ring
      rw [hderiv_div]
      exact (hdg_int.const_mul a⁻¹).sub hsub_int
    have hFWx2_int : Integrable (fun z ↦ F t₀ z * (gaussConvWx f c₁ v₁₀ (x + a * z)) ^ 2)
        (gaussianReal 0 1) := by
      refine ((integrable_exp_mul_abs_gaussianReal (c₂ * a)).const_mul
        (Real.exp (c₂ * |gaussConvW f c₁ v₁₀ x|))).mono' ?_ (ae_of_all _ fun z ↦ ?_)
      · have hcWx : Continuous (fun z : ℝ ↦ gaussConvWx f c₁ v₁₀ (x + a * z)) :=
          continuous_iff_continuousAt.mpr fun z ↦
            ((hasDerivAt_gaussConvWx_x hf_cont hf_lip hc₁ hv₁₀ _).continuousAt).comp
              (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
        exact ((hF_cont t₀ hv₁₀).mul (hcWx.pow 2)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have hWx := abs_gaussConvWx_le_one hf_cont hf_lip hf'_m hf'_bd hf_deriv hc₁ hv₁₀
          (x + a * z)
        calc F t₀ z * |gaussConvWx f c₁ v₁₀ (x + a * z)| ^ 2
            ≤ (Real.exp (c₂ * |gaussConvW f c₁ v₁₀ x|) * Real.exp ((c₂ * a) * |z|)) * 1 :=
              mul_le_mul (hF_bd z) (by nlinarith [abs_nonneg (gaussConvWx f c₁ v₁₀ (x + a * z))])
                (sq_nonneg _) (by positivity)
          _ = Real.exp (c₂ * |gaussConvW f c₁ v₁₀ x|) * Real.exp ((c₂ * a) * |z|) := by ring
    have hFWv_neg_int : Integrable
        (fun z : ℝ ↦ -(F t₀ z * gaussConvWv f c₁ v₁₀ (x + a * z))) (gaussianReal 0 1) :=
      hFWv_int.neg
    have hF'_eq : ∫ z : ℝ, F' t₀ z ∂(gaussianReal 0 1) =
        c₂ * (-∫ z : ℝ, F t₀ z * gaussConvWv f c₁ v₁₀ (x + a * z) ∂(gaussianReal 0 1) +
          ∫ z : ℝ, F t₀ z * gaussConvWx f c₁ v₁₀ (x + a * z) * (z / (2 * a))
            ∂(gaussianReal 0 1)) := by
      rw [show (fun z ↦ F' t₀ z) = fun z ↦ c₂ * (-(F t₀ z * gaussConvWv f c₁ v₁₀ (x + a * z)) +
          F t₀ z * gaussConvWx f c₁ v₁₀ (x + a * z) * (z / (2 * a))) from funext fun z ↦ by
            dsimp only [F', v₁₀, a]; ring,
        integral_const_mul, integral_add hFWv_neg_int hFWx_z_int, integral_neg]
    have h2_ibp : ∫ z : ℝ, F t₀ z * gaussConvWx f c₁ v₁₀ (x + a * z) * (z / (2 * a))
          ∂(gaussianReal 0 1) =
        (1 / 2 : ℝ) * ∫ z : ℝ, F t₀ z * gaussConvWxx f c₁ v₁₀ (x + a * z) ∂(gaussianReal 0 1) +
          (c₂ / 2) * ∫ z : ℝ, F t₀ z * (gaussConvWx f c₁ v₁₀ (x + a * z)) ^ 2
            ∂(gaussianReal 0 1) := by
      have hl : (fun z : ℝ ↦ F t₀ z * gaussConvWx f c₁ v₁₀ (x + a * z) * (z / (2 * a))) =
          fun z ↦ (2 * a)⁻¹ * (z * g z) := by ext z; dsimp only [F, g]; ring
      have hr : ∫ z : ℝ, deriv g z ∂(gaussianReal 0 1) =
          a * (c₂ * ∫ z : ℝ, F t₀ z * (gaussConvWx f c₁ v₁₀ (x + a * z)) ^ 2 ∂(gaussianReal 0 1) +
            ∫ z : ℝ, F t₀ z * gaussConvWxx f c₁ v₁₀ (x + a * z) ∂(gaussianReal 0 1)) := by
        rw [show (fun z ↦ deriv g z) = fun z ↦ a * (c₂ * (F t₀ z *
            (gaussConvWx f c₁ v₁₀ (x + a * z)) ^ 2) + F t₀ z * gaussConvWxx f c₁ v₁₀ (x + a * z))
            from funext fun z ↦ by rw [hg_deriv z]; ring,
          integral_const_mul, integral_add (hFWx2_int.const_mul c₂) hFWxx_int, integral_const_mul]
      rw [hl, integral_const_mul, hibp, hr]
      field_simp [ha_pos.ne']; ring
    have htot : ∫ z : ℝ, F' t₀ z ∂(gaussianReal 0 1) =
        c₂ * ((c₂ - c₁) / 2) *
          ∫ z : ℝ, F t₀ z * (gaussConvWx f c₁ v₁₀ (x + a * z)) ^ 2 ∂(gaussianReal 0 1) := by
      rw [hF'_eq, h2_ibp]
      have hc_comb : -∫ z : ℝ, F t₀ z * gaussConvWv f c₁ v₁₀ (x + a * z) ∂(gaussianReal 0 1) +
          ((1 / 2 : ℝ) * ∫ z : ℝ, F t₀ z * gaussConvWxx f c₁ v₁₀ (x + a * z)
            ∂(gaussianReal 0 1) +
            (c₂ / 2) * ∫ z : ℝ, F t₀ z * (gaussConvWx f c₁ v₁₀ (x + a * z)) ^ 2
              ∂(gaussianReal 0 1)) =
          ((c₂ - c₁) / 2) * ∫ z : ℝ, F t₀ z * (gaussConvWx f c₁ v₁₀ (x + a * z)) ^ 2
            ∂(gaussianReal 0 1) := by
        have hstep1 : -∫ z : ℝ, F t₀ z * gaussConvWv f c₁ v₁₀ (x + a * z) ∂(gaussianReal 0 1) +
            (1 / 2 : ℝ) * ∫ z : ℝ, F t₀ z * gaussConvWxx f c₁ v₁₀ (x + a * z)
              ∂(gaussianReal 0 1) =
            -(c₁ / 2) * ∫ z : ℝ, F t₀ z * (gaussConvWx f c₁ v₁₀ (x + a * z)) ^ 2
              ∂(gaussianReal 0 1) := by
          rw [← integral_const_mul, ← integral_neg, ← integral_const_mul,
            ← integral_add hFWv_neg_int (hFWxx_int.const_mul (1 / 2 : ℝ))]
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only; rw [gaussConvWv_eq f c₁ v₁₀ (x + a * z) hc₁.ne']; ring
        linarith
      rw [hc_comb]; ring
    change c₂⁻¹ * ((∫ z : ℝ, F' t₀ z ∂(gaussianReal 0 1)) / Z t₀) = _
    rw [htot, show (∫ z : ℝ, (F t₀ z / Z t₀) * (gaussConvWx f c₁ v₁₀ (x + a * z)) ^ 2
        ∂(gaussianReal 0 1)) =
        (∫ z : ℝ, F t₀ z * (gaussConvWx f c₁ v₁₀ (x + a * z)) ^ 2 ∂(gaussianReal 0 1)) /
          Z t₀ from by
      rw [← integral_div]; refine integral_congr_ae (ae_of_all _ fun z ↦ by ring)]
    field_simp [hc₂.ne', hZ_pos.ne']
  · filter_upwards [hs] with t ht
    exact (hF_cont t (lt_of_lt_of_le hv₁_lo (hs_v₁ t ht).1)).aestronglyMeasurable
  · exact hF_int t₀ (sub_pos.mpr ht₀_hi)
  · exact hF'_meas t₀ (sub_pos.mpr ht₀_hi)
  · refine ae_of_all _ fun z t ht ↦ ?_
    have hv₁ := hs_v₁ t ht; have hv₂ := hs_v₂ t ht
    have hv₁_pos : 0 < q_hi - t := lt_of_lt_of_le hv₁_lo hv₁.1
    have hv₂_pos : 0 < t - q_lo := lt_of_lt_of_le hv₂_lo hv₂.1
    have hF_bd : F t z ≤ Real.exp (c₂ * B₀ + (c₂ * √v₂_hi) * |z|) := by
      dsimp only [F]; refine Real.exp_le_exp.mpr ?_
      have h1 := abs_gaussConvW_sub_le hf_cont hf_lip hc₁ hv₁_pos (x + √(t - q_lo) * z) x
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
      have h1' : gaussConvW f c₁ (q_hi - t) (x + √(t - q_lo) * z) - gaussConvW f c₁ (q_hi - t) x ≤
          √v₂_hi * |z| :=
        (abs_le.mp h1).2.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hv₂.2) (abs_nonneg _))
      have h2 := hB₀_bd t ht
      nlinarith [h1', (abs_le.mp h2).2, hc₂.le]
    have hWv := hbd_v (x + √(t - q_lo) * z) (q_hi - t) hv₁
    have hWx := abs_gaussConvWx_le_one hf_cont hf_lip hf'_m hf'_bd hf_deriv hc₁ hv₁_pos
      (x + √(t - q_lo) * z)
    have hder_bd : |-gaussConvWv f c₁ (q_hi - t) (x + √(t - q_lo) * z) +
        gaussConvWx f c₁ (q_hi - t) (x + √(t - q_lo) * z) * (z / (2 * √(t - q_lo)))| ≤
        max M_v (2 * √v₂_lo)⁻¹ * (1 + |z|) := by
      have h1 : |gaussConvWx f c₁ (q_hi - t) (x + √(t - q_lo) * z) *
          (z / (2 * √(t - q_lo)))| ≤ (2 * √v₂_lo)⁻¹ * |z| := by
        rw [abs_mul, abs_div, abs_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr hv₂_pos)),
          div_eq_inv_mul]
        calc |gaussConvWx f c₁ (q_hi - t) (x + √(t - q_lo) * z)| * ((2 * √(t - q_lo))⁻¹ * |z|)
            ≤ 1 * ((2 * √v₂_lo)⁻¹ * |z|) := mul_le_mul hWx (mul_le_mul_of_nonneg_right
                (inv_anti₀ (mul_pos two_pos (Real.sqrt_pos.mpr hv₂_lo))
                  (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv₂.1) two_pos.le))
                (abs_nonneg _)) (by positivity) zero_le_one
          _ = (2 * √v₂_lo)⁻¹ * |z| := one_mul _
      calc |-gaussConvWv f c₁ (q_hi - t) (x + √(t - q_lo) * z) +
              gaussConvWx f c₁ (q_hi - t) (x + √(t - q_lo) * z) * (z / (2 * √(t - q_lo)))|
          ≤ M_v + (2 * √v₂_lo)⁻¹ * |z| :=
            (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add hWv h1)
        _ ≤ max M_v (2 * √v₂_lo)⁻¹ * 1 + max M_v (2 * √v₂_lo)⁻¹ * |z| :=
            add_le_add (by rw [mul_one]; exact le_max_left _ _)
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
        _ = max M_v (2 * √v₂_lo)⁻¹ * (1 + |z|) := by ring
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hc₂, abs_of_pos (Real.exp_pos _)]
    calc c₂ * F t z * |-gaussConvWv f c₁ (q_hi - t) (x + √(t - q_lo) * z) +
            gaussConvWx f c₁ (q_hi - t) (x + √(t - q_lo) * z) * (z / (2 * √(t - q_lo)))|
        ≤ c₂ * Real.exp (c₂ * B₀ + (c₂ * √v₂_hi) * |z|) *
            (max M_v (2 * √v₂_lo)⁻¹ * (1 + |z|)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hF_bd hc₂.le) hder_bd (abs_nonneg _)
            (by positivity)
      _ = M_fac * ((1 + |z|) * Real.exp (c₂ * B₀ + (c₂ * √v₂_hi) * |z|)) := by
          dsimp only [M_fac]; ring
  · exact (integrable_one_add_abs_exp_gaussianReal (c₂ * B₀) (c₂ * √v₂_hi)).const_mul M_fac
  · refine ae_of_all _ fun z t ht ↦ ?_
    have hv₁_loc : ∀ᶠ u in 𝓝 t, 0 < q_hi - u :=
      (continuous_const.sub continuous_id).continuousAt.eventually (Ioi_mem_nhds
        (lt_of_lt_of_le hv₁_lo (hs_v₁ t ht).1))
    have hv_d : HasDerivAt (fun u : ℝ ↦ q_hi - u) (-1) t :=
      (hasDerivAt_id t).const_sub q_hi
    have hw_d : HasDerivAt (fun u : ℝ ↦ x + √(u - q_lo) * z) (z / (2 * √(t - q_lo))) t := by
      have h1 := (Real.hasDerivAt_sqrt (lt_of_lt_of_le hv₂_lo (hs_v₂ t ht).1).ne').comp t
        ((hasDerivAt_id t).sub_const q_lo)
      refine ((h1.mul_const z).const_add x).congr_deriv ?_
      ring
    have hW := hasDerivAt_gaussConvW_comp hf_cont hf_lip hc₁ hv_d hw_d hv₁_loc
    exact ((hW.const_mul c₂).exp).congr_deriv (by dsimp only [F', F]; ring)

lemma hasDerivAt_parisiLogMoment_uniform_t {U U' : ℝ → ℝ → ℝ} {c_out a h t₀ : ℝ}
    {s : Set ℝ} (hs : s ∈ 𝓝 t₀) (hc : 0 < c_out) {M B₀ : ℝ} (_hM : 0 ≤ M)
    (hU_cont : ∀ t ∈ s, Continuous (U t))
    (hU_lip : ∀ t ∈ s, ∀ y, |U t y - U t 0| ≤ |y|)
    (hU_bd : ∀ t ∈ s, |U t 0| ≤ B₀)
    (hU'_meas : ∀ t ∈ s, Measurable (U' t))
    (hU'_bd : ∀ t ∈ s, ∀ y, |U' t y| ≤ M)
    (hU_deriv : ∀ y, ∀ t ∈ s, HasDerivAt (fun u ↦ U u y) (U' t y) t) :
    let Z : ℝ → ℝ := fun t ↦ ∫ z : ℝ, Real.exp (c_out * U t (h + a * z)) ∂(gaussianReal 0 1)
    let D := (Z t₀)⁻¹ * ∫ z : ℝ, Real.exp (c_out * U t₀ (h + a * z)) * U' t₀ (h + a * z)
      ∂(gaussianReal 0 1)
    HasDerivAt (fun t ↦ parisiLogMoment (gaussianReal 0 1) c_out (fun z ↦ U t (h + a * z)))
      D t₀ ∧ |D| ≤ M := by
  intro Z D
  have ht₀ : t₀ ∈ s := mem_of_mem_nhds hs
  have hU_int (t : ℝ) (ht : t ∈ s) :
      Integrable (fun z : ℝ ↦ Real.exp (c_out * U t (h + a * z))) (gaussianReal 0 1) := by
    refine ((integrable_exp_mul_abs_gaussianReal (c_out * |a|)).const_mul
      (Real.exp (c_out * (B₀ + |h|)))).mono'
      (Real.continuous_exp.comp (continuous_const.mul ((hU_cont t ht).comp
        (continuous_const.add (continuous_const.mul continuous_id))))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := hU_lip t ht (h + a * z)
    have h2 := hU_bd t ht
    have htri : |h + a * z| ≤ |h| + |a| * |z| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
    nlinarith [(abs_le.mp h1).2, (abs_le.mp h2).2, hc.le]
  have hZ_pos : 0 < Z t₀ := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun z ↦ (Real.exp_pos _).le)
        (hU_int t₀ ht₀),
      show Function.support (fun z : ℝ ↦ Real.exp (c_out * U t₀ (h + a * z))) = Set.univ from by
        ext z; simp [(Real.exp_pos _).ne'], measure_univ]
    exact zero_lt_one
  have hderivZ := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ)
    (μ := gaussianReal 0 1) hs
    (F := fun t z ↦ Real.exp (c_out * U t (h + a * z)))
    (F' := fun t z ↦ c_out * Real.exp (c_out * U t (h + a * z)) * U' t (h + a * z))
    (bound := fun z ↦ (c_out * M * Real.exp (c_out * (B₀ + |h|))) *
      Real.exp ((c_out * |a|) * |z|))
    ?_ (hU_int t₀ ht₀) ?_ ?_ ?_ ?_).2
  · have hW : HasDerivAt
        (fun t ↦ parisiLogMoment (gaussianReal 0 1) c_out (fun z ↦ U t (h + a * z))) D t₀ := by
      refine ((hderivZ.log hZ_pos.ne').const_mul c_out⁻¹).congr_deriv ?_
      rw [show (fun z : ℝ ↦ c_out * Real.exp (c_out * U t₀ (h + a * z)) * U' t₀ (h + a * z)) =
          fun z ↦ c_out * (Real.exp (c_out * U t₀ (h + a * z)) * U' t₀ (h + a * z)) from
          funext fun _ ↦ mul_assoc _ _ _,
        integral_const_mul]
      dsimp only [D, Z]; field_simp [hc.ne', hZ_pos.ne']
    refine ⟨hW, ?_⟩
    have hnum_int : Integrable (fun z : ℝ ↦ Real.exp (c_out * U t₀ (h + a * z)) *
        U' t₀ (h + a * z)) (gaussianReal 0 1) := by
      refine ((hU_int t₀ ht₀).const_mul M).mono'
        ((Real.continuous_exp.measurable.comp (measurable_const.mul
          ((hU_cont t₀ ht₀).measurable.comp (by fun_prop)))).mul
          ((hU'_meas t₀ ht₀).comp (by fun_prop))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hU'_bd t₀ ht₀ _) (Real.exp_pos _).le
    have hnorm := norm_integral_le_integral_norm
      (fun z : ℝ ↦ Real.exp (c_out * U t₀ (h + a * z)) * U' t₀ (h + a * z))
      (μ := gaussianReal 0 1)
    rw [Real.norm_eq_abs] at hnorm
    have hle_int : ∫ z : ℝ, ‖Real.exp (c_out * U t₀ (h + a * z)) * U' t₀ (h + a * z)‖
        ∂(gaussianReal 0 1) ≤ M * Z t₀ := by
      calc ∫ z : ℝ, ‖Real.exp (c_out * U t₀ (h + a * z)) * U' t₀ (h + a * z)‖
            ∂(gaussianReal 0 1)
          ≤ ∫ z : ℝ, M * Real.exp (c_out * U t₀ (h + a * z)) ∂(gaussianReal 0 1) := by
            refine integral_mono hnum_int.norm ((hU_int t₀ ht₀).const_mul M) fun z ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
            exact mul_le_mul_of_nonneg_left (hU'_bd t₀ ht₀ _) (Real.exp_pos _).le
        _ = M * Z t₀ := integral_const_mul _ _
    dsimp only [D]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hZ_pos)]
    calc (Z t₀)⁻¹ * |∫ z : ℝ, Real.exp (c_out * U t₀ (h + a * z)) * U' t₀ (h + a * z)
            ∂(gaussianReal 0 1)|
        ≤ (Z t₀)⁻¹ * (M * Z t₀) := mul_le_mul_of_nonneg_left (hnorm.trans hle_int)
            (inv_nonneg.mpr hZ_pos.le)
      _ = M := by field_simp [hZ_pos.ne']
  · filter_upwards [hs] with t ht
    exact (Real.continuous_exp.comp (continuous_const.mul ((hU_cont t ht).comp
      (continuous_const.add (continuous_const.mul continuous_id))))).aestronglyMeasurable
  · exact ((Real.continuous_exp.measurable.comp (measurable_const.mul
      ((hU_cont t₀ ht₀).measurable.comp (by fun_prop)))).const_mul _ |>.mul
      ((hU'_meas t₀ ht₀).comp (by fun_prop))).aestronglyMeasurable
  · refine ae_of_all _ fun z t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hc, abs_of_pos (Real.exp_pos _)]
    have hexp_bd : Real.exp (c_out * U t (h + a * z)) ≤
        Real.exp (c_out * (B₀ + |h|)) * Real.exp ((c_out * |a|) * |z|) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h1 := hU_lip t ht (h + a * z)
      have h2 := hU_bd t ht
      have htri : |h + a * z| ≤ |h| + |a| * |z| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
      nlinarith [(abs_le.mp h1).2, (abs_le.mp h2).2, hc.le]
    calc c_out * Real.exp (c_out * U t (h + a * z)) * |U' t (h + a * z)|
        ≤ c_out * (Real.exp (c_out * (B₀ + |h|)) * Real.exp ((c_out * |a|) * |z|)) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_bd hc.le) (hU'_bd t ht _) (abs_nonneg _)
            (by positivity)
      _ = (c_out * M * Real.exp (c_out * (B₀ + |h|))) * Real.exp ((c_out * |a|) * |z|) := by ring
  · exact (integrable_exp_mul_abs_gaussianReal (c_out * |a|)).const_mul _
  · refine ae_of_all _ fun z t ht ↦ ?_
    exact (((hU_deriv (h + a * z) t ht).const_mul c_out).exp).congr_deriv (by ring)

lemma update_castSucc_of_castSucc {d : ℕ} (v : Fin (d + 3) → ℝ) (i : Fin (d + 2)) (t : ℝ) :
    (fun k : Fin (d + 2) ↦ Function.update v i.castSucc t k.castSucc) =
      Function.update (fun k : Fin (d + 2) ↦ v k.castSucc) i t := by
  ext k
  by_cases hk : k = i
  · subst hk; simp [Function.update_self]
  · rw [Function.update_of_ne hk, Function.update_of_ne (Fin.castSucc_injective (d + 2) |>.ne hk)]

lemma update_castSucc_eq_self {d : ℕ} (v : Fin (d + 3) → ℝ) (t : ℝ)
    {idx : Fin (d + 3)} (hidx : idx = Fin.last (d + 2)) :
    (fun k : Fin (d + 2) ↦ Function.update v idx t k.castSucc) = fun k ↦ v k.castSucc := by
  ext k; rw [Function.update_of_ne (by subst hidx; exact (Fin.castSucc_lt_last k).ne)]

end Papers.arxiv_2312_00071
