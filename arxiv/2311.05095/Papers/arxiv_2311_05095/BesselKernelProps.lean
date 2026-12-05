module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Fischbacher, Fritz Gesztesy,
   Roger Nichols, "A Bessel Analog of the Riesz Composition Formula", arXiv:2311.05095,
   https://arxiv.org/abs/2311.05095. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05095.BesselKernel
public import Papers.arxiv_2311_05095.BesselKernelAsymptotics
public import Papers.arxiv_2311_05095.RieszPotential

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Integrability, Monotonicity, Riesz Domination, and Sectorial Limits of the Bessel Kernel

This module formalizes the $L^1$ and $L^q$ membership properties and Lemma 2.2 of Christoph
Fischbacher, Fritz Gesztesy, and Roger Nichols, *"A Bessel Analog of the Riesz Composition
Formula"* (`arXiv:2311.05095v1`, `main.tex`).

## Main declarations

* **$L^1$ and $L^q$ membership**: `integrable_besselPotentialKernel`, `memLp_helmholtzSymbol`, and
  `memLp_besselPotentialKernel_of_conj`.
* **Positivity and monotonicity**: `besselPotentialKernel_ofReal_im_eq_zero`,
  `besselPotentialKernel_ofReal_re_pos`, `besselPotentialKernel_ofReal_re_strictAnti`,
  `strictAntiOn_re_besselPotentialKernel_ofReal`, and
  `norm_besselPotentialKernel_ofReal_strictAnti`.
* **Pointwise Riesz domination**: `norm_besselPotentialKernel_lt_sharp`,
  `norm_besselPotentialKernel_lt`, `norm_besselPotentialKernel_ofReal_lt_riesz`,
  `re_besselPotentialKernel_ofReal_lt_riesz`, `rieszPotentialKernel_ofReal_eq`, and
  `re_besselPotentialKernel_ofReal_lt_rieszPotentialKernel`.
* **Sectorial limit to the Riesz kernel**: `sectorLeft`, `sectorLeft_def`, `mem_sectorLeft_iff`,
  `mem_sectorLeft_iff_re_le`, `sectorLeft_eq_setOf_re_le`, `sectorLeft_subset_re_neg`,
  `neg_ofReal_mem_sectorLeft`, `tendsto_besselPotentialKernel_nhds_zero_re_neg`,
  `tendsto_besselPotentialKernel_nhds_zero_sectorLeft`,
  `tendsto_besselPotentialKernel_nhds_zero_re_neg_rieszPotentialKernel`, and
  `tendsto_besselPotentialKernel_nhds_zero_sectorLeft_rieszPotentialKernel`.

## Source correspondence

All references are to `main.tex` (`arXiv:2311.05095v1`):

* Equations `(2.21)`–`(2.22)` (lines 607–618): `integrable_besselPotentialKernel`,
  `memLp_helmholtzSymbol`, `memLp_besselPotentialKernel_of_conj`.
* Lemma 2.2 (eqs. `(2.25)`–`(2.31)`, lines 641–703):
  - Item `(i)`: `besselPotentialKernel_ofReal_*`, `strictAntiOn_re_besselPotentialKernel_ofReal`,
    `norm_besselPotentialKernel_ofReal_strictAnti`.
  - Item `(ii)`: `norm_besselPotentialKernel_lt_sharp` (sharp `π^{-n/2}` constant),
    `norm_besselPotentialKernel_lt` (printed `(2.25)` bound `2^{n/2}`),
    `re_besselPotentialKernel_ofReal_lt_riesz`,
    `re_besselPotentialKernel_ofReal_lt_rieszPotentialKernel`.
  - Item `(iii)`: `sectorLeft*`, `tendsto_besselPotentialKernel_nhds_zero_*`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2311_05095

/-! ### Shared helpers -/

private lemma ofReal_mul_cpow_pos {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) (s : ℂ) :
    ((r : ℂ) * w) ^ s = (r : ℂ) ^ s * w ^ s := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hrC hw), Complex.cpow_def_of_ne_zero hrC,
    Complex.cpow_def_of_ne_zero hw, mul_comm (r : ℂ) w, Complex.log_mul_ofReal r hr w hw,
    ← Complex.ofReal_log hr.le, add_mul, Complex.exp_add, mul_comm]

private lemma sub_mem_slitPlane_ofReal {ξ_sq : ℝ} (hξ : 0 ≤ ξ_sq) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    ((ξ_sq : ℂ) - z) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    have hre : z.re < 0 := by
      by_contra! hle; exact hz ⟨z.re, hle, Complex.ext rfl him.symm⟩
    simp only [Complex.sub_re, Complex.ofReal_re]; linarith
  · right; simp [him]

private lemma nontrivial_euclideanSpace_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h⟩⟩

private lemma integrableOn_exp_neg_mul_rpow_Ioi_props {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-b * u) * u ^ (a - 1)) (Ioi 0) := by
  have hcomp : IntegrableOn (fun u : ℝ ↦ Real.exp (-(b * u)) * (b * u) ^ (a - 1)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (f := fun v : ℝ ↦ Real.exp (-v) * v ^ (a - 1))
      (c := 0) hb).mpr (by simpa using Real.GammaIntegral_convergent ha)
  refine IntegrableOn.congr_fun (hcomp.const_mul (b ^ (-(a - 1)))) (fun u hu ↦ ?_) measurableSet_Ioi
  rw [Real.mul_rpow hb.le (mem_Ioi.mp hu).le, neg_mul]
  have hbr : b ^ (-(a - 1)) * b ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
  linear_combination Real.exp (-(b * u)) * u ^ (a - 1) * hbr

private lemma integrableOn_exp_neg_div_mul_exp_neg_mul_rpow {lam b : ℝ} (hlam : 0 < lam)
    (hb : 0 < b) (μ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam / t) * Real.exp (-b * t) * t ^ μ) (Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-lam / t) * Real.exp (-b * t) * t ^ μ)
      (Ioi 0) := fun t (ht : 0 < t) ↦
    (((Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div continuousAt_id ht.ne')).mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id))).mul
      (continuousAt_id.rpow continuousAt_const (Or.inl ht.ne'))).continuousWithinAt
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · let m : ℕ := Nat.ceil (max 0 (-μ)) + 1
    have hm_ge : 0 ≤ μ + (m : ℝ) := by
      have hc : -μ ≤ (Nat.ceil (max 0 (-μ)) : ℝ) :=
        (le_max_right 0 (-μ)).trans (Nat.le_ceil _)
      dsimp only [m]; push_cast; linarith
    let C₁ : ℝ := (m.factorial : ℝ) / lam ^ m
    refine (integrableOn_const (C := C₁) (hs := measure_Ioc_lt_top.ne)).mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hexp1 : Real.exp (-lam / t) ≤ C₁ * t ^ m := by
      have hpow := Real.pow_div_factorial_le_exp (lam / t) (div_pos hlam ht0).le m
      have hrec := inv_anti₀ (div_pos (pow_pos (div_pos hlam ht0) m) (by positivity)) hpow
      rw [← Real.exp_neg, ← neg_div] at hrec
      refine hrec.trans_eq ?_
      dsimp only [C₁]; rw [div_pow]; field_simp [hlam.ne', ht0.ne']
    have hexp2 : Real.exp (-b * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hnn : 0 ≤ Real.exp (-lam / t) * Real.exp (-b * t) * t ^ μ :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (Real.rpow_nonneg ht0.le _)
    rw [Real.norm_of_nonneg hnn]
    calc Real.exp (-lam / t) * Real.exp (-b * t) * t ^ μ
        ≤ (C₁ * t ^ m) * 1 * t ^ μ :=
          mul_le_mul (mul_le_mul hexp1 hexp2 (Real.exp_pos _).le (by positivity)) le_rfl
            (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = C₁ * t ^ (μ + (m : ℝ)) := by
          rw [mul_one, ← Real.rpow_natCast t m, mul_assoc, ← Real.rpow_add ht0]; ring_nf
      _ ≤ C₁ * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one ht0.le ht1 hm_ge) (by positivity)
      _ = C₁ := mul_one _
  · let k : ℕ := Nat.ceil (max 0 μ) + 1
    have hk_ge : μ ≤ (k : ℝ) := by
      have hc : μ ≤ (Nat.ceil (max 0 μ) : ℝ) := (le_max_right 0 μ).trans (Nat.le_ceil _)
      dsimp only [k]; push_cast; linarith
    let C₂ : ℝ := (k.factorial : ℝ) / (b / 2) ^ k
    have hint_tail : IntegrableOn (fun t : ℝ ↦ C₂ * Real.exp (-(b / 2) * t)) (Ioi 1) :=
      ((integrableOn_exp_neg_mul_rpow_Ioi_props zero_lt_one (half_pos hb)).congr_fun
        (fun t _ ↦ by simp) measurableSet_Ioi).mono_set (Ioi_subset_Ioi zero_le_one) |>.const_mul C₂
    refine hint_tail.mono' ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hexp1 : Real.exp (-lam / t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) ht0.le)
    have ht_pow : t ^ μ ≤ t ^ k := by
      rw [← Real.rpow_natCast t k]
      exact Real.rpow_le_rpow_of_exponent_le ht.le hk_ge
    have hexp2 : Real.exp (-(b / 2) * t) * t ^ k ≤ C₂ := by
      have hpow := Real.pow_div_factorial_le_exp (b / 2 * t) (by positivity) k
      have hrec := inv_anti₀ (div_pos (pow_pos (by positivity : 0 < b / 2 * t) k)
        (by positivity)) hpow
      rw [← Real.exp_neg, inv_div, mul_pow] at hrec
      have h1 : Real.exp (-(b / 2) * t) * t ^ k =
          Real.exp (-(b / 2 * t)) * t ^ k := by ring_nf
      rw [h1]
      calc Real.exp (-(b / 2 * t)) * t ^ k
          ≤ ((k.factorial : ℝ) / ((b / 2) ^ k * t ^ k)) * t ^ k :=
            mul_le_mul_of_nonneg_right hrec (pow_nonneg ht0.le _)
        _ = C₂ := by dsimp only [C₂]; field_simp [(half_pos hb).ne', ht0.ne']
    have hnn : 0 ≤ Real.exp (-lam / t) * Real.exp (-b * t) * t ^ μ :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (Real.rpow_nonneg ht0.le _)
    rw [Real.norm_of_nonneg hnn]
    calc Real.exp (-lam / t) * Real.exp (-b * t) * t ^ μ
        ≤ 1 * Real.exp (-b * t) * t ^ k :=
          mul_le_mul (mul_le_mul hexp1 le_rfl (Real.exp_pos _).le zero_le_one) ht_pow
            (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = Real.exp (-(b / 2) * t) * (Real.exp (-(b / 2) * t) * t ^ k) := by
          rw [one_mul, ← mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-(b / 2) * t) * C₂ :=
          mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos _).le
      _ = C₂ * Real.exp (-(b / 2) * t) := mul_comm _ _

private lemma setIntegral_pos_of_continuousOn_pos {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioi 0))
    (hf_cont : ContinuousOn f (Ioi 0))
    (hf_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < f t) :
    0 < ∫ t in Ioi (0 : ℝ), f t := by
  have hsub : Icc (1 / 2 : ℝ) 2 ⊆ Ioi 0 := fun _ ht ↦ lt_of_lt_of_le (by norm_num) ht.1
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(1 : ℝ), by norm_num⟩ (hf_cont.mono hsub)
  have ht₀_pos : 0 < f t₀ := hf_pos t₀ (hsub ht₀_mem)
  have hIoc_sub : Ioc (1 / 2 : ℝ) 2 ⊆ Ioi 0 := Ioc_subset_Icc_self.trans hsub
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ f t₀) (Ioc (1 / 2 : ℝ) 2) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have h1 : (3 / 2 : ℝ) * f t₀ = ∫ _ in Ioc (1 / 2 : ℝ) 2, f t₀ := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, smul_eq_mul]; norm_num
  have h2 : ∫ _ in Ioc (1 / 2 : ℝ) 2, f t₀ ≤ ∫ t in Ioc (1 / 2 : ℝ) 2, f t :=
    setIntegral_mono_on hconst_int (hf_int.mono_set hIoc_sub) measurableSet_Ioc fun t ht ↦
      ht₀_min (Ioc_subset_Icc_self ht)
  have h3 : ∫ t in Ioc (1 / 2 : ℝ) 2, f t ≤ ∫ t in Ioi (0 : ℝ), f t :=
    setIntegral_mono_set hf_int
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hf_pos t ht).le)
      hIoc_sub.eventuallySubset
  linarith [mul_pos (by norm_num : (0 : ℝ) < 3 / 2) ht₀_pos]

/-! ### 1. $L^1$ and $L^q$ Membership `(2.21)`–`(2.22)` -/

section Integrability

private lemma continuousOn_besselPotentialKernel_compl_zero (n : ℕ) (α z : ℂ)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    ContinuousOn (besselPotentialKernel n α z) ({0}ᶜ) := by
  intro x (hx : x ≠ 0)
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hζ : 0 < ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ)).re := by
    simpa using mul_pos (re_cpow_half_neg_pos hz) hx0
  have hK : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦
      macdonaldK ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖y‖ : ℂ))) x :=
    (analyticAt_macdonaldK_right ((n : ℂ) / 2 - α) hζ).continuousAt.comp
      (f := fun y : EuclideanSpace ℝ (Fin n) ↦ (-z) ^ (1 / 2 : ℂ) * (‖y‖ : ℂ))
      (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt))
  have hpow : ContinuousAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (‖y‖ : ℂ) ^ (α - (n : ℂ) / 2)) x :=
    (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt).cpow
      continuousAt_const (Complex.ofReal_mem_slitPlane.mpr hx0)
  exact ((continuousAt_const.mul hpow).mul hK |>.congr (Eventually.of_forall fun y ↦
    (besselPotentialKernel_def n α z y).symm)).continuousWithinAt

private lemma aestronglyMeasurable_besselPotentialKernel (n : ℕ) (α z : ℂ)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    AEStronglyMeasurable (besselPotentialKernel n α z)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have h1 : Measurable (({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))).indicator
      (besselPotentialKernel n α z)) :=
    (measurable_of_continuousOn_compl_singleton (0 : EuclideanSpace ℝ (Fin n))
      (continuousOn_besselPotentialKernel_compl_zero n α z hz)).indicator isOpen_ne.measurableSet
  have h2 : Measurable (({0} : Set (EuclideanSpace ℝ (Fin n))).indicator
      (besselPotentialKernel n α z)) := by
    rw [show ({0} : Set (EuclideanSpace ℝ (Fin n))).indicator (besselPotentialKernel n α z) =
        ({0} : Set (EuclideanSpace ℝ (Fin n))).indicator (fun _ ↦ besselPotentialKernel n α z 0)
      from by ext y; by_cases hy : y = 0 <;> simp [hy]]
    exact measurable_const.indicator (measurableSet_singleton 0)
  rw [show besselPotentialKernel n α z =
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))).indicator (besselPotentialKernel n α z) +
      ({0} : Set (EuclideanSpace ℝ (Fin n))).indicator (besselPotentialKernel n α z)
    from by ext y; by_cases hy : y = 0 <;> simp [hy]]
  exact (h1.add h2).aestronglyMeasurable

private lemma norm_besselPotentialKernel_large_le {n : ℕ} {α z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin n), 1 ≤ ‖x‖ →
      ‖besselPotentialKernel n α z x‖ ≤ C * ‖x‖ ^ (-((n : ℝ) + 1)) := by
  have hβ : 0 < ((-z) ^ (1 / 2 : ℂ)).re := re_cpow_half_neg_pos hz
  set b : ℝ := ((-z) ^ (1 / 2 : ℂ)).re
  let ν : ℝ := ((n : ℂ) / 2 - α).re
  let A : ℝ := ‖(((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (2 : ℂ) ^ (1 - α) *
    (Complex.Gamma α)⁻¹ * (-z) ^ (((n : ℂ) - 2 * α) / 4)‖
  let m : ℕ := Nat.ceil (max 0 (α.re - (n : ℝ) / 2)) + n + 1
  let B : ℝ := A * Real.sqrt (2 * Real.pi / b) * Real.exp (ν ^ 2 / (2 * b)) *
    ((m.factorial : ℝ) / b ^ m)
  refine ⟨B + 1, by positivity, fun x hx1 ↦ ?_⟩
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans_le hx1
  have hbx : 0 < b * ‖x‖ := mul_pos hβ hx0
  have hsqrt_le : Real.sqrt (2 * Real.pi / (b * ‖x‖)) ≤ Real.sqrt (2 * Real.pi / b) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hβ
      (le_mul_of_one_le_right hβ.le hx1))
  have hexp_le : Real.exp (-(b * ‖x‖) + ν ^ 2 / (2 * (b * ‖x‖))) ≤
      Real.exp (ν ^ 2 / (2 * b)) * Real.exp (-(b * ‖x‖)) := by
    rw [Real.exp_add, mul_comm (Real.exp (-(b * ‖x‖)))]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_left (sq_nonneg ν) (by positivity) (by nlinarith [hβ])))
      (Real.exp_pos _).le
  have hexp_poly : Real.exp (-(b * ‖x‖)) ≤ (m.factorial : ℝ) / b ^ m * ‖x‖ ^ (-(m : ℝ)) := by
    have hinv := inv_anti₀ (div_pos (pow_pos hbx m) (by positivity : (0 : ℝ) < m.factorial))
      (Real.pow_div_factorial_le_exp (b * ‖x‖) hbx.le m)
    rw [← Real.exp_neg] at hinv
    refine hinv.trans_eq ?_
    rw [inv_div, mul_pow, Real.rpow_neg hx0.le, Real.rpow_natCast]
    field_simp [(pow_pos hβ m).ne', (pow_pos hx0 m).ne']
  have hpow_le : ‖x‖ ^ (α.re - (n : ℝ) / 2) * ‖x‖ ^ (-(m : ℝ)) ≤ ‖x‖ ^ (-((n : ℝ) + 1)) := by
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by
      have hc := (le_max_right 0 (α.re - (n : ℝ) / 2)).trans (Nat.le_ceil _)
      dsimp only [m]; push_cast; linarith)
  rw [besselPotentialKernel_def, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
    Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re]
  have hbd_re : Real.besselK ((n : ℂ) / 2 - α).re ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ)).re ≤
      Real.sqrt (2 * Real.pi / (b * ‖x‖)) *
        Real.exp (-(b * ‖x‖) + ν ^ 2 / (2 * (b * ‖x‖))) := by
    simpa [ν, b] using Real.besselK_le_sqrt_two_mul_pi_div_mul_exp ν hbx
  have hK := (norm_macdonaldK_le ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))).trans
    (hbd_re.trans (mul_le_mul hsqrt_le (hexp_le.trans (mul_le_mul_of_nonneg_left hexp_poly
      (Real.exp_pos _).le)) (Real.exp_pos _).le (Real.sqrt_nonneg _)))
  calc A * ‖x‖ ^ (α.re - (n : ℝ) / 2) *
        ‖macdonaldK ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))‖
      ≤ B * (‖x‖ ^ (α.re - (n : ℝ) / 2) * ‖x‖ ^ (-(m : ℝ))) :=
        (mul_le_mul_of_nonneg_left hK (by positivity)).trans_eq (by dsimp [B]; ring)
    _ ≤ (B + 1) * ‖x‖ ^ (-((n : ℝ) + 1)) :=
        (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx0.le _))

private lemma memLp_besselPotentialKernel_of_re {n : ℕ} (hn : 1 ≤ n) {α z : ℂ}
    (hα : 0 < α.re) (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) {r : ℝ} (hr : 1 ≤ r)
    (hcrit : α.re < (n : ℝ) / 2 → -(n : ℝ) < (2 * α.re - (n : ℝ)) * r) :
    MemLp (besselPotentialKernel n α z) (ENNReal.ofReal r)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hm := aestronglyMeasurable_besselPotentialKernel n α z hz
  refine (integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hr_pos).ne'
    ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hr_pos.le, ← integrableOn_univ,
    ← union_compl_self (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1), integrableOn_union]
  constructor
  · have hm_ball : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖besselPotentialKernel n α z x‖ ^ r)
        (volume.restrict (closedBall 0 1)) :=
      (hm.norm.aemeasurable.pow_const r).aestronglyMeasurable.restrict
    have hcont := continuousOn_besselPotentialKernel_compl_zero n α z hz
    have hcompact_bd : ∀ δ : ℝ, 0 < δ → ∃ M > 0, ∀ x : EuclideanSpace ℝ (Fin n),
        δ ≤ ‖x‖ → ‖x‖ ≤ 1 → ‖besselPotentialKernel n α z x‖ ≤ M := fun δ hδ ↦ by
      have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ ball 0 δ) :=
        (isCompact_closedBall 0 1).diff isOpen_ball
      have hsub : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \ ball 0 δ ⊆ ({0}ᶜ) := by
        rintro x ⟨_, hx2⟩ rfl; exact hx2 (mem_ball_self hδ)
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hcont.mono hsub)
      exact ⟨max M 1, by positivity, fun x hxδ hx1 ↦ (hM x ⟨mem_closedBall_zero_iff.mpr hx1,
        by rw [mem_ball_zero_iff]; exact not_lt.mpr hxδ⟩).trans (le_max_left _ _)⟩
    have hball_of_bound : ∀ (e C : ℝ), 0 < C → -(n : ℝ) < e * r →
        (∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → ‖x‖ ≤ 1 →
          ‖besselPotentialKernel n α z x‖ ≤ C * ‖x‖ ^ e) →
        IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖besselPotentialKernel n α z x‖ ^ r) (closedBall 0 1) := by
      intro e C hC hs hbd
      have hs' : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < e * r := by
        rwa [finrank_euclideanSpace_fin]
      refine (((TauCeti.integrableOn_norm_rpow_ball hs' (R := 2)).mono_set
        (closedBall_subset_ball one_lt_two)).const_mul (C ^ r)).mono' hm_ball ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton 0))] with x hx1 hx0
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      calc ‖besselPotentialKernel n α z x‖ ^ r
          ≤ (C * ‖x‖ ^ e) ^ r := Real.rpow_le_rpow (norm_nonneg _)
            (hbd x hx0 (mem_closedBall_zero_iff.mp hx1)) hr_pos.le
        _ = C ^ r * ‖x‖ ^ (e * r) := by
            rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul (norm_nonneg _)]
    rcases lt_trichotomy α.re ((n : ℝ) / 2) with hlt | heq | hgt
    · obtain ⟨ε, hε, hε_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (besselPotentialKernel_smallArg_re_lt hn hα hlt hz) 1 zero_lt_one
      obtain ⟨M, hM, hM_bd⟩ := hcompact_bd (min ε 1) (lt_min hε zero_lt_one)
      let C : ℝ := max (‖besselSmallArgConst α n‖ + 1) M
      refine hball_of_bound (2 * α.re - n) C (lt_of_lt_of_le hM (le_max_right _ _)) (hcrit hlt)
        fun x hx0 hx1 ↦ ?_
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      by_cases hxδ : ‖x‖ < min ε 1
      · have hbd_pt := (hε_bd hx0 (by
          rw [dist_zero_right]; exact hxδ.trans_le (min_le_left _ 1))).le
        rw [dist_eq_norm] at hbd_pt
        have hle := (norm_sub_norm_le _ _).trans hbd_pt
        have hexp : ((n : ℂ) - 2 * α).re = (n : ℝ) - 2 * α.re := by simp
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hexp] at hle
        have hmul := mul_le_mul_of_nonneg_left (by linarith :
          ‖x‖ ^ ((n : ℝ) - 2 * α.re) * ‖besselPotentialKernel n α z x‖ ≤
            ‖besselSmallArgConst α n‖ + 1) (Real.rpow_nonneg hx_pos.le (2 * α.re - (n : ℝ)))
        rw [← mul_assoc, ← Real.rpow_add hx_pos, show 2 * α.re - (n : ℝ) + ((n : ℝ) - 2 * α.re)
          = 0 by ring, Real.rpow_zero, one_mul] at hmul
        exact (hmul.trans (mul_le_mul_of_nonneg_left (le_max_left _ M)
          (Real.rpow_nonneg hx_pos.le _))).trans_eq (mul_comm _ _)
      · have h1_le : 1 ≤ ‖x‖ ^ (2 * α.re - (n : ℝ)) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx_pos hx1 (by linarith)
        exact (hM_bd x (not_lt.mp hxδ) hx1).trans (by
          calc M = M * 1 := (mul_one M).symm
            _ ≤ C * ‖x‖ ^ (2 * α.re - (n : ℝ)) :=
                mul_le_mul (le_max_right _ _) h1_le zero_le_one (by positivity))
    · have hβ : 0 < ((-z) ^ (1 / 2 : ℂ)).re := re_cpow_half_neg_pos hz
      set b : ℝ := ((-z) ^ (1 / 2 : ℂ)).re
      let A : ℝ := ‖(((2 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * (2 : ℂ) ^ (1 - α) *
        (Complex.Gamma α)⁻¹ * (-z) ^ (((n : ℂ) - 2 * α) / 4)‖
      obtain ⟨M₀, hM₀, hM_bd⟩ := hcompact_bd (min 1 (2 / b))
        (lt_min zero_lt_one (div_pos two_pos hβ))
      let ε : ℝ := (n : ℝ) / (2 * r)
      have hε : 0 < ε := by positivity
      let M : ℝ := max M₀ (A * (ε⁻¹ * (2 / b) ^ ε + Real.exp (-1)))
      have hM : 0 < M := lt_of_lt_of_le hM₀ (le_max_left _ _)
      have hs : -(n : ℝ) < -ε * r := by
        rw [show -ε * r = -(n : ℝ) / 2 by dsimp [ε]; field_simp [hr_pos.ne']]
        linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
      refine hball_of_bound (-ε) M hM hs fun x hx0 hx1 ↦ ?_
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have h1_le : 1 ≤ ‖x‖ ^ (-ε) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx_pos hx1 (neg_nonpos.mpr hε.le)
      by_cases hxδ : ‖x‖ ≤ min 1 (2 / b)
      · have hbx2 : b * ‖x‖ ≤ 2 := (mul_le_mul_of_nonneg_left
          (hxδ.trans (min_le_right 1 (2 / b))) hβ.le).trans_eq (mul_div_cancel₀ _ hβ.ne')
        have hord0 : ((n : ℂ) / 2 - α).re = 0 := by simp [heq]
        have hK : ‖macdonaldK ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))‖ ≤
            Real.log (2 / (b * ‖x‖)) + Real.exp (-1) :=
          (norm_macdonaldK_le _ _).trans (by
            simpa [b, hord0, one_div] using Real.besselK_zero_le_log_two_div_add_exp_neg_one
              (mul_pos hβ hx_pos) hbx2)
        have hlog_le : Real.log (2 / (b * ‖x‖)) ≤ ε⁻¹ * (2 / b) ^ ε * ‖x‖ ^ (-ε) := by
          have h1 : ε * Real.log (2 / (b * ‖x‖)) ≤ (2 / (b * ‖x‖)) ^ ε := by
            rw [← Real.log_rpow (by positivity)]
            linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity :
              0 < 2 / (b * ‖x‖)) ε)]
          have hsplit : (2 / (b * ‖x‖)) ^ ε = (2 / b) ^ ε * ‖x‖ ^ (-ε) := by
            rw [show 2 / (b * ‖x‖) = (2 / b) * ‖x‖⁻¹ by ring,
              Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hx_pos.le,
              ← Real.rpow_neg hx_pos.le]
          rw [hsplit] at h1
          exact ((le_inv_mul_iff₀ hε).mpr h1).trans_eq (by ring)
        have hnorm_x : ‖(‖x‖ : ℂ) ^ (α - (n : ℂ) / 2)‖ = 1 := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp [heq]
        rw [besselPotentialKernel_def, norm_mul, norm_mul, hnorm_x, mul_one]
        calc A * ‖macdonaldK ((n : ℂ) / 2 - α) ((-z) ^ (1 / 2 : ℂ) * (‖x‖ : ℂ))‖
            ≤ A * (Real.log (2 / (b * ‖x‖)) + Real.exp (-1)) :=
              mul_le_mul_of_nonneg_left hK (by positivity)
          _ ≤ A * (ε⁻¹ * (2 / b) ^ ε * ‖x‖ ^ (-ε) + Real.exp (-1) * ‖x‖ ^ (-ε)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              linarith [mul_le_mul_of_nonneg_left h1_le (Real.exp_pos (-1)).le]
          _ = A * (ε⁻¹ * (2 / b) ^ ε + Real.exp (-1)) * ‖x‖ ^ (-ε) := by ring
          _ ≤ M * ‖x‖ ^ (-ε) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      · exact (hM_bd x (not_le.mp hxδ).le hx1).trans (by
          calc M₀ = M₀ * 1 := (mul_one M₀).symm
            _ ≤ M * ‖x‖ ^ (-ε) := mul_le_mul (le_max_left _ _) h1_le zero_le_one hM.le)
    · obtain ⟨ε, hε, hε_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (besselPotentialKernel_smallArg_re_gt hn hgt hz) 1 zero_lt_one
      obtain ⟨M, hM, hM_bd⟩ := hcompact_bd (min ε 1) (lt_min hε zero_lt_one)
      let C : ℝ := max (‖besselSmallArgConst α n * (-z) ^ (((n : ℂ) - 2 * α) / 2)‖ + 1) M
      refine hball_of_bound 0 C (lt_of_lt_of_le hM (le_max_right _ _))
        (by simp only [zero_mul, Left.neg_neg_iff, Nat.cast_pos]; exact hn)
        fun x hx0 hx1 ↦ ?_
      rw [Real.rpow_zero, mul_one]
      by_cases hxδ : ‖x‖ < min ε 1
      · have hbd_pt := (hε_bd hx0 (by
          rw [dist_zero_right]; exact hxδ.trans_le (min_le_left _ 1))).le
        rw [dist_eq_norm] at hbd_pt
        have hle := (norm_sub_norm_le _ _).trans hbd_pt
        exact (by linarith : ‖besselPotentialKernel n α z x‖ ≤ _).trans (le_max_left _ _)
      · exact (hM_bd x (not_lt.mp hxδ) hx1).trans (le_max_right _ _)
  · obtain ⟨C, hC, hbd⟩ := norm_besselPotentialKernel_large_le (n := n) (α := α) hz
    have hm_compl : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖besselPotentialKernel n α z x‖ ^ r)
        (volume.restrict (closedBall 0 1)ᶜ) :=
      (hm.norm.aemeasurable.pow_const r).aestronglyMeasurable.restrict
    have hs : -((n : ℝ) + 1) * r < -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) := by
      rw [finrank_euclideanSpace_fin]; nlinarith
    refine (((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one).mpr hs).const_mul
      (C ^ r)).mono' hm_compl ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
    have hx1 : 1 ≤ ‖x‖ := by
      simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx; exact hx.le
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc ‖besselPotentialKernel n α z x‖ ^ r
        ≤ (C * ‖x‖ ^ (-((n : ℝ) + 1))) ^ r :=
          Real.rpow_le_rpow (norm_nonneg _) (hbd x hx1) hr_pos.le
      _ = C ^ r * ‖x‖ ^ (-((n : ℝ) + 1) * r) := by
          rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul (norm_nonneg _)]

/-- $L^1$ membership of `besselPotentialKernel` on `ℝⁿ` for `0 < α.re` and `z ∉ [0, ∞)`. -/
theorem integrable_besselPotentialKernel (n : ℕ) {α z : ℂ} (hα : 0 < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    Integrable (besselPotentialKernel n α z) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin 0))) :=
      ⟨isCompact_univ.measure_lt_top⟩
    rw [show besselPotentialKernel 0 α z = fun _ ↦ besselPotentialKernel 0 α z 0 from by
      ext x; rw [Subsingleton.elim x 0]]
    exact integrable_const _
  · have h1 := memLp_besselPotentialKernel_of_re hn hα hz le_rfl (fun _ ↦ by linarith)
    rw [ENNReal.ofReal_one] at h1
    exact memLp_one_iff_integrable.mp h1

/-- $L^p$ membership of the Helmholtz resolvent symbol `ξ ↦ (‖ξ‖² - z)^(-α)` for `1 ≤ n`,
`1 < p`, `n / (2p) < α.re`, and `z ∉ [0, ∞)`. -/
theorem memLp_helmholtzSymbol {n : ℕ} (hn : 1 ≤ n) {α z : ℂ} {p : ℝ} (hp : 1 < p)
    (hαp : (n : ℝ) / (2 * p) < α.re) (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z) ^ (-α))
      (ENNReal.ofReal p) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα0 : 0 < α.re := lt_trans (by positivity) hαp
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z) ^ (-α)) := continuous_iff_continuousAt.mpr fun ξ ↦
    ((Complex.continuous_ofReal.continuousAt.comp
      (continuous_norm.pow 2).continuousAt).sub continuousAt_const).cpow
      continuousAt_const (sub_mem_slitPlane_ofReal (sq_nonneg ‖ξ‖) hz)
  refine (integrable_norm_rpow_iff hcont.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hp0.le]
  set R : ℝ := max 1 (Real.sqrt (2 * ‖z‖))
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : EuclideanSpace ℝ (Fin n)) R),
    integrableOn_union]
  constructor
  · exact (hcont.norm.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)
  · let C : ℝ := 2 ^ α.re * Real.exp (Real.pi * |α.im|)
    have hs : -2 * α.re * p < -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) := by
      rw [finrank_euclideanSpace_fin]
      have h1 : (n : ℝ) < α.re * (2 * p) := (div_lt_iff₀ (by positivity)).mp hαp
      linarith
    refine (((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR).mpr hs).const_mul
      (C ^ p)).mono' ((hcont.norm.rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable.restrict)
      ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with ξ hξ
    have hξR : R < ‖ξ‖ := by
      simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hξ; exact hξ
    have hξ0 : 0 < ‖ξ‖ := hR.trans hξR
    have hsq_ge : 2 * ‖z‖ ≤ ‖ξ‖ ^ 2 := by
      calc 2 * ‖z‖ = (Real.sqrt (2 * ‖z‖)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ ‖ξ‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hξR.le) 2
    have hsub_ge : ‖ξ‖ ^ 2 / 2 ≤ ‖((‖ξ‖ ^ 2 : ℝ) : ℂ) - z‖ := by
      have htri := norm_sub_norm_le (((‖ξ‖ ^ 2 : ℝ) : ℂ)) z
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at htri; linarith
    have harg_le : Real.exp (-(Complex.arg (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z) * (-α).im)) ≤
        Real.exp (Real.pi * |α.im|) := by
      refine Real.exp_le_exp.mpr ?_
      calc -(Complex.arg (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z) * (-α).im)
          = Complex.arg (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z) * α.im := by simp
        _ ≤ |Complex.arg (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z) * α.im| := le_abs_self _
        _ = |Complex.arg (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)| * |α.im| := abs_mul _ _
        _ ≤ Real.pi * |α.im| :=
            mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _)
    have hhalf : (‖ξ‖ ^ 2 / 2) ^ (-α.re) = 2 ^ α.re * ‖ξ‖ ^ (-2 * α.re) := by
      rw [Real.div_rpow (sq_nonneg _) zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
        neg_neg, ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg _)]; ring_nf
    have hcpow_le : ‖(((‖ξ‖ ^ 2 : ℝ) : ℂ) - z) ^ (-α)‖ ≤ C * ‖ξ‖ ^ (-2 * α.re) := by
      have h1 := Complex.norm_cpow_le (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z) (-α)
      rw [Complex.neg_re, div_eq_mul_inv, ← Real.exp_neg] at h1
      refine h1.trans ((mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) hsub_ge
        (neg_nonpos.mpr hα0.le)) harg_le (Real.exp_pos _).le (by positivity)).trans_eq ?_)
      rw [hhalf]; dsimp [C]; ring
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc ‖(((‖ξ‖ ^ 2 : ℝ) : ℂ) - z) ^ (-α)‖ ^ p
        ≤ (C * ‖ξ‖ ^ (-2 * α.re)) ^ p := Real.rpow_le_rpow (norm_nonneg _) hcpow_le hp0.le
      _ = C ^ p * ‖ξ‖ ^ (-2 * α.re * p) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (norm_nonneg _)]

/-- $L^1 \cap L^q$ membership of `besselPotentialKernel` for `1 ≤ n`, `1 < p`, `p⁻¹ + q⁻¹ = 1`,
`n / (2p) < α.re`, and `z ∉ [0, ∞)`. -/
theorem memLp_besselPotentialKernel_of_conj {n : ℕ} (hn : 1 ≤ n) {α z : ℂ} {p q : ℝ}
    (hp : 1 < p) (hpq : p⁻¹ + q⁻¹ = 1) (hαp : (n : ℝ) / (2 * p) < α.re)
    (hz : z ∉ Complex.ofReal '' Set.Ici (0 : ℝ)) :
    Integrable (besselPotentialKernel n α z) (volume : Measure (EuclideanSpace ℝ (Fin n))) ∧
      MemLp (besselPotentialKernel n α z) (ENNReal.ofReal q)
        (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
  have hα0 : 0 < α.re := lt_trans (by positivity) hαp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq_inv : q⁻¹ = 1 - p⁻¹ := by linarith
  have hq_gt : 1 < q := by
    rw [← inv_inv q]
    exact one_lt_inv_iff₀.mpr ⟨by rw [hq_inv, sub_pos]; exact inv_lt_one_of_one_lt₀ hp,
      by rw [hq_inv]; linarith [inv_pos.mpr hp0]⟩
  refine ⟨integrable_besselPotentialKernel n hα0 hz,
    memLp_besselPotentialKernel_of_re hn hα0 hz hq_gt.le fun _ ↦ ?_⟩
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt
  have hnp : (n : ℝ) < α.re * (2 * p) := (div_lt_iff₀ (by positivity : 0 < 2 * p)).mp hαp
  have h2α : (n : ℝ) / p < 2 * α.re := (div_lt_iff₀ hp0).mpr (by linarith)
  have hnq : (n : ℝ) - 2 * α.re < (n : ℝ) / q := by
    rw [div_eq_mul_inv, hq_inv, mul_sub, mul_one, ← div_eq_mul_inv]; linarith
  linarith [(lt_div_iff₀ hq_pos).mp hnq]

end Integrability

/-! ### 2. Positivity and Strict Monotonicity on the Negative Real Axis -/

section Monotonicity

private lemma besselPotentialKernel_ofReal_eq (n : ℕ) (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    besselPotentialKernel n (α : ℂ) (-(lam : ℂ)) x =
      (((4 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) * (Real.Gamma α)⁻¹ *
        ∫ t in Ioi (0 : ℝ), Real.exp (-lam / t) * Real.exp (-‖x‖ ^ 2 * t / 4) *
          t ^ ((n : ℝ) / 2 - α - 1) : ℝ) : ℂ) := by
  have hz : (-(lam : ℂ)).re < 0 := by simpa using hlam
  rw [besselPotentialKernel_eq_integral_div (α : ℂ) hz hx, Complex.Gamma_ofReal]
  have hint :
      (∫ t in Ioi (0 : ℝ),
          Complex.exp (-(lam : ℂ) / (t : ℂ)) * (Real.exp (-‖x‖ ^ 2 * t / 4) : ℂ) *
            (t : ℂ) ^ ((n : ℂ) / 2 - (α : ℂ) - 1)) =
        ((∫ t in Ioi (0 : ℝ), Real.exp (-lam / t) * Real.exp (-‖x‖ ^ 2 * t / 4) *
          t ^ ((n : ℝ) / 2 - α - 1) : ℝ) : ℂ) := by
    refine (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_).trans
      integral_ofReal
    have hexp : Complex.exp (-(lam : ℂ) / (t : ℂ)) = (Real.exp (-lam / t) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; rfl
    have hpow : (t : ℂ) ^ ((n : ℂ) / 2 - (α : ℂ) - 1) =
        ((t ^ ((n : ℝ) / 2 - α - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht.le]; push_cast; rfl
    rw [hexp, hpow, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; rfl
  rw [hint, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]

/-- Reality of `besselPotentialKernel n α (-λ) x` for real `α`, `λ > 0`, and `x ≠ 0`. -/
theorem besselPotentialKernel_ofReal_im_eq_zero {n : ℕ} (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    (besselPotentialKernel n (α : ℂ) (-(lam : ℂ)) x).im = 0 := by
  rw [besselPotentialKernel_ofReal_eq n α hlam hx, Complex.ofReal_im]

/-- Strict positivity of `(besselPotentialKernel n α (-λ) x).re` for `α > 0`, `λ > 0`, and
`x ≠ 0`. -/
theorem besselPotentialKernel_ofReal_re_pos {n : ℕ} {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < (besselPotentialKernel n (α : ℂ) (-(lam : ℂ)) x).re := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hb : 0 < ‖x‖ ^ 2 / 4 := by positivity
  rw [besselPotentialKernel_ofReal_eq n α hlam hx, Complex.ofReal_re]
  refine mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (inv_pos.mpr (Real.Gamma_pos_of_pos hα))) ?_
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam / t) * Real.exp (-‖x‖ ^ 2 * t / 4) *
      t ^ ((n : ℝ) / 2 - α - 1)) (Ioi 0) := by
    refine (integrableOn_exp_neg_div_mul_exp_neg_mul_rpow hlam hb _).congr_fun
      (fun t _ ↦ by ring_nf) measurableSet_Ioi
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-lam / t) * Real.exp (-‖x‖ ^ 2 * t / 4) *
      t ^ ((n : ℝ) / 2 - α - 1)) (Ioi 0) := fun t (ht : 0 < t) ↦
    (((Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div continuousAt_id ht.ne')).mul
      (Real.continuous_exp.continuousAt.comp
        ((continuousAt_const.mul continuousAt_id).div_const 4))).mul
      (continuousAt_id.rpow continuousAt_const (Or.inl ht.ne'))).continuousWithinAt
  exact setIntegral_pos_of_continuousOn_pos hint hcont fun t (ht : 0 < t) ↦
    mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.rpow_pos_of_pos ht _)

/-- Strict monotonicity of `λ ↦ (besselPotentialKernel n α (-λ) x).re` on `(0, ∞)` for `α > 0`
and `x ≠ 0`: `0 < λ₁ < λ₂ → (g_{α,n}^∨(-λ₂; x)).re < (g_{α,n}^∨(-λ₁; x)).re`. -/
theorem besselPotentialKernel_ofReal_re_strictAnti {n : ℕ} {α lam₁ lam₂ : ℝ} (hα : 0 < α)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    (besselPotentialKernel n (α : ℂ) (-(lam₂ : ℂ)) x).re <
      (besselPotentialKernel n (α : ℂ) (-(lam₁ : ℂ)) x).re := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hb : 0 < ‖x‖ ^ 2 / 4 := by positivity
  have hlam₂ : 0 < lam₂ := hlam₁.trans hlam
  rw [besselPotentialKernel_ofReal_eq n α hlam₁ hx, besselPotentialKernel_ofReal_eq n α hlam₂ hx,
    Complex.ofReal_re, Complex.ofReal_re]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (inv_pos.mpr (Real.Gamma_pos_of_pos hα)))
  let f₁ : ℝ → ℝ := fun t ↦ Real.exp (-lam₁ / t) * Real.exp (-‖x‖ ^ 2 * t / 4) *
    t ^ ((n : ℝ) / 2 - α - 1)
  let f₂ : ℝ → ℝ := fun t ↦ Real.exp (-lam₂ / t) * Real.exp (-‖x‖ ^ 2 * t / 4) *
    t ^ ((n : ℝ) / 2 - α - 1)
  have hf₁ : IntegrableOn f₁ (Ioi 0) :=
    (integrableOn_exp_neg_div_mul_exp_neg_mul_rpow hlam₁ hb _).congr_fun
      (fun t _ ↦ by dsimp [f₁]; ring_nf) measurableSet_Ioi
  have hf₂ : IntegrableOn f₂ (Ioi 0) :=
    (integrableOn_exp_neg_div_mul_exp_neg_mul_rpow hlam₂ hb _).congr_fun
      (fun t _ ↦ by dsimp [f₂]; ring_nf) measurableSet_Ioi
  have hdiff_cont : ContinuousOn (fun t : ℝ ↦ f₁ t - f₂ t) (Ioi 0) := fun t (ht : 0 < t) ↦
    ((((Real.continuous_exp.continuousAt.comp
      (continuousAt_const.div continuousAt_id ht.ne')).mul
      (Real.continuous_exp.continuousAt.comp
        ((continuousAt_const.mul continuousAt_id).div_const 4))).mul
      (continuousAt_id.rpow continuousAt_const (Or.inl ht.ne'))).sub
      (((Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div continuousAt_id ht.ne')).mul
        (Real.continuous_exp.continuousAt.comp
          ((continuousAt_const.mul continuousAt_id).div_const 4))).mul
        (continuousAt_id.rpow continuousAt_const (Or.inl ht.ne')))).continuousWithinAt
  have hdiff_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < f₁ t - f₂ t := fun t (ht : 0 < t) ↦ by
    dsimp only [f₁, f₂]
    have hexp_lt : Real.exp (-lam₂ / t) < Real.exp (-lam₁ / t) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) ht)
    have hfac : 0 < Real.exp (-‖x‖ ^ 2 * t / 4) * t ^ ((n : ℝ) / 2 - α - 1) :=
      mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht _)
    nlinarith
  have hpos := setIntegral_pos_of_continuousOn_pos (hf₁.sub hf₂) hdiff_cont hdiff_pos
  change 0 < ∫ t in Ioi (0 : ℝ), (f₁ t - f₂ t) at hpos
  rw [integral_sub hf₁ hf₂] at hpos
  linarith

/-- Strict monotonicity as `StrictAntiOn` on `Ioi 0` for `λ ↦ (g_{α,n}^∨(-λ; x)).re`. -/
theorem strictAntiOn_re_besselPotentialKernel_ofReal {n : ℕ} {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    StrictAntiOn (fun lam : ℝ ↦ (besselPotentialKernel n (α : ℂ) (-(lam : ℂ)) x).re) (Ioi 0) :=
  fun _ h₁ _ _ hlt ↦ besselPotentialKernel_ofReal_re_strictAnti hα h₁ hlt hx

/-- Strict monotonicity of `λ ↦ ‖besselPotentialKernel n α (-λ) x‖` on `(0, ∞)` for `α > 0`
and `x ≠ 0`. -/
theorem norm_besselPotentialKernel_ofReal_strictAnti {n : ℕ} {α lam₁ lam₂ : ℝ} (hα : 0 < α)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖besselPotentialKernel n (α : ℂ) (-(lam₂ : ℂ)) x‖ <
      ‖besselPotentialKernel n (α : ℂ) (-(lam₁ : ℂ)) x‖ := by
  have hnorm : ∀ lam : ℝ, 0 < lam →
      ‖besselPotentialKernel n (α : ℂ) (-(lam : ℂ)) x‖ =
        (besselPotentialKernel n (α : ℂ) (-(lam : ℂ)) x).re := fun lam hl ↦ by
    have him := besselPotentialKernel_ofReal_im_eq_zero α hl hx
    have hre := (besselPotentialKernel_ofReal_re_pos hα hl hx).le
    conv_lhs =>
      rw [← Complex.re_add_im (besselPotentialKernel n (α : ℂ) (-(lam : ℂ)) x), him,
        Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_of_nonneg hre]
  rw [hnorm lam₂ (hlam₁.trans hlam), hnorm lam₁ hlam₁]
  exact besselPotentialKernel_ofReal_re_strictAnti hα hlam₁ hlam hx

end Monotonicity

/-! ### 3. Pointwise Riesz-Type Domination -/

section PointwiseBounds

/-- Sharp pointwise Riesz-type domination of `besselPotentialKernel n α z x` for `0 < α.re < n / 2`,
`z.re < 0`, and `x ≠ 0`, with the exact `π^{-n/2}` prefactor. -/
theorem norm_besselPotentialKernel_lt_sharp {n : ℕ} {α z : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2) (hz : z.re < 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖besselPotentialKernel n α z x‖ <
      Real.pi ^ (-(n : ℝ) / 2) *
        (Real.Gamma ((n : ℝ) / 2 - α.re) / (2 ^ (2 * α.re) * ‖Complex.Gamma α‖)) *
        ‖x‖ ^ (2 * α.re - (n : ℝ)) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hb : 0 < ‖x‖ ^ 2 / 4 := by positivity
  have ha : 0 < (n : ℝ) / 2 - α.re := sub_pos.mpr hαn
  have hGa : 0 < ‖Complex.Gamma α‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hα0)
  have hpref_pos : 0 < (4 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) * ‖Complex.Gamma α‖⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (inv_pos.mpr hGa)
  rw [besselPotentialKernel_eq_integral_div α hz hx, norm_mul, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos (by positivity) _).le]
  let g_z : ℝ → ℝ := fun t ↦ Real.exp (z.re / t) * Real.exp (-‖x‖ ^ 2 * t / 4) *
    t ^ ((n : ℝ) / 2 - α.re - 1)
  let g_0 : ℝ → ℝ := fun t ↦ Real.exp (-‖x‖ ^ 2 * t / 4) * t ^ ((n : ℝ) / 2 - α.re - 1)
  have hz_pos : 0 < -z.re := neg_pos.mpr hz
  have hgz_int : IntegrableOn g_z (Ioi 0) :=
    (integrableOn_exp_neg_div_mul_exp_neg_mul_rpow hz_pos hb _).congr_fun
      (fun t _ ↦ by dsimp [g_z]; ring_nf) measurableSet_Ioi
  have hg0_int : IntegrableOn g_0 (Ioi 0) :=
    (integrableOn_exp_neg_mul_rpow_Ioi_props ha hb).congr_fun
      (fun t _ ↦ by dsimp [g_0]; ring_nf) measurableSet_Ioi
  have hnorm_int : ‖∫ t in Ioi (0 : ℝ), Complex.exp (z / (t : ℂ)) *
        (Real.exp (-‖x‖ ^ 2 * t / 4) : ℂ) * (t : ℂ) ^ ((n : ℂ) / 2 - α - 1)‖ ≤
      ∫ t in Ioi (0 : ℝ), g_z t := by
    refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioi
      fun t (ht : 0 < t) ↦ ?_)
    have hre : (z / (t : ℂ)).re = z.re / t := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
    rw [norm_mul, norm_mul, Complex.norm_exp, hre, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.one_re, g_z]
  have hstrict : ∫ t in Ioi (0 : ℝ), g_z t < ∫ t in Ioi (0 : ℝ), g_0 t := by
    have hcont : ContinuousOn (fun t : ℝ ↦ g_0 t - g_z t) (Ioi 0) := fun t (ht : 0 < t) ↦
      (((Real.continuous_exp.continuousAt.comp
        ((continuousAt_const.mul continuousAt_id).div_const 4)).mul
        (continuousAt_id.rpow continuousAt_const (Or.inl ht.ne'))).sub
        (((Real.continuous_exp.continuousAt.comp
          (continuousAt_const.div continuousAt_id ht.ne')).mul
          (Real.continuous_exp.continuousAt.comp
            ((continuousAt_const.mul continuousAt_id).div_const 4))).mul
          (continuousAt_id.rpow continuousAt_const (Or.inl ht.ne')))).continuousWithinAt
    have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < g_0 t - g_z t := fun t (ht : 0 < t) ↦ by
      dsimp only [g_0, g_z]
      have hexp1 : Real.exp (z.re / t) < 1 :=
        Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hz ht)
      have hfac : 0 < Real.exp (-‖x‖ ^ 2 * t / 4) * t ^ ((n : ℝ) / 2 - α.re - 1) :=
        mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht _)
      nlinarith
    have hdiff := setIntegral_pos_of_continuousOn_pos (hg0_int.sub hgz_int) hcont hpos
    change 0 < ∫ t in Ioi (0 : ℝ), (g_0 t - g_z t) at hdiff
    rw [integral_sub hg0_int hgz_int] at hdiff
    linarith
  have heval : ∫ t in Ioi (0 : ℝ), g_0 t =
      (1 / (‖x‖ ^ 2 / 4)) ^ ((n : ℝ) / 2 - α.re) * Real.Gamma ((n : ℝ) / 2 - α.re) := by
    rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [g_0]; ring_nf
  have hstep1 := mul_le_mul_of_nonneg_left hnorm_int hpref_pos.le
  have hstep2 := mul_lt_mul_of_pos_left (hstrict.trans_eq heval) hpref_pos
  refine (hstep1.trans_lt hstep2).trans_eq ?_
  have h4pi : (4 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) =
      Real.pi ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [mul_comm 4 Real.pi, Real.mul_rpow Real.pi_pos.le (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    congr 2; ring
  have hbx : (1 / (‖x‖ ^ 2 / 4)) ^ ((n : ℝ) / 2 - α.re) =
      (2 : ℝ) ^ ((n : ℝ) - 2 * α.re) * ‖x‖ ^ (2 * α.re - (n : ℝ)) := by
    rw [show (1 / (‖x‖ ^ 2 / 4) : ℝ) = 4 * (‖x‖ ^ 2)⁻¹ by ring,
      Real.mul_rpow (by positivity) (by positivity),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
      Real.inv_rpow (sq_nonneg _), ← Real.rpow_neg (sq_nonneg _),
      ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx0.le]
    congr 2 <;> ring
  have h2comb : (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) - 2 * α.re) = (2 ^ (2 * α.re))⁻¹ := by
    rw [← Real.rpow_add zero_lt_two, ← Real.rpow_neg zero_le_two]
    congr 1; ring
  rw [h4pi, hbx]
  calc (Real.pi ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ))) * ‖Complex.Gamma α‖⁻¹ *
        ((2 : ℝ) ^ ((n : ℝ) - 2 * α.re) * ‖x‖ ^ (2 * α.re - (n : ℝ)) *
          Real.Gamma ((n : ℝ) / 2 - α.re))
      = Real.pi ^ (-(n : ℝ) / 2) *
          (Real.Gamma ((n : ℝ) / 2 - α.re) *
            (((2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) - 2 * α.re)) *
              ‖Complex.Gamma α‖⁻¹)) * ‖x‖ ^ (2 * α.re - (n : ℝ)) := by ring
    _ = Real.pi ^ (-(n : ℝ) / 2) *
          (Real.Gamma ((n : ℝ) / 2 - α.re) / (2 ^ (2 * α.re) * ‖Complex.Gamma α‖)) *
          ‖x‖ ^ (2 * α.re - (n : ℝ)) := by
        have h2a : (2 : ℝ) ^ (2 * α.re) ≠ 0 := by positivity
        rw [h2comb]; field_simp [h2a, hGa.ne']

/-- Pointwise Riesz-type domination of `besselPotentialKernel n α z x` for `0 < α.re < n / 2`,
`z.re < 0`, and `x ≠ 0`. -/
theorem norm_besselPotentialKernel_lt {n : ℕ} {α z : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2) (hz : z.re < 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖besselPotentialKernel n α z x‖ <
      (2 : ℝ) ^ ((n : ℝ) / 2) *
        (Real.Gamma ((n : ℝ) / 2 - α.re) / (2 ^ (2 * α.re) * ‖Complex.Gamma α‖)) *
        ‖x‖ ^ (2 * α.re - (n : ℝ)) := by
  have hpi_le : Real.pi ^ (-(n : ℝ) / 2) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by
    have h1 : Real.pi ^ (-(n : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) :=
      Real.one_le_rpow one_le_two (by positivity)
    exact h1.trans h2
  have hfac_nn : 0 ≤ (Real.Gamma ((n : ℝ) / 2 - α.re) / (2 ^ (2 * α.re) * ‖Complex.Gamma α‖)) *
      ‖x‖ ^ (2 * α.re - (n : ℝ)) :=
    mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (sub_pos.mpr hαn)).le
      (mul_nonneg (Real.rpow_nonneg zero_le_two _) (norm_nonneg _)))
      (Real.rpow_nonneg (norm_nonneg _) _)
  refine (norm_besselPotentialKernel_lt_sharp hα0 hαn hz hx).trans_le ?_
  rw [mul_assoc (Real.pi ^ _), mul_assoc ((2 : ℝ) ^ _)]
  exact mul_le_mul_of_nonneg_right hpi_le hfac_nn

/-- Pointwise norm bound of `besselPotentialKernel n α (-λ) x` by `(rieszGammaReal α n)⁻¹`
times `‖x‖^{2α - n}` for real `0 < α < n / 2`, `λ > 0`, and `x ≠ 0`. -/
theorem norm_besselPotentialKernel_ofReal_lt_riesz {n : ℕ} {α lam : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ) / 2) (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖besselPotentialKernel n (α : ℂ) (-(lam : ℂ)) x‖ <
      (rieszGammaReal α n)⁻¹ * ‖x‖ ^ (2 * α - (n : ℝ)) := by
  have hsharp := norm_besselPotentialKernel_lt_sharp (n := n) (α := (α : ℂ))
    (z := -(lam : ℂ)) (by simpa using hα0) (by simpa using hαn) (by simpa using hlam) hx
  have hgam : ‖Complex.Gamma (α : ℂ)‖ = Real.Gamma α := by
    rw [Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hα0).le]
  have hconst : Real.pi ^ (-(n : ℝ) / 2) *
      (Real.Gamma ((n : ℝ) / 2 - α) / (2 ^ (2 * α) * Real.Gamma α)) =
      (rieszGammaReal α n)⁻¹ := by
    rw [rieszGammaReal_def, inv_div, neg_div, Real.rpow_neg Real.pi_pos.le]
    ring
  rw [Complex.ofReal_re, hgam, hconst] at hsharp
  exact hsharp

/-- Pointwise domination `(besselPotentialKernel n α (-λ) x).re < (rieszGammaReal α n)⁻¹ ‖x‖^{2α-n}`
for real `0 < α < n / 2`, `λ > 0`, and `x ≠ 0`. -/
theorem re_besselPotentialKernel_ofReal_lt_riesz {n : ℕ} {α lam : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ) / 2) (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    (besselPotentialKernel n (α : ℂ) (-(lam : ℂ)) x).re <
      (rieszGammaReal α n)⁻¹ * ‖x‖ ^ (2 * α - (n : ℝ)) :=
  (Complex.re_le_norm _).trans_lt (norm_besselPotentialKernel_ofReal_lt_riesz hα0 hαn hlam hx)

/-- Real-parameter evaluation of `rieszPotentialKernel` away from the origin. -/
theorem rieszPotentialKernel_ofReal_eq {n : ℕ} (α : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    rieszPotentialKernel n (α : ℂ) x =
      (((rieszGammaReal α n)⁻¹ * ‖x‖ ^ (2 * α - (n : ℝ)) : ℝ) : ℂ) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [rieszPotentialKernel_apply, rieszGamma_ofReal, ← Complex.ofReal_inv,
    show 2 * (α : ℂ) - (n : ℂ) = ((2 * α - (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hx0.le, ← Complex.ofReal_mul]

/-- Pointwise comparison `(besselPotentialKernel n α (-λ) x).re < (rieszPotentialKernel n α x).re`
for real `0 < α < n / 2`, `λ > 0`, and `x ≠ 0`. -/
theorem re_besselPotentialKernel_ofReal_lt_rieszPotentialKernel {n : ℕ} {α lam : ℝ}
    (hα0 : 0 < α) (hαn : α < (n : ℝ) / 2) (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    (besselPotentialKernel n (α : ℂ) (-(lam : ℂ)) x).re <
      (rieszPotentialKernel n (α : ℂ) x).re := by
  rw [rieszPotentialKernel_ofReal_eq α hx, Complex.ofReal_re]
  exact re_besselPotentialKernel_ofReal_lt_riesz hα0 hαn hlam hx

end PointwiseBounds

/-! ### 4. Sectorial Limit to the Riesz Potential Kernel -/

section SectorLimit

/-- Left-half sector `S_ε = {z ≠ 0 | |arg(-z)| ≤ π / 2 - ε}` for `ε ∈ (0, π / 2]`. -/
@[expose] def sectorLeft (ε : ℝ) : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ |Complex.arg (-z)| ≤ Real.pi / 2 - ε}

/-- Definitional unfolding of `sectorLeft`. -/
theorem sectorLeft_def (ε : ℝ) :
    sectorLeft ε = {z : ℂ | z ≠ 0 ∧ |Complex.arg (-z)| ≤ Real.pi / 2 - ε} := by rfl

/-- Membership characterization for `sectorLeft`. -/
@[simp, grind =]
theorem mem_sectorLeft_iff (ε : ℝ) (z : ℂ) :
    z ∈ sectorLeft ε ↔ z ≠ 0 ∧ |Complex.arg (-z)| ≤ Real.pi / 2 - ε := by exact Iff.rfl

/-- Real-part slope characterization of `sectorLeft ε` for `0 ≤ ε ≤ π / 2`:
`z ∈ sectorLeft ε ↔ z ≠ 0 ∧ z.re ≤ -Real.sin ε * ‖z‖`. -/
theorem mem_sectorLeft_iff_re_le {ε : ℝ} (hε0 : 0 ≤ ε) (hεπ : ε ≤ Real.pi / 2) {z : ℂ} :
    z ∈ sectorLeft ε ↔ z ≠ 0 ∧ z.re ≤ -Real.sin ε * ‖z‖ := by
  rw [mem_sectorLeft_iff]
  refine and_congr_right fun hz ↦ ?_
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hre : ‖z‖ * Real.cos (Complex.arg (-z)) = -z.re := by
    rw [← norm_neg z, Complex.norm_mul_cos_arg, Complex.neg_re]
  have hcos_abs : Real.cos |Complex.arg (-z)| = Real.cos (Complex.arg (-z)) := by
    rcases abs_choice (Complex.arg (-z)) with h | h <;> simp [h]
  have hsin : Real.sin ε = Real.cos (Real.pi / 2 - ε) := (Real.cos_pi_div_two_sub ε).symm
  have hmono : Real.cos (Real.pi / 2 - ε) ≤ Real.cos |Complex.arg (-z)| ↔
      |Complex.arg (-z)| ≤ Real.pi / 2 - ε := by
    have hmem1 : Real.pi / 2 - ε ∈ Icc 0 Real.pi := ⟨by linarith, by linarith [Real.pi_pos]⟩
    have hmem2 : |Complex.arg (-z)| ∈ Icc 0 Real.pi := ⟨abs_nonneg _, Complex.abs_arg_le_pi (-z)⟩
    exact Real.strictAntiOn_cos.le_iff_ge hmem1 hmem2
  rw [← hmono, ← hsin, hcos_abs]
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hzn.le
    rw [hre] at hmul
    linarith
  · intro h
    have hmul : ‖z‖ * Real.sin ε ≤ ‖z‖ * Real.cos (Complex.arg (-z)) := by
      rw [hre]; linarith
    exact (mul_le_mul_iff_right₀ hzn).mp hmul

/-- Set-equality form of `mem_sectorLeft_iff_re_le`. -/
theorem sectorLeft_eq_setOf_re_le {ε : ℝ} (hε0 : 0 ≤ ε) (hεπ : ε ≤ Real.pi / 2) :
    sectorLeft ε = {z : ℂ | z ≠ 0 ∧ z.re ≤ -Real.sin ε * ‖z‖} := by
  ext z; exact mem_sectorLeft_iff_re_le hε0 hεπ

/-- For `0 < ε ≤ π / 2`, `sectorLeft ε` lies strictly in the open left half-plane
`{z | z.re < 0}`. -/
theorem sectorLeft_subset_re_neg {ε : ℝ} (hε0 : 0 < ε) (hεπ : ε ≤ Real.pi / 2) :
    sectorLeft ε ⊆ {z : ℂ | z.re < 0} := by
  intro z hz
  obtain ⟨hz0, hle⟩ := (mem_sectorLeft_iff_re_le hε0.le hεπ).mp hz
  have hsin : 0 < Real.sin ε :=
    Real.sin_pos_of_pos_of_lt_pi hε0 (hεπ.trans_lt (half_lt_self Real.pi_pos))
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  change z.re < 0
  nlinarith

/-- Every negative real number `-(r : ℂ)` (`r > 0`) belongs to `sectorLeft ε` for `ε ≤ π / 2`. -/
theorem neg_ofReal_mem_sectorLeft {ε r : ℝ} (hr : 0 < r) (hεπ : ε ≤ Real.pi / 2) :
    -(r : ℂ) ∈ sectorLeft ε := by
  rw [mem_sectorLeft_iff]
  refine ⟨neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne'), ?_⟩
  rw [neg_neg, Complex.arg_ofReal_of_nonneg hr.le, abs_zero]
  linarith

/-- Convergence of the Bessel potential kernel to the Riesz potential kernel as `z → 0` in the
open left half-plane `{z : ℂ | z.re < 0}`, for `0 < α.re < n / 2` and `x ≠ 0`. -/
theorem tendsto_besselPotentialKernel_nhds_zero_re_neg {n : ℕ} {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Tendsto (fun z ↦ besselPotentialKernel n α z x) (𝓝[{z : ℂ | z.re < 0}] 0)
      (𝓝 ((rieszGamma α n)⁻¹ * (‖x‖ : ℂ) ^ (2 * α - (n : ℂ)))) := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hb : 0 < ‖x‖ ^ 2 / 4 := by positivity
  have ha : 0 < ((n : ℂ) / 2 - α).re := by simp; linarith
  let F : ℂ → ℝ → ℂ := fun z t ↦
    Complex.exp (z / (t : ℂ)) * (Real.exp (-‖x‖ ^ 2 * t / 4) : ℂ) *
      (t : ℂ) ^ ((n : ℂ) / 2 - α - 1)
  let bound : ℝ → ℝ := fun t ↦ Real.exp (-‖x‖ ^ 2 * t / 4) * t ^ ((n : ℝ) / 2 - α.re - 1)
  let limF : ℝ → ℂ := fun t ↦
    (Real.exp (-‖x‖ ^ 2 * t / 4) : ℂ) * (t : ℂ) ^ ((n : ℂ) / 2 - α - 1)
  have hF_meas : ∀ᶠ z in 𝓝[{z : ℂ | z.re < 0}] 0,
      AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) := by
    refine Eventually.of_forall fun z ↦ ContinuousOn.aestronglyMeasurable (fun t (ht : 0 < t) ↦ ?_)
      measurableSet_Ioi
    exact (((Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.div Complex.continuous_ofReal.continuousAt
        (Complex.ofReal_ne_zero.mpr ht.ne'))).mul
      (Complex.continuous_ofReal.continuousAt.comp (Real.continuous_exp.continuousAt.comp
        ((continuousAt_const.mul continuousAt_id).div_const 4)))).mul
      (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (Complex.ofReal_mem_slitPlane.mpr ht))).continuousWithinAt
  have hF_bound : ∀ᶠ z in 𝓝[{z : ℂ | z.re < 0}] 0,
      ∀ᵐ t ∂(volume.restrict (Ioi 0)), ‖F z t‖ ≤ bound t := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z.re < 0)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp only [F, bound]
    have hre : (z / (t : ℂ)).re = z.re / t := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
    have hexp1 : ‖Complex.exp (z / (t : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, hre]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hz.le ht.le)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Real.exp_pos _).le hexp1)
      (Real.rpow_nonneg ht.le _)
  have hb_int : Integrable bound (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_neg_mul_rpow_Ioi_props (sub_pos.mpr hαn) hb).congr_fun
      (fun t _ ↦ by dsimp [bound]; ring_nf) measurableSet_Ioi
  have hF_lim : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      Tendsto (fun z ↦ F z t) (𝓝[{z : ℂ | z.re < 0}] 0) (𝓝 (limF t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hexp_lim : Tendsto (fun z : ℂ ↦ Complex.exp (z / (t : ℂ)))
        (𝓝[{z : ℂ | z.re < 0}] 0) (𝓝 1) := by
      have hc : Continuous (fun z : ℂ ↦ Complex.exp (z / (t : ℂ))) := by
        fun_prop (disch := exact htC)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [F, limF, one_mul, mul_assoc] using hexp_lim.mul_const (limF t)
  have hdct := (tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hb_int
    hF_lim).const_mul (((4 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) * (Complex.Gamma α)⁻¹)
  have heval : ((4 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) * (Complex.Gamma α)⁻¹ *
      ∫ t in Ioi (0 : ℝ), limF t =
      (rieszGamma α n)⁻¹ * (‖x‖ : ℂ) ^ (2 * α - (n : ℂ)) := by
    have hint_val : ∫ t in Ioi (0 : ℝ), limF t =
        (1 / ((‖x‖ ^ 2 / 4 : ℝ) : ℂ)) ^ ((n : ℂ) / 2 - α) * Complex.Gamma ((n : ℂ) / 2 - α) := by
      have hg := Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hb
      rw [← hg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [limF]
      rw [Complex.ofReal_exp, mul_comm]
      congr 2; push_cast; ring
    have h4pi : (((4 * Real.pi : ℝ) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) =
        (Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (4 : ℂ) ^ (-(n : ℂ) / 2) := by
      rw [mul_comm 4 Real.pi, Real.mul_rpow Real.pi_pos.le (by norm_num), Complex.ofReal_mul,
        Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_cpow (by norm_num)]
      push_cast; rfl
    have hbx : (1 / ((‖x‖ ^ 2 / 4 : ℝ) : ℂ)) ^ ((n : ℂ) / 2 - α) =
        (4 : ℂ) ^ ((n : ℂ) / 2 - α) * (‖x‖ : ℂ) ^ (2 * α - (n : ℂ)) := by
      have hxC : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
      have hx2_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx0
      have h1 : (1 / ((‖x‖ ^ 2 / 4 : ℝ) : ℂ)) = ((4 : ℝ) : ℂ) * (((‖x‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
        push_cast; ring
      have hinv : (((‖x‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ ((n : ℂ) / 2 - α) =
          (‖x‖ : ℂ) ^ (2 * α - (n : ℂ)) := by
        rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
          ite_eq_right (Complex.slitPlane_arg_ne_pi (Complex.ofReal_mem_slitPlane.mpr hx2_pos)),
          ← Complex.cpow_neg, show (‖x‖ ^ 2 : ℝ) = ‖x‖ * ‖x‖ by ring, Complex.ofReal_mul,
          ofReal_mul_cpow_pos hx0 hxC, ← Complex.cpow_add _ _ hxC]
        congr 1; ring
      rw [h1, ofReal_mul_cpow_pos (by norm_num) (Complex.ofReal_ne_zero.mpr (inv_pos.mpr
        hx2_pos).ne'), hinv]; norm_num
    have h4comb : (4 : ℂ) ^ (-(n : ℂ) / 2) * (4 : ℂ) ^ ((n : ℂ) / 2 - α) = (2 : ℂ) ^ (-2 * α) := by
      rw [← Complex.cpow_add _ _ (by norm_num : (4 : ℂ) ≠ 0),
        show -(n : ℂ) / 2 + ((n : ℂ) / 2 - α) = -α by ring,
        show (4 : ℂ) = ((2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) by norm_num,
        ofReal_mul_cpow_pos zero_lt_two (Complex.ofReal_ne_zero.mpr two_ne_zero),
        Complex.ofReal_ofNat, ← Complex.cpow_add _ _ two_ne_zero]
      congr 1; ring
    have hrg : (Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (2 : ℂ) ^ (-2 * α) * (Complex.Gamma α)⁻¹ *
        Complex.Gamma ((n : ℂ) / 2 - α) = (rieszGamma α n)⁻¹ := by
      have hpi0 : (Real.pi : ℂ) ^ ((n : ℂ) / 2) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      have h20 : (2 : ℂ) ^ (2 * α) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
      have hG0 : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hα0
      rw [rieszGamma_def, inv_div, neg_div, Complex.cpow_neg,
        show (-2 * α : ℂ) = -(2 * α) by ring, Complex.cpow_neg]
      field_simp [hpi0, h20, hG0]
    rw [hint_val, h4pi, hbx, ← hrg]
    calc (Real.pi : ℂ) ^ (-(n : ℂ) / 2) * (4 : ℂ) ^ (-(n : ℂ) / 2) * (Complex.Gamma α)⁻¹ *
          ((4 : ℂ) ^ ((n : ℂ) / 2 - α) * (‖x‖ : ℂ) ^ (2 * α - (n : ℂ)) *
            Complex.Gamma ((n : ℂ) / 2 - α))
        = (Real.pi : ℂ) ^ (-(n : ℂ) / 2) *
            ((4 : ℂ) ^ (-(n : ℂ) / 2) * (4 : ℂ) ^ ((n : ℂ) / 2 - α)) *
            (Complex.Gamma α)⁻¹ * Complex.Gamma ((n : ℂ) / 2 - α) *
            (‖x‖ : ℂ) ^ (2 * α - (n : ℂ)) := by ring
      _ = _ := by rw [h4comb]
  rw [heval] at hdct
  refine hdct.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z.re < 0)
  exact (besselPotentialKernel_eq_integral_div α hz hx).symm

/-- Sectorial convergence of `besselPotentialKernel n α z x` to `(rieszGamma α n)⁻¹ * ‖x‖^{2α - n}`
as `z → 0` inside `sectorLeft ε` (`0 < ε ≤ π / 2`), for `0 < α.re < n / 2` and `x ≠ 0`. -/
theorem tendsto_besselPotentialKernel_nhds_zero_sectorLeft {n : ℕ} {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {ε : ℝ} (hε0 : 0 < ε) (hεπ : ε ≤ Real.pi / 2) :
    Tendsto (fun z ↦ besselPotentialKernel n α z x) (𝓝[sectorLeft ε] 0)
      (𝓝 ((rieszGamma α n)⁻¹ * (‖x‖ : ℂ) ^ (2 * α - (n : ℂ)))) :=
  (tendsto_besselPotentialKernel_nhds_zero_re_neg hα0 hαn hx).mono_left
    (nhdsWithin_mono 0 (sectorLeft_subset_re_neg hε0 hεπ))

/-- Convergence of `besselPotentialKernel n α z x` to `rieszPotentialKernel n α x` as `z → 0` in
`{z : ℂ | z.re < 0}`, for `0 < α.re < n / 2` and `x ≠ 0`. -/
theorem tendsto_besselPotentialKernel_nhds_zero_re_neg_rieszPotentialKernel {n : ℕ} {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    Tendsto (fun z ↦ besselPotentialKernel n α z x) (𝓝[{z : ℂ | z.re < 0}] 0)
      (𝓝 (rieszPotentialKernel n α x)) := by
  simpa only [rieszPotentialKernel_apply] using
    tendsto_besselPotentialKernel_nhds_zero_re_neg hα0 hαn hx

/-- Sectorial convergence of `besselPotentialKernel n α z x` to `rieszPotentialKernel n α x` as
`z → 0` in `sectorLeft ε` (`0 < ε ≤ π / 2`), for `0 < α.re < n / 2` and `x ≠ 0`. -/
theorem tendsto_besselPotentialKernel_nhds_zero_sectorLeft_rieszPotentialKernel {n : ℕ} {α : ℂ}
    (hα0 : 0 < α.re) (hαn : α.re < (n : ℝ) / 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) {ε : ℝ} (hε0 : 0 < ε) (hεπ : ε ≤ Real.pi / 2) :
    Tendsto (fun z ↦ besselPotentialKernel n α z x) (𝓝[sectorLeft ε] 0)
      (𝓝 (rieszPotentialKernel n α x)) := by
  simpa only [rieszPotentialKernel_apply] using
    tendsto_besselPotentialKernel_nhds_zero_sectorLeft hα0 hαn hx hε0 hεπ

end SectorLimit

end Papers.arxiv_2311_05095
end
