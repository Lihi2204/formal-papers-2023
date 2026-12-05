module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, T. Raja Sekhar, "On a
   degenerate boundary value problem to relativistic magnetohydrodynamics with a general
   pressure law", arXiv:2306.13974, https://arxiv.org/abs/2306.13974. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2306_13974.HodographRegularity
public import Papers.arxiv_2306_13974.PicardIteration

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.Compact

/-!
# Corner Compatibility and Necessity for the Homogenized Hodograph System

Corner Taylor analysis along `χ = 0` at `(0, 0)` for the RMHD-form homogenized singular hyperbolic
system (equation (4.20) of Barthwal and Raja Sekhar, `arXiv:2306.13974v1`). Establishes even-`C²`
Taylor remainder estimates, the RMHD-form boundary value problem structure `HomogenizedCornerBVP`,
the integrating-factor singular ODE estimate `singular_ode_bound`, and necessity of the second-
and third-order corner compatibility conditions for classical `C¹` solutions. The fourth-order
Taylor bootstrap and classical `C¹` existence theorem live in
`Papers/arxiv_2306_13974/CornerExistence.lean`.

## Main declarations

- `abs_sub_zero_le_sq_of_contDiffOn_two`, `abs_comp_sqrt_one_sub_sq_sub_quad_le`
- `homLam`, `homE₁`, `homE₂`, `homLam_def`, `homE₁_def`, `homE₂_def`, `HomogenizedCornerBVP`
- `cornerBeta2`, `cornerBeta3`, `cornerBeta4`, `cornerV2`, `cornerV3`, `cornerV4`
- `corner_alg_v2`, `corner_alg_b2`, `corner_alg_v3`, `corner_alg_b3`, `corner_alg_v4`,
  `corner_alg_b4`
- `singular_ode_bound`
- `necessity_corner_compat_order2`, `necessity_corner_compat_order3`

## Source correspondence

Formalizes and repairs the corner compatibility analysis in Section 4.3 of Barthwal and Raja Sekhar
(`arXiv:2306.13974v1`, `main.tex`, equations `eq: 4.19`, `eq: 4.20`,
and Theorem `t: 4.1`).

## Formalization Notes

Under first-order compatibility `b₁(0) = b₁'(0) = 0` alone, no classical `C¹` solution exists
unless the higher-order corner compatibility equations `2 β₂ = -c₂(0) a₀(0)` and
`6 β₃ = -5 a₀'(0) / F(0)` hold (proved necessary below); together with the fourth-order condition
on `b₁'` they yield a unique classical `C¹` solution on `[0, δ] × [0, δ]` in
`Papers/arxiv_2306_13974/CornerExistence.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_13974

open Filter MeasureTheory Set Topology

/-! ### 1. Even-`C²` Composition Taylor Remainder Estimates -/

private lemma abs_sub_linear_le_sq_of_contDiffOn_two {f : ℝ → ℝ} {U : Set ℝ} {a b : ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hsub : Icc a b ⊆ U) :
    ∃ M ≥ 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |f x - (f y + deriv f y * (x - y))| ≤ M * (x - y) ^ 2 := by
  have hf1 : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (m := 1) (by norm_num)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf1.deriv_of_isOpen hU (m := 0) (by norm_num)).continuousOn.mono hsub)
  refine ⟨max B 0, le_max_right _ _, fun x hx y hy ↦ ?_⟩
  have hB' : ∀ z ∈ Icc a b, |deriv (deriv f) z| ≤ max B 0 := fun z hz ↦
    ((by simpa [Real.norm_eq_abs] using hB z hz) : |deriv (deriv f) z| ≤ B).trans (le_max_left _ _)
  have hd : ∀ z ∈ Icc a b, HasDerivAt f (deriv f z) z := fun z hz ↦
    ((hf.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by norm_num)).hasDerivAt
  have hd2 : ∀ z ∈ Icc a b, HasDerivAt (deriv f) (deriv (deriv f) z) z := fun z hz ↦
    ((hf1.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by norm_num)).hasDerivAt
  have hseg : uIcc y x ⊆ Icc a b := (convex_Icc a b).ordConnected.uIcc_subset hy hx
  have hlip : ∀ z ∈ uIcc y x, |deriv f z - deriv f y| ≤ max B 0 * |x - y| := fun z hz ↦ by
    have hzsub : uIcc y z ⊆ Icc a b := (convex_Icc a b).ordConnected.uIcc_subset hy (hseg hz)
    have hm := (convex_uIcc y z).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv f) (f' := deriv (deriv f)) (C := max B 0)
      (fun w hw ↦ (hd2 w (hzsub hw)).hasDerivWithinAt)
      (fun w hw ↦ by simpa [Real.norm_eq_abs] using hB' w (hzsub hw))
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
    have hzy : |z - y| ≤ |x - y| := by
      rcases le_total y x with hle | hle
      · rw [Set.uIcc_of_le hle] at hz
        rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hz.2]
      · rw [Set.uIcc_of_ge hle] at hz
        rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_nonpos (sub_nonpos.mpr hle)]
        linarith [hz.1]
    exact hm.trans (mul_le_mul_of_nonneg_left hzy (le_max_right _ _))
  let φ : ℝ → ℝ := fun z ↦ f z - (f y + deriv f y * (z - y))
  have hφ : ∀ z ∈ uIcc y x, HasDerivWithinAt φ (deriv f z - deriv f y) (uIcc y x) z := fun z hz ↦ by
    have hl : HasDerivAt (fun w : ℝ ↦ f y + deriv f y * (w - y)) (deriv f y) z :=
      ((hasDerivAt_id z |>.sub_const y |>.const_mul (deriv f y)).const_add (f y)).congr_deriv
        (by ring)
    exact ((hd z (hseg hz)).sub hl).hasDerivWithinAt
  have hm := (convex_uIcc y x).norm_image_sub_le_of_norm_hasDerivWithin_le hφ
    (fun z hz ↦ by simpa [Real.norm_eq_abs] using hlip z hz) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [show φ y = 0 by simp [φ], sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hm
  exact hm.trans_eq (by rw [mul_assoc, ← sq, sq_abs])

/-- Second-order vanishing at `0` for a `C²` function with zero first derivative at `0`. -/
theorem abs_sub_zero_le_sq_of_contDiffOn_two {h : ℝ → ℝ} {δ₀ δ : ℝ}
    (hδ : 0 < δ) (hδ_lt : δ < δ₀) (hh : ContDiffOn ℝ 2 h (Ioo (-δ₀) δ₀))
    (hd0 : deriv h 0 = 0) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 δ, |h t - h 0| ≤ C * t ^ 2 := by
  have hsub : Icc 0 δ ⊆ Ioo (-δ₀) δ₀ := fun t ht ↦ ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 hδ_lt⟩
  obtain ⟨M, hM, hbd⟩ := abs_sub_linear_le_sq_of_contDiffOn_two isOpen_Ioo hh hsub
  exact ⟨M, hM, fun t ht ↦ by simpa [hd0] using hbd t ht 0 ⟨le_rfl, hδ.le⟩⟩

/-- Fourth-order Taylor remainder for the even `C²` composition `t ↦ g (√(1 - t²))` near `t = 0`:
`C²` regularity of `g` near `1` alone yields `deriv h 0 = 0`, `deriv (deriv h) 0 = -deriv g 1`,
and `|h t - (h 0 + (deriv (deriv h) 0 / 2) * t²)| ≤ C * t⁴` on `[0, δ]`. -/
theorem abs_comp_sqrt_one_sub_sq_sub_quad_le {g : ℝ → ℝ} {η δ : ℝ}
    (hη : η ∈ Ioo 0 1) (hg : ContDiffOn ℝ 2 g (Ioo (1 - η) (1 + η)))
    (hδ_pos : 0 < δ) (hδ_sq : δ ^ 2 < η) (hδ_half : δ ≤ 1 / 2) :
    let h : ℝ → ℝ := fun t ↦ g (Real.sqrt (1 - t ^ 2))
    deriv h 0 = 0 ∧ deriv (deriv h) 0 = -deriv g 1 ∧
      ∃ C ≥ 0, ∀ t ∈ Icc 0 δ, |h t - (h 0 + (deriv (deriv h) 0 / 2) * t ^ 2)| ≤ C * t ^ 4 := by
  intro h; set q : ℝ → ℝ := fun t ↦ Real.sqrt (1 - t ^ 2)
  have hg1 : ContDiffOn ℝ 1 (deriv g) (Ioo (1 - η) (1 + η)) :=
    hg.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)
  have hq_mem : ∀ t ∈ Ioo (-δ) δ, q t ∈ Ioo (1 - η) (1 + η) := fun t ht ↦ by
    have h1mt : 1 - η < 1 - t ^ 2 := by nlinarith [sq_lt_sq' ht.1 ht.2]
    have hle1 : q t ≤ 1 := (Real.sqrt_le_sqrt (by nlinarith : 1 - t ^ 2 ≤ 1)).trans_eq Real.sqrt_one
    refine ⟨?_, by linarith [hη.1]⟩
    rw [← Real.sqrt_sq (by linarith [hη.2] : 0 ≤ 1 - η)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [hη.1, hη.2])
  have hq_d : ∀ t ∈ Ioo (-δ) δ, HasDerivAt q (-t / q t) t := fun t ht ↦ by
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hδ_half]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    exact (h1.sqrt hpos.ne').congr_deriv (by
      have hqne : q t ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'; dsimp only [q]; field_simp [hqne])
  have hh_d : ∀ t ∈ Ioo (-δ) δ, HasDerivAt h (deriv g (q t) * (-t / q t)) t := fun t ht ↦
    (((hg.contDiffAt (isOpen_Ioo.mem_nhds (hq_mem t ht))).differentiableAt
      (by norm_num)).hasDerivAt).comp t (hq_d t ht)
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩
  have hd1 : deriv h 0 = 0 := by rw [(hh_d 0 h0_mem).deriv]; simp
  have hd2 : deriv (deriv h) 0 = -deriv g 1 := by
    have hq0 : q 0 = 1 := by simp [q]
    have hq_d0 : HasDerivAt q 0 0 := by simpa [hq0] using hq_d 0 h0_mem
    have hdg_d0 : HasDerivAt (fun t ↦ deriv g (q t)) 0 0 := by
      have h1 : (1 : ℝ) ∈ Ioo (1 - η) (1 + η) := ⟨by linarith [hη.1], by linarith [hη.1]⟩
      have hd : HasDerivAt (deriv g) (deriv (deriv g) (q 0)) (q 0) := by
        rw [hq0]; exact ((hg1.contDiffAt (isOpen_Ioo.mem_nhds h1)).differentiableAt
          (by norm_num)).hasDerivAt
      simpa [Function.comp_def] using hd.comp 0 hq_d0
    have hrat_d0 : HasDerivAt (fun t ↦ -t / q t) (-1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).neg).fun_div hq_d0 (by simp [hq0])).congr_deriv (by simp [hq0])
    have hmul : HasDerivAt (fun t ↦ deriv g (q t) * (-t / q t)) (-deriv g 1) 0 := by
      simpa [hq0] using hdg_d0.fun_mul hrat_d0
    have hev : deriv h =ᶠ[𝓝 0] fun t ↦ deriv g (q t) * (-t / q t) :=
      Filter.Eventually.mono (Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos) fun t ht ↦
        (hh_d t ht).deriv
    exact (hmul.congr_of_eventuallyEq hev).deriv
  have hsub : Icc (1 - δ ^ 2) 1 ⊆ Ioo (1 - η) (1 + η) := fun x hx ↦
    ⟨lt_of_lt_of_le (by linarith) hx.1, lt_of_le_of_lt hx.2 (by linarith [hη.1])⟩
  obtain ⟨M, hM, hg_bd⟩ := abs_sub_linear_le_sq_of_contDiffOn_two isOpen_Ioo hg hsub
  refine ⟨hd1, hd2, M + |deriv g 1| / 2, by positivity, fun t ht ↦ ?_⟩
  have h1mt_nn : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hδ_half]
  have hq_nn : 0 ≤ q t := Real.sqrt_nonneg _
  have hq_le1 : q t ≤ 1 := (Real.sqrt_le_sqrt (by nlinarith : 1 - t ^ 2 ≤ 1)).trans_eq Real.sqrt_one
  have hq_ge : 1 - t ^ 2 ≤ q t := by
    rw [← Real.sqrt_sq h1mt_nn]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hq_Icc : q t ∈ Icc (1 - δ ^ 2) 1 :=
    ⟨by nlinarith [sq_le_sq' (by linarith [ht.1, hδ_pos]) ht.2], hq_le1⟩
  have hu_le : 1 - q t ≤ t ^ 2 := by linarith
  have hu_rem : |1 - q t - t ^ 2 / 2| ≤ t ^ 4 / 2 := by
    have hpos : 0 < 1 + q t := by linarith
    have hid : 1 - q t - t ^ 2 / 2 = t ^ 4 / (2 * (1 + q t) ^ 2) := by
      have hsq : (q t) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1mt_nn
      field_simp [hpos.ne']; nlinarith
    rw [hid, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hsplit : h t - (h 0 + (deriv (deriv h) 0 / 2) * t ^ 2) =
      (g (q t) - (g 1 + deriv g 1 * (q t - 1))) - deriv g 1 * (1 - q t - t ^ 2 / 2) := by
    rw [hd2, show h 0 = g 1 by simp [h]]; dsimp only [h, q]; ring
  have hg_est : |g (q t) - (g 1 + deriv g 1 * (q t - 1))| ≤ M * t ^ 4 :=
    (hg_bd (q t) hq_Icc 1 ⟨by nlinarith, le_rfl⟩).trans
      (mul_le_mul_of_nonneg_left (by nlinarith : (q t - 1) ^ 2 ≤ t ^ 4) hM)
  rw [hsplit]
  have htri := abs_sub (g (q t) - (g 1 + deriv g 1 * (q t - 1))) (deriv g 1 * (1 - q t - t ^ 2 / 2))
  rw [abs_mul] at htri
  linarith [mul_le_mul_of_nonneg_left hu_rem (abs_nonneg (deriv g 1))]

/-! ### 2. RMHD-Form Homogenized BVP and Corner Compatibility Constants -/

/-- Characteristic speed `λ(t) = 2 t² √(1 - t²) / F(t)` in the homogenized system (4.20). -/
def homLam (F : ℝ → ℝ) (t : ℝ) : ℝ := 2 * t ^ 2 * Real.sqrt (1 - t ^ 2) / F t
/-- Inhomogeneous forcing `E₁(t, χ)` of the `U`-equation in the homogenized system (4.20). -/
def homE₁ (F c₂ a₀ a₁ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -c₂ p.1 * a₀ p.2 -
    (2 * p.1 * Real.sqrt (1 - p.1 ^ 2) / F p.1) * (deriv a₀ p.2 - deriv a₁ p.2 * p.1) -
    a₁ p.2 * p.1 ^ 3 / F p.1
/-- Inhomogeneous forcing `E₂(t, χ)` of the `V`-equation in the homogenized system (4.20). -/
def homE₂ (F c₂ a₀ a₁ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -c₂ p.1 * a₀ p.2 + a₁ p.2 * p.1 ^ 3 / F p.1
/-- Second-order corner Taylor coefficient `β₂ = -c₂(0) a₀(0) / 2` of `b₁`. -/
def cornerBeta2 (c₂₀ a₀₀ : ℝ) : ℝ := -(c₂₀ * a₀₀) / 2
/-- Third-order corner Taylor coefficient `β₃ = -5 a₀'(0) / (6 F(0))` of `b₁`. -/
def cornerBeta3 (F₀ a₀'₀ : ℝ) : ℝ := -(5 * a₀'₀) / (6 * F₀)
/-- Fourth-order corner Taylor coefficient `β₄` of `b₁`. -/
def cornerBeta4 (F₀ c₂₀ c₂''₀ a₀₀ a₁'₀ : ℝ) : ℝ :=
  ((c₂₀ ^ 2 - c₂''₀) * a₀₀) / 8 + (7 * a₁'₀) / (12 * F₀)
/-- Second-order corner Taylor coefficient `v₂ = β₂` of `V(t, 0)`. -/
def cornerV2 (c₂₀ a₀₀ : ℝ) : ℝ := cornerBeta2 c₂₀ a₀₀
/-- Third-order corner Taylor coefficient `v₃ = -β₃ / 5` of `V(t, 0)`. -/
def cornerV3 (F₀ a₀'₀ : ℝ) : ℝ := -cornerBeta3 F₀ a₀'₀ / 5
/-- Fourth-order corner Taylor coefficient `v₄` of `V(t, 0)`. -/
def cornerV4 (F₀ c₂₀ c₂''₀ a₀₀ a₁'₀ : ℝ) : ℝ :=
  -cornerBeta4 F₀ c₂₀ c₂''₀ a₀₀ a₁'₀ / 7 + ((c₂₀ ^ 2 - c₂''₀) * a₀₀) / 7

/-- Defining formula for `homLam`. -/
theorem homLam_def (F : ℝ → ℝ) (t : ℝ) :
    homLam F t = 2 * t ^ 2 * Real.sqrt (1 - t ^ 2) / F t := by rfl
/-- Defining formula for `homE₁`. -/
theorem homE₁_def (F c₂ a₀ a₁ : ℝ → ℝ) (p : ℝ × ℝ) :
    homE₁ F c₂ a₀ a₁ p = -c₂ p.1 * a₀ p.2 -
      (2 * p.1 * Real.sqrt (1 - p.1 ^ 2) / F p.1) * (deriv a₀ p.2 - deriv a₁ p.2 * p.1) -
      a₁ p.2 * p.1 ^ 3 / F p.1 := by rfl
/-- Defining formula for `homE₂`. -/
theorem homE₂_def (F c₂ a₀ a₁ : ℝ → ℝ) (p : ℝ × ℝ) :
    homE₂ F c₂ a₀ a₁ p = -c₂ p.1 * a₀ p.2 + a₁ p.2 * p.1 ^ 3 / F p.1 := by rfl
/-- Defining formula for `cornerBeta2`. -/
theorem cornerBeta2_def (c₂₀ a₀₀ : ℝ) : cornerBeta2 c₂₀ a₀₀ = -(c₂₀ * a₀₀) / 2 := by rfl
/-- Defining formula for `cornerBeta3`. -/
theorem cornerBeta3_def (F₀ a₀'₀ : ℝ) : cornerBeta3 F₀ a₀'₀ = -(5 * a₀'₀) / (6 * F₀) := by rfl
/-- Defining formula for `cornerBeta4`. -/
theorem cornerBeta4_def (F₀ c₂₀ c₂''₀ a₀₀ a₁'₀ : ℝ) :
    cornerBeta4 F₀ c₂₀ c₂''₀ a₀₀ a₁'₀ =
      ((c₂₀ ^ 2 - c₂''₀) * a₀₀) / 8 + (7 * a₁'₀) / (12 * F₀) := by rfl
/-- Defining formula for `cornerV2`. -/
theorem cornerV2_def (c₂₀ a₀₀ : ℝ) : cornerV2 c₂₀ a₀₀ = cornerBeta2 c₂₀ a₀₀ := by rfl
/-- Defining formula for `cornerV3`. -/
theorem cornerV3_def (F₀ a₀'₀ : ℝ) : cornerV3 F₀ a₀'₀ = -cornerBeta3 F₀ a₀'₀ / 5 := by rfl
/-- Defining formula for `cornerV4`. -/
theorem cornerV4_def (F₀ c₂₀ c₂''₀ a₀₀ a₁'₀ : ℝ) :
    cornerV4 F₀ c₂₀ c₂''₀ a₀₀ a₁'₀ =
      -cornerBeta4 F₀ c₂₀ c₂''₀ a₀₀ a₁'₀ / 7 + ((c₂₀ ^ 2 - c₂''₀) * a₀₀) / 7 := by rfl

/-- Coefficients and boundary traces of the RMHD-form homogenized singular hyperbolic boundary
value problem eq. (4.20) on `[0, δ₀]` (`0 < δ₀ ≤ 1/2`). -/
structure HomogenizedCornerBVP where
  /-- Initial side length `δ₀ ∈ (0, 1/2]`. -/
  δ₀ : ℝ
  /-- Positivity of `δ₀`. -/
  hδ₀_pos : 0 < δ₀
  /-- Upper bound `δ₀ ≤ 1/2` ensuring `1 - t² ≥ 3/4` on `[0, δ₀]`. -/
  hδ₀_half : δ₀ ≤ 1 / 2
  /-- Positive hodograph denominator `F(t)`. -/
  F : ℝ → ℝ
  /-- Linear coupling coefficient `c₁(t)`. -/
  c₁ : ℝ → ℝ
  /-- Linear damping coefficient `c₂(t)`. -/
  c₂ : ℝ → ℝ
  /-- Second derivative `c₂''(0)` in the quadratic expansion of `c₂`. -/
  c₂_d2 : ℝ
  /-- Continuity of `F` on `[0, δ₀]`. -/
  F_cont : ContinuousOn F (Icc 0 δ₀)
  /-- Strict positivity of `F` on `[0, δ₀]`. -/
  F_pos : ∀ t ∈ Icc 0 δ₀, 0 < F t
  /-- Quadratic Taylor remainder for `1 / F` at `0`. -/
  invF_taylor : ∃ C ≥ 0, ∀ t ∈ Icc 0 δ₀, |1 / F t - 1 / F 0| ≤ C * t ^ 2
  /-- Continuity of `c₁` on `[0, δ₀]`. -/
  c₁_cont : ContinuousOn c₁ (Icc 0 δ₀)
  /-- Continuity of `c₂` on `[0, δ₀]`. -/
  c₂_cont : ContinuousOn c₂ (Icc 0 δ₀)
  /-- Fourth-order Taylor remainder for `c₂` at `0`. -/
  c₂_taylor : ∃ C ≥ 0, ∀ t ∈ Icc 0 δ₀, |c₂ t - (c₂ 0 + (c₂_d2 / 2) * t ^ 2)| ≤ C * t ^ 4
  /-- Open domain in `χ` containing `[0, δ₀]` on which `a₀, a₁` are `C²`. -/
  Uχ : Set ℝ
  /-- Openness of `Uχ`. -/
  hUχ_open : IsOpen Uχ
  /-- Containment `[0, δ₀] ⊆ Uχ`. -/
  hUχ_sub : Icc 0 δ₀ ⊆ Uχ
  /-- Zeroth-order sonic boundary trace `a₀(χ)`. -/
  a₀ : ℝ → ℝ
  /-- First-order sonic boundary trace `a₁(χ)`. -/
  a₁ : ℝ → ℝ
  /-- `C²` regularity of `a₀` on `Uχ`. -/
  a₀_smooth : ContDiffOn ℝ 2 a₀ Uχ
  /-- `C²` regularity of `a₁` on `Uχ`. -/
  a₁_smooth : ContDiffOn ℝ 2 a₁ Uχ
  /-- Homogenized characteristic boundary trace `b₁(t)`. -/
  b₁ : ℝ → ℝ
  /-- Derivative `b₁'(t)` on `[0, δ₀]`. -/
  b₁' : ℝ → ℝ
  /-- Vanishing `b₁(0) = 0`. -/
  b₁_zero : b₁ 0 = 0
  /-- Vanishing `b₁'(0) = 0`. -/
  b₁'_zero : b₁' 0 = 0
  /-- Continuity of `b₁'` on `[0, δ₀]`. -/
  b₁'_cont : ContinuousOn b₁' (Icc 0 δ₀)
  /-- Differentiability `HasDerivWithinAt b₁ (b₁' s) (Icc 0 δ₀) s` on `[0, δ₀]`. -/
  b₁_deriv : ∀ s ∈ Icc 0 δ₀, HasDerivWithinAt b₁ (b₁' s) (Icc 0 δ₀) s

/-- Algebraic balance at order `s` for the `V`-equation corner coefficient `v₂`. -/
theorem corner_alg_v2 (c₂₀ a₀₀ : ℝ) :
    2 * cornerV2 c₂₀ a₀₀ = (cornerV2 c₂₀ a₀₀ - cornerBeta2 c₂₀ a₀₀) / 2 - c₂₀ * a₀₀ := by
  rw [cornerV2_def, cornerBeta2_def]; ring

/-- Algebraic balance at order `s` for the `U`-equation corner coefficient `β₂`. -/
theorem corner_alg_b2 (c₂₀ a₀₀ : ℝ) :
    2 * cornerBeta2 c₂₀ a₀₀ = (cornerBeta2 c₂₀ a₀₀ - cornerV2 c₂₀ a₀₀) / 2 - c₂₀ * a₀₀ := by
  rw [cornerV2_def, cornerBeta2_def]; ring

/-- Algebraic balance at order `s²` for the `V`-equation corner coefficient `v₃`. -/
theorem corner_alg_v3 (F₀ a₀'₀ : ℝ) :
    3 * cornerV3 F₀ a₀'₀ = (cornerV3 F₀ a₀'₀ - cornerBeta3 F₀ a₀'₀) / 2 := by
  rw [cornerV3_def]; ring

/-- Algebraic balance at order `s²` for the `U`-equation corner coefficient `β₃`. -/
theorem corner_alg_b3 {F₀ : ℝ} (hF₀ : F₀ ≠ 0) (a₀'₀ : ℝ) :
    3 * cornerBeta3 F₀ a₀'₀ = (cornerBeta3 F₀ a₀'₀ - cornerV3 F₀ a₀'₀) / 2 - 2 * a₀'₀ / F₀ := by
  rw [cornerV3_def, cornerBeta3_def]; field_simp [hF₀]; ring

/-- Algebraic balance at order `s³` for the `V`-equation corner coefficient `v₄`. -/
theorem corner_alg_v4 (F₀ c₂₀ c₂''₀ a₀₀ a₁'₀ : ℝ) :
    4 * cornerV4 F₀ c₂₀ c₂''₀ a₀₀ a₁'₀ =
      (cornerV4 F₀ c₂₀ c₂''₀ a₀₀ a₁'₀ - cornerBeta4 F₀ c₂₀ c₂''₀ a₀₀ a₁'₀) / 2 -
        c₂₀ * cornerV2 c₂₀ a₀₀ - (c₂''₀ / 2) * a₀₀ := by
  rw [cornerV4_def, cornerV2_def, cornerBeta2_def]; ring

/-- Algebraic balance at order `s³` for the `U`-equation corner coefficient `β₄`. -/
theorem corner_alg_b4 {F₀ : ℝ} (hF₀ : F₀ ≠ 0) (c₂₀ c₂''₀ a₀₀ a₁'₀ : ℝ) :
    4 * cornerBeta4 F₀ c₂₀ c₂''₀ a₀₀ a₁'₀ =
      (cornerBeta4 F₀ c₂₀ c₂''₀ a₀₀ a₁'₀ - cornerV4 F₀ c₂₀ c₂''₀ a₀₀ a₁'₀) / 2 -
        c₂₀ * cornerBeta2 c₂₀ a₀₀ - (c₂''₀ / 2) * a₀₀ + 2 * a₁'₀ / F₀ := by
  rw [cornerV4_def, cornerBeta4_def, cornerBeta2_def]; field_simp [hF₀]; ring

/-! ### 3. Singular ODE Integrating-Factor Estimate and Necessity of Compatibility -/

/-- Integrating-factor estimate for the singular linear ODE `R'(s) - R(s) / (2 s) = O(s^{n+1})`:
any `C¹` remainder `R` vanishing at least linearly at `0` satisfies
`|R(s)| ≤ (2 C / (2 n + 3)) s^{n+2}` on `[0, r]`. -/
theorem singular_ode_bound {r C A : ℝ} {n : ℕ} {R R' : ℝ → ℝ}
    (hr : 0 < r) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hR_c : ContinuousOn R (Icc 0 r)) (hR'_c : ContinuousOn R' (Icc 0 r))
    (hRd : ∀ s ∈ Icc 0 r, HasDerivWithinAt R (R' s) (Icc 0 r) s)
    (hR_lin : ∀ s ∈ Icc 0 r, |R s| ≤ A * s)
    (hode : ∀ s ∈ Ioc 0 r, |R' s - R s / (2 * s)| ≤ C * s ^ (n + 1)) :
    ∀ s ∈ Icc 0 r, |R s| ≤ (2 * C / (2 * n + 3 : ℝ)) * s ^ (n + 2) := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hspos
  · have h0 := hR_lin 0 ⟨le_rfl, hr.le⟩; simp only [mul_zero, abs_nonpos_iff] at h0; simp [h0]
  · set Q : ℝ → ℝ := fun u ↦ R u / Real.sqrt u
    have hden : (0 : ℝ) < 2 * n + 3 := by positivity
    have hQ_bound : ∀ ε ∈ Ioo 0 s,
        |Q s| ≤ (2 * C / (2 * n + 3 : ℝ)) * s ^ (n + 1) * Real.sqrt s + A * Real.sqrt ε := by
      intro ε hε
      have hsub : Icc ε s ⊆ Icc 0 r := Icc_subset_Icc hε.1.le hs.2
      have hsq_c : ContinuousOn Real.sqrt (Icc ε s) := Real.continuous_sqrt.continuousOn
      have hQ_c : ContinuousOn Q (Icc ε s) :=
        (hR_c.mono hsub).div hsq_c fun u hu ↦ (Real.sqrt_pos.mpr (lt_of_lt_of_le hε.1 hu.1)).ne'
      have hQ_d : ∀ u ∈ Ioo ε s, HasDerivAt Q ((R' u - R u / (2 * u)) / Real.sqrt u) u := by
        intro u hu; have hupos : 0 < u := lt_trans hε.1 hu.1
        have hsqne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hupos).ne'
        have h1 := (hRd u (hsub (Ioo_subset_Icc_self hu))).hasDerivAt
          (Icc_mem_nhds hupos (lt_of_lt_of_le hu.2 hs.2))
        exact (h1.fun_div (Real.hasDerivAt_sqrt hupos.ne') hsqne).congr_deriv (by
          have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hupos.le
          field_simp [hupos.ne', hsqne]; ring_nf; rw [hsq]; ring)
      have hQ'_c : ContinuousOn (fun u ↦ (R' u - R u / (2 * u)) / Real.sqrt u) (Icc ε s) :=
        ((hR'_c.mono hsub).sub ((hR_c.mono hsub).div
          (continuous_const.mul continuous_id).continuousOn
          fun u hu ↦ mul_ne_zero two_ne_zero (lt_of_lt_of_le hε.1 hu.1).ne')).div hsq_c
          fun u hu ↦ (Real.sqrt_pos.mpr (lt_of_lt_of_le hε.1 hu.1)).ne'
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le hQ_c hQ_d
        (hQ'_c.intervalIntegrable_of_Icc hε.2.le)
      have hmaj_c : ContinuousOn (fun u ↦ C * u ^ (n + 1) / Real.sqrt u) (Icc ε s) :=
        (continuousOn_const.mul (continuous_pow (n + 1)).continuousOn).div hsq_c
          fun u hu ↦ (Real.sqrt_pos.mpr (lt_of_lt_of_le hε.1 hu.1)).ne'
      have hmaj_ftc : (∫ u in ε..s, C * u ^ (n + 1) / Real.sqrt u) =
          (2 * C / (2 * n + 3 : ℝ)) * (s ^ (n + 1) * Real.sqrt s -
            ε ^ (n + 1) * Real.sqrt ε) := by
        have hF_c : ContinuousOn
            (fun x ↦ (2 * C / (2 * n + 3 : ℝ)) * (x ^ (n + 1) * Real.sqrt x)) (Icc ε s) :=
          continuousOn_const.mul ((continuous_pow (n + 1)).continuousOn.mul hsq_c)
        have hF_d : ∀ u ∈ Ioo ε s,
            HasDerivAt (fun x ↦ (2 * C / (2 * n + 3 : ℝ)) * (x ^ (n + 1) * Real.sqrt x))
              (C * u ^ (n + 1) / Real.sqrt u) u := fun u hu ↦ by
          have hupos : 0 < u := lt_trans hε.1 hu.1
          have hsqne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hupos).ne'
          exact (((hasDerivAt_pow (n + 1) u).fun_mul (Real.hasDerivAt_sqrt hupos.ne')).const_mul
            (2 * C / (2 * n + 3 : ℝ))).congr_deriv (by
            have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hupos.le
            have hp : u ^ (n + 1) = u ^ n * u := pow_succ u n
            push_cast; field_simp [hden.ne', hsqne]; rw [hp, hsq]; ring)
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le hF_c hF_d
          (hmaj_c.intervalIntegrable_of_Icc hε.2.le)
        rw [h]; ring
      have habs_int : |Q s - Q ε| ≤ (2 * C / (2 * n + 3 : ℝ)) * s ^ (n + 1) * Real.sqrt s := by
        rw [← hftc]
        have h1 := (intervalIntegral.abs_integral_le_integral_abs hε.2.le).trans
          (intervalIntegral.integral_mono_on hε.2.le
            (hQ'_c.intervalIntegrable_of_Icc (μ := volume) hε.2.le).abs
            (hmaj_c.intervalIntegrable_of_Icc (μ := volume) hε.2.le) fun u hu ↦ by
              have hupos : 0 < u := lt_of_lt_of_le hε.1 hu.1
              rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hupos)]
              exact div_le_div_of_nonneg_right (hode u ⟨hupos, hu.2.trans hs.2⟩)
                (Real.sqrt_nonneg u))
        rw [hmaj_ftc] at h1
        have hnn : 0 ≤ (2 * C / (2 * n + 3 : ℝ)) * (ε ^ (n + 1) * Real.sqrt ε) := by
          positivity [hε.1]
        linarith
      have hQε : |Q ε| ≤ A * Real.sqrt ε := by
        dsimp only [Q]; rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hε.1)]
        exact (div_le_div_of_nonneg_right (hR_lin ε ⟨hε.1.le, hε.2.le.trans hs.2⟩)
          (Real.sqrt_nonneg ε)).trans_eq (by
          have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.1.le
          field_simp [(Real.sqrt_pos.mpr hε.1).ne']; nlinarith)
      linarith [abs_sub_abs_le_abs_sub (Q s) (Q ε)]
    have hQs_le : |Q s| ≤ (2 * C / (2 * n + 3 : ℝ)) * s ^ (n + 1) * Real.sqrt s := by
      by_contra hgt; push Not at hgt
      set η := |Q s| - (2 * C / (2 * n + 3 : ℝ)) * s ^ (n + 1) * Real.sqrt s
      have hη : 0 < η := by linarith
      set ε := min (s / 2) ((η / (2 * (A + 1))) ^ 2)
      have hε_pos : 0 < ε := lt_min (half_pos hspos) (sq_pos_of_pos (by positivity))
      have hsq_le : Real.sqrt ε ≤ η / (2 * (A + 1)) :=
        (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
      have hA_lt : A * Real.sqrt ε < η := by
        have h1 := (mul_le_mul_of_nonneg_left hsq_le hA).trans_lt
          (mul_lt_mul_of_pos_right (show A < A + 1 by linarith) (by positivity))
        have h3 : (A + 1) * (η / (2 * (A + 1))) = η / 2 := by
          field_simp [show A + 1 ≠ 0 by linarith]
        linarith
      linarith [hQ_bound ε ⟨hε_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hspos)⟩]
    have hRs : |R s| = |Q s| * Real.sqrt s := by
      dsimp only [Q]; rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hspos),
        div_mul_cancel₀ _ (Real.sqrt_pos.mpr hspos).ne']
    rw [hRs]
    exact (mul_le_mul_of_nonneg_right hQs_le (Real.sqrt_nonneg s)).trans_eq (by
      rw [mul_assoc, Real.mul_self_sqrt hspos.le, pow_succ]; ring)

private lemma eq_div_succ_of_deriv_div_pow_tendsto {δ L β : ℝ} {k : ℕ} {f g : ℝ → ℝ}
    (hδ : 0 < δ) (hk : 1 ≤ k) (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hg_c : ContinuousOn g (Icc 0 δ))
    (hfd : ∀ s ∈ Icc 0 δ, HasDerivWithinAt f (g s) (Icc 0 δ) s)
    (hg_lim : Tendsto (fun s ↦ g s / s ^ k) (𝓝[Ioc 0 δ] 0) (𝓝 L))
    (hf_lim : Tendsto (fun s ↦ f s / s ^ (k + 1)) (𝓝[Ioc 0 δ] 0) (𝓝 β)) :
    (k + 1 : ℝ) * β = L := by
  have hne : (𝓝[Ioc 0 δ] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioc hδ.ne]; exact ⟨le_rfl, hδ.le⟩)
  have hlim' : Tendsto (fun s ↦ f s / s ^ (k + 1)) (𝓝[Ioc 0 δ] 0) (𝓝 (L / (k + 1 : ℝ))) := by
    rw [Metric.tendsto_nhdsWithin_nhds] at hg_lim ⊢
    intro ε hε; obtain ⟨r, hr, hrbd⟩ := hg_lim ε hε
    refine ⟨r, hr, fun s hs hdist ↦ ?_⟩
    have hs_lt : s < r := by rwa [Real.dist_eq, sub_zero, abs_of_pos hs.1] at hdist
    have hsub : Icc 0 s ⊆ Icc 0 δ := Icc_subset_Icc_right hs.2
    have hgI : IntervalIntegrable g volume 0 s :=
      (hg_c.mono hsub).intervalIntegrable_of_Icc hs.1.le
    have hftc : ∫ u in (0 : ℝ)..s, g u = f s := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le
        (fun u hu ↦ (hfd u (hsub hu)).continuousWithinAt.mono hsub)
        (fun u hu ↦ (hfd u (hsub (Ioo_subset_Icc_self hu))).hasDerivAt
          (Icc_mem_nhds hu.1 (lt_of_lt_of_le hu.2 hs.2))) hgI
      rwa [hf0, sub_zero] at h
    have hpI : ∀ c : ℝ, IntervalIntegrable (fun u : ℝ ↦ c * u ^ k) volume 0 s := fun c ↦
      (continuous_const.mul (continuous_pow k)).intervalIntegrable 0 s
    have hpVal : ∀ c : ℝ, ∫ u in (0 : ℝ)..s, c * u ^ k = c / (k + 1 : ℝ) * s ^ (k + 1) := fun c ↦ by
      rw [intervalIntegral.integral_const_mul, integral_pow]; ring
    have hsub_int : f s - L / (k + 1 : ℝ) * s ^ (k + 1) = ∫ u in (0 : ℝ)..s, (g u - L * u ^ k) := by
      rw [intervalIntegral.integral_sub hgI (hpI L), hftc, hpVal L]
    have hdiff_bd : |f s - L / (k + 1 : ℝ) * s ^ (k + 1)| ≤ ε / (k + 1 : ℝ) * s ^ (k + 1) := by
      rw [hsub_int, ← hpVal ε]
      refine (intervalIntegral.abs_integral_le_integral_abs hs.1.le).trans
        (intervalIntegral.integral_mono_on hs.1.le (hgI.sub (hpI L)).abs (hpI ε) fun u hu ↦ ?_)
      rcases eq_or_lt_of_le hu.1 with rfl | hupos
      · rw [hg0, zero_pow (Nat.one_le_iff_ne_zero.mp hk)]; simp
      · have hlt := hrbd ⟨hupos, hu.2.trans hs.2⟩ (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hupos]; exact lt_of_le_of_lt hu.2 hs_lt)
        rw [Real.dist_eq] at hlt
        have huk : 0 < u ^ k := pow_pos hupos k
        calc |g u - L * u ^ k| = |(g u / u ^ k - L) * u ^ k| := by
              congr 1; field_simp [huk.ne']
          _ = |g u / u ^ k - L| * u ^ k := by rw [abs_mul, abs_of_pos huk]
          _ ≤ ε * u ^ k := mul_le_mul_of_nonneg_right hlt.le huk.le
    have hsk : 0 < s ^ (k + 1) := pow_pos hs.1 (k + 1)
    rw [Real.dist_eq]
    have hdiv : |f s / s ^ (k + 1) - L / (k + 1 : ℝ)| ≤ ε / (k + 1 : ℝ) := by
      rw [show f s / s ^ (k + 1) - L / (k + 1 : ℝ) =
        (f s - L / (k + 1 : ℝ) * s ^ (k + 1)) / s ^ (k + 1) by field_simp [hsk.ne'],
        abs_div, abs_of_pos hsk]
      exact (div_le_iff₀ hsk).mpr hdiff_bd
    exact lt_of_le_of_lt hdiv (div_lt_self hε (by exact_mod_cast Nat.succ_le_succ hk))
  have heq : β = L / (k + 1 : ℝ) := tendsto_nhds_unique hf_lim hlim'
  rw [heq]; field_simp [show (k + 1 : ℝ) ≠ 0 by positivity]

private lemma tendsto_zero_of_abs_le_mul_pow {δ C : ℝ} {m : ℕ} {φ : ℝ → ℝ}
    (hm : 1 ≤ m) (hbd : ∀ s ∈ Ioc 0 δ, |φ s| ≤ C * s ^ m) :
    Tendsto φ (𝓝[Ioc 0 δ] 0) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun s ↦ C * s ^ m)
    (eventually_nhdsWithin_of_forall fun s hs ↦ by simpa [Real.norm_eq_abs] using hbd s hs) ?_
  have hpow : Tendsto (fun s : ℝ ↦ s ^ m) (𝓝 0) (𝓝 (0 ^ m)) :=
    (continuous_pow m).continuousAt.tendsto
  rw [zero_pow (Nat.one_le_iff_ne_zero.mp hm)] at hpow
  simpa using (hpow.mono_left nhdsWithin_le_nhds).const_mul C

private lemma abs_V_zero_snd_lin {ker : SingularHyperbolicKernel}
    {frc : SingularIntegralForcing ker} {U V Vt : ℝ × ℝ → ℝ}
    (hsol : IsHomogenizedC1Sol ker frc U V) (hVt_c : ContinuousOn Vt ker.omegaSq)
    (hVt : ∀ p ∈ ker.omegaSq, HasDerivWithinAt (fun t ↦ V (t, p.2)) (Vt p) (Icc 0 ker.δ) p.1) :
    ∃ MV ≥ 0, ∀ s ∈ Icc 0 ker.δ, |V (s, 0)| ≤ MV * s := by
  obtain ⟨B, hB⟩ := ker.isCompact_omegaSq.exists_bound_of_continuousOn hVt_c
  have h0 : (0 : ℝ) ∈ Icc 0 ker.δ := ⟨le_rfl, ker.hδ_pos.le⟩
  refine ⟨max B 0, le_max_right _ _, fun s hs ↦ ?_⟩
  have hsub : Icc 0 s ⊆ Icc 0 ker.δ := Icc_subset_Icc_right hs.2
  have hm := (convex_Icc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t ↦ V (t, 0)) (f' := fun t ↦ Vt (t, 0)) (C := max B 0)
    (fun t ht ↦ (hVt (t, 0) ⟨hsub ht, h0⟩).mono hsub)
    (fun t ht ↦ (hB (t, 0) ⟨hsub ht, h0⟩).trans (le_max_left _ _)) ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
  simpa [hsol.bc_V_zero 0 h0, Real.norm_eq_abs, abs_of_nonneg hs.1] using hm

private lemma abs_sum5_pmmmp {x₁ x₂ x₃ x₄ x₅ b₁ b₂ b₃ b₄ b₅ : ℝ}
    (h₁ : |x₁| ≤ b₁) (h₂ : |x₂| ≤ b₂) (h₃ : |x₃| ≤ b₃) (h₄ : |x₄| ≤ b₄) (h₅ : |x₅| ≤ b₅) :
    |x₁ + x₂ - x₃ - x₄ + x₅| ≤ b₁ + b₂ + b₃ + b₄ + b₅ := by
  linarith [abs_add_le (x₁ + x₂ - x₃ - x₄) x₅, abs_sub (x₁ + x₂ - x₃) x₄,
    abs_sub (x₁ + x₂) x₃, abs_add_le x₁ x₂]

private lemma abs_sum6_pmmmpm {x₁ x₂ x₃ x₄ x₅ x₆ b₁ b₂ b₃ b₄ b₅ b₆ : ℝ}
    (h₁ : |x₁| ≤ b₁) (h₂ : |x₂| ≤ b₂) (h₃ : |x₃| ≤ b₃)
    (h₄ : |x₄| ≤ b₄) (h₅ : |x₅| ≤ b₅) (h₆ : |x₆| ≤ b₆) :
    |x₁ + x₂ - x₃ - x₄ + x₅ - x₆| ≤ b₁ + b₂ + b₃ + b₄ + b₅ + b₆ := by
  linarith [abs_sub (x₁ + x₂ - x₃ - x₄ + x₅) x₆, abs_add_le (x₁ + x₂ - x₃ - x₄) x₅,
    abs_sub (x₁ + x₂ - x₃) x₄, abs_sub (x₁ + x₂) x₃, abs_add_le x₁ x₂]

private lemma pow_succ_le_mul {s δ : ℝ} (k : ℕ) (hs0 : 0 ≤ s) (hsδ : s ≤ δ) :
    s ^ (k + 1) ≤ δ * s ^ k := by
  rw [pow_succ]; exact (mul_le_mul_of_nonneg_left hsδ (pow_nonneg hs0 k)).trans_eq (mul_comm _ _)

private lemma abs_b_le_lin {ker : SingularHyperbolicKernel} (frc : SingularIntegralForcing ker)
    {s : ℝ} (hs : s ∈ Icc 0 ker.δ) : |frc.b s| ≤ (frc.M * ker.δ / 2) * s := by
  have hsq : s ^ 2 ≤ ker.δ * s := by simpa [pow_one] using pow_succ_le_mul 1 hs.1 hs.2
  calc |frc.b s| ≤ frc.M * s ^ 2 / 2 := frc.b_bound s hs
    _ = (frc.M / 2) * s ^ 2 := by ring
    _ ≤ (frc.M / 2) * (ker.δ * s) := mul_le_mul_of_nonneg_left hsq (by linarith [frc.hM_pos])
    _ = (frc.M * ker.δ / 2) * s := by ring

/-- Necessity of the second-order corner compatibility condition `2 β₂ = -c₂(0) a₀(0)`: if `(U, V)`
is any classical `C¹` solution on `ker.omegaSq` and `b₁(s) = β₂ s² + O(s³)` along `χ = 0`, then
`2 β₂ = -c₂(0) a₀(0)`. -/
theorem necessity_corner_compat_order2 {ker : SingularHyperbolicKernel}
    {frc : SingularIntegralForcing ker} {U V : ℝ × ℝ → ℝ}
    (hsol : IsHomogenizedC1Sol ker frc U V) {F a₀ a₁ : ℝ → ℝ}
    (hE₁ : frc.E₁ (0, 0) = homE₁ F ker.c₂ a₀ a₁ (0, 0))
    (hE₂ : frc.E₂ (0, 0) = homE₂ F ker.c₂ a₀ a₁ (0, 0))
    {β₂ : ℝ} (hb : ∃ C ≥ 0, ∀ s ∈ Icc 0 ker.δ, |frc.b s - β₂ * s ^ 2| ≤ C * s ^ 3) :
    2 * β₂ = -ker.c₂ 0 * a₀ 0 := by
  obtain ⟨Cb, hCb, hb_bd⟩ := hb
  obtain ⟨Ut, hUt_c, hUt, hUt0⟩ := hsol.deriv_t_U
  obtain ⟨Uχ, hUχ_c, hUχ⟩ := hsol.deriv_χ_U
  obtain ⟨Vt, hVt_c, hVt, hVt0⟩ := hsol.deriv_t_V
  have h0 : (0 : ℝ) ∈ Icc 0 ker.δ := ⟨le_rfl, ker.hδ_pos.le⟩
  have hpdeU := hsol.pde_U_on_omegaSq hUt_c hUχ_c hUt hUt0 hUχ
  have hpdeV := hsol.pde_V_on_omegaSq hVt_c hVt hVt0
  have hE₁0 : frc.E₁ (0, 0) = -ker.c₂ 0 * a₀ 0 := by rw [hE₁, homE₁_def]; simp
  have hE₂0 : frc.E₂ (0, 0) = -ker.c₂ 0 * a₀ 0 := by rw [hE₂, homE₂_def]; simp
  obtain ⟨MV, hMV, hV_lin⟩ := abs_V_zero_snd_lin hsol hVt_c hVt
  obtain ⟨BUχ, hBUχ⟩ := ker.isCompact_omegaSq.exists_bound_of_continuousOn hUχ_c
  set Mχ := max BUχ 0
  set v₂ : ℝ := (-β₂ + 2 * frc.E₂ (0, 0)) / 3
  set R : ℝ → ℝ := fun s ↦ V (s, 0) - v₂ * s ^ 2
  set R' : ℝ → ℝ := fun s ↦ Vt (s, 0) - 2 * v₂ * s
  have hR_c : ContinuousOn R (Icc 0 ker.δ) :=
    (hsol.cont_V.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hs ↦ ⟨hs, h0⟩).sub (continuousOn_const.mul (continuous_pow 2).continuousOn)
  have hR'_c : ContinuousOn R' (Icc 0 ker.δ) :=
    (hVt_c.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hs ↦ ⟨hs, h0⟩).sub (continuousOn_const.mul continuousOn_id)
  have hRd : ∀ s ∈ Icc 0 ker.δ, HasDerivWithinAt R (R' s) (Icc 0 ker.δ) s := fun s hs ↦
    (hVt (s, 0) ⟨hs, h0⟩).fun_sub (((hasDerivAt_pow 2 s).const_mul v₂).hasDerivWithinAt.congr_deriv
      (by ring))
  have hR_lin : ∀ s ∈ Icc 0 ker.δ, |R s| ≤ (MV + |v₂| * ker.δ) * s := fun s hs ↦ by
    have h2 : |v₂ * s ^ 2| ≤ |v₂| * ker.δ * s := by
      rw [abs_mul, abs_pow, abs_of_nonneg hs.1]
      have hsq : s ^ 2 ≤ ker.δ * s := by simpa [pow_one] using pow_succ_le_mul 1 hs.1 hs.2
      exact (mul_le_mul_of_nonneg_left hsq (abs_nonneg v₂)).trans_eq (by ring)
    linarith [abs_sub (V (s, 0)) (v₂ * s ^ 2), hV_lin s hs]
  have hE₂_tend : Tendsto (fun s ↦ frc.E₂ (s, 0) - frc.E₂ (0, 0)) (𝓝[Ioc 0 ker.δ] 0) (𝓝 0) := by
    have hcont : ContinuousOn (fun s ↦ frc.E₂ (s, 0)) (Icc 0 ker.δ) :=
      frc.E₂_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦ ⟨hs, h0⟩
    simpa using ((hcont 0 h0).mono Ioc_subset_Icc_self).sub_const (frc.E₂ (0, 0))
  have hR_tend : Tendsto (fun s ↦ R s / s ^ 2) (𝓝[Ioc 0 ker.δ] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨r₁, hr₁, hE₂_r⟩ := Metric.tendsto_nhdsWithin_nhds.mp hE₂_tend (ε / 2) (by positivity)
    set C₁ := Cb / 2 + (ker.K / 2) * (MV + frc.M * ker.δ / 2) + ker.K * MV
    have hC₁ : 0 ≤ C₁ := by positivity [ker.hK_pos, frc.hM_pos, ker.hδ_pos]
    set r := min (min ker.δ (r₁ / 2)) (ε / (2 * (C₁ + 1)))
    have hr_pos : 0 < r := lt_min (lt_min ker.hδ_pos (half_pos hr₁)) (by positivity)
    have hr_leδ : r ≤ ker.δ := (min_le_left _ _).trans (min_le_left _ _)
    have hode_r : ∀ s ∈ Ioc 0 r, |R' s - R s / (2 * s)| ≤ ε * s ^ 1 := fun s hs ↦ by
      have hspos : 0 < s := hs.1
      have hsδ : s ∈ Ioc 0 ker.δ := ⟨hspos, hs.2.trans hr_leδ⟩
      have hsI : s ∈ Icc 0 ker.δ := Ioc_subset_Icc_self hsδ
      have hvp := hpdeV (s, 0) ⟨hsI, h0⟩
      rw [integrandV_def, hsol.bc_U_char s hsI] at hvp
      have hid : R' s - R s / (2 * s) = (-(frc.b s - β₂ * s ^ 2) / (2 * s ^ 2) +
          ker.c₁ s * (V (s, 0) - frc.b s) - ker.c₂ s * V (s, 0) +
          (frc.E₂ (s, 0) - frc.E₂ (0, 0))) * s := by
        dsimp only [R, R', v₂]; rw [hvp]; field_simp [hspos.ne']; ring
      rw [hid, abs_mul, abs_of_pos hspos, pow_one]
      refine mul_le_mul_of_nonneg_right ?_ hspos.le
      have t1 : |-(frc.b s - β₂ * s ^ 2) / (2 * s ^ 2)| ≤ (Cb / 2) * s := by
        rw [neg_div, abs_neg, abs_div, abs_of_pos (mul_pos two_pos (sq_pos_of_pos hspos))]
        exact (div_le_div_of_nonneg_right (hb_bd s hsI) (by positivity)).trans_eq
          (by field_simp [hspos.ne'])
      have t2 : |ker.c₁ s * (V (s, 0) - frc.b s)| ≤
          (ker.K / 2) * (MV + frc.M * ker.δ / 2) * s := by
        rw [abs_mul]
        have hd : |V (s, 0) - frc.b s| ≤ (MV + frc.M * ker.δ / 2) * s := by
          linarith [abs_sub (V (s, 0)) (frc.b s), hV_lin s hsI, abs_b_le_lin frc hsI]
        exact (mul_le_mul (ker.c₁_bound s hsI) hd (abs_nonneg _)
          (by linarith [ker.hK_pos])).trans_eq (by ring)
      have t3 : |ker.c₂ s * V (s, 0)| ≤ ker.K * MV * s := by
        rw [abs_mul]
        exact (mul_le_mul (ker.c₂_bound s hsI) (hV_lin s hsI) (abs_nonneg _)
          ker.hK_pos.le).trans_eq (by ring)
      have t4 : |frc.E₂ (s, 0) - frc.E₂ (0, 0)| ≤ ε / 2 := by
        have hsr : s < r₁ :=
          (hs.2.trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hr₁)
        have hd := hE₂_r hsδ (by rwa [Real.dist_eq, sub_zero, abs_of_pos hspos])
        simpa [Real.dist_eq] using hd.le
      have hC1s : C₁ * s ≤ ε / 2 :=
        (show C₁ * s ≤ (C₁ + 1) * (ε / (2 * (C₁ + 1))) by
          nlinarith [hspos, hs.2.trans (min_le_right _ _)]).trans_eq
          (by field_simp [show C₁ + 1 ≠ 0 by linarith])
      have hsum : |-(frc.b s - β₂ * s ^ 2) / (2 * s ^ 2) + ker.c₁ s * (V (s, 0) - frc.b s) -
          ker.c₂ s * V (s, 0) + (frc.E₂ (s, 0) - frc.E₂ (0, 0))| ≤ C₁ * s + ε / 2 := by
        have h := abs_sum5_pmmmp t1 t2 t3 (show |(0 : ℝ)| ≤ 0 by simp) t4
        simpa only [sub_zero] using h.trans_eq (by dsimp only [C₁]; ring)
      linarith
    have hR_r := singular_ode_bound (n := 0) (A := MV + |v₂| * ker.δ)
      hr_pos hε.le (by positivity [ker.hδ_pos])
      (hR_c.mono (Icc_subset_Icc_right hr_leδ)) (hR'_c.mono (Icc_subset_Icc_right hr_leδ))
      (fun s hs ↦ (hRd s (Icc_subset_Icc_right hr_leδ hs)).mono (Icc_subset_Icc_right hr_leδ))
      (fun s hs ↦ hR_lin s (Icc_subset_Icc_right hr_leδ hs)) hode_r
    refine ⟨r, hr_pos, fun s hs hdist ↦ ?_⟩
    have hs_lt : s < r := by rwa [Real.dist_eq, sub_zero, abs_of_pos hs.1] at hdist
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (sq_pos_of_pos hs.1)]
    calc |R s| / s ^ 2 ≤ ((2 * ε / (2 * (0 : ℕ) + 3 : ℝ)) * s ^ 2) / s ^ 2 :=
          div_le_div_of_nonneg_right (hR_r s ⟨hs.1.le, hs_lt.le⟩) (sq_nonneg s)
      _ = 2 * ε / 3 := by field_simp [hs.1.ne']; ring
      _ < ε := by linarith
  have hb_lim : Tendsto (fun s ↦ frc.b s / s ^ 2) (𝓝[Ioc 0 ker.δ] 0) (𝓝 β₂) := by
    have h0' : Tendsto (fun s ↦ (frc.b s - β₂ * s ^ 2) / s ^ 2) (𝓝[Ioc 0 ker.δ] 0) (𝓝 0) :=
      tendsto_zero_of_abs_le_mul_pow (m := 1) le_rfl fun s hs ↦ by
        rw [abs_div, abs_of_pos (sq_pos_of_pos hs.1), pow_one]
        exact (div_le_div_of_nonneg_right (hb_bd s (Ioc_subset_Icc_self hs)) (sq_nonneg s)).trans_eq
          (by field_simp [hs.1.ne'])
    simpa using (h0'.add_const β₂).congr' (eventually_nhdsWithin_of_forall fun s hs ↦ by
      field_simp [hs.1.ne']; ring)
  have hV_lim : Tendsto (fun s ↦ V (s, 0) / s ^ 2) (𝓝[Ioc 0 ker.δ] 0) (𝓝 v₂) := by
    simpa using (hR_tend.add_const v₂).congr' (eventually_nhdsWithin_of_forall fun s hs ↦ by
      dsimp only [R]; field_simp [hs.1.ne']; ring)
  have hE₁_lim : Tendsto (fun s ↦ frc.E₁ (s, 0)) (𝓝[Ioc 0 ker.δ] 0) (𝓝 (frc.E₁ (0, 0))) :=
    ((frc.E₁_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hs ↦ ⟨hs, h0⟩) 0 h0).mono Ioc_subset_Icc_self
  have hrem_lim : Tendsto (fun s ↦ ker.c₁ s * (frc.b s - V (s, 0)) - ker.c₂ s * frc.b s -
      (ker.lam s / s) * Uχ (s, 0)) (𝓝[Ioc 0 ker.δ] 0) (𝓝 0) :=
    tendsto_zero_of_abs_le_mul_pow (m := 1) le_rfl (C := (ker.K / 2) * (frc.M * ker.δ / 2 + MV) +
        ker.K * (frc.M * ker.δ / 2) + 2 * ker.K * Mχ) fun s hs ↦ by
      have hsI : s ∈ Icc 0 ker.δ := Ioc_subset_Icc_self hs
      have h1 : |ker.c₁ s * (frc.b s - V (s, 0))| ≤
          (ker.K / 2) * (frc.M * ker.δ / 2 + MV) * s := by
        rw [abs_mul]
        have hd : |frc.b s - V (s, 0)| ≤ (frc.M * ker.δ / 2 + MV) * s := by
          linarith [abs_sub (frc.b s) (V (s, 0)), hV_lin s hsI, abs_b_le_lin frc hsI]
        exact (mul_le_mul (ker.c₁_bound s hsI) hd (abs_nonneg _)
          (by linarith [ker.hK_pos])).trans_eq (by ring)
      have h2 : |ker.c₂ s * frc.b s| ≤ ker.K * (frc.M * ker.δ / 2) * s := by
        rw [abs_mul]
        exact (mul_le_mul (ker.c₂_bound s hsI) (abs_b_le_lin frc hsI) (abs_nonneg _)
          ker.hK_pos.le).trans_eq (by ring)
      have h3 : |(ker.lam s / s) * Uχ (s, 0)| ≤ 2 * ker.K * Mχ * s := by
        rw [abs_mul, abs_div, abs_of_nonneg (ker.lam_nonneg hsI), abs_of_pos hs.1]
        have hlam : ker.lam s / s ≤ 2 * ker.K * s :=
          (div_le_div_of_nonneg_right (ker.lam_le s hsI) hs.1.le).trans_eq
            (by field_simp [hs.1.ne'])
        exact (mul_le_mul hlam ((hBUχ (s, 0) ⟨hsI, h0⟩).trans (le_max_left _ _)) (abs_nonneg _)
          (by positivity [ker.hK_pos, hs.1])).trans_eq (by ring)
      rw [pow_one]
      linarith [abs_sub (ker.c₁ s * (frc.b s - V (s, 0)) - ker.c₂ s * frc.b s)
        ((ker.lam s / s) * Uχ (s, 0)),
        abs_sub (ker.c₁ s * (frc.b s - V (s, 0))) (ker.c₂ s * frc.b s)]
  have hUt_lim : Tendsto (fun s ↦ Ut (s, 0) / s ^ 1) (𝓝[Ioc 0 ker.δ] 0)
      (𝓝 ((β₂ - v₂) / 2 + frc.E₁ (0, 0))) := by
    have hcomb := (((hb_lim.sub hV_lim).div_const 2).add hE₁_lim).add hrem_lim
    rw [add_zero] at hcomb
    exact hcomb.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ by
      have hsI : s ∈ Icc 0 ker.δ := Ioc_subset_Icc_self hs
      have hup := hpdeU (s, 0) ⟨hsI, h0⟩
      rw [integrandU_def, hsol.bc_U_char s hsI] at hup
      have hUt_eq : Ut (s, 0) = (frc.b s - V (s, 0)) / (2 * s) +
          ker.c₁ s * (frc.b s - V (s, 0)) * s - ker.c₂ s * frc.b s * s +
          frc.E₁ (s, 0) * s - ker.lam s * Uχ (s, 0) := by linarith
      dsimp only; rw [hUt_eq, pow_one]; field_simp [hs.1.ne']; ring)
  have hb_d : ∀ s ∈ Icc 0 ker.δ, HasDerivWithinAt frc.b (Ut (s, 0)) (Icc 0 ker.δ) s := fun s hs ↦
    (hUt (s, 0) ⟨hs, h0⟩).congr (fun t ht ↦ (hsol.bc_U_char t ht).symm) (hsol.bc_U_char s hs).symm
  have hrel := eq_div_succ_of_deriv_div_pow_tendsto ker.hδ_pos le_rfl frc.b_zero (hUt0 0 h0)
    (hUt_c.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦ ⟨hs, h0⟩)
    hb_d hUt_lim hb_lim
  push_cast at hrel; dsimp only [v₂] at hrel; linarith [hE₁0, hE₂0]

private lemma necessity_order3_V_bounds {ker : SingularHyperbolicKernel}
    {frc : SingularIntegralForcing ker} {U V Vt : ℝ × ℝ → ℝ}
    (hsol : IsHomogenizedC1Sol ker frc U V) (hVt_c : ContinuousOn Vt ker.omegaSq)
    (hVt : ∀ p ∈ ker.omegaSq, HasDerivWithinAt (fun t ↦ V (t, p.2)) (Vt p) (Icc 0 ker.δ) p.1)
    (hpdeV : ∀ p ∈ ker.omegaSq, Vt p = integrandV ker frc U V p.1 p.2)
    {F a₀ a₁ : ℝ → ℝ} {Fmin Cc₂ Cb β₂ β₃ : ℝ}
    (hFmin_pos : 0 < Fmin) (hF_pos : ∀ s ∈ Icc 0 ker.δ, 0 < F s)
    (hFmin_le : ∀ s ∈ Icc 0 ker.δ, Fmin ≤ F s)
    (hE₂ : ∀ s ∈ Icc 0 ker.δ, frc.E₂ (s, 0) = homE₂ F ker.c₂ a₀ a₁ (s, 0))
    (hCc₂ : 0 ≤ Cc₂) (hc₂_bd : ∀ s ∈ Icc 0 ker.δ, |ker.c₂ s - ker.c₂ 0| ≤ Cc₂ * s ^ 2)
    (hCb : 0 ≤ Cb) (hb_bd : ∀ s ∈ Icc 0 ker.δ, |frc.b s - (β₂ * s ^ 2 + β₃ * s ^ 3)| ≤ Cb * s ^ 4)
    (hb2_bd : ∀ s ∈ Icc 0 ker.δ, |frc.b s - β₂ * s ^ 2| ≤ (|β₃| + Cb * ker.δ) * s ^ 3)
    (hβ₂ : 2 * β₂ = -ker.c₂ 0 * a₀ 0) :
    ∃ (A3 A4 : ℝ), 0 ≤ A3 ∧ 0 ≤ A4 ∧
      (∀ s ∈ Icc 0 ker.δ, |V (s, 0) - β₂ * s ^ 2| ≤ A3 * s ^ 3) ∧
      (∀ s ∈ Icc 0 ker.δ, |V (s, 0) - (β₂ * s ^ 2 + (-β₃ / 5) * s ^ 3)| ≤ A4 * s ^ 4) := by
  have h0 : (0 : ℝ) ∈ Icc 0 ker.δ := ⟨le_rfl, ker.hδ_pos.le⟩
  obtain ⟨MV, hMV, hV_lin⟩ := abs_V_zero_snd_lin hsol hVt_c hVt
  have hV_c : ContinuousOn (fun s ↦ V (s, 0)) (Icc 0 ker.δ) :=
    hsol.cont_V.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦ ⟨hs, h0⟩
  have hVt_c0 : ContinuousOn (fun s ↦ Vt (s, 0)) (Icc 0 ker.δ) :=
    hVt_c.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦ ⟨hs, h0⟩
  let C2 : ℝ := (|β₃| + Cb * ker.δ) / 2 + (ker.K / 2) * (MV + frc.M * ker.δ / 2) +
    ker.K * MV + Cc₂ * |a₀ 0| * ker.δ + |a₁ 0| / Fmin * ker.δ ^ 2
  have hC2 : 0 ≤ C2 := by positivity [ker.hK_pos, frc.hM_pos, ker.hδ_pos]
  let A3 : ℝ := 2 * C2 / 5; have hA3 : 0 ≤ A3 := by positivity
  have hR2 : ∀ s ∈ Icc 0 ker.δ, |V (s, 0) - β₂ * s ^ 2| ≤ A3 * s ^ 3 := by
    let R2 : ℝ → ℝ := fun s ↦ V (s, 0) - β₂ * s ^ 2
    let R2' : ℝ → ℝ := fun s ↦ Vt (s, 0) - 2 * β₂ * s
    have hR2_c : ContinuousOn R2 (Icc 0 ker.δ) :=
      hV_c.sub (continuousOn_const.mul (continuous_pow 2).continuousOn)
    have hR2'_c : ContinuousOn R2' (Icc 0 ker.δ) :=
      hVt_c0.sub (continuousOn_const.mul continuousOn_id)
    have h := singular_ode_bound (n := 1) (A := MV + |β₂| * ker.δ)
      ker.hδ_pos hC2 (by positivity [ker.hδ_pos]) hR2_c hR2'_c
      (fun s hs ↦ (hVt (s, 0) ⟨hs, h0⟩).fun_sub
        (((hasDerivAt_pow 2 s).const_mul β₂).hasDerivWithinAt.congr_deriv (by ring)))
      (fun s hs ↦ by
        have hsq : s ^ 2 ≤ ker.δ * s := by simpa [pow_one] using pow_succ_le_mul 1 hs.1 hs.2
        have h2 : |β₂ * s ^ 2| ≤ |β₂| * ker.δ * s := by
          rw [abs_mul, abs_pow, abs_of_nonneg hs.1]
          exact (mul_le_mul_of_nonneg_left hsq (abs_nonneg β₂)).trans_eq (by ring)
        dsimp only [R2]; linarith [abs_sub (V (s, 0)) (β₂ * s ^ 2), hV_lin s hs])
      (fun s hs ↦ by
        have hspos : 0 < s := hs.1
        have hsI := Ioc_subset_Icc_self hs; have hvp := hpdeV (s, 0) ⟨hsI, h0⟩
        rw [integrandV_def, hsol.bc_U_char s hsI, hE₂ s hsI, homE₂_def] at hvp
        have hid : R2' s - R2 s / (2 * s) =
            -(frc.b s - β₂ * s ^ 2) / (2 * s) + ker.c₁ s * (V (s, 0) - frc.b s) * s -
              ker.c₂ s * V (s, 0) * s - (ker.c₂ s - ker.c₂ 0) * a₀ 0 * s +
              a₁ 0 * s ^ 4 / F s := by
          dsimp only [R2, R2']; rw [hvp]; field_simp [hspos.ne']
          linear_combination -2 * s ^ 2 * hβ₂
        rw [hid]
        have t1 : |-(frc.b s - β₂ * s ^ 2) / (2 * s)| ≤ ((|β₃| + Cb * ker.δ) / 2) * s ^ 2 := by
          rw [neg_div, abs_neg, abs_div, abs_of_pos (mul_pos two_pos hspos)]
          exact (div_le_div_of_nonneg_right (hb2_bd s hsI) (by positivity)).trans_eq
            (by field_simp [hspos.ne'])
        have t2 : |ker.c₁ s * (V (s, 0) - frc.b s) * s| ≤
            (ker.K / 2) * (MV + frc.M * ker.δ / 2) * s ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos hspos]
          have hd : |V (s, 0) - frc.b s| ≤ (MV + frc.M * ker.δ / 2) * s := by
            linarith [abs_sub (V (s, 0)) (frc.b s), hV_lin s hsI, abs_b_le_lin frc hsI]
          exact (mul_le_mul_of_nonneg_right
            (mul_le_mul (ker.c₁_bound s hsI) hd (abs_nonneg _) (by linarith [ker.hK_pos]))
            hspos.le).trans_eq (by ring)
        have t3 : |ker.c₂ s * V (s, 0) * s| ≤ ker.K * MV * s ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos hspos]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul (ker.c₂_bound s hsI) (hV_lin s hsI)
            (abs_nonneg _) ker.hK_pos.le) hspos.le).trans_eq (by ring)
        have t4 : |(ker.c₂ s - ker.c₂ 0) * a₀ 0 * s| ≤ Cc₂ * |a₀ 0| * ker.δ * s ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos hspos]
          have hm := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc₂_bd s hsI)
            (abs_nonneg (a₀ 0))) hspos.le).trans_eq
            (show Cc₂ * s ^ 2 * |a₀ 0| * s = Cc₂ * |a₀ 0| * s ^ 3 by ring)
          exact hm.trans ((mul_le_mul_of_nonneg_left (pow_succ_le_mul 2 hspos.le hs.2)
            (by positivity)).trans_eq (by ring))
        have t5 : |a₁ 0 * s ^ 4 / F s| ≤ |a₁ 0| / Fmin * ker.δ ^ 2 * s ^ 2 := by
          rw [abs_div, abs_mul, abs_pow, abs_of_pos hspos, abs_of_pos (hF_pos s hsI)]
          have hinv := one_div_le_one_div_of_le hFmin_pos (hFmin_le s hsI)
          have h4 : s ^ 4 ≤ ker.δ ^ 2 * s ^ 2 := (show s ^ 4 = s ^ 2 * s ^ 2 by ring).trans_le
            (mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [hspos, ker.hδ_pos]) hs.2)
              (sq_nonneg s))
          exact (show |a₁ 0| * s ^ 4 / F s = |a₁ 0| * s ^ 4 * (1 / F s) by ring).trans_le
            ((mul_le_mul (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)) hinv
              (div_nonneg zero_le_one (hF_pos s hsI).le) (by positivity)).trans_eq (by ring))
        exact (abs_sum5_pmmmp t1 t2 t3 t4 t5).trans_eq (by dsimp only [C2]; ring))
    rw [show (2 * (1 : ℕ) + 3 : ℝ) = 5 by norm_num] at h; exact h
  let v₃ : ℝ := -β₃ / 5
  let C3 : ℝ := Cb / 2 + (ker.K / 2) * (A3 + |β₃| + Cb * ker.δ) * ker.δ +
    ker.K * (|β₂| + A3 * ker.δ) + Cc₂ * |a₀ 0| + |a₁ 0| / Fmin * ker.δ
  have hC3 : 0 ≤ C3 := by positivity [ker.hK_pos, ker.hδ_pos]
  have hR3 : ∀ s ∈ Icc 0 ker.δ, |V (s, 0) - (β₂ * s ^ 2 + v₃ * s ^ 3)| ≤ (2 * C3 / 7) * s ^ 4 := by
    let R3 : ℝ → ℝ := fun s ↦ V (s, 0) - (β₂ * s ^ 2 + v₃ * s ^ 3)
    let R3' : ℝ → ℝ := fun s ↦ Vt (s, 0) - (2 * β₂ * s + 3 * v₃ * s ^ 2)
    have hR3_c : ContinuousOn R3 (Icc 0 ker.δ) :=
      hV_c.sub ((continuousOn_const.mul (continuous_pow 2).continuousOn).add
        (continuousOn_const.mul (continuous_pow 3).continuousOn))
    have hR3'_c : ContinuousOn R3' (Icc 0 ker.δ) :=
      hVt_c0.sub ((continuousOn_const.mul continuousOn_id).add
        (continuousOn_const.mul (continuous_pow 2).continuousOn))
    have h := singular_ode_bound (n := 2) (A := MV + |β₂| * ker.δ + |v₃| * ker.δ ^ 2)
      ker.hδ_pos hC3 (by positivity [ker.hδ_pos]) hR3_c hR3'_c
      (fun s hs ↦ (hVt (s, 0) ⟨hs, h0⟩).fun_sub ((((hasDerivAt_pow 2 s).const_mul β₂).fun_add
        ((hasDerivAt_pow 3 s).const_mul v₃)).hasDerivWithinAt.congr_deriv (by ring)))
      (fun s hs ↦ by
        have ha := abs_add_le (β₂ * s ^ 2) (v₃ * s ^ 3)
        rw [abs_mul, abs_pow, abs_mul, abs_pow, abs_of_nonneg hs.1] at ha
        have hs2 : s ^ 2 ≤ ker.δ * s := by simpa [pow_one] using pow_succ_le_mul 1 hs.1 hs.2
        have hs3 : s ^ 3 ≤ ker.δ ^ 2 * s := (show s ^ 3 = s ^ 2 * s by ring).trans_le
          (mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [hs.1, ker.hδ_pos]) hs.2) hs.1)
        dsimp only [R3]
        linarith [abs_sub (V (s, 0)) (β₂ * s ^ 2 + v₃ * s ^ 3), hV_lin s hs,
          mul_le_mul_of_nonneg_left hs2 (abs_nonneg β₂),
          mul_le_mul_of_nonneg_left hs3 (abs_nonneg v₃)])
      (fun s hs ↦ by
        have hspos : 0 < s := hs.1
        have hsI := Ioc_subset_Icc_self hs; have hvp := hpdeV (s, 0) ⟨hsI, h0⟩
        rw [integrandV_def, hsol.bc_U_char s hsI, hE₂ s hsI, homE₂_def] at hvp
        have hid : R3' s - R3 s / (2 * s) =
            -(frc.b s - (β₂ * s ^ 2 + β₃ * s ^ 3)) / (2 * s) +
              ker.c₁ s * (V (s, 0) - frc.b s) * s - ker.c₂ s * V (s, 0) * s -
              (ker.c₂ s - ker.c₂ 0) * a₀ 0 * s + a₁ 0 * s ^ 4 / F s := by
          dsimp only [R3, R3', v₃]; rw [hvp]; field_simp [hspos.ne']
          linear_combination -10 * s ^ 2 * hβ₂
        rw [hid]
        have t1 : |-(frc.b s - (β₂ * s ^ 2 + β₃ * s ^ 3)) / (2 * s)| ≤ (Cb / 2) * s ^ 3 := by
          rw [neg_div, abs_neg, abs_div, abs_of_pos (mul_pos two_pos hspos)]
          exact (div_le_div_of_nonneg_right (hb_bd s hsI) (by positivity)).trans_eq
            (by field_simp [hspos.ne'])
        have hdiff3 : |V (s, 0) - frc.b s| ≤ (A3 + |β₃| + Cb * ker.δ) * s ^ 3 := by
          rw [show V (s, 0) - frc.b s = (V (s, 0) - β₂ * s ^ 2) - (frc.b s - β₂ * s ^ 2) by ring]
          linarith [abs_sub (V (s, 0) - β₂ * s ^ 2) (frc.b s - β₂ * s ^ 2), hR2 s hsI, hb2_bd s hsI]
        have hs4 : s ^ 4 ≤ ker.δ * s ^ 3 := pow_succ_le_mul 3 hspos.le hs.2
        have t2 : |ker.c₁ s * (V (s, 0) - frc.b s) * s| ≤
            (ker.K / 2) * (A3 + |β₃| + Cb * ker.δ) * ker.δ * s ^ 3 := by
          rw [abs_mul, abs_mul, abs_of_pos hspos]
          have hm := (mul_le_mul_of_nonneg_right (mul_le_mul (ker.c₁_bound s hsI) hdiff3
            (abs_nonneg _) (by linarith [ker.hK_pos])) hspos.le).trans_eq
            (by ring : ker.K / 2 * ((A3 + |β₃| + Cb * ker.δ) * s ^ 3) * s =
              ker.K / 2 * (A3 + |β₃| + Cb * ker.δ) * s ^ 4)
          exact hm.trans ((mul_le_mul_of_nonneg_left hs4
            (by positivity [ker.hK_pos, ker.hδ_pos])).trans_eq (by ring))
        have hVq : |V (s, 0)| ≤ (|β₂| + A3 * ker.δ) * s ^ 2 := by
          have ha := abs_add_le (V (s, 0) - β₂ * s ^ 2) (β₂ * s ^ 2)
          rw [show V (s, 0) - β₂ * s ^ 2 + β₂ * s ^ 2 = V (s, 0) by ring,
            abs_mul, abs_pow, abs_of_pos hspos] at ha
          have hA3s : A3 * s ^ 3 ≤ A3 * ker.δ * s ^ 2 :=
            (mul_le_mul_of_nonneg_left (pow_succ_le_mul 2 hspos.le hs.2) hA3).trans_eq (by ring)
          linarith [hR2 s hsI]
        have t3 : |ker.c₂ s * V (s, 0) * s| ≤ ker.K * (|β₂| + A3 * ker.δ) * s ^ 3 := by
          rw [abs_mul, abs_mul, abs_of_pos hspos]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul (ker.c₂_bound s hsI) hVq (abs_nonneg _)
            ker.hK_pos.le) hspos.le).trans_eq (by ring)
        have t4 : |(ker.c₂ s - ker.c₂ 0) * a₀ 0 * s| ≤ Cc₂ * |a₀ 0| * s ^ 3 := by
          rw [abs_mul, abs_mul, abs_of_pos hspos]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc₂_bd s hsI)
            (abs_nonneg (a₀ 0))) hspos.le).trans_eq (by ring)
        have t5 : |a₁ 0 * s ^ 4 / F s| ≤ |a₁ 0| / Fmin * ker.δ * s ^ 3 := by
          rw [abs_div, abs_mul, abs_pow, abs_of_pos hspos, abs_of_pos (hF_pos s hsI)]
          have hinv := one_div_le_one_div_of_le hFmin_pos (hFmin_le s hsI)
          exact (show |a₁ 0| * s ^ 4 / F s = |a₁ 0| * s ^ 4 * (1 / F s) by ring).trans_le
            ((mul_le_mul (mul_le_mul_of_nonneg_left hs4 (abs_nonneg _)) hinv
              (div_nonneg zero_le_one (hF_pos s hsI).le) (by positivity [ker.hδ_pos])).trans_eq
              (by ring))
        exact (abs_sum5_pmmmp t1 t2 t3 t4 t5).trans_eq (by dsimp only [C3]; ring))
    rw [show (2 * (2 : ℕ) + 3 : ℝ) = 7 by norm_num] at h; exact h
  exact ⟨A3, 2 * C3 / 7, hA3, by positivity, hR2, hR3⟩

/-- Necessity of the third-order corner compatibility condition `6 β₃ = -5 a₀'(0) / F(0)`:
under the RMHD forcing form on `χ = 0` with `c₂(s) - c₂(0) = O(s²)` and
`b₁(s) = β₂ s² + β₃ s³ + O(s⁴)`, any classical `C¹` solution satisfies `6 β₃ = -5 a₀'(0) / F(0)`. -/
theorem necessity_corner_compat_order3 {ker : SingularHyperbolicKernel}
    {frc : SingularIntegralForcing ker} {U V : ℝ × ℝ → ℝ}
    (hsol : IsHomogenizedC1Sol ker frc U V) {F a₀ a₁ : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Icc 0 ker.δ)) (hF_pos : ∀ s ∈ Icc 0 ker.δ, 0 < F s)
    (hE₁ : ∀ s ∈ Icc 0 ker.δ, frc.E₁ (s, 0) = homE₁ F ker.c₂ a₀ a₁ (s, 0))
    (hE₂ : ∀ s ∈ Icc 0 ker.δ, frc.E₂ (s, 0) = homE₂ F ker.c₂ a₀ a₁ (s, 0))
    (hc₂ : ∃ C ≥ 0, ∀ s ∈ Icc 0 ker.δ, |ker.c₂ s - ker.c₂ 0| ≤ C * s ^ 2)
    {β₂ β₃ : ℝ}
    (hb : ∃ C ≥ 0, ∀ s ∈ Icc 0 ker.δ, |frc.b s - (β₂ * s ^ 2 + β₃ * s ^ 3)| ≤ C * s ^ 4) :
    6 * β₃ = -5 * deriv a₀ 0 / F 0 := by
  obtain ⟨Cb, hCb, hb_bd⟩ := hb; obtain ⟨Cc₂, hCc₂, hc₂_bd⟩ := hc₂
  have h0 : (0 : ℝ) ∈ Icc 0 ker.δ := ⟨le_rfl, ker.hδ_pos.le⟩
  have hb2_bd : ∀ s ∈ Icc 0 ker.δ, |frc.b s - β₂ * s ^ 2| ≤ (|β₃| + Cb * ker.δ) * s ^ 3 :=
    fun s hs ↦ by
      have h1 := abs_add_le (frc.b s - (β₂ * s ^ 2 + β₃ * s ^ 3)) (β₃ * s ^ 3)
      rw [show frc.b s - (β₂ * s ^ 2 + β₃ * s ^ 3) + β₃ * s ^ 3 = frc.b s - β₂ * s ^ 2 by ring,
        abs_mul, abs_pow, abs_of_nonneg hs.1] at h1
      have hCb4 : Cb * s ^ 4 ≤ Cb * ker.δ * s ^ 3 :=
        (mul_le_mul_of_nonneg_left (pow_succ_le_mul 3 hs.1 hs.2) hCb).trans_eq (by ring)
      linarith [hb_bd s hs]
  have hβ₂ : 2 * β₂ = -ker.c₂ 0 * a₀ 0 := necessity_corner_compat_order2 hsol (hE₁ 0 h0) (hE₂ 0 h0)
    ⟨|β₃| + Cb * ker.δ, by positivity [ker.hδ_pos], hb2_bd⟩
  obtain ⟨Ut, hUt_c, hUt, hUt0⟩ := hsol.deriv_t_U
  obtain ⟨Uχ, hUχ_c, hUχ⟩ := hsol.deriv_χ_U
  obtain ⟨Vt, hVt_c, hVt, hVt0⟩ := hsol.deriv_t_V
  have hpdeU := hsol.pde_U_on_omegaSq hUt_c hUχ_c hUt hUt0 hUχ
  have hpdeV := hsol.pde_V_on_omegaSq hVt_c hVt hVt0
  obtain ⟨tmin, htmin, hFmin_le⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0⟩ hF_cont
  have hFmin_pos : 0 < F tmin := hF_pos tmin htmin
  obtain ⟨A3, A4, hA3, hA4, hR2, hR3⟩ := necessity_order3_V_bounds hsol hVt_c hVt hpdeV
    hFmin_pos hF_pos (fun s hs ↦ hFmin_le hs) hE₂ hCc₂ hc₂_bd hCb hb_bd hb2_bd hβ₂
  let v₃ : ℝ := -β₃ / 5
  have hUχ0 : Uχ (0, 0) = 0 := (uniqueDiffOn_Icc ker.hδ_pos 0 h0).eq_deriv _ (hUχ (0, 0) ⟨h0, h0⟩)
    ((hasDerivWithinAt_const (0 : ℝ) (Icc 0 ker.δ) (0 : ℝ)).congr
      (fun χ hχ ↦ hsol.bc_U_zero χ hχ) (hsol.bc_U_zero 0 h0))
  have hUχ_lim : Tendsto (fun s ↦ Uχ (s, 0)) (𝓝[Ioc 0 ker.δ] 0) (𝓝 0) := by
    simpa [Function.comp_def, hUχ0] using
      (((hUχ_c.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hs ↦ ⟨hs, h0⟩) 0 h0).mono Ioc_subset_Icc_self).tendsto
  have hlamUχ : Tendsto (fun s ↦ (ker.lam s / s ^ 2) * Uχ (s, 0)) (𝓝[Ioc 0 ker.δ] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s ↦ (2 * ker.K) * |Uχ (s, 0)|)
      (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
      (by simpa using hUχ_lim.abs.const_mul (2 * ker.K))
    have hsI := Ioc_subset_Icc_self hs
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (ker.lam_nonneg hsI),
      abs_of_pos (sq_pos_of_pos hs.1)]
    exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right (ker.lam_le s hsI)
      (sq_nonneg s)).trans_eq (by field_simp [hs.1.ne'])) (abs_nonneg _)
  have hqF_lim : Tendsto (fun s ↦ 2 * Real.sqrt (1 - s ^ 2) / F s) (𝓝[Ioc 0 ker.δ] 0)
      (𝓝 (2 / F 0)) := by
    have hc : Continuous (fun s : ℝ ↦ 2 * Real.sqrt (1 - s ^ 2)) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
    exact (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds :
      Tendsto (fun s : ℝ ↦ 2 * Real.sqrt (1 - s ^ 2)) (𝓝[Ioc 0 ker.δ] 0) (𝓝 2)).div
      ((hF_cont 0 h0).mono Ioc_subset_Icc_self) (hF_pos 0 h0).ne'
  have hrest_lim : Tendsto (fun s ↦
      ((frc.b s - (β₂ * s ^ 2 + β₃ * s ^ 3)) - (V (s, 0) - (β₂ * s ^ 2 + v₃ * s ^ 3))) /
        (2 * s ^ 3) +
      ker.c₁ s * (frc.b s - V (s, 0)) / s - ker.c₂ s * frc.b s / s -
      (ker.c₂ s - ker.c₂ 0) * a₀ 0 / s +
      (2 * s * Real.sqrt (1 - s ^ 2) / F s) * deriv a₁ 0 - a₁ 0 * s ^ 2 / F s)
      (𝓝[Ioc 0 ker.δ] 0) (𝓝 0) :=
    tendsto_zero_of_abs_le_mul_pow (m := 1) le_rfl (C := (Cb + A4) / 2 +
        (ker.K / 2) * (A3 + |β₃| + Cb * ker.δ) * ker.δ + ker.K * (frc.M / 2) +
        Cc₂ * |a₀ 0| + 2 / F tmin * |deriv a₁ 0| + |a₁ 0| / F tmin * ker.δ) fun s hs ↦ by
      have hspos : 0 < s := hs.1; have hsI := Ioc_subset_Icc_self hs
      have hinv := one_div_le_one_div_of_le hFmin_pos (hFmin_le hsI)
      have t1 : |((frc.b s - (β₂ * s ^ 2 + β₃ * s ^ 3)) -
          (V (s, 0) - (β₂ * s ^ 2 + v₃ * s ^ 3))) / (2 * s ^ 3)| ≤ ((Cb + A4) / 2) * s := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * s ^ 3)]
        exact (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hb_bd s hsI)
          (hR3 s hsI))) (by positivity)).trans_eq (by field_simp [hspos.ne'])
      have hdiff3 : |frc.b s - V (s, 0)| ≤ (A3 + |β₃| + Cb * ker.δ) * s ^ 3 := by
        rw [show frc.b s - V (s, 0) = (frc.b s - β₂ * s ^ 2) - (V (s, 0) - β₂ * s ^ 2) by ring]
        linarith [abs_sub (frc.b s - β₂ * s ^ 2) (V (s, 0) - β₂ * s ^ 2), hb2_bd s hsI, hR2 s hsI]
      have t2 : |ker.c₁ s * (frc.b s - V (s, 0)) / s| ≤
          (ker.K / 2) * (A3 + |β₃| + Cb * ker.δ) * ker.δ * s := by
        rw [abs_div, abs_mul, abs_of_pos hspos]
        have hm := mul_le_mul (ker.c₁_bound s hsI) hdiff3 (abs_nonneg _) (by linarith [ker.hK_pos])
        have h4 : (ker.K / 2) * ((A3 + |β₃| + Cb * ker.δ) * s ^ 3) ≤
            (ker.K / 2) * ((A3 + |β₃| + Cb * ker.δ) * (ker.δ * s ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_succ_le_mul 2 hspos.le hs.2)
            (by positivity [ker.hδ_pos])) (by positivity [ker.hK_pos])
        exact (div_le_div_of_nonneg_right (hm.trans h4) hspos.le).trans_eq
          (by field_simp [hspos.ne'])
      have t3 : |ker.c₂ s * frc.b s / s| ≤ ker.K * (frc.M / 2) * s := by
        rw [abs_div, abs_mul, abs_of_pos hspos]
        exact (div_le_div_of_nonneg_right (mul_le_mul (ker.c₂_bound s hsI) (frc.b_bound s hsI)
          (abs_nonneg _) ker.hK_pos.le) hspos.le).trans_eq (by field_simp [hspos.ne'])
      have t4 : |(ker.c₂ s - ker.c₂ 0) * a₀ 0 / s| ≤ Cc₂ * |a₀ 0| * s := by
        rw [abs_div, abs_mul, abs_of_pos hspos]
        exact (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hc₂_bd s hsI) (abs_nonneg (a₀ 0))) hspos.le).trans_eq
          (by field_simp [hspos.ne'])
      have t5 : |(2 * s * Real.sqrt (1 - s ^ 2) / F s) * deriv a₁ 0| ≤
          2 / F tmin * |deriv a₁ 0| * s := by
        rw [abs_mul, abs_div, abs_mul, abs_mul, abs_two, abs_of_pos hspos,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (hF_pos s hsI)]
        have hsq : Real.sqrt (1 - s ^ 2) ≤ 1 :=
          (Real.sqrt_le_sqrt (sub_le_self 1 (sq_nonneg s))).trans_eq Real.sqrt_one
        exact (show 2 * s * Real.sqrt (1 - s ^ 2) / F s * |deriv a₁ 0| =
            2 * s * Real.sqrt (1 - s ^ 2) * |deriv a₁ 0| * (1 / F s) by ring).trans_le
          ((mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq (by positivity)) (abs_nonneg _)) hinv
            (div_nonneg zero_le_one (hF_pos s hsI).le) (by positivity)).trans_eq (by ring))
      have t6 : |a₁ 0 * s ^ 2 / F s| ≤ |a₁ 0| / F tmin * ker.δ * s := by
        rw [abs_div, abs_mul, abs_pow, abs_of_pos hspos, abs_of_pos (hF_pos s hsI)]
        have hs2 : s ^ 2 ≤ ker.δ * s := by simpa [pow_one] using pow_succ_le_mul 1 hspos.le hs.2
        exact (show |a₁ 0| * s ^ 2 / F s = |a₁ 0| * s ^ 2 * (1 / F s) by ring).trans_le
          ((mul_le_mul (mul_le_mul_of_nonneg_left hs2 (abs_nonneg _)) hinv
            (div_nonneg zero_le_one (hF_pos s hsI).le) (by positivity [ker.hδ_pos])).trans_eq
            (by ring))
      rw [pow_one]
      exact (abs_sum6_pmmmpm t1 t2 t3 t4 t5 t6).trans_eq (by ring)
  have hUt2_lim : Tendsto (fun s ↦ (Ut (s, 0) - 2 * β₂ * s) / s ^ 2) (𝓝[Ioc 0 ker.δ] 0)
      (𝓝 ((β₃ - v₃) / 2 - 2 / F 0 * deriv a₀ 0)) := by
    have hcomb := (((tendsto_const_nhds (x := (β₃ - v₃) / 2)).sub
      (hqF_lim.mul_const (deriv a₀ 0))).add hrest_lim).sub hlamUχ
    rw [add_zero, sub_zero] at hcomb
    exact hcomb.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ by
      have hsI := Ioc_subset_Icc_self hs; have hup := hpdeU (s, 0) ⟨hsI, h0⟩
      rw [integrandU_def, hsol.bc_U_char s hsI, hE₁ s hsI, homE₁_def] at hup
      have hUt_eq : Ut (s, 0) = (frc.b s - V (s, 0)) / (2 * s) +
          ker.c₁ s * (frc.b s - V (s, 0)) * s - ker.c₂ s * frc.b s * s +
          (-ker.c₂ s * a₀ 0 - (2 * s * Real.sqrt (1 - s ^ 2) / F s) *
            (deriv a₀ 0 - deriv a₁ 0 * s) - a₁ 0 * s ^ 3 / F s) * s -
          ker.lam s * Uχ (s, 0) := by linarith
      dsimp only; rw [hUt_eq]; field_simp [hs.1.ne', (hF_pos s hsI).ne']
      linear_combination 2 * s ^ 2 * F s * hβ₂)
  have hb3_lim : Tendsto (fun s ↦ (frc.b s - β₂ * s ^ 2) / s ^ 3) (𝓝[Ioc 0 ker.δ] 0) (𝓝 β₃) := by
    have h0' : Tendsto (fun s ↦ (frc.b s - (β₂ * s ^ 2 + β₃ * s ^ 3)) / s ^ 3)
        (𝓝[Ioc 0 ker.δ] 0) (𝓝 0) :=
      tendsto_zero_of_abs_le_mul_pow (m := 1) le_rfl fun s hs ↦ by
        rw [abs_div, abs_of_pos (pow_pos hs.1 3), pow_one]
        exact (div_le_div_of_nonneg_right (hb_bd s (Ioc_subset_Icc_self hs))
          (pow_nonneg hs.1.le 3)).trans_eq (by field_simp [hs.1.ne'])
    simpa using (h0'.add_const β₃).congr' (eventually_nhdsWithin_of_forall fun s hs ↦ by
      field_simp [hs.1.ne']; ring)
  let g2 : ℝ → ℝ := fun s ↦ Ut (s, 0) - 2 * β₂ * s
  have hg2_c : ContinuousOn g2 (Icc 0 ker.δ) :=
    (hUt_c.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦ ⟨hs, h0⟩).sub
      (continuousOn_const.mul continuousOn_id)
  have hrel := eq_div_succ_of_deriv_div_pow_tendsto (k := 2) (g := g2) ker.hδ_pos (by norm_num)
    (by simp [frc.b_zero]) (by simp [g2, hUt0 0 h0]) hg2_c
    (fun s hs ↦ ((hUt (s, 0) ⟨hs, h0⟩).congr (fun t ht ↦ (hsol.bc_U_char t ht).symm)
      (hsol.bc_U_char s hs).symm).fun_sub
      (((hasDerivAt_pow 2 s).const_mul β₂).hasDerivWithinAt.congr_deriv (by ring)))
    hUt2_lim hb3_lim
  push_cast at hrel; dsimp only [v₃] at hrel
  have hF0 : F 0 ≠ 0 := (hF_pos 0 h0).ne'
  field_simp [hF0] at hrel ⊢; linarith

end Papers.arxiv_2306_13974
