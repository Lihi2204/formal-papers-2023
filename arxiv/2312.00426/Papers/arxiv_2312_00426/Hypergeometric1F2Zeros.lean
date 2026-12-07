module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Zullo, "Integral representations
   and zeros of the Lommel function and the hypergeometric $_1F_2$ function", arXiv:2312.00426v3,
   https://arxiv.org/abs/2312.00426v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GeneralizedOneTwo
public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2312_00426.Defs

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2312_00426.ContourPositivity
import Papers.arxiv_2312_00426.Hypergeometric1F2LP
import Papers.arxiv_2312_00426.IntegralRepresentations
import Papers.arxiv_2312_00426.LommelZeros
import Papers.arxiv_2312_00426.Monotonicity
import Papers.arxiv_2312_00426.PolyaTheorem

/-!
# Zero Distribution of Hypergeometric `₁F₂` Functions (`arXiv:2312.00426v3`, Section 4)

Formalization of Corollaries `\ref{corhy1}`, `\ref{corhy4}`, `\ref{corhy2}`, `\ref{corvhy1}`,
and `\ref{corvhy2}` (`Lommel.tex:525-569`) from Federico Zullo's *Integral representations and
zeros of the Lommel function and the hypergeometric $_1F_2$ function* (`arXiv:2312.00426v3`).

## Main declarations

* `Papers.arxiv_2312_00426.corhy1_hypergeometric1F2`: real negative simple zeros of
  `₁F₂(1; (μ - ν + 3)/2, (μ + ν + 3)/2; z)` in `(-(k+1)^2 π^2 / 4, -k^2 π^2 / 4)` (`k ≥ 1`)
  for `μ ∈ (-1/2, 1/2)` and `|μ| ≤ |ν| < μ + 1` (`\ref{corhy1}`).
* `Papers.arxiv_2312_00426.corhy4_hypergeometric1F2`: real negative simple zeros of
  `₁F₂(1; (μ - ν + 3)/2, (μ + ν + 3)/2; z)` in `(-(2k+3)^2 π^2 / 16, -(2k+1)^2 π^2 / 16)`
  (`k : ℕ`) for `μ ∈ (-3/2, -1/2)` and `|μ + 1| < |ν| < μ + 2` (`\ref{corhy4}`).
* `Papers.arxiv_2312_00426.corhy2_hypergeometric1F2`: strict positivity on `ℝ` and absence of
  real zeros for `μ > 1/2` and `|ν| ≤ μ` (`\ref{corhy2}`).
* `Papers.arxiv_2312_00426.corvhy1Fun`, `Papers.arxiv_2312_00426.corvhy1_zeros`: real simple
  zeros of `c ((μ + 1)^2 - ν^2) (1 - cos z) / z^2 - ₁F₂(...)` (`c ≥ 1`, `\ref{corvhy1}`).
* `Papers.arxiv_2312_00426.corvhy2Fun`, `Papers.arxiv_2312_00426.corvhy2_zeros`: real simple
  zeros of `a_{μ+2,ν} (c a_{μ+1,ν} + 1) sin z / z - ₁F₂(...)` (`c ≥ 0`, `\ref{corvhy2}`).

## Source correspondence

* `Lommel.tex:525-527`: `corhy1_hypergeometric1F2`,
  `corhy1_reversed_interval_empty`.
* `Lommel.tex:529-531`: `corhy4_hypergeometric1F2`,
  `corhy4_reversed_interval_empty`.
* `Lommel.tex:549-551`: `corhy2_hypergeometric1F2`.
* `Lommel.tex:553-559`: `corvhy1Fun`, `corvhy1_zeros`.
* `Lommel.tex:563-569`: `corvhy2Fun`, `corvhy2_zeros`.

## Formalization notes

* `Lommel.tex:526`, `530` (`\ref{corhy1}`, `\ref{corhy4}`): negative-real zero intervals are
  printed in reversed endpoint order `(-k^2 π^2 / 4, -(k + 1)^2 π^2 / 4)` and
  `(-(2k + 1)^2 π^2 / 16, -(2k + 3)^2 π^2 / 16)` (`corhy1_reversed_interval_empty`,
  `corhy4_reversed_interval_empty`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2312_00426

/-! ### 1. Simplicity and Boundary Helpers -/

private lemma analyticOrderNatAt_eq_one_of_deriv_ne_zero_hy {F : ℂ → ℂ} {w : ℂ}
    (hF : AnalyticAt ℂ F w) (hFw : F w = 0) (hd : deriv F w ≠ 0) :
    analyticOrderNatAt F w = 1 := by
  have hsub := hF.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero
  rw [show (fun z ↦ F z - F w) = F from funext fun z ↦ by simp [hFw]] at hsub
  have h1 : analyticOrderAt F w = 1 := hsub.mpr hd
  simp [analyticOrderNatAt, h1]

private lemma simple_of_eq_const_mul_hy {G P : ℂ → ℂ} {c w : ℂ}
    (hG : AnalyticAt ℂ G w) (hP : AnalyticAt ℂ P w) (heq : ∀ z : ℂ, G z = c * P z)
    (hc : c ≠ 0) (hGw : G w = 0) (hPd : deriv P w ≠ 0) :
    analyticOrderNatAt G w = 1 ∧ deriv G w ≠ 0 := by
  have hfun : G = fun z : ℂ ↦ c * P z := funext heq
  have hGd : deriv G w ≠ 0 := by
    rw [hfun, deriv_const_mul _ hP.differentiableAt]
    exact mul_ne_zero hc hPd
  exact ⟨analyticOrderNatAt_eq_one_of_deriv_ne_zero_hy hG hGw hGd, hGd⟩

private lemma simple_of_comp_neg_sq_div_four {F G : ℂ → ℂ} {c w : ℂ}
    (hF_an : AnalyticAt ℂ F (-(w ^ 2) / 4))
    (hG_eq : ∀ ζ : ℂ, G ζ = c * F (-(ζ ^ 2) / 4))
    (hFz : F (-(w ^ 2) / 4) = 0) (hGd : deriv G w ≠ 0) :
    analyticOrderNatAt F (-(w ^ 2) / 4) = 1 ∧ deriv F (-(w ^ 2) / 4) ≠ 0 := by
  have harg : HasDerivAt (fun ζ : ℂ ↦ -(ζ ^ 2) / 4) (-w / 2) w := by
    have h := ((hasDerivAt_pow 2 w).neg).div_const (4 : ℂ)
    exact h.congr_deriv (by ring)
  have hfun : G = fun ζ : ℂ ↦ c * (F ∘ fun ζ : ℂ ↦ -(ζ ^ 2) / 4) ζ := funext hG_eq
  have hG_deriv : HasDerivAt G (c * (deriv F (-(w ^ 2) / 4) * (-w / 2))) w := by
    rw [hfun]
    exact (HasDerivAt.comp w hF_an.differentiableAt.hasDerivAt harg).const_mul c
  have hdeq : deriv G w = c * (deriv F (-(w ^ 2) / 4) * (-w / 2)) := hG_deriv.deriv
  have hFd : deriv F (-(w ^ 2) / 4) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul, mul_zero] at hdeq
    exact hGd hdeq
  exact ⟨analyticOrderNatAt_eq_one_of_deriv_ne_zero_hy hF_an hFz hFd, hFd⟩

private lemma polyaV_nat_mul_pi_ne_zero {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f)
    {m : ℕ} (hm : 1 ≤ m) : polyaV f ((m : ℝ) * Real.pi) ≠ 0 := by
  intro h0
  have heq : (((m : ℤ) : ℝ) - 1 / 2) * Real.pi + Real.pi / 2 = (m : ℝ) * Real.pi := by
    push_cast; ring
  have ha_pos : 0 < (((m : ℤ) : ℝ) - 1 / 2) * Real.pi + Real.pi / 2 := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [heq]
    positivity
  have hpos := szegoW_re_vertical_pos_of_pos (θ := Real.pi / 2) hf_pos hf_mono hf_int
    (k := (m : ℤ)) ha_pos (fun _ _ ↦ Or.inl hf_sg) 0
  change 0 < (Complex.exp (-Complex.I * (((m + 1 : ℤ) : ℝ) * Real.pi)) *
    szegoW (Real.pi / 2) f (((((m : ℤ) : ℝ) - 1 / 2) * Real.pi + Real.pi / 2 : ℝ) +
      (0 : ℝ) * Complex.I)).re at hpos
  have harg : (((((m : ℤ) : ℝ) - 1 / 2) * Real.pi + Real.pi / 2 : ℝ) : ℂ) +
      (0 : ℝ) * Complex.I = ((m : ℝ) * Real.pi : ℂ) := by
    push_cast; ring
  rw [harg, szegoW_pi_div_two, h0, mul_zero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

private lemma polyaU_odd_pi_div_two_ne_zero {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f)
    (m : ℕ) : polyaU f ((2 * (m : ℝ) + 1) * Real.pi / 2) ≠ 0 := by
  intro h0
  have heq : (((m + 1 : ℤ) : ℝ) - 1 / 2) * Real.pi + 0 =
      (2 * (m : ℝ) + 1) * Real.pi / 2 := by
    push_cast; ring
  have ha_pos : 0 < (((m + 1 : ℤ) : ℝ) - 1 / 2) * Real.pi + 0 := by
    rw [heq]
    positivity
  have hpos := szegoW_re_vertical_pos_of_pos (θ := 0) hf_pos hf_mono hf_int
    (k := (m : ℤ) + 1) ha_pos (fun _ _ ↦ Or.inl hf_sg) 0
  change 0 < (Complex.exp (-Complex.I * ((((m : ℤ) + 1 + 1 : ℤ) : ℝ) * Real.pi)) *
    szegoW 0 f (((((m + 1 : ℤ) : ℝ) - 1 / 2) * Real.pi + 0 : ℝ) +
      (0 : ℝ) * Complex.I)).re at hpos
  have harg : (((((m + 1 : ℤ) : ℝ) - 1 / 2) * Real.pi + 0 : ℝ) : ℂ) +
      (0 : ℝ) * Complex.I = ((2 * (m : ℝ) + 1) * Real.pi / 2 : ℂ) := by
    push_cast; ring
  rw [harg, szegoW_zero, h0, mul_zero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

private lemma pos_real_mem_Ioo_nat_mul_pi {x : ℝ} (hx : 0 < x)
    (h0 : ∀ y ∈ Set.Ioo 0 Real.pi, x ≠ y)
    (hgrid : ∀ m : ℕ, 1 ≤ m → x ≠ (m : ℝ) * Real.pi) :
    ∃ k : ℕ, 1 ≤ k ∧ x ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) := by
  let k : ℕ := Nat.floor (x / Real.pi)
  have hk_le : (k : ℝ) * Real.pi ≤ x := by
    have := Nat.floor_le (div_nonneg hx.le Real.pi_pos.le)
    exact (le_div_iff₀ Real.pi_pos).mp this
  have hk_lt : x < ((k : ℝ) + 1) * Real.pi := by
    have := Nat.lt_floor_add_one (x / Real.pi)
    exact (div_lt_iff₀ Real.pi_pos).mp this
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · rw [hk0] at hk_lt
    simp only [Nat.cast_zero, zero_add, one_mul] at hk_lt
    exact False.elim (h0 x ⟨hx, hk_lt⟩ rfl)
  · rcases eq_or_lt_of_le hk_le with heq | hlt
    · exact False.elim (hgrid k hk_pos heq.symm)
    · exact ⟨k, hk_pos, hlt, hk_lt⟩

private lemma nonneg_real_mem_Ioo_odd_pi_div_two {x : ℝ} (hx : 0 ≤ x)
    (h0 : ∀ y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), x ≠ y)
    (hgrid : ∀ m : ℕ, x ≠ (2 * (m : ℝ) + 1) * Real.pi / 2) :
    ∃ k : ℕ,
      x ∈ Set.Ioo ((2 * (k : ℝ) + 1) * Real.pi / 2) ((2 * (k : ℝ) + 3) * Real.pi / 2) := by
  have hpi2 : Real.pi / 2 < x := by
    by_contra hle
    push Not at hle
    exact h0 x ⟨by linarith [Real.pi_pos], hle⟩ rfl
  let u : ℝ := x / Real.pi - 1 / 2
  have hu_pos : 0 < u := by
    dsimp [u]
    have : 1 / 2 < x / Real.pi := (lt_div_iff₀ Real.pi_pos).mpr (by linarith)
    linarith
  let k : ℕ := Nat.floor u
  have hk_le : (2 * (k : ℝ) + 1) * Real.pi / 2 ≤ x := by
    have h1 := Nat.floor_le hu_pos.le
    dsimp [k, u] at h1 ⊢
    have h2 : (↑⌊x / Real.pi - 1 / 2⌋₊ : ℝ) + 1 / 2 ≤ x / Real.pi := by linarith
    have h3 := (le_div_iff₀ Real.pi_pos).mp h2
    linarith
  have hk_lt : x < (2 * (k : ℝ) + 3) * Real.pi / 2 := by
    have h1 := Nat.lt_floor_add_one u
    dsimp [k, u] at h1 ⊢
    have h2 : x / Real.pi < (↑⌊x / Real.pi - 1 / 2⌋₊ : ℝ) + 3 / 2 := by linarith
    have h3 := (div_lt_iff₀ Real.pi_pos).mp h2
    linarith
  rcases eq_or_lt_of_le hk_le with heq | hlt
  · exact False.elim (hgrid k heq.symm)
  · exact ⟨k, hlt, hk_lt⟩

/-! ### 2. Corollaries `\ref{corhy1}` and `\ref{corhy4}` (`Lommel.tex:525-531`) -/

private lemma cor1_grid_ne_zero {μ ν : ℝ} (hμ_lo : -1 / 2 < μ) (hμ_hi : μ < 1 / 2)
    (hν_lo : |μ| ≤ |ν|) (hν_hi : |ν| < μ + 1) {m : ℕ} (hm : 1 ≤ m) :
    lommelS μ ν ((m : ℝ) * Real.pi) ≠ 0 := by
  have hadm : LommelAdmissible μ ν := by
    have hplus : -1 < μ + |ν| := by have := neg_le_abs μ; linarith
    have hminus : -1 < μ - |ν| := by linarith
    rw [lommelAdmissible_iff]
    rcases le_or_gt 0 ν with hν | hν
    · rw [abs_of_nonneg hν] at hplus hminus
      exact (lommelAdmissible_iff μ ν).mp (lommelAdmissible_of_gt_neg_one hplus hminus)
    · rw [abs_of_neg hν] at hplus hminus
      exact (lommelAdmissible_iff μ ν).mp
        (lommelAdmissible_of_gt_neg_one (by linarith) (by linarith))
  have hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < lommelKernel μ ν t := fun t ht ↦
    by linarith [one_lt_lommelKernel_of_lt_half hμ_lo hμ_hi hν_lo hν_hi ht]
  have hf_mono : MonotoneOn (lommelKernel μ ν) (Set.Ioo 0 1) :=
    (strictMonoOn_lommelKernel_of_lt_half hμ_lo hμ_hi hν_lo hν_hi).monotoneOn.mono
      Set.Ioo_subset_Ico_self
  have hf_int := intervalIntegrable_lommelKernel hμ_lo ν
  have hf_sg := steadyGrowth_lommelKernel_of_lt_half hμ_lo hμ_hi hν_lo hν_hi
  have hP := polyaV_nat_mul_pi_ne_zero hf_pos hf_mono hf_int hf_sg hm
  let y : ℝ := (m : ℝ) * Real.pi
  have hy_ne : (y : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_pos.ne')
  intro hS
  have hSy : lommelS μ ν (y : ℂ) = 0 := by
    convert hS
    dsimp [y]
    push_cast
    rfl
  rw [lommelS_eq_zero_iff hy_ne] at hSy
  apply hP
  have hmul := lommelSReduced_mul_eq_integral_sin hμ_lo hadm (y : ℂ)
  rw [hSy, mul_zero] at hmul
  have hy_eq : (y : ℂ) = ((m : ℝ) : ℂ) * (Real.pi : ℂ) := by
    dsimp [y]
    push_cast
    rfl
  rw [polyaV_def]
  simp_rw [← hy_eq]
  convert hmul.symm using 2
  ext t
  ring

private lemma lommelAdmissible_of_abs_lt_neg_one {a b : ℝ} (h1 : -1 < a + |b|)
    (h2 : -3 < a - |b|) (h3 : a - |b| < -1) : LommelAdmissible a b := by
  have h1' : ∀ n : ℕ, a + |b| ≠ -((2 * n + 1 : ℕ) : ℝ) := fun n heq ↦ by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast at heq
    linarith
  have h2' : ∀ n : ℕ, a - |b| ≠ -((2 * n + 1 : ℕ) : ℝ) := fun n heq ↦ by
    rcases n with _ | k
    · push_cast at heq; linarith
    · have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast at heq
      linarith
  rw [lommelAdmissible_iff]
  rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg hb] at h1' h2'
    exact ⟨h1', h2'⟩
  · rw [abs_of_neg hb] at h1' h2'
    exact ⟨fun n h ↦ h2' n (by linarith), fun n h ↦ h1' n (by linarith)⟩

private lemma cor4_grid_ne_zero {μ ν : ℝ} (hμ_lo : -3 / 2 < μ) (hμ_hi : μ < -1 / 2)
    (hν_lo : |μ + 1| < |ν|) (hν_hi : |ν| < μ + 2) (m : ℕ) :
    lommelS μ ν ((2 * (m : ℝ) + 1) * Real.pi / 2) ≠ 0 := by
  have hadm : LommelAdmissible μ ν :=
    lommelAdmissible_of_abs_lt_neg_one (by linarith [neg_le_abs (μ + 1)]) (by linarith)
      (by linarith [le_abs_self (μ + 1)])
  have hadm1 : LommelAdmissible (μ + 1) ν := by
    have hplus : -1 < (μ + 1) + |ν| := by have := neg_le_abs (μ + 1); linarith
    have hminus : -1 < (μ + 1) - |ν| := by linarith
    rcases le_or_gt 0 ν with hν | hν
    · rw [abs_of_nonneg hν] at hplus hminus
      exact lommelAdmissible_of_gt_neg_one hplus hminus
    · rw [abs_of_neg hν] at hplus hminus
      exact lommelAdmissible_of_gt_neg_one (by linarith) (by linarith)
  let g : ℝ → ℝ := fun t ↦ -(lommelAConst (μ + 1) ν)⁻¹ * lommelKernel (μ + 1) ν t
  have hg_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < g t := fun t ht ↦
    neg_inv_lommelAConst_mul_kernel_pos hμ_lo hμ_hi hν_lo hν_hi ht
  have hg_mono : MonotoneOn g (Set.Ioo 0 1) :=
    (strictMonoOn_neg_inv_lommelAConst_mul_kernel hμ_lo hμ_hi hν_lo hν_hi).monotoneOn
  have hg_int := intervalIntegrable_neg_inv_lommelAConst_mul_kernel hμ_lo ν
  have hg_sg := steadyGrowth_neg_inv_lommelAConst_mul_kernel hμ_lo hμ_hi hν_lo hν_hi
  have hP := polyaU_odd_pi_div_two_ne_zero hg_pos hg_mono hg_int hg_sg m
  let y : ℝ := (2 * (m : ℝ) + 1) * Real.pi / 2
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by dsimp [y]; positivity)
  intro hS
  have hSy : lommelS μ ν (y : ℂ) = 0 := by
    convert hS
    dsimp [y]
    push_cast
    rfl
  rw [lommelS_eq_zero_iff hy_ne] at hSy
  apply hP
  have hcos := lommelSReduced_eq_inv_a_integral_cos hμ_lo hadm hadm1 (y : ℂ)
  rw [hSy] at hcos
  have heq : (-1 : ℂ) * ∫ t in (0 : ℝ)..1, (g t : ℂ) * Complex.cos ((y : ℂ) * (t : ℂ)) =
      ((lommelAConst (μ + 1) ν)⁻¹ : ℂ) *
        ∫ t in (0 : ℝ)..1, Complex.cos ((y : ℂ) * (t : ℂ)) * (lommelKernel (μ + 1) ν t : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [g]
    push_cast
    ring
  have hneg : (-1 : ℂ) * ∫ t in (0 : ℝ)..1, (g t : ℂ) * Complex.cos ((y : ℂ) * (t : ℂ)) = 0 := by
    rw [heq, ← hcos]
  have hy_eq : (y : ℂ) = (2 * ((m : ℝ) : ℂ) + 1) * (Real.pi : ℂ) / 2 := by
    dsimp [y]
    push_cast
    rfl
  rw [polyaU_def]
  simp_rw [← hy_eq]
  exact (mul_eq_zero.mp hneg).resolve_left (by norm_num)

/-- **Corollary `\ref{corhy1}` (`Lommel.tex:525-527`)**:
For `μ ∈ (-1/2, 1/2)` and `|μ| ≤ |ν| < μ + 1` (covering `|ν| ∈ (|μ|, μ + 1)` and `|ν| = |μ|`),
`F(z) = ₁F₂(1; (μ - ν + 3)/2, (μ + ν + 3)/2; z)` has only real negative zeros, all zeros are
simple (`analyticOrderNatAt F w = 1` and `deriv F w ≠ 0`), `[-π^2 / 4, 0]` is zero-free, each
interval `(-(k + 1)^2 π^2 / 4, -k^2 π^2 / 4)` (`k ≥ 1`) contains a unique zero, and every zero
of `F` lies in `⋃ k ≥ 1, (-(k + 1)^2 π^2 / 4, -k^2 π^2 / 4)`. -/
theorem corhy1_hypergeometric1F2 {μ ν : ℝ} (hμ_lo : -1 / 2 < μ) (hμ_hi : μ < 1 / 2)
    (hν_lo : |μ| ≤ |ν|) (hν_hi : |ν| < μ + 1) :
    let F : ℂ → ℂ :=
      Complex.hypergeometric1F2 1 (((μ : ℂ) - ν + 3) / 2) (((μ : ℂ) + ν + 3) / 2)
    (∀ w : ℂ, F w = 0 → w.im = 0 ∧ w.re < 0 ∧ analyticOrderNatAt F w = 1 ∧ deriv F w ≠ 0) ∧
    (∀ x ∈ Set.Icc (-(Real.pi ^ 2 / 4)) (0 : ℝ), F x ≠ 0) ∧
    (∀ k : ℕ, 1 ≤ k →
      ∃! x : ℝ,
        x ∈ Set.Ioo (-(((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 4))
            (-((k : ℝ) ^ 2 * Real.pi ^ 2 / 4)) ∧
          F x = 0) ∧
    (∀ w : ℂ, F w = 0 →
      ∃ k : ℕ, 1 ≤ k ∧
        w.re ∈ Set.Ioo (-(((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 4))
            (-((k : ℝ) ^ 2 * Real.pi ^ 2 / 4))) := by
  intro F
  have hadm : LommelAdmissible μ ν := by
    have hplus : -1 < μ + |ν| := by have := neg_le_abs μ; linarith
    have hminus : -1 < μ - |ν| := by linarith
    rw [lommelAdmissible_iff]
    rcases le_or_gt 0 ν with hν | hν
    · rw [abs_of_nonneg hν] at hplus hminus
      exact (lommelAdmissible_iff μ ν).mp (lommelAdmissible_of_gt_neg_one hplus hminus)
    · rw [abs_of_neg hν] at hplus hminus
      exact (lommelAdmissible_iff μ ν).mp
        (lommelAdmissible_of_gt_neg_one (by linarith) (by linarith))
  have hF_an : AnalyticOnNhd ℂ F Set.univ :=
    Complex.analyticOnNhd_hypergeometric1F2 1 hadm.b1_add_nat_ne_zero hadm.b2_add_nat_ne_zero
  let C : ℂ := (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2)⁻¹
  have hC_ne : C ≠ 0 := inv_ne_zero (by exact_mod_cast hadm.one_add_sq_sub_sq_ne_zero)
  have hred_eq : ∀ ζ : ℂ, lommelSReduced μ ν ζ = C * F (-(ζ ^ 2) / 4) :=
    fun ζ ↦ lommelSReduced_def μ ν ζ
  have hS_iff : ∀ {ζ : ℂ}, ζ ≠ 0 → (lommelS μ ν ζ = 0 ↔ F (-(ζ ^ 2) / 4) = 0) := by
    intro ζ hζ
    rw [lommelS_eq_zero_iff hζ, hred_eq, mul_eq_zero]
    exact or_iff_right hC_ne
  obtain ⟨hS_real, _, _, hS_pos0, hS_k, _, _, _⟩ := cor1_lommelS hμ_lo hμ_hi hν_lo hν_hi
  have hw_zeros :
      ∀ w : ℂ, F w = 0 → w.im = 0 ∧ w.re < 0 ∧ analyticOrderNatAt F w = 1 ∧ deriv F w ≠ 0 := by
    intro w hw
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      rw [h0] at hw
      simp [F] at hw
    have h4w : (-4 : ℂ) * w ≠ 0 := mul_ne_zero (by norm_num) hw_ne
    let ζ : ℂ := (-4 * w) ^ ((1 / 2 : ℂ))
    have hζ_sq : ζ ^ 2 = -4 * w := by
      rw [sq, ← Complex.cpow_add _ _ h4w]
      norm_num
    have hζ_w : -(ζ ^ 2) / 4 = w := by rw [hζ_sq]; ring
    have hζ_ne : ζ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero, neg_zero, zero_div] at hζ_w
      exact hw_ne hζ_w.symm
    have hSζ : lommelS μ ν ζ = 0 := (hS_iff hζ_ne).mpr (hζ_w ▸ hw)
    obtain ⟨hζ_im, _, hred_d⟩ := hS_real ζ hζ_ne hSζ
    have hζ_eq : ζ = (ζ.re : ℂ) := Complex.ext rfl hζ_im
    have hxζ_ne0 : ζ.re ≠ 0 := fun h0 ↦ hζ_ne (by rw [hζ_eq, h0, Complex.ofReal_zero])
    obtain ⟨xζ, hxζ_eq, hxζ_ne⟩ : ∃ xζ : ℝ, ζ = (xζ : ℂ) ∧ xζ ≠ 0 :=
      ⟨ζ.re, hζ_eq, hxζ_ne0⟩
    have hw_eq : w = ((-(xζ ^ 2 / 4) : ℝ) : ℂ) := by
      rw [← hζ_w, hxζ_eq]
      push_cast
      ring
    have hw_im : w.im = 0 := by rw [hw_eq, Complex.ofReal_im]
    have hw_re : w.re < 0 := by
      rw [hw_eq, Complex.ofReal_re]
      have : 0 < xζ ^ 2 := sq_pos_of_ne_zero hxζ_ne
      linarith
    have hsimp := simple_of_comp_neg_sq_div_four
      (hζ_w ▸ hF_an w (Set.mem_univ _)) hred_eq (hζ_w ▸ hw) hred_d
    rw [hζ_w] at hsimp
    exact ⟨hw_im, hw_re, hsimp⟩
  have hcenter : ∀ x ∈ Set.Icc (-(Real.pi ^ 2 / 4)) (0 : ℝ), F x ≠ 0 := by
    intro x hx hFx
    rcases eq_or_lt_of_le hx.2 with rfl | hx_neg
    · simp [F] at hFx
    · let y : ℝ := 2 * Real.sqrt (-x)
      have hy_pos : 0 < y := mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hx_neg))
      have hy_pi : y ≤ Real.pi := by
        have hsq : (-x) ≤ (Real.pi / 2) ^ 2 := by linarith [hx.1]
        have hrt : Real.sqrt (-x) ≤ Real.pi / 2 :=
          Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
        dsimp [y]
        linarith
      have hy_arg : -((y : ℂ) ^ 2) / 4 = (x : ℂ) := by
        dsimp [y]
        push_cast
        rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (neg_pos.mpr hx_neg).le]
        push_cast
        ring
      have hSy : lommelS μ ν y = 0 :=
        (hS_iff (Complex.ofReal_ne_zero.mpr hy_pos.ne')).mpr (hy_arg ▸ hFx)
      rcases eq_or_lt_of_le hy_pi with hy_eq | hy_lt
      · exact cor1_grid_ne_zero hμ_lo hμ_hi hν_lo hν_hi (m := 1) le_rfl
          (by simpa [hy_eq] using hSy)
      · exact (hS_pos0 y ⟨hy_pos, hy_lt⟩).2 hSy
  have hk_uniq : ∀ k : ℕ, 1 ≤ k →
      ∃! x : ℝ,
        x ∈ Set.Ioo (-(((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 4))
            (-((k : ℝ) ^ 2 * Real.pi ^ 2 / 4)) ∧
          F x = 0 := by
    intro k hk
    obtain ⟨y₀, ⟨hy₀_mem, hy₀_zero⟩, hy₀_uniq⟩ := hS_k k hk
    have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hkpi : 0 < (k : ℝ) * Real.pi := mul_pos (by linarith) Real.pi_pos
    have hy₀_pos : 0 < y₀ := hkpi.trans hy₀_mem.1
    let x₀ : ℝ := -(y₀ ^ 2 / 4)
    have hx₀_arg : -((y₀ : ℂ) ^ 2) / 4 = (x₀ : ℂ) := by dsimp [x₀]; push_cast; ring
    have hx₀_mem :
        x₀ ∈ Set.Ioo (-(((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 4))
            (-((k : ℝ) ^ 2 * Real.pi ^ 2 / 4)) := by
      have hsq1 : ((k : ℝ) * Real.pi) ^ 2 < y₀ ^ 2 :=
        pow_lt_pow_left₀ hy₀_mem.1 hkpi.le two_ne_zero
      have hsq2 : y₀ ^ 2 < (((k : ℝ) + 1) * Real.pi) ^ 2 :=
        pow_lt_pow_left₀ hy₀_mem.2 hy₀_pos.le two_ne_zero
      dsimp [x₀]
      refine ⟨by linarith, by linarith⟩
    have hx₀_zero : F x₀ = 0 := by
      rw [← hx₀_arg]
      exact (hS_iff (Complex.ofReal_ne_zero.mpr hy₀_pos.ne')).mp hy₀_zero
    refine ⟨x₀, ⟨hx₀_mem, hx₀_zero⟩, fun z ⟨hz_mem, hz_zero⟩ ↦ ?_⟩
    have hz_neg : z < 0 := by
      have h1 : 0 < (k : ℝ) ^ 2 * Real.pi ^ 2 / 4 := by positivity
      linarith [hz_mem.2]
    let y : ℝ := 2 * Real.sqrt (-z)
    have hy_pos : 0 < y := mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hz_neg))
    have hy_sq : y ^ 2 = -4 * z := by
      dsimp [y]
      rw [mul_pow, Real.sq_sqrt (neg_pos.mpr hz_neg).le]
      ring
    have hy_mem : y ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) := by
      have h1 : ((k : ℝ) * Real.pi) ^ 2 < y ^ 2 := by rw [hy_sq]; linarith [hz_mem.2]
      have h2 : y ^ 2 < (((k : ℝ) + 1) * Real.pi) ^ 2 := by rw [hy_sq]; linarith [hz_mem.1]
      exact ⟨(abs_lt_of_sq_lt_sq' h1 hy_pos.le).2, (abs_lt_of_sq_lt_sq' h2 (by positivity)).2⟩
    have hy_arg : -((y : ℂ) ^ 2) / 4 = (z : ℂ) := by
      rw [← Complex.ofReal_pow, hy_sq]; push_cast; ring
    have hSy : lommelS μ ν y = 0 :=
      (hS_iff (Complex.ofReal_ne_zero.mpr hy_pos.ne')).mpr (hy_arg ▸ hz_zero)
    have hy_eq : y = y₀ := hy₀_uniq y ⟨hy_mem, hSy⟩
    have hz_eq : z = -(y ^ 2 / 4) := by linarith
    rw [hz_eq, hy_eq]
  refine ⟨hw_zeros, hcenter, hk_uniq, fun w hw ↦ ?_⟩
  obtain ⟨hw_im, hw_re, _⟩ := hw_zeros w hw
  have hw_eq : w = (w.re : ℂ) := Complex.ext rfl hw_im
  let y : ℝ := 2 * Real.sqrt (-w.re)
  have hy_pos : 0 < y := mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hw_re))
  have hy_sq : y ^ 2 = -4 * w.re := by
    dsimp [y]
    rw [mul_pow, Real.sq_sqrt (neg_pos.mpr hw_re).le]
    ring
  have hy_arg : -((y : ℂ) ^ 2) / 4 = w := by
    calc -((y : ℂ) ^ 2) / 4 = -(((y ^ 2 : ℝ) : ℂ)) / 4 := by rw [Complex.ofReal_pow]
      _ = -(((-4 * w.re : ℝ) : ℂ)) / 4 := by rw [hy_sq]
      _ = (w.re : ℂ) := by push_cast; ring
      _ = w := hw_eq.symm
  have hSy : lommelS μ ν y = 0 :=
    (hS_iff (Complex.ofReal_ne_zero.mpr hy_pos.ne')).mpr (hy_arg ▸ hw)
  have h0 : ∀ u ∈ Set.Ioo 0 Real.pi, y ≠ u := fun u hu heq ↦
    (hS_pos0 u hu).2 (by simpa [heq] using hSy)
  have hgrid : ∀ m : ℕ, 1 ≤ m → y ≠ (m : ℝ) * Real.pi := fun m hm heq ↦
    cor1_grid_ne_zero hμ_lo hμ_hi hν_lo hν_hi hm (by simpa [heq] using hSy)
  obtain ⟨k, hk, hy_mem⟩ := pos_real_mem_Ioo_nat_mul_pi hy_pos h0 hgrid
  have hkpi : 0 < (k : ℝ) * Real.pi := mul_pos (by exact_mod_cast hk) Real.pi_pos
  have hsq1 : ((k : ℝ) * Real.pi) ^ 2 < y ^ 2 :=
    pow_lt_pow_left₀ hy_mem.1 hkpi.le two_ne_zero
  have hsq2 : y ^ 2 < (((k : ℝ) + 1) * Real.pi) ^ 2 :=
    pow_lt_pow_left₀ hy_mem.2 hy_pos.le two_ne_zero
  rw [hy_sq] at hsq1 hsq2
  exact ⟨k, hk, by linarith, by linarith⟩

/-- Note on `Lommel.tex:526`: writing `(-k^2 π^2 / 4, -(k + 1)^2 π^2 / 4)` reverses the real
endpoints (`-(k + 1)^2 π^2 / 4 < -k^2 π^2 / 4`), so the literal open interval `Set.Ioo` with
those reversed bounds is empty for every `k : ℕ`. -/
theorem corhy1_reversed_interval_empty (k : ℕ) :
    -(((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 4) < -((k : ℝ) ^ 2 * Real.pi ^ 2 / 4) ∧
      Set.Ioo (-((k : ℝ) ^ 2 * Real.pi ^ 2 / 4))
        (-(((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 4)) = ∅ := by
  have hlt : -(((k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 4) < -((k : ℝ) ^ 2 * Real.pi ^ 2 / 4) := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    nlinarith
  exact ⟨hlt, Set.Ioo_eq_empty_of_le hlt.le⟩

/-- **Corollary `\ref{corhy4}` (`Lommel.tex:529-531`)**:
For `μ ∈ (-3/2, -1/2)` and `|μ + 1| < |ν| < μ + 2`,
`F(z) = ₁F₂(1; (μ - ν + 3)/2, (μ + ν + 3)/2; z)` has only real negative zeros, all zeros are
simple, `[-π^2 / 16, 0]` is zero-free, each interval
`(-(2k + 3)^2 π^2 / 16, -(2k + 1)^2 π^2 / 16)` (`k : ℕ`) contains a unique zero, and every zero
of `F` lies in `⋃ k : ℕ, (-(2k + 3)^2 π^2 / 16, -(2k + 1)^2 π^2 / 16)`. -/
theorem corhy4_hypergeometric1F2 {μ ν : ℝ} (hμ_lo : -3 / 2 < μ) (hμ_hi : μ < -1 / 2)
    (hν_lo : |μ + 1| < |ν|) (hν_hi : |ν| < μ + 2) :
    let F : ℂ → ℂ :=
      Complex.hypergeometric1F2 1 (((μ : ℂ) - ν + 3) / 2) (((μ : ℂ) + ν + 3) / 2)
    (∀ w : ℂ, F w = 0 → w.im = 0 ∧ w.re < 0 ∧ analyticOrderNatAt F w = 1 ∧ deriv F w ≠ 0) ∧
    (∀ x ∈ Set.Icc (-(Real.pi ^ 2 / 16)) (0 : ℝ), F x ≠ 0) ∧
    (∀ k : ℕ,
      ∃! x : ℝ,
        x ∈ Set.Ioo (-((2 * (k : ℝ) + 3) ^ 2 * Real.pi ^ 2 / 16))
            (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16)) ∧
          F x = 0) ∧
    (∀ w : ℂ, F w = 0 →
      ∃ k : ℕ,
        w.re ∈ Set.Ioo (-((2 * (k : ℝ) + 3) ^ 2 * Real.pi ^ 2 / 16))
            (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16))) := by
  intro F
  have hadm : LommelAdmissible μ ν :=
    lommelAdmissible_of_abs_lt_neg_one (by linarith [neg_le_abs (μ + 1)]) (by linarith)
      (by linarith [le_abs_self (μ + 1)])
  have hF_an : AnalyticOnNhd ℂ F Set.univ :=
    Complex.analyticOnNhd_hypergeometric1F2 1 hadm.b1_add_nat_ne_zero hadm.b2_add_nat_ne_zero
  let C : ℂ := (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2)⁻¹
  have hC_ne : C ≠ 0 := inv_ne_zero (by exact_mod_cast hadm.one_add_sq_sub_sq_ne_zero)
  have hred_eq : ∀ ζ : ℂ, lommelSReduced μ ν ζ = C * F (-(ζ ^ 2) / 4) :=
    fun ζ ↦ lommelSReduced_def μ ν ζ
  have hS_iff : ∀ {ζ : ℂ}, ζ ≠ 0 → (lommelS μ ν ζ = 0 ↔ F (-(ζ ^ 2) / 4) = 0) := by
    intro ζ hζ
    rw [lommelS_eq_zero_iff hζ, hred_eq, mul_eq_zero]
    exact or_iff_right hC_ne
  obtain ⟨hS_real, _, hS_center, hS_k, _, _, _⟩ := cor4_lommelS hμ_lo hμ_hi hν_lo hν_hi
  have hw_zeros :
      ∀ w : ℂ, F w = 0 → w.im = 0 ∧ w.re < 0 ∧ analyticOrderNatAt F w = 1 ∧ deriv F w ≠ 0 := by
    intro w hw
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      rw [h0] at hw
      simp [F] at hw
    have h4w : (-4 : ℂ) * w ≠ 0 := mul_ne_zero (by norm_num) hw_ne
    let ζ : ℂ := (-4 * w) ^ ((1 / 2 : ℂ))
    have hζ_sq : ζ ^ 2 = -4 * w := by
      rw [sq, ← Complex.cpow_add _ _ h4w]
      norm_num
    have hζ_w : -(ζ ^ 2) / 4 = w := by rw [hζ_sq]; ring
    have hζ_ne : ζ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero, neg_zero, zero_div] at hζ_w
      exact hw_ne hζ_w.symm
    have hSζ : lommelS μ ν ζ = 0 := (hS_iff hζ_ne).mpr (hζ_w ▸ hw)
    obtain ⟨hζ_im, _, hred_d⟩ := hS_real ζ hζ_ne hSζ
    have hζ_eq : ζ = (ζ.re : ℂ) := Complex.ext rfl hζ_im
    have hxζ_ne0 : ζ.re ≠ 0 := fun h0 ↦ hζ_ne (by rw [hζ_eq, h0, Complex.ofReal_zero])
    obtain ⟨xζ, hxζ_eq, hxζ_ne⟩ : ∃ xζ : ℝ, ζ = (xζ : ℂ) ∧ xζ ≠ 0 :=
      ⟨ζ.re, hζ_eq, hxζ_ne0⟩
    have hw_eq : w = ((-(xζ ^ 2 / 4) : ℝ) : ℂ) := by
      rw [← hζ_w, hxζ_eq]
      push_cast
      ring
    have hw_im : w.im = 0 := by rw [hw_eq, Complex.ofReal_im]
    have hw_re : w.re < 0 := by
      rw [hw_eq, Complex.ofReal_re]
      have : 0 < xζ ^ 2 := sq_pos_of_ne_zero hxζ_ne
      linarith
    have hsimp := simple_of_comp_neg_sq_div_four
      (hζ_w ▸ hF_an w (Set.mem_univ _)) hred_eq (hζ_w ▸ hw) hred_d
    rw [hζ_w] at hsimp
    exact ⟨hw_im, hw_re, hsimp⟩
  have hcenter : ∀ x ∈ Set.Icc (-(Real.pi ^ 2 / 16)) (0 : ℝ), F x ≠ 0 := by
    intro x hx hFx
    rcases eq_or_lt_of_le hx.2 with rfl | hx_neg
    · simp [F] at hFx
    · let y : ℝ := 2 * Real.sqrt (-x)
      have hy_pos : 0 < y := mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hx_neg))
      have hy_pi2 : y ≤ Real.pi / 2 := by
        have hsq : (-x) ≤ (Real.pi / 4) ^ 2 := by linarith [hx.1]
        have hrt : Real.sqrt (-x) ≤ Real.pi / 4 :=
          Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
        dsimp [y]
        linarith
      have hy_arg : -((y : ℂ) ^ 2) / 4 = (x : ℂ) := by
        dsimp [y]
        push_cast
        rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (neg_pos.mpr hx_neg).le]
        push_cast
        ring
      have hSy : lommelS μ ν y = 0 :=
        (hS_iff (Complex.ofReal_ne_zero.mpr hy_pos.ne')).mpr (hy_arg ▸ hFx)
      have hred_y : lommelSReduced μ ν y = 0 :=
        (lommelS_eq_zero_iff (Complex.ofReal_ne_zero.mpr hy_pos.ne')).mp hSy
      exact hS_center y ⟨by linarith [Real.pi_pos], hy_pi2⟩ hred_y
  have hk_uniq : ∀ k : ℕ,
      ∃! x : ℝ,
        x ∈ Set.Ioo (-((2 * (k : ℝ) + 3) ^ 2 * Real.pi ^ 2 / 16))
            (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16)) ∧
          F x = 0 := by
    intro k
    obtain ⟨y₀, ⟨hy₀_mem, hy₀_zero⟩, hy₀_uniq⟩ := hS_k k
    have hkpi : 0 < (2 * (k : ℝ) + 1) * Real.pi / 2 := by positivity
    have hy₀_pos : 0 < y₀ := hkpi.trans hy₀_mem.1
    let x₀ : ℝ := -(y₀ ^ 2 / 4)
    have hx₀_arg : -((y₀ : ℂ) ^ 2) / 4 = (x₀ : ℂ) := by dsimp [x₀]; push_cast; ring
    have hx₀_mem :
        x₀ ∈ Set.Ioo (-((2 * (k : ℝ) + 3) ^ 2 * Real.pi ^ 2 / 16))
            (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16)) := by
      have hsq1 : ((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 < y₀ ^ 2 :=
        pow_lt_pow_left₀ hy₀_mem.1 hkpi.le two_ne_zero
      have hsq2 : y₀ ^ 2 < ((2 * (k : ℝ) + 3) * Real.pi / 2) ^ 2 :=
        pow_lt_pow_left₀ hy₀_mem.2 hy₀_pos.le two_ne_zero
      dsimp [x₀]
      refine ⟨by linarith, by linarith⟩
    have hx₀_zero : F x₀ = 0 := by
      rw [← hx₀_arg]
      exact (hS_iff (Complex.ofReal_ne_zero.mpr hy₀_pos.ne')).mp hy₀_zero
    refine ⟨x₀, ⟨hx₀_mem, hx₀_zero⟩, fun z ⟨hz_mem, hz_zero⟩ ↦ ?_⟩
    have hz_neg : z < 0 := by
      have h1 : 0 < (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16 := by positivity
      linarith [hz_mem.2]
    let y : ℝ := 2 * Real.sqrt (-z)
    have hy_pos : 0 < y := mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hz_neg))
    have hy_sq : y ^ 2 = -4 * z := by
      dsimp [y]
      rw [mul_pow, Real.sq_sqrt (neg_pos.mpr hz_neg).le]
      ring
    have hy_mem :
        y ∈ Set.Ioo ((2 * (k : ℝ) + 1) * Real.pi / 2) ((2 * (k : ℝ) + 3) * Real.pi / 2) := by
      have h1 : ((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 < y ^ 2 := by
        rw [hy_sq]; linarith [hz_mem.2]
      have h2 : y ^ 2 < ((2 * (k : ℝ) + 3) * Real.pi / 2) ^ 2 := by
        rw [hy_sq]; linarith [hz_mem.1]
      exact ⟨(abs_lt_of_sq_lt_sq' h1 hy_pos.le).2, (abs_lt_of_sq_lt_sq' h2 (by positivity)).2⟩
    have hy_arg : -((y : ℂ) ^ 2) / 4 = (z : ℂ) := by
      rw [← Complex.ofReal_pow, hy_sq]; push_cast; ring
    have hSy : lommelS μ ν y = 0 :=
      (hS_iff (Complex.ofReal_ne_zero.mpr hy_pos.ne')).mpr (hy_arg ▸ hz_zero)
    have hy_eq : y = y₀ := hy₀_uniq y ⟨hy_mem, hSy⟩
    have hz_eq : z = -(y ^ 2 / 4) := by linarith
    rw [hz_eq, hy_eq]
  refine ⟨hw_zeros, hcenter, hk_uniq, fun w hw ↦ ?_⟩
  obtain ⟨hw_im, hw_re, _⟩ := hw_zeros w hw
  have hw_eq : w = (w.re : ℂ) := Complex.ext rfl hw_im
  let y : ℝ := 2 * Real.sqrt (-w.re)
  have hy_pos : 0 < y := mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hw_re))
  have hy_sq : y ^ 2 = -4 * w.re := by
    dsimp [y]
    rw [mul_pow, Real.sq_sqrt (neg_pos.mpr hw_re).le]
    ring
  have hy_arg : -((y : ℂ) ^ 2) / 4 = w := by
    calc -((y : ℂ) ^ 2) / 4 = -(((y ^ 2 : ℝ) : ℂ)) / 4 := by rw [Complex.ofReal_pow]
      _ = -(((-4 * w.re : ℝ) : ℂ)) / 4 := by rw [hy_sq]
      _ = (w.re : ℂ) := by push_cast; ring
      _ = w := hw_eq.symm
  have hSy : lommelS μ ν y = 0 :=
    (hS_iff (Complex.ofReal_ne_zero.mpr hy_pos.ne')).mpr (hy_arg ▸ hw)
  have h0 : ∀ u ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), y ≠ u := fun u hu heq ↦ by
    subst heq
    exact hS_center y hu ((lommelS_eq_zero_iff (Complex.ofReal_ne_zero.mpr hy_pos.ne')).mp hSy)
  have hgrid : ∀ m : ℕ, y ≠ (2 * (m : ℝ) + 1) * Real.pi / 2 := fun m heq ↦
    cor4_grid_ne_zero hμ_lo hμ_hi hν_lo hν_hi m (by simpa [heq] using hSy)
  obtain ⟨k, hy_mem⟩ := nonneg_real_mem_Ioo_odd_pi_div_two hy_pos.le h0 hgrid
  have hkpi : 0 < (2 * (k : ℝ) + 1) * Real.pi / 2 := by positivity
  have hsq1 : ((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 < y ^ 2 :=
    pow_lt_pow_left₀ hy_mem.1 hkpi.le two_ne_zero
  have hsq2 : y ^ 2 < ((2 * (k : ℝ) + 3) * Real.pi / 2) ^ 2 :=
    pow_lt_pow_left₀ hy_mem.2 hy_pos.le two_ne_zero
  rw [hy_sq] at hsq1 hsq2
  exact ⟨k, by linarith, by linarith⟩

/-- Note on `Lommel.tex:530`: writing `(-(2k + 1)^2 π^2 / 16, -(2k + 3)^2 π^2 / 16)` reverses
the real endpoints, so the literal `Set.Ioo` with those reversed bounds is empty for every
`k : ℕ`. -/
theorem corhy4_reversed_interval_empty (k : ℕ) :
    -((2 * (k : ℝ) + 3) ^ 2 * Real.pi ^ 2 / 16) <
        -((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16) ∧
      Set.Ioo (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16))
        (-((2 * (k : ℝ) + 3) ^ 2 * Real.pi ^ 2 / 16)) = ∅ := by
  have hlt : -((2 * (k : ℝ) + 3) ^ 2 * Real.pi ^ 2 / 16) <
      -((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16) := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    nlinarith
  exact ⟨hlt, Set.Ioo_eq_empty_of_le hlt.le⟩

/-! ### 3. Corollary `\ref{corhy2}` (`Lommel.tex:549-551`) -/

/-- **Corollary `\ref{corhy2}` (`Lommel.tex:549-551`)**:
For `μ > 1 / 2` and `|ν| ≤ μ` (in particular `|ν| ∈ (0, μ)`),
`Real.hypergeometric1F2 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2) x > 0` for all `x : ℝ` (in
particular for `x > 0`), and `Complex.hypergeometric1F2 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2)`
has no real zeros (every complex zero `w` satisfies `w.im ≠ 0`). -/
theorem corhy2_hypergeometric1F2 {μ ν : ℝ} (hμ : 1 / 2 < μ) (hν : |ν| ≤ μ) :
    (∀ x : ℝ, 0 < Real.hypergeometric1F2 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2) x) ∧
    (∀ w : ℂ,
      Complex.hypergeometric1F2 1 (((μ : ℂ) - ν + 3) / 2) (((μ : ℂ) + ν + 3) / 2) w = 0 →
        w.im ≠ 0) := by
  have hb1_pos : 0 < (μ - ν + 3) / 2 := by linarith [abs_le.mp hν]
  have hb2_pos : 0 < (μ + ν + 3) / 2 := by linarith [abs_le.mp hν]
  have hden_pos : 0 < (μ + 1) ^ 2 - ν ^ 2 := by
    have hfac : (μ + 1) ^ 2 - ν ^ 2 = (μ + 1 - ν) * (μ + 1 + ν) := by ring
    rw [hfac]
    exact mul_pos (by linarith [abs_le.mp hν]) (by linarith [abs_le.mp hν])
  have hreal_pos :
      ∀ x : ℝ, 0 < Real.hypergeometric1F2 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2) x := by
    intro x
    rcases le_or_gt 0 x with hx | hx
    · exact Real.hypergeometric1F2_pos_of_nonneg zero_le_one hb1_pos hb2_pos hx
    · let y : ℝ := 2 * Real.sqrt (-x)
      have hy_pos : 0 < y := mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hx))
      have hy_sq : -(y ^ 2) / 4 = x := by
        dsimp [y]
        rw [mul_pow, Real.sq_sqrt (neg_pos.mpr hx).le]
        ring
      have hS := (cor2_lommelS hμ hν).1 y hy_pos
      rw [lommelS_ofReal_of_pos μ ν hy_pos, Complex.ofReal_re, hy_sq] at hS
      have hcoeff_pos : 0 < y ^ (μ + 1) / ((μ + 1) ^ 2 - ν ^ 2) :=
        div_pos (Real.rpow_pos_of_pos hy_pos (μ + 1)) hden_pos
      exact pos_of_mul_pos_right hS.2 hcoeff_pos.le
  refine ⟨hreal_pos, fun w hw him ↦ ?_⟩
  have hweq : w = (w.re : ℂ) := Complex.ext rfl him
  have h1 : (((μ : ℂ) - ν + 3) / 2) = (((μ - ν + 3) / 2 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : (((μ : ℂ) + ν + 3) / 2) = (((μ + ν + 3) / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hfc :
      Complex.hypergeometric1F2 1 (((μ : ℂ) - ν + 3) / 2) (((μ : ℂ) + ν + 3) / 2) w =
        (Real.hypergeometric1F2 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2) w.re : ℂ) := by
    rw [hweq, h1, h2]
    simpa using Real.complex_hypergeometric1F2_ofReal 1 ((μ - ν + 3) / 2) ((μ + ν + 3) / 2) w.re
  rw [hfc, Complex.ofReal_eq_zero] at hw
  exact (hreal_pos w.re).ne' hw

/-! ### 4. Corollaries `\ref{corvhy1}` and `\ref{corvhy2}` (`Lommel.tex:553-569`) -/

/-- Shifted hypergeometric cosine difference (`Lommel.tex:556`), with the removable singularity
at `z = 0` extended analytically by `lim_{z → 0} (1 - cos z) / z^2 = 1 / 2`:
`c ((μ + 1)^2 - ν^2) (1 - cos z) / z^2 - ₁F₂(1; (μ - ν + 3)/2, (μ + ν + 3)/2; -z^2 / 4)`. -/
def corvhy1Fun (c μ ν : ℝ) (z : ℂ) : ℂ :=
  (c : ℂ) * (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2) *
      (if z = 0 then (1 / 2 : ℂ) else (1 - Complex.cos z) / z ^ 2) -
    Complex.hypergeometric1F2 1 (((μ : ℂ) - ν + 3) / 2) (((μ : ℂ) + ν + 3) / 2)
      (-(z ^ 2) / 4)

/-- Definitional unfolding of `corvhy1Fun`. -/
theorem corvhy1Fun_def (c μ ν : ℝ) (z : ℂ) :
    corvhy1Fun c μ ν z =
      (c : ℂ) * (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2) *
          (if z = 0 then (1 / 2 : ℂ) else (1 - Complex.cos z) / z ^ 2) -
        Complex.hypergeometric1F2 1 (((μ : ℂ) - ν + 3) / 2) (((μ : ℂ) + ν + 3) / 2)
          (-(z ^ 2) / 4) := by
  rfl

/-- Evaluation of `corvhy1Fun` away from the origin. -/
theorem corvhy1Fun_of_ne_zero (c μ ν : ℝ) {z : ℂ} (hz : z ≠ 0) :
    corvhy1Fun c μ ν z =
      (c : ℂ) * (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2) * ((1 - Complex.cos z) / z ^ 2) -
        Complex.hypergeometric1F2 1 (((μ : ℂ) - ν + 3) / 2) (((μ : ℂ) + ν + 3) / 2)
          (-(z ^ 2) / 4) := by
  simp [corvhy1Fun_def, hz]

/-- Evenness `corvhy1Fun c μ ν (-z) = corvhy1Fun c μ ν z`. -/
@[simp]
theorem corvhy1Fun_neg (c μ ν : ℝ) (z : ℂ) : corvhy1Fun c μ ν (-z) = corvhy1Fun c μ ν z := by
  by_cases hz : z = 0 <;> simp [corvhy1Fun_def, hz]

/-- Origin value (analytic limit as `z → 0`):
`corvhy1Fun c μ ν 0 = c * ((μ + 1)^2 - ν^2) / 2 - 1`. -/
@[simp]
theorem corvhy1Fun_zero (c μ ν : ℝ) :
    corvhy1Fun c μ ν 0 = (c : ℂ) * (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2) / 2 - 1 := by
  simp [corvhy1Fun_def]
  ring

private lemma corvhy1Fun_zero_ne_zero {c μ ν : ℝ} (hc : 1 ≤ c) (hμ_lo : -1 / 2 < μ)
    (hν_lo : μ + 1 < |ν|) : corvhy1Fun c μ ν 0 ≠ 0 := by
  rw [corvhy1Fun_zero]
  have hval : (c : ℂ) * (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2) / 2 - 1 =
      ((c * ((μ + 1) ^ 2 - ν ^ 2) / 2 - 1 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hval, Complex.ofReal_ne_zero]
  have hsq : (μ + 1) ^ 2 < ν ^ 2 := by
    have hpos : 0 < μ + 1 := by linarith
    have habs : (μ + 1) ^ 2 < |ν| ^ 2 := by nlinarith
    simpa [sq_abs] using habs
  have hlt : c * ((μ + 1) ^ 2 - ν ^ 2) / 2 - 1 < 0 := by
    nlinarith
  exact hlt.ne

private lemma lommelVAlt_eq_cpow_mul_corvhy1Fun (c μ ν : ℝ)
    (hden : (μ + 1) ^ 2 - ν ^ 2 ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    lommelVAlt c μ ν z =
      z ^ ((μ : ℂ) + 1) / (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2) * corvhy1Fun c μ ν z := by
  rw [lommelVAlt_def, lommelS_eq_hypergeometric1F2, corvhy1Fun_of_ne_zero c μ ν hz]
  have hcpow : z ^ ((μ : ℂ) - 1) = z ^ ((μ : ℂ) + 1) / z ^ 2 := by
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
    rw [eq_div_iff hz2, ← Complex.cpow_natCast z 2, ← Complex.cpow_add _ _ hz]
    congr 1
    push_cast
    ring
  have hden_c : ((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden
  rw [hcpow]
  field_simp [hden_c, hz]

private lemma sinc_patch_eq_hypergeometric1F2 (z : ℂ) :
    (if z = 0 then (1 : ℂ) else Complex.sin z / z) =
      Complex.hypergeometric1F2 1 1 (3 / 2) (-(z ^ 2) / 4) := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [ite_eq_right hz, ← mul_hypergeometric1F2_one_three_halves_eq_sin z,
      mul_div_cancel_left₀ _ hz]

private lemma one_sub_cos_div_sq_patch_eq (z : ℂ) :
    (if z = 0 then (1 / 2 : ℂ) else (1 - Complex.cos z) / z ^ 2) =
      (1 / 2 : ℂ) * (Complex.hypergeometric1F2 1 1 (3 / 2) (-((z / 2) ^ 2) / 4)) ^ 2 := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [ite_eq_right hz]
    have hcos : 1 - Complex.cos z = 2 * Complex.sin (z / 2) ^ 2 := by
      have h2 := Complex.cos_two_mul (z / 2)
      rw [show (2 : ℂ) * (z / 2) = z by ring] at h2
      linear_combination -h2 - 2 * Complex.sin_sq_add_cos_sq (z / 2)
    rw [hcos, ← mul_hypergeometric1F2_one_three_halves_eq_sin (z / 2)]
    field_simp [hz]

private lemma analyticOnNhd_sinc_hypergeometric :
    AnalyticOnNhd ℂ (fun ζ : ℂ ↦ Complex.hypergeometric1F2 1 1 (3 / 2) (-(ζ ^ 2) / 4))
      Set.univ := by
  have h1F2 : AnalyticOnNhd ℂ (Complex.hypergeometric1F2 1 1 (3 / 2)) Set.univ :=
    Complex.analyticOnNhd_hypergeometric1F2 1
      (fun n ↦ by exact_mod_cast (by positivity : (0 : ℝ) < 1 + n).ne')
      (fun n ↦ by
        rw [show (3 : ℂ) / 2 + (n : ℂ) = (((3 : ℝ) / 2 + (n : ℝ) : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_ne_zero.mpr (by positivity))
  exact h1F2.comp
    (analyticOnNhd_univ_iff_differentiable.mpr ((differentiable_pow 2).neg.div_const 4))
    (Set.mapsTo_univ _ _)

/-- `corvhy1Fun c μ ν` is an entire function on `ℂ` (the `z = 0` value `1 / 2` is the unique
analytic continuation of `(1 - cos z) / z^2`). -/
theorem analyticOnNhd_corvhy1Fun (c : ℝ) {μ ν : ℝ} (hadm : LommelAdmissible μ ν) :
    AnalyticOnNhd ℂ (corvhy1Fun c μ ν) Set.univ := by
  have hF_an : AnalyticOnNhd ℂ
      (fun ζ : ℂ ↦ Complex.hypergeometric1F2 1 (((μ : ℂ) - ν + 3) / 2) (((μ : ℂ) + ν + 3) / 2)
        (-(ζ ^ 2) / 4)) Set.univ :=
    (Complex.analyticOnNhd_hypergeometric1F2 1
      hadm.b1_add_nat_ne_zero hadm.b2_add_nat_ne_zero).comp
      (analyticOnNhd_univ_iff_differentiable.mpr ((differentiable_pow 2).neg.div_const 4))
      (Set.mapsTo_univ _ _)
  have hhalf_an : AnalyticOnNhd ℂ
      (fun ζ : ℂ ↦ (1 / 2 : ℂ) *
        (Complex.hypergeometric1F2 1 1 (3 / 2) (-((ζ / 2) ^ 2) / 4)) ^ 2) Set.univ := by
    have hcomp := analyticOnNhd_sinc_hypergeometric.comp
      (analyticOnNhd_univ_iff_differentiable.mpr (differentiable_id.div_const 2))
      (Set.mapsTo_univ _ _)
    exact analyticOnNhd_const.mul (hcomp.pow 2)
  have hEq : corvhy1Fun c μ ν = fun ζ : ℂ ↦
      (c : ℂ) * (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2) *
          ((1 / 2 : ℂ) * (Complex.hypergeometric1F2 1 1 (3 / 2) (-((ζ / 2) ^ 2) / 4)) ^ 2) -
        Complex.hypergeometric1F2 1 (((μ : ℂ) - ν + 3) / 2) (((μ : ℂ) + ν + 3) / 2)
          (-(ζ ^ 2) / 4) :=
    funext fun ζ ↦ by rw [corvhy1Fun_def, one_sub_cos_div_sq_patch_eq]
  rw [hEq]
  exact (analyticOnNhd_const.mul hhalf_an).sub hF_an

private lemma simple_of_slitPlane_mul_even {F V : ℂ → ℂ} {p : ℂ}
    (hV_eq : ∀ z ∈ Complex.slitPlane, V z = z ^ p * F z)
    (hF_an : ∀ z : ℂ, z ≠ 0 → AnalyticAt ℂ F z)
    (hF_even : ∀ z : ℂ, F (-z) = F z)
    (hV_simple : ∀ x : ℝ, 0 < x → V x = 0 → analyticOrderNatAt V x = 1 ∧ deriv V x ≠ 0)
    {x : ℝ} (hx_ne : x ≠ 0) (hFx : F x = 0) :
    analyticOrderNatAt F x = 1 ∧ deriv F x ≠ 0 := by
  have hpos_case : ∀ y : ℝ, 0 < y → F y = 0 →
      analyticOrderNatAt F y = 1 ∧ deriv F y ≠ 0 := by
    intro y hy hFy
    have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hslit : (y : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hy
    have hVy : V y = 0 := by rw [hV_eq y hslit, hFy, mul_zero]
    have hVs := hV_simple y hy hVy
    have hev : V =ᶠ[𝓝 (y : ℂ)] fun z ↦ z ^ p * F z := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hslit] with z hz
      exact hV_eq z hz
    have hpow_d : HasDerivAt (fun z : ℂ ↦ z ^ p) (p * (y : ℂ) ^ (p - 1)) y := by
      simpa using (hasDerivAt_id (y : ℂ)).cpow_const (c := p) hslit
    have hd : HasDerivAt V
        (p * (y : ℂ) ^ (p - 1) * F y + (y : ℂ) ^ p * deriv F y) y :=
      (hpow_d.mul (hF_an y hy_ne).differentiableAt.hasDerivAt).congr_of_eventuallyEq hev
    rw [hFy, mul_zero, zero_add] at hd
    have hFd : deriv F y ≠ 0 := fun h0 ↦ by
      have hVd : deriv V y = 0 := by rw [hd.deriv, h0, mul_zero]
      exact hVs.2 hVd
    exact ⟨analyticOrderNatAt_eq_one_of_deriv_ne_zero_hy (hF_an y hy_ne) hFy hFd, hFd⟩
  rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
  · have hy_pos : 0 < -x := neg_pos.mpr hx_neg
    have hFy : F (-x : ℝ) = 0 := by
      rw [Complex.ofReal_neg, hF_even]
      exact hFx
    have hys := hpos_case (-x) hy_pos hFy
    have hcomp : HasDerivAt (fun z : ℂ ↦ F (-z)) (deriv F (-x : ℝ) * (-1)) (x : ℂ) := by
      have hneg : HasDerivAt (fun z : ℂ ↦ -z) (-1) (x : ℂ) := (hasDerivAt_id (x : ℂ)).neg
      have h1 := (hF_an (-x : ℝ)
        (Complex.ofReal_ne_zero.mpr hy_pos.ne')).differentiableAt.hasDerivAt
      rw [Complex.ofReal_neg] at h1 ⊢
      exact h1.comp (x : ℂ) hneg
    have hfun : (fun z : ℂ ↦ F (-z)) = F := funext hF_even
    rw [hfun] at hcomp
    have hFd : deriv F x ≠ 0 := by
      rw [hcomp.deriv]
      simpa [Complex.ofReal_neg] using hys.2
    exact ⟨analyticOrderNatAt_eq_one_of_deriv_ne_zero_hy
      (hF_an x (Complex.ofReal_ne_zero.mpr hx_ne)) hFx hFd, hFd⟩
  · exact hpos_case x hx_pos hFx

/-- **Corollary `\ref{corvhy1}` (`Lommel.tex:553-559`)**:
For `c ≥ 1`, `μ ∈ (-1/2, 1/2)`, and `|ν| ∈ (μ + 1, μ + 2)`, all complex zeros of
`corvhy1Fun c μ ν` are real, nonzero, and simple, `[-π, π]` is zero-free, each `(kπ, (k+1)π)`
and `(-(k+1)π, -kπ)` (`k ≥ 1`) contains a unique zero, and every non-negative real zero lies in
`⋃ k ≥ 1, (kπ, (k + 1)π)`. -/
theorem corvhy1_zeros {c μ ν : ℝ} (hc : 1 ≤ c) (hμ_lo : -1 / 2 < μ) (hμ_hi : μ < 1 / 2)
    (hν_lo : μ + 1 < |ν|) (hν_hi : |ν| ≤ μ + 2) :
    (∀ w : ℂ, corvhy1Fun c μ ν w = 0 →
      w.im = 0 ∧ w ≠ 0 ∧ analyticOrderNatAt (corvhy1Fun c μ ν) w = 1 ∧
        deriv (corvhy1Fun c μ ν) w ≠ 0) ∧
    (∀ x ∈ Set.Icc (-Real.pi) Real.pi, corvhy1Fun c μ ν x ≠ 0) ∧
    (∀ k : ℕ, 1 ≤ k →
      ∃! x : ℝ, x ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) ∧
        corvhy1Fun c μ ν x = 0) ∧
    (∀ k : ℕ, 1 ≤ k →
      ∃! x : ℝ, x ∈ Set.Ioo (-(((k : ℝ) + 1) * Real.pi)) (-((k : ℝ) * Real.pi)) ∧
        corvhy1Fun c μ ν x = 0) ∧
    (∀ x : ℝ, 0 ≤ x → corvhy1Fun c μ ν x = 0 →
      ∃ k : ℕ, 1 ≤ k ∧ x ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)) := by
  have hadm : LommelAdmissible μ ν :=
    lommelAdmissible_of_abs_lt_neg_one (by linarith) (by linarith) (by linarith)
  have hzero_ne : corvhy1Fun c μ ν 0 ≠ 0 := corvhy1Fun_zero_ne_zero hc hμ_lo hν_lo
  let C : ℂ := (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2)⁻¹
  have hC_ne : C ≠ 0 := inv_ne_zero (by exact_mod_cast hadm.one_add_sq_sub_sq_ne_zero)
  have hV_iff : ∀ {z : ℂ}, z ≠ 0 → (lommelVAlt c μ ν z = 0 ↔ corvhy1Fun c μ ν z = 0) := by
    intro z hz
    rw [lommelVAlt_eq_cpow_mul_corvhy1Fun c μ ν hadm.one_add_sq_sub_sq_ne_zero hz,
      mul_eq_zero, div_eq_zero_iff]
    have hpow : z ^ ((μ : ℂ) + 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz)
    have hden : (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2) ≠ 0 :=
      by exact_mod_cast hadm.one_add_sq_sub_sq_ne_zero
    simp [hpow, hden]
  obtain ⟨hV_real, hV_pos_simp, hV_neg0, hV_pos0, hV_pos_k, hV_neg_k, _, _⟩ :=
    corv1_lommelVAlt hc hμ_lo hμ_hi hν_lo hν_hi
  have hV_slit : ∀ z ∈ Complex.slitPlane,
      lommelVAlt c μ ν z =
        z ^ ((μ : ℂ) + 1) * (C * corvhy1Fun c μ ν z) := fun z hz ↦ by
    rw [lommelVAlt_eq_cpow_mul_corvhy1Fun c μ ν hadm.one_add_sq_sub_sq_ne_zero
      (Complex.slitPlane_ne_zero hz)]
    dsimp [C]
    ring
  have hsimp_real : ∀ x : ℝ, x ≠ 0 → corvhy1Fun c μ ν x = 0 →
      analyticOrderNatAt (corvhy1Fun c μ ν) x = 1 ∧ deriv (corvhy1Fun c μ ν) x ≠ 0 := by
    intro x hx hFx
    have hCF : (fun z : ℂ ↦ C * corvhy1Fun c μ ν z) x = 0 := by simp [hFx]
    have hCF_s := simple_of_slitPlane_mul_even (F := fun z ↦ C * corvhy1Fun c μ ν z)
      (V := lommelVAlt c μ ν) hV_slit
      (fun z _ ↦ analyticAt_const.mul (analyticOnNhd_corvhy1Fun c hadm z (Set.mem_univ _)))
      (fun z ↦ by simp) hV_pos_simp hx hCF
    have hC_eq : ∀ z : ℂ, corvhy1Fun c μ ν z = C⁻¹ * (C * corvhy1Fun c μ ν z) := fun z ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hC_ne, one_mul]
    exact simple_of_eq_const_mul_hy
      (analyticOnNhd_corvhy1Fun c hadm x (Set.mem_univ _))
      (analyticAt_const.mul (analyticOnNhd_corvhy1Fun c hadm x (Set.mem_univ _)))
      hC_eq (inv_ne_zero hC_ne) hFx hCF_s.2
  have hw_zeros : ∀ w : ℂ, corvhy1Fun c μ ν w = 0 →
      w.im = 0 ∧ w ≠ 0 ∧ analyticOrderNatAt (corvhy1Fun c μ ν) w = 1 ∧
        deriv (corvhy1Fun c μ ν) w ≠ 0 := by
    intro w hw
    have hw_ne : w ≠ 0 := fun h0 ↦ hzero_ne (h0 ▸ hw)
    have him := (hV_real w hw_ne ((hV_iff hw_ne).mpr hw)).1
    have hweq : w = (w.re : ℂ) := Complex.ext rfl him
    have hw_re_ne : w.re ≠ 0 := fun h0 ↦ hw_ne (by rw [hweq, h0, Complex.ofReal_zero])
    have hs := hsimp_real w.re hw_re_ne (hweq ▸ hw)
    rw [← hweq] at hs
    exact ⟨him, hw_ne, hs⟩
  have hcenter : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, corvhy1Fun c μ ν x ≠ 0 := by
    intro x hx hFx
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
      · have hpi_pos : 0 < Real.pi := Real.pi_pos
        have hFpi : corvhy1Fun c μ ν Real.pi = 0 := by
          have h1 := corvhy1Fun_neg c μ ν (Real.pi : ℂ)
          rw [← Complex.ofReal_neg, hFx] at h1
          exact h1.symm
        have hVpi : lommelVAlt c μ ν Real.pi = 0 :=
          (hV_iff (Complex.ofReal_ne_zero.mpr hpi_pos.ne')).mpr hFpi
        have hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < c - lommelKernel μ ν t :=
          fun t ht ↦ pos_sub_lommelKernel_of_ge_one hc hμ_lo hμ_hi hν_lo hν_hi ht
        have hf_mono := (strictMonoOn_sub_lommelKernel c hμ_lo hμ_hi hν_lo hν_hi).monotoneOn
        have hf_int := intervalIntegrable_sub_lommelKernel c hμ_lo ν
        have hf_sg := steadyGrowth_sub_lommelKernel c hμ_lo hμ_hi hν_lo hν_hi
        have hP := polyaV_nat_mul_pi_ne_zero hf_pos hf_mono hf_int hf_sg (m := 1) le_rfl
        have hPy : polyaV (fun t ↦ c - lommelKernel μ ν t) ((Real.pi : ℝ) : ℂ) ≠ 0 := by
          convert hP
          norm_num
        rw [lommelVAlt_eq_cpow_mul_polyaV c hμ_lo hadm
          (Complex.ofReal_ne_zero.mpr hpi_pos.ne'), mul_eq_zero] at hVpi
        exact hPy (hVpi.resolve_left (Complex.cpow_ne_zero_iff.mpr
          (Or.inl (Complex.ofReal_ne_zero.mpr hpi_pos.ne'))))
      · exact hV_neg0 x ⟨hx_gt, hx_neg⟩ ((hV_iff (Complex.ofReal_ne_zero.mpr hx_neg.ne)).mpr hFx)
    · rw [Complex.ofReal_zero] at hFx
      exact hzero_ne hFx
    · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · have hVpi : lommelVAlt c μ ν Real.pi = 0 :=
          (hV_iff (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')).mpr hFx
        have hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < c - lommelKernel μ ν t :=
          fun t ht ↦ pos_sub_lommelKernel_of_ge_one hc hμ_lo hμ_hi hν_lo hν_hi ht
        have hf_mono := (strictMonoOn_sub_lommelKernel c hμ_lo hμ_hi hν_lo hν_hi).monotoneOn
        have hf_int := intervalIntegrable_sub_lommelKernel c hμ_lo ν
        have hf_sg := steadyGrowth_sub_lommelKernel c hμ_lo hμ_hi hν_lo hν_hi
        have hP := polyaV_nat_mul_pi_ne_zero hf_pos hf_mono hf_int hf_sg (m := 1) le_rfl
        have hPy : polyaV (fun t ↦ c - lommelKernel μ ν t) ((Real.pi : ℝ) : ℂ) ≠ 0 := by
          convert hP
          norm_num
        rw [lommelVAlt_eq_cpow_mul_polyaV c hμ_lo hadm
          (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'), mul_eq_zero] at hVpi
        exact hPy (hVpi.resolve_left (Complex.cpow_ne_zero_iff.mpr
          (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))))
      · exact hV_pos0 x ⟨hx_pos, hx_lt⟩ ((hV_iff (Complex.ofReal_ne_zero.mpr hx_pos.ne')).mpr hFx)
  refine ⟨hw_zeros, hcenter, fun k hk ↦ ?_, fun k hk ↦ ?_, fun x hx hFx ↦ ?_⟩
  · obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, huniq⟩ := hV_pos_k k hk
    have hkpi : 0 < (k : ℝ) * Real.pi := mul_pos (by exact_mod_cast hk) Real.pi_pos
    have hx₀_ne : (x₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hkpi.trans hx₀1.1).ne'
    refine ⟨x₀, ⟨hx₀1, (hV_iff hx₀_ne).mp hx₀2⟩, fun y ⟨hy1, hy2⟩ ↦ huniq y ⟨hy1, ?_⟩⟩
    exact (hV_iff (Complex.ofReal_ne_zero.mpr (hkpi.trans hy1.1).ne')).mpr hy2
  · obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, huniq⟩ := hV_neg_k k hk
    have hkpi : -((k : ℝ) * Real.pi) < 0 :=
      neg_neg_of_pos (mul_pos (by exact_mod_cast hk) Real.pi_pos)
    have hx₀_ne : (x₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hx₀1.2.trans hkpi).ne
    refine ⟨x₀, ⟨hx₀1, (hV_iff hx₀_ne).mp hx₀2⟩, fun y ⟨hy1, hy2⟩ ↦ huniq y ⟨hy1, ?_⟩⟩
    exact (hV_iff (Complex.ofReal_ne_zero.mpr (hy1.2.trans hkpi).ne)).mpr hy2
  · have hx_pos : 0 < x := lt_of_le_of_ne hx fun h0 ↦ by
      rw [← h0, Complex.ofReal_zero] at hFx
      exact hzero_ne hFx
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hVx : lommelVAlt c μ ν x = 0 := (hV_iff hx_ne).mpr hFx
    have h0 : ∀ y ∈ Set.Ioo 0 Real.pi, x ≠ y := fun y hy heq ↦ by
      subst heq
      exact hcenter x ⟨by linarith [hx, Real.pi_pos], hy.2.le⟩ hFx
    have hgrid : ∀ m : ℕ, 1 ≤ m → x ≠ (m : ℝ) * Real.pi := by
      intro m hm heq
      have hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < c - lommelKernel μ ν t :=
        fun t ht ↦ pos_sub_lommelKernel_of_ge_one hc hμ_lo hμ_hi hν_lo hν_hi ht
      have hf_mono := (strictMonoOn_sub_lommelKernel c hμ_lo hμ_hi hν_lo hν_hi).monotoneOn
      have hf_int := intervalIntegrable_sub_lommelKernel c hμ_lo ν
      have hf_sg := steadyGrowth_sub_lommelKernel c hμ_lo hμ_hi hν_lo hν_hi
      have hP := polyaV_nat_mul_pi_ne_zero hf_pos hf_mono hf_int hf_sg hm
      have hPy : polyaV (fun t ↦ c - lommelKernel μ ν t)
          (((m : ℝ) * Real.pi : ℝ) : ℂ) ≠ 0 := by
        convert hP
        push_cast
        rfl
      have hm_ne : (((m : ℝ) * Real.pi : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_pos.ne')
      have hVm := heq ▸ hVx
      rw [lommelVAlt_eq_cpow_mul_polyaV c hμ_lo hadm hm_ne, mul_eq_zero] at hVm
      exact hPy (hVm.resolve_left (Complex.cpow_ne_zero_iff.mpr (Or.inl hm_ne)))
    exact pos_real_mem_Ioo_nat_mul_pi hx_pos h0 hgrid

/-- Shifted hypergeometric sinc difference (`Lommel.tex:566`), with the removable singularity at
`z = 0` extended analytically by `lim_{z → 0} sin z / z = 1`:
`a_{μ+2,ν} (c a_{μ+1,ν} + 1) (sin z / z) - ₁F₂(1; (μ - ν + 3)/2, (μ + ν + 3)/2; -z^2 / 4)`. -/
def corvhy2Fun (c μ ν : ℝ) (z : ℂ) : ℂ :=
  ((lommelAConst (μ + 2) ν * (c * lommelAConst (μ + 1) ν + 1) : ℝ) : ℂ) *
      (if z = 0 then (1 : ℂ) else Complex.sin z / z) -
    Complex.hypergeometric1F2 1 (((μ : ℂ) - ν + 3) / 2) (((μ : ℂ) + ν + 3) / 2)
      (-(z ^ 2) / 4)

/-- Definitional unfolding of `corvhy2Fun`. -/
theorem corvhy2Fun_def (c μ ν : ℝ) (z : ℂ) :
    corvhy2Fun c μ ν z =
      ((lommelAConst (μ + 2) ν * (c * lommelAConst (μ + 1) ν + 1) : ℝ) : ℂ) *
          (if z = 0 then (1 : ℂ) else Complex.sin z / z) -
        Complex.hypergeometric1F2 1 (((μ : ℂ) - ν + 3) / 2) (((μ : ℂ) + ν + 3) / 2)
          (-(z ^ 2) / 4) := by
  rfl

/-- Evaluation of `corvhy2Fun` away from the origin. -/
theorem corvhy2Fun_of_ne_zero (c μ ν : ℝ) {z : ℂ} (hz : z ≠ 0) :
    corvhy2Fun c μ ν z =
      ((lommelAConst (μ + 2) ν * (c * lommelAConst (μ + 1) ν + 1) : ℝ) : ℂ) *
          (Complex.sin z / z) -
        Complex.hypergeometric1F2 1 (((μ : ℂ) - ν + 3) / 2) (((μ : ℂ) + ν + 3) / 2)
          (-(z ^ 2) / 4) := by
  simp [corvhy2Fun_def, hz]

/-- Evenness `corvhy2Fun c μ ν (-z) = corvhy2Fun c μ ν z`. -/
@[simp]
theorem corvhy2Fun_neg (c μ ν : ℝ) (z : ℂ) : corvhy2Fun c μ ν (-z) = corvhy2Fun c μ ν z := by
  by_cases hz : z = 0 <;> simp [corvhy2Fun_def, hz, div_neg, neg_div]

/-- Origin value (analytic limit as `z → 0`):
`corvhy2Fun c μ ν 0 = a_{μ+2,ν} (c a_{μ+1,ν} + 1) - 1`. -/
@[simp]
theorem corvhy2Fun_zero (c μ ν : ℝ) :
    corvhy2Fun c μ ν 0 =
      ((lommelAConst (μ + 2) ν * (c * lommelAConst (μ + 1) ν + 1) : ℝ) : ℂ) - 1 := by
  simp [corvhy2Fun_def]

private lemma not_neg_two_mul_of_Ioo_neg_two_zero {x : ℝ} (hlo : -2 < x) (hhi : x < 0)
    (n : ℕ) : x ≠ -((2 * n : ℕ) : ℝ) := by
  intro hn
  rcases n with _ | k
  · simp at hn; linarith
  · have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    push_cast at hn
    linarith

private lemma lommelAConst_add_one_mul_add_two_corvhy2 {μ ν : ℝ}
    (hreg : (-3 / 2 < μ ∧ μ < -1 / 2 ∧ μ + 2 < |ν| ∧ |ν| < μ + 3) ∨
      (-1 / 2 < μ ∧ |ν| < μ + 1)) :
    lommelAConst (μ + 1) ν * lommelAConst (μ + 2) ν = (μ + 1) ^ 2 - ν ^ 2 := by
  have h1 : ∀ n : ℕ, (μ + 1) + ν ≠ -((2 * n : ℕ) : ℝ) := by
    rcases hreg with ⟨hμ_lo, _, hν_lo, hν_hi⟩ | ⟨_, hν⟩
    · rcases le_or_gt 0 ν with hν | hν
      · rw [abs_of_nonneg hν] at hν_lo hν_hi
        intro n hn
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        push_cast at hn
        linarith
      · rw [abs_of_neg hν] at hν_lo hν_hi
        exact not_neg_two_mul_of_Ioo_neg_two_zero (by linarith) (by linarith)
    · intro n hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast at hn
      linarith [abs_lt.mp hν]
  have h2 : ∀ n : ℕ, (μ + 1) - ν ≠ -((2 * n : ℕ) : ℝ) := by
    rcases hreg with ⟨hμ_lo, _, hν_lo, hν_hi⟩ | ⟨_, hν⟩
    · rcases le_or_gt 0 ν with hν | hν
      · rw [abs_of_nonneg hν] at hν_lo hν_hi
        exact not_neg_two_mul_of_Ioo_neg_two_zero (by linarith) (by linarith)
      · rw [abs_of_neg hν] at hν_lo hν_hi
        intro n hn
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        push_cast at hn
        linarith
    · intro n hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast at hn
      linarith [abs_lt.mp hν]
  have h3 : ∀ n : ℕ, (μ + 1) + 1 + ν ≠ -((2 * n : ℕ) : ℝ) := by
    rcases hreg with ⟨hμ_lo, _, hν_lo, hν_hi⟩ | ⟨_, hν⟩
    · rcases le_or_gt 0 ν with hν | hν
      · rw [abs_of_nonneg hν] at hν_lo hν_hi
        intro n hn
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        push_cast at hn
        linarith
      · rw [abs_of_neg hν] at hν_lo hν_hi
        exact not_neg_two_mul_of_Ioo_neg_two_zero (by linarith) (by linarith)
    · intro n hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast at hn
      linarith [abs_lt.mp hν]
  have h4 : ∀ n : ℕ, (μ + 1) + 1 - ν ≠ -((2 * n : ℕ) : ℝ) := by
    rcases hreg with ⟨hμ_lo, _, hν_lo, hν_hi⟩ | ⟨_, hν⟩
    · rcases le_or_gt 0 ν with hν | hν
      · rw [abs_of_nonneg hν] at hν_lo hν_hi
        exact not_neg_two_mul_of_Ioo_neg_two_zero (by linarith) (by linarith)
      · rw [abs_of_neg hν] at hν_lo hν_hi
        intro n hn
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        push_cast at hn
        linarith
    · intro n hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast at hn
      linarith [abs_lt.mp hν]
  simpa [show μ + 1 + 1 = μ + 2 by ring] using lommelAConst_mul_add_one h1 h2 h3 h4

private lemma corvhy2Fun_zero_ne_zero {c μ ν : ℝ} (hc : 0 ≤ c)
    (hreg : (-3 / 2 < μ ∧ μ < -1 / 2 ∧ μ + 2 < |ν| ∧ |ν| < μ + 3) ∨
      (-1 / 2 < μ ∧ |ν| < μ + 1))
    (hadm : LommelAdmissible μ ν) (hadm1 : LommelAdmissible (μ + 1) ν) :
    corvhy2Fun c μ ν 0 ≠ 0 := by
  have hμ_lo : -3 / 2 < μ := by rcases hreg with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hadm2 : LommelAdmissible (μ + 1 + 1) ν := by
    have hplus : -1 < (μ + 1 + 1) + |ν| := by linarith [abs_nonneg ν]
    have hminus : -1 < (μ + 1 + 1) - |ν| := by
      rcases hreg with ⟨_, _, _, hν_hi⟩ | ⟨_, hν⟩ <;> linarith
    rcases le_or_gt 0 ν with hν | hν
    · rw [abs_of_nonneg hν] at hplus hminus
      exact lommelAdmissible_of_gt_neg_one hplus hminus
    · rw [abs_of_neg hν] at hplus hminus
      exact lommelAdmissible_of_gt_neg_one (by linarith) (by linarith)
  have ha1_pos : 0 < lommelAConst (μ + 1) ν := by
    rcases hreg with ⟨hμ_lo', _, hν_lo, hν_hi⟩ | ⟨_, hν⟩
    · exact lommelAConst_add_one_pos_of_band hμ_lo' hν_lo hν_hi
    · exact lommelAConst_add_one_pos_of_gt hν
  have ha_mul : lommelAConst (μ + 1) ν * lommelAConst (μ + 2) ν = (μ + 1) ^ 2 - ν ^ 2 :=
    lommelAConst_add_one_mul_add_two_corvhy2 hreg
  have hden : (μ + 1) ^ 2 - ν ^ 2 ≠ 0 := hadm.one_add_sq_sub_sq_ne_zero
  have ha1_ne : lommelAConst (μ + 1) ν ≠ 0 := ha1_pos.ne'
  have ha2_ne : lommelAConst (μ + 2) ν ≠ 0 := right_ne_zero_of_mul (ha_mul.symm ▸ hden)
  have hk_int : IntervalIntegrable (lommelKernel (μ + 1) ν) volume 0 1 :=
    intervalIntegrable_lommelKernel (by linarith) ν
  have hk_val : ∫ t in (0 : ℝ)..1, lommelKernel (μ + 1) ν t = (lommelAConst (μ + 2) ν)⁻¹ := by
    simpa [show μ + 1 + 1 = μ + 2 by ring] using
      integral_lommelKernel_eq_inv_a (μ := μ + 1) (by linarith) hadm1 hadm2
  have hg_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 < c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν :=
    fun t ht ↦ add_one_sub_div_lommelAConst_pos hc hreg ht
  have hg_int : IntervalIntegrable
      (fun t ↦ c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν) volume 0 1 :=
    intervalIntegrable_add_one_sub_div_lommelAConst c hμ_lo ν
  have hU0_pos : 0 < (polyaU
      (fun t ↦ c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν) 0).re :=
    polyaU_zero_pos hg_pos hg_int
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl, polyaU_ofReal_re hg_int 0] at hU0_pos
  simp only [zero_mul, Real.cos_zero, mul_one] at hU0_pos
  have hint_eq : ∫ t in (0 : ℝ)..1,
      (c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν) =
      c + (1 - (lommelAConst (μ + 2) ν)⁻¹) / lommelAConst (μ + 1) ν := by
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ c) volume 0 1 := intervalIntegrable_const
    have h2 : IntervalIntegrable
        (fun t : ℝ ↦ (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν) volume 0 1 :=
      (intervalIntegrable_const.sub hk_int).div_const _
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
      intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const hk_int,
      intervalIntegral.integral_const, hk_val]
    simp
  rw [hint_eq] at hU0_pos
  have hre_eq : lommelAConst (μ + 2) ν * (c * lommelAConst (μ + 1) ν + 1) - 1 =
      ((μ + 1) ^ 2 - ν ^ 2) *
        (c + (1 - (lommelAConst (μ + 2) ν)⁻¹) / lommelAConst (μ + 1) ν) := by
    rw [← ha_mul]
    field_simp [ha1_ne, ha2_ne]
    ring
  rw [corvhy2Fun_zero]
  have hval : ((lommelAConst (μ + 2) ν * (c * lommelAConst (μ + 1) ν + 1) : ℝ) : ℂ) - 1 =
      ((lommelAConst (μ + 2) ν * (c * lommelAConst (μ + 1) ν + 1) - 1 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hval, Complex.ofReal_ne_zero, hre_eq]
  exact mul_ne_zero hden hU0_pos.ne'

private lemma lommelUAlt_eq_cpow_mul_corvhy2Fun (c : ℝ) {μ ν : ℝ}
    (hreg : (-3 / 2 < μ ∧ μ < -1 / 2 ∧ μ + 2 < |ν| ∧ |ν| < μ + 3) ∨
      (-1 / 2 < μ ∧ |ν| < μ + 1)) (hden : (μ + 1) ^ 2 - ν ^ 2 ≠ 0)
    {z : ℂ} (hz : z ≠ 0) :
    lommelUAlt c μ ν z =
      z ^ ((μ : ℂ) + 1) / (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2) * corvhy2Fun c μ ν z := by
  have ha1_pos : 0 < lommelAConst (μ + 1) ν := by
    rcases hreg with ⟨hμ_lo, _, hν_lo, hν_hi⟩ | ⟨_, hν⟩
    · exact lommelAConst_add_one_pos_of_band hμ_lo hν_lo hν_hi
    · exact lommelAConst_add_one_pos_of_gt hν
  have ha_mul : (lommelAConst (μ + 1) ν : ℂ) * (lommelAConst (μ + 2) ν : ℂ) =
      ((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2 := by
    exact_mod_cast lommelAConst_add_one_mul_add_two_corvhy2 hreg
  have hden_c : ((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden
  have ha1_ne : (lommelAConst (μ + 1) ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha1_pos.ne'
  have ha2_ne : (lommelAConst (μ + 2) ν : ℂ) ≠ 0 :=
    right_ne_zero_of_mul (ha_mul.symm ▸ hden_c)
  have hcoeff : (c : ℂ) + ((lommelAConst (μ + 1) ν : ℝ)⁻¹ : ℂ) =
      ((lommelAConst (μ + 2) ν * (c * lommelAConst (μ + 1) ν + 1) : ℝ) : ℂ) /
        (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2) := by
    push_cast
    rw [← ha_mul]
    field_simp [ha1_ne, ha2_ne]
  have hcpow : z ^ (μ : ℂ) = z ^ ((μ : ℂ) + 1) / z := by
    calc
      z ^ (μ : ℂ) = z ^ ((μ : ℂ) + 1 + (-1)) := by ring_nf
      _ = z ^ ((μ : ℂ) + 1) * z ^ (-1 : ℂ) := Complex.cpow_add _ _ hz
      _ = z ^ ((μ : ℂ) + 1) / z := by rw [Complex.cpow_neg_one, div_eq_mul_inv]
  rw [lommelUAlt_def, lommelS_eq_hypergeometric1F2, corvhy2Fun_of_ne_zero c μ ν hz, hcoeff, hcpow]
  field_simp [hden_c, hz]

/-- `corvhy2Fun c μ ν` is an entire function on `ℂ` (the `z = 0` value `1` is the unique
analytic continuation of `sin z / z`). -/
theorem analyticOnNhd_corvhy2Fun (c : ℝ) {μ ν : ℝ} (hadm : LommelAdmissible μ ν) :
    AnalyticOnNhd ℂ (corvhy2Fun c μ ν) Set.univ := by
  have hF_an : AnalyticOnNhd ℂ
      (fun ζ : ℂ ↦ Complex.hypergeometric1F2 1 (((μ : ℂ) - ν + 3) / 2) (((μ : ℂ) + ν + 3) / 2)
        (-(ζ ^ 2) / 4)) Set.univ :=
    (Complex.analyticOnNhd_hypergeometric1F2 1
      hadm.b1_add_nat_ne_zero hadm.b2_add_nat_ne_zero).comp
      (analyticOnNhd_univ_iff_differentiable.mpr ((differentiable_pow 2).neg.div_const 4))
      (Set.mapsTo_univ _ _)
  have hEq : corvhy2Fun c μ ν = fun ζ : ℂ ↦
      ((lommelAConst (μ + 2) ν * (c * lommelAConst (μ + 1) ν + 1) : ℝ) : ℂ) *
          Complex.hypergeometric1F2 1 1 (3 / 2) (-(ζ ^ 2) / 4) -
        Complex.hypergeometric1F2 1 (((μ : ℂ) - ν + 3) / 2) (((μ : ℂ) + ν + 3) / 2)
          (-(ζ ^ 2) / 4) :=
    funext fun ζ ↦ by rw [corvhy2Fun_def, sinc_patch_eq_hypergeometric1F2]
  rw [hEq]
  exact (analyticOnNhd_const.mul analyticOnNhd_sinc_hypergeometric).sub hF_an

/-- **Corollary `\ref{corvhy2}` (`Lommel.tex:563-569`)**:
For `c ≥ 0` and either `-3/2 < μ < -1/2` with `μ + 2 < |ν| < μ + 3` or `-1/2 < μ` with
`|ν| < μ + 1` (in particular `ν ∈ (μ + 2, μ + 3)` or `ν ∈ (0, μ + 1)`), all complex zeros of
`corvhy2Fun c μ ν` are real, nonzero, and simple, `[-π/2, π/2]` is zero-free, each interval
`((2k + 1)π/2, (2k + 3)π/2)` and `(-(2k + 3)π/2, -(2k + 1)π/2)` (`k : ℕ`) contains a unique zero,
and every non-negative real zero lies in `⋃ k : ℕ, ((2k + 1)π/2, (2k + 3)π/2)`. -/
theorem corvhy2_zeros {c μ ν : ℝ} (hc : 0 ≤ c)
    (hreg : (-3 / 2 < μ ∧ μ < -1 / 2 ∧ μ + 2 < |ν| ∧ |ν| < μ + 3) ∨
      (-1 / 2 < μ ∧ |ν| < μ + 1)) :
    (∀ w : ℂ, corvhy2Fun c μ ν w = 0 →
      w.im = 0 ∧ w ≠ 0 ∧ analyticOrderNatAt (corvhy2Fun c μ ν) w = 1 ∧
        deriv (corvhy2Fun c μ ν) w ≠ 0) ∧
    (∀ x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), corvhy2Fun c μ ν x ≠ 0) ∧
    (∀ k : ℕ,
      ∃! x : ℝ, x ∈ Set.Ioo ((2 * (k : ℝ) + 1) * Real.pi / 2)
          ((2 * (k : ℝ) + 3) * Real.pi / 2) ∧
        corvhy2Fun c μ ν x = 0) ∧
    (∀ k : ℕ,
      ∃! x : ℝ, x ∈ Set.Ioo (-((2 * (k : ℝ) + 3) * Real.pi / 2))
          (-((2 * (k : ℝ) + 1) * Real.pi / 2)) ∧
        corvhy2Fun c μ ν x = 0) ∧
    (∀ x : ℝ, 0 ≤ x → corvhy2Fun c μ ν x = 0 →
      ∃ k : ℕ,
        x ∈ Set.Ioo ((2 * (k : ℝ) + 1) * Real.pi / 2) ((2 * (k : ℝ) + 3) * Real.pi / 2)) := by
  have hμ_lo : -3 / 2 < μ := by rcases hreg with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hadm : LommelAdmissible μ ν := by
    rcases hreg with ⟨_, _, hν_lo, hν_hi⟩ | ⟨hμ, hν⟩
    · exact lommelAdmissible_of_abs_lt_neg_one (by linarith) (by linarith) (by linarith)
    · have hplus : -1 < μ + |ν| := by linarith [abs_nonneg ν]
      have hminus : -1 < μ - |ν| := by linarith
      rcases le_or_gt 0 ν with hν | hν
      · rw [abs_of_nonneg hν] at hplus hminus
        exact lommelAdmissible_of_gt_neg_one hplus hminus
      · rw [abs_of_neg hν] at hplus hminus
        exact lommelAdmissible_of_gt_neg_one (by linarith) (by linarith)
  have hadm1 : LommelAdmissible (μ + 1) ν := by
    rcases hreg with ⟨_, _, hν_lo, hν_hi⟩ | ⟨hμ, hν⟩
    · exact lommelAdmissible_of_abs_lt_neg_one (by linarith) (by linarith) (by linarith)
    · have hplus : -1 < (μ + 1) + |ν| := by linarith [abs_nonneg ν]
      have hminus : -1 < (μ + 1) - |ν| := by linarith
      rcases le_or_gt 0 ν with hν | hν
      · rw [abs_of_nonneg hν] at hplus hminus
        exact lommelAdmissible_of_gt_neg_one hplus hminus
      · rw [abs_of_neg hν] at hplus hminus
        exact lommelAdmissible_of_gt_neg_one (by linarith) (by linarith)
  have hzero_ne : corvhy2Fun c μ ν 0 ≠ 0 := corvhy2Fun_zero_ne_zero hc hreg hadm hadm1
  let C : ℂ := (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2)⁻¹
  have hC_ne : C ≠ 0 := inv_ne_zero (by exact_mod_cast hadm.one_add_sq_sub_sq_ne_zero)
  have hU_iff : ∀ {z : ℂ}, z ≠ 0 → (lommelUAlt c μ ν z = 0 ↔ corvhy2Fun c μ ν z = 0) := by
    intro z hz
    rw [lommelUAlt_eq_cpow_mul_corvhy2Fun c hreg hadm.one_add_sq_sub_sq_ne_zero hz,
      mul_eq_zero, div_eq_zero_iff]
    have hpow : z ^ ((μ : ℂ) + 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz)
    have hden : (((μ : ℂ) + 1) ^ 2 - (ν : ℂ) ^ 2) ≠ 0 :=
      by exact_mod_cast hadm.one_add_sq_sub_sq_ne_zero
    simp [hpow, hden]
  obtain ⟨hU_real, hU_pos_simp, hU_center, hU_pos_k, hU_neg_k, _, _⟩ := corv2_lommelUAlt hc hreg
  have hU_slit : ∀ z ∈ Complex.slitPlane,
      lommelUAlt c μ ν z =
        z ^ ((μ : ℂ) + 1) * (C * corvhy2Fun c μ ν z) := fun z hz ↦ by
    rw [lommelUAlt_eq_cpow_mul_corvhy2Fun c hreg hadm.one_add_sq_sub_sq_ne_zero
      (Complex.slitPlane_ne_zero hz)]
    dsimp [C]
    ring
  have hsimp_real : ∀ x : ℝ, x ≠ 0 → corvhy2Fun c μ ν x = 0 →
      analyticOrderNatAt (corvhy2Fun c μ ν) x = 1 ∧ deriv (corvhy2Fun c μ ν) x ≠ 0 := by
    intro x hx hFx
    have hCF : (fun z : ℂ ↦ C * corvhy2Fun c μ ν z) x = 0 := by simp [hFx]
    have hCF_s := simple_of_slitPlane_mul_even (F := fun z ↦ C * corvhy2Fun c μ ν z)
      (V := lommelUAlt c μ ν) hU_slit
      (fun z _ ↦ analyticAt_const.mul (analyticOnNhd_corvhy2Fun c hadm z (Set.mem_univ _)))
      (fun z ↦ by simp) hU_pos_simp hx hCF
    have hC_eq : ∀ z : ℂ, corvhy2Fun c μ ν z = C⁻¹ * (C * corvhy2Fun c μ ν z) := fun z ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ hC_ne, one_mul]
    exact simple_of_eq_const_mul_hy
      (analyticOnNhd_corvhy2Fun c hadm x (Set.mem_univ _))
      (analyticAt_const.mul (analyticOnNhd_corvhy2Fun c hadm x (Set.mem_univ _)))
      hC_eq (inv_ne_zero hC_ne) hFx hCF_s.2
  have hw_zeros : ∀ w : ℂ, corvhy2Fun c μ ν w = 0 →
      w.im = 0 ∧ w ≠ 0 ∧ analyticOrderNatAt (corvhy2Fun c μ ν) w = 1 ∧
        deriv (corvhy2Fun c μ ν) w ≠ 0 := by
    intro w hw
    have hw_ne : w ≠ 0 := fun h0 ↦ hzero_ne (h0 ▸ hw)
    have him := (hU_real w hw_ne ((hU_iff hw_ne).mpr hw)).1
    have hweq : w = (w.re : ℂ) := Complex.ext rfl him
    have hw_re_ne : w.re ≠ 0 := fun h0 ↦ hw_ne (by rw [hweq, h0, Complex.ofReal_zero])
    have hs := hsimp_real w.re hw_re_ne (hweq ▸ hw)
    rw [← hweq] at hs
    exact ⟨him, hw_ne, hs⟩
  have hcenter : ∀ x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), corvhy2Fun c μ ν x ≠ 0 := by
    intro x hx hFx
    rcases eq_or_lt_of_le hx.2 with hpi2 | hlt
    · have hx_pos : 0 < x := by rw [hpi2]; positivity
      have hUx : lommelUAlt c μ ν x = 0 :=
        (hU_iff (Complex.ofReal_ne_zero.mpr hx_pos.ne')).mpr hFx
      have hg_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          0 < c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν :=
        fun t ht ↦ add_one_sub_div_lommelAConst_pos hc hreg ht
      have hg_mono := (strictMonoOn_add_one_sub_div_lommelAConst c hreg).monotoneOn
      have hg_int := intervalIntegrable_add_one_sub_div_lommelAConst c hμ_lo ν
      have hg_sg := steadyGrowth_add_one_sub_div_lommelAConst c hreg
      have hP := polyaU_odd_pi_div_two_ne_zero hg_pos hg_mono hg_int hg_sg 0
      have hPy : polyaU
          (fun t ↦ c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν)
          ((Real.pi / 2 : ℝ) : ℂ) ≠ 0 := by
        convert hP
        norm_num
      rw [lommelUAlt_eq_cpow_mul_polyaU c hμ_lo hadm hadm1
        (Complex.ofReal_ne_zero.mpr hx_pos.ne'), hpi2, mul_eq_zero] at hUx
      exact hPy (hUx.resolve_left (Complex.cpow_ne_zero_iff.mpr
        (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity)))))
    · rcases eq_or_lt_of_le hx.1 with hmpi2 | hgt
      · have hpi_pos : 0 < Real.pi / 2 := by positivity
        have hFpi : corvhy2Fun c μ ν ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
          have h1 := corvhy2Fun_neg c μ ν ((Real.pi / 2 : ℝ) : ℂ)
          rw [← Complex.ofReal_neg, hmpi2, hFx] at h1
          exact h1.symm
        have hUpi : lommelUAlt c μ ν ((Real.pi / 2 : ℝ) : ℂ) = 0 :=
          (hU_iff (Complex.ofReal_ne_zero.mpr hpi_pos.ne')).mpr hFpi
        have hg_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
            0 < c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν :=
          fun t ht ↦ add_one_sub_div_lommelAConst_pos hc hreg ht
        have hg_mono := (strictMonoOn_add_one_sub_div_lommelAConst c hreg).monotoneOn
        have hg_int := intervalIntegrable_add_one_sub_div_lommelAConst c hμ_lo ν
        have hg_sg := steadyGrowth_add_one_sub_div_lommelAConst c hreg
        have hP := polyaU_odd_pi_div_two_ne_zero hg_pos hg_mono hg_int hg_sg 0
        have hPy : polyaU
            (fun t ↦ c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν)
            ((Real.pi / 2 : ℝ) : ℂ) ≠ 0 := by
          convert hP
          norm_num
        rw [lommelUAlt_eq_cpow_mul_polyaU c hμ_lo hadm hadm1
          (Complex.ofReal_ne_zero.mpr hpi_pos.ne'), mul_eq_zero] at hUpi
        exact hPy (hUpi.resolve_left (Complex.cpow_ne_zero_iff.mpr
          (Or.inl (Complex.ofReal_ne_zero.mpr hpi_pos.ne'))))
      · by_cases hx0 : x = 0
        · rw [hx0, Complex.ofReal_zero] at hFx
          exact hzero_ne hFx
        · have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
          have hUx : lommelUAlt c μ ν x = 0 := (hU_iff hx_ne).mpr hFx
          exact hU_center x hx hx0 hUx
  refine ⟨hw_zeros, hcenter, fun k ↦ ?_, fun k ↦ ?_, fun x hx hFx ↦ ?_⟩
  · obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, huniq⟩ := hU_pos_k k
    have hkpi : 0 < (2 * (k : ℝ) + 1) * Real.pi / 2 := by positivity
    have hx₀_ne : (x₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hkpi.trans hx₀1.1).ne'
    refine ⟨x₀, ⟨hx₀1, (hU_iff hx₀_ne).mp hx₀2⟩, fun y ⟨hy1, hy2⟩ ↦ huniq y ⟨hy1, ?_⟩⟩
    exact (hU_iff (Complex.ofReal_ne_zero.mpr (hkpi.trans hy1.1).ne')).mpr hy2
  · obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, huniq⟩ := hU_neg_k k
    have hkpi : -((2 * (k : ℝ) + 1) * Real.pi / 2) < 0 :=
      neg_neg_of_pos (by positivity)
    have hx₀_ne : (x₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hx₀1.2.trans hkpi).ne
    refine ⟨x₀, ⟨hx₀1, (hU_iff hx₀_ne).mp hx₀2⟩, fun y ⟨hy1, hy2⟩ ↦ huniq y ⟨hy1, ?_⟩⟩
    exact (hU_iff (Complex.ofReal_ne_zero.mpr (hy1.2.trans hkpi).ne)).mpr hy2
  · have hx_ne : (x : ℂ) ≠ 0 := fun h0 ↦ hzero_ne (h0 ▸ hFx)
    have hUx : lommelUAlt c μ ν x = 0 := (hU_iff hx_ne).mpr hFx
    have h0 : ∀ y ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), x ≠ y := fun y hy heq ↦
      hcenter x (heq ▸ hy) hFx
    have hgrid : ∀ m : ℕ, x ≠ (2 * (m : ℝ) + 1) * Real.pi / 2 := by
      intro m heq
      have hg_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          0 < c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν :=
        fun t ht ↦ add_one_sub_div_lommelAConst_pos hc hreg ht
      have hg_mono := (strictMonoOn_add_one_sub_div_lommelAConst c hreg).monotoneOn
      have hg_int := intervalIntegrable_add_one_sub_div_lommelAConst c hμ_lo ν
      have hg_sg := steadyGrowth_add_one_sub_div_lommelAConst c hreg
      have hP := polyaU_odd_pi_div_two_ne_zero hg_pos hg_mono hg_int hg_sg m
      have hPy : polyaU
          (fun t ↦ c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν)
          ((((2 * (m : ℝ) + 1) * Real.pi / 2 : ℝ)) : ℂ) ≠ 0 := by
        convert hP
        push_cast
        rfl
      have hm_ne : (((2 * (m : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      have hUm := heq ▸ hUx
      rw [lommelUAlt_eq_cpow_mul_polyaU c hμ_lo hadm hadm1 hm_ne, mul_eq_zero] at hUm
      exact hPy (hUm.resolve_left (Complex.cpow_ne_zero_iff.mpr (Or.inl hm_ne)))
    exact nonneg_real_mem_Ioo_odd_pi_div_two hx h0 hgrid

end Papers.arxiv_2312_00426

end
