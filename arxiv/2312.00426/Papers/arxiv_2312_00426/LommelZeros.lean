module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Zullo, "Integral representations
   and zeros of the Lommel function and the hypergeometric $_1F_2$ function", arXiv:2312.00426v1,
   https://arxiv.org/abs/2312.00426v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2312_00426.Defs
public import Papers.arxiv_2312_00426.PolyaTheorem

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2312_00426.IntegralRepresentations
import Papers.arxiv_2312_00426.Monotonicity

/-!
# Zero Distribution and Positivity of Lommel Functions (`arXiv:2312.00426v1`)

Formalization of Corollaries `\ref{cor0}`, `\ref{cor1}`, `\ref{cor2}`, `\ref{corv1}`,
`\ref{cor4}`, `\ref{corv2}`, and `\ref{corfin}` (`Lommel.tex:254-256`, `399-420`, `473-506`),
together with explicit refutations and repairs of the literal interval-indexing issues in
`\ref{cor0}` and `\ref{corfin}`.

## Main declarations

* `Papers.arxiv_2312_00426.cor0_repaired`, `Papers.arxiv_2312_00426.cor0_literal_disproof`:
  zero distribution of `s_{0,ν}` for `|ν| < 1` (`Lommel.tex:254-256`), plus refutation of the
  literal `k = 0` (`(0, π)`) claim.
* `Papers.arxiv_2312_00426.cor1_lommelS`: real simple zeros of `s_{μ,ν}` in `(kπ, (k+1)π)` for
  `μ ∈ (-1/2, 1/2)` and `|μ| ≤ |ν| < μ + 1` (`\ref{cor1}`).
* `Papers.arxiv_2312_00426.cor2_lommelS`: positivity on `(0, ∞)` and absence of nonzero real
  zeros for `μ > 1/2`, `|ν| ≤ μ` (`\ref{cor2}`).
* `Papers.arxiv_2312_00426.corv1_lommelVAlt`: real simple zeros of `V_{μ,ν}` for `c ≥ 1`,
  `μ ∈ (-1/2, 1/2)`, `μ + 1 < |ν| ≤ μ + 2` (`\ref{corv1}`).
* `Papers.arxiv_2312_00426.cor4_lommelS`: real simple zeros of `s_{μ,ν}` in `((2k+1)π/2, ...)`
  for `μ ∈ (-3/2, -1/2)`, `|μ + 1| < |ν| < μ + 2` (`\ref{cor4}`).
* `Papers.arxiv_2312_00426.corv2_lommelUAlt`: real simple zeros of `U_{μ,ν}` for `c ≥ 0`
  (`Lommel.tex:488-490`, `\ref{corv2}`).
* `Papers.arxiv_2312_00426.lommelThetaComb`, `Papers.arxiv_2312_00426.corfin_repaired`,
  `Papers.arxiv_2312_00426.corfin_literal_disproof`: Szegő combination and exact localization
  for `\ref{corfin}` (`Lommel.tex:504-506`), plus refutation of universal single-zero containment
  across both `k = -1` and `k = 0`.

## Source correspondence

* `Lommel.tex:254-256`: `cor0_repaired`, `cor0_literal_disproof`.
* `Lommel.tex:399-405`: `cor1_lommelS`, `cor2_lommelS`.
* `Lommel.tex:415-420`: `lommelVAlt_eq_cpow_mul_polyaV`, `corv1_lommelVAlt`.
* `Lommel.tex:473-475`: `cor4_lommelS`.
* `Lommel.tex:484-490`: `lommelUAlt_eq_cpow_mul_polyaU`,
  `corv2_lommelUAlt`.
* `Lommel.tex:504-506`: `lommelThetaComb`, `corfin_repaired`,
  `corfin_literal_disproof`.

## Formalization notes

* `Lommel.tex:254-256` (`\ref{cor0}`): literal `k = 0, 1, 2, ...` for "non-negative zeros"
  is false because `s_{0,ν}(0) = 0 ∉ (0, π)` and `(0, π)` is zero-free (`cor0_literal_disproof`).
* `Lommel.tex:504-506` (`\ref{corfin}`): for every `θ ∈ [0, π]`, at least one of `k = -1` or
  `k = 0` in `(\ref{genint})` is zero-free (`corfin_literal_disproof`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2312_00426

/-! ### 1. Parameter Admissibility and Simplicity Transfer Helpers -/

private lemma not_odd_neg_int_of_Ioo_neg_three_neg_one {x : ℝ} (hlo : -3 < x) (hhi : x < -1)
    (n : ℕ) : x ≠ -((2 * n + 1 : ℕ) : ℝ) := by
  intro heq
  rcases n with _ | m
  · push_cast at heq; linarith
  · have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast at heq
    linarith

private lemma lommelAdmissible_of_gt_band {μ ν : ℝ} (hlo : -1 < μ + |ν|)
    (h1 : -3 < μ - |ν|) (h2 : μ - |ν| < -1) : LommelAdmissible μ ν := by
  have h1' : ∀ n : ℕ, μ + |ν| ≠ -((2 * n + 1 : ℕ) : ℝ) := fun n heq ↦ by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast at heq
    linarith
  have h2' : ∀ n : ℕ, μ - |ν| ≠ -((2 * n + 1 : ℕ) : ℝ) :=
    not_odd_neg_int_of_Ioo_neg_three_neg_one h1 h2
  rw [lommelAdmissible_iff]
  rcases le_or_gt 0 ν with hν | hν
  · rw [abs_of_nonneg hν] at h1' h2'
    exact ⟨h1', h2'⟩
  · rw [abs_of_neg hν] at h1' h2'
    exact ⟨fun n h ↦ h2' n (by linarith), fun n h ↦ h1' n (by linarith)⟩

private lemma lommelAdmissible_of_lt_half_band_pos {μ ν : ℝ}
    (hν_lo : |μ| ≤ |ν|) (hν_hi : |ν| < μ + 1) : LommelAdmissible μ ν := by
  have hplus : -1 < μ + |ν| := by have := neg_le_abs μ; linarith
  have hminus : -1 < μ - |ν| := by linarith
  rcases le_or_gt 0 ν with hν | hν
  · rw [abs_of_nonneg hν] at hplus hminus
    exact lommelAdmissible_of_gt_neg_one hplus hminus
  · rw [abs_of_neg hν] at hplus hminus
    exact lommelAdmissible_of_gt_neg_one (by linarith) (by linarith)

private lemma lommelAdmissible_sub_one_of_lt_half {μ ν : ℝ}
    (hν_lo : |μ| < |ν|) (hν_hi : |ν| < μ + 1) : LommelAdmissible (μ - 1) ν := by
  have hplus : -1 < (μ - 1) + |ν| := by have := neg_le_abs μ; linarith
  have h1 : -3 < (μ - 1) - |ν| := by linarith
  have h2 : (μ - 1) - |ν| < -1 := by have := le_abs_self μ; linarith
  exact lommelAdmissible_of_gt_band hplus h1 h2

private lemma lommelAdmissible_of_cor2_regime {μ ν : ℝ} (hμ : 1 / 2 < μ) (hν : |ν| ≤ μ) :
    LommelAdmissible μ ν := by
  have hplus : -1 < μ + |ν| := by linarith [abs_nonneg ν]
  have hminus : -1 < μ - |ν| := by linarith
  rcases le_or_gt 0 ν with hle | hlt
  · rw [abs_of_nonneg hle] at hplus hminus
    exact lommelAdmissible_of_gt_neg_one hplus hminus
  · rw [abs_of_neg hlt] at hplus hminus
    exact lommelAdmissible_of_gt_neg_one (by linarith) (by linarith)

private lemma lommelAdmissible_of_corv1_regime {μ ν : ℝ} (hμ_lo : -1 / 2 < μ)
    (hν_lo : μ + 1 < |ν|) (hν_hi : |ν| ≤ μ + 2) : LommelAdmissible μ ν :=
  lommelAdmissible_of_gt_band (by linarith) (by linarith) (by linarith)

private lemma lommelAdmissible_of_cor4_regime {μ ν : ℝ}
    (hν_lo : |μ + 1| < |ν|) (hν_hi : |ν| < μ + 2) :
    LommelAdmissible μ ν ∧ LommelAdmissible (μ + 1) ν := by
  have h0 : LommelAdmissible μ ν := lommelAdmissible_of_gt_band
    (by have := neg_le_abs (μ + 1); linarith) (by linarith)
    (by have := le_abs_self (μ + 1); linarith)
  have h1 : LommelAdmissible (μ + 1) ν := lommelAdmissible_of_lt_half_band_pos
    hν_lo.le (by linarith : |ν| < (μ + 1) + 1)
  exact ⟨h0, h1⟩

private lemma lommelAdmissible_of_corv2_regime {μ ν : ℝ}
    (hreg : (-3 / 2 < μ ∧ μ < -1 / 2 ∧ μ + 2 < |ν| ∧ |ν| < μ + 3) ∨
      (-1 / 2 < μ ∧ |ν| < μ + 1)) :
    LommelAdmissible μ ν ∧ LommelAdmissible (μ + 1) ν := by
  rcases hreg with ⟨hμ_lo, hμ_hi, hν_lo, hν_hi⟩ | ⟨hμ, hν⟩
  · exact ⟨lommelAdmissible_of_gt_band (by linarith) (by linarith) (by linarith),
      lommelAdmissible_of_gt_band (by linarith) (by linarith) (by linarith)⟩
  · have h0 : LommelAdmissible μ ν := by
      have hplus : -1 < μ + |ν| := by linarith [abs_nonneg ν]
      have hminus : -1 < μ - |ν| := by linarith
      rcases le_or_gt 0 ν with hle | hlt
      · rw [abs_of_nonneg hle] at hplus hminus
        exact lommelAdmissible_of_gt_neg_one hplus hminus
      · rw [abs_of_neg hlt] at hplus hminus
        exact lommelAdmissible_of_gt_neg_one (by linarith) (by linarith)
    have h1 : LommelAdmissible (μ + 1) ν := by
      have hplus : -1 < μ + 1 + |ν| := by linarith [abs_nonneg ν]
      have hminus : -1 < μ + 1 - |ν| := by linarith
      rcases le_or_gt 0 ν with hle | hlt
      · rw [abs_of_nonneg hle] at hplus hminus
        exact lommelAdmissible_of_gt_neg_one hplus hminus
      · rw [abs_of_neg hlt] at hplus hminus
        exact lommelAdmissible_of_gt_neg_one (by linarith) (by linarith)
    exact ⟨h0, h1⟩

private lemma analyticOrderNatAt_eq_one_of_deriv_ne_zero {F : ℂ → ℂ} {w : ℂ}
    (hF : AnalyticAt ℂ F w) (hFw : F w = 0) (hd : deriv F w ≠ 0) :
    analyticOrderNatAt F w = 1 := by
  have hsub := hF.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero
  rw [show (fun z ↦ F z - F w) = F from funext fun z ↦ by simp [hFw]] at hsub
  have h1 : analyticOrderAt F w = 1 := hsub.mpr hd
  simp [analyticOrderNatAt, h1]

private lemma simple_cpow_mul_of_slitPlane {F G : ℂ → ℂ} {p w : ℂ}
    (hw : w ∈ Complex.slitPlane)
    (heq : ∀ z ∈ Complex.slitPlane, F z = z ^ p * G z)
    (hG : AnalyticAt ℂ G w) (hGw : G w = 0) (hGd : deriv G w ≠ 0) :
    analyticOrderNatAt F w = 1 ∧ deriv F w ≠ 0 := by
  have hev : F =ᶠ[𝓝 w] fun z ↦ z ^ p * G z := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hw] with z hz
    exact heq z hz
  have hpow_d : HasDerivAt (fun z : ℂ ↦ z ^ p) (p * w ^ (p - 1)) w := by
    simpa using (hasDerivAt_id w).cpow_const (c := p) hw
  have hd : HasDerivAt F (p * w ^ (p - 1) * G w + w ^ p * deriv G w) w :=
    (hpow_d.mul hG.differentiableAt.hasDerivAt).congr_of_eventuallyEq hev
  rw [hGw, mul_zero, zero_add] at hd
  have hw_ne : w ≠ 0 := Complex.slitPlane_ne_zero hw
  have hpow_ne : w ^ p ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hw_ne)
  have hFd : deriv F w ≠ 0 := by rw [hd.deriv]; exact mul_ne_zero hpow_ne hGd
  have hpow_an : AnalyticAt ℂ (fun z : ℂ ↦ z ^ p) w :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦
      ((hasDerivAt_id z).cpow_const hz).differentiableAt.differentiableWithinAt)
      Complex.isOpen_slitPlane w hw
  have hFan : AnalyticAt ℂ F w := (hpow_an.mul hG).congr hev.symm
  have hFw : F w = 0 := by rw [heq w hw, hGw, mul_zero]
  exact ⟨analyticOrderNatAt_eq_one_of_deriv_ne_zero hFan hFw hFd, hFd⟩

private lemma simple_of_mul_eq_const_mul {G P : ℂ → ℂ} {c w : ℂ}
    (hG : AnalyticAt ℂ G w) (hP : AnalyticAt ℂ P w) (heq : ∀ z : ℂ, z * G z = c * P z)
    (hc : c ≠ 0) (hGw : G w = 0) (hPd : deriv P w ≠ 0) :
    analyticOrderNatAt G w = 1 ∧ deriv G w ≠ 0 := by
  have h1 : HasDerivAt (fun z : ℂ ↦ z * G z) (1 * G w + w * deriv G w) w :=
    (hasDerivAt_id w).mul hG.differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun z : ℂ ↦ c * P z) (c * deriv P w) w :=
    hP.differentiableAt.hasDerivAt.const_mul c
  have hfun : (fun z : ℂ ↦ z * G z) = fun z : ℂ ↦ c * P z := funext heq
  rw [hfun] at h1
  have hdeq : 1 * G w + w * deriv G w = c * deriv P w := h1.unique h2
  simp only [hGw, mul_zero, zero_add] at hdeq
  have hGd : deriv G w ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hdeq
    exact mul_ne_zero hc hPd hdeq.symm
  exact ⟨analyticOrderNatAt_eq_one_of_deriv_ne_zero hG hGw hGd, hGd⟩

private lemma simple_of_eq_const_mul {G P : ℂ → ℂ} {c w : ℂ}
    (hG : AnalyticAt ℂ G w) (hP : AnalyticAt ℂ P w) (heq : ∀ z : ℂ, G z = c * P z)
    (hc : c ≠ 0) (hGw : G w = 0) (hPd : deriv P w ≠ 0) :
    analyticOrderNatAt G w = 1 ∧ deriv G w ≠ 0 := by
  have hfun : G = fun z : ℂ ↦ c * P z := funext heq
  have hGd : deriv G w ≠ 0 := by
    rw [hfun, deriv_const_mul _ hP.differentiableAt]
    exact mul_ne_zero hc hPd
  exact ⟨analyticOrderNatAt_eq_one_of_deriv_ne_zero hG hGw hGd, hGd⟩

private lemma polyaV_pos_on_Ioo_pi {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t) (hf_int : IntervalIntegrable f volume 0 1)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) : 0 < (polyaV f x).re := by
  rw [polyaV_ofReal_re hf_int x]
  have hint : IntervalIntegrable (fun t : ℝ ↦ f t * Real.sin (x * t)) volume 0 1 :=
    hf_int.mul_continuousOn
      (Continuous.continuousOn (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hint (fun t ht ↦ ?_) zero_lt_one
  exact mul_pos (hf_pos t ht) (Real.sin_pos_of_pos_of_lt_pi (mul_pos hx.1 ht.1)
    (by nlinarith [hx.1, hx.2, ht.1, ht.2]))

private lemma szegoW_grid_ne_zero (θ : ℝ) {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f)
    (k : ℤ) (ha : ((k : ℝ) - 1 / 2) * Real.pi + θ ≠ 0) :
    szegoW θ f ((((k : ℝ) - 1 / 2) * Real.pi + θ : ℝ) : ℂ) ≠ 0 := by
  intro h0
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have hpos := szegoW_re_vertical_pos_of_neg (θ := θ) hf_pos hf_mono hf_int ha_neg
      (fun _ _ ↦ Or.inl hf_sg) 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hpos
    rw [h0, mul_zero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  · have hpos := szegoW_re_vertical_pos_of_pos (θ := θ) hf_pos hf_mono hf_int ha_pos
      (fun _ _ ↦ Or.inl hf_sg) 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hpos
    rw [h0, mul_zero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos

private lemma szegoW_ne_zero_at_grid (θ : ℝ) {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f)
    (k : ℤ) {x : ℝ} (hx : x = ((k : ℝ) - 1 / 2) * Real.pi + θ) (hx0 : x ≠ 0) :
    szegoW θ f x ≠ 0 := by
  subst hx
  exact szegoW_grid_ne_zero θ hf_pos hf_mono hf_int hf_sg k hx0

private lemma polyaV_pos_zero_mem_Ioo {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f)
    {x : ℝ} (hx : 0 < x) (hFx : polyaV f x = 0) :
    ∃ k : ℕ, 1 ≤ k ∧ x ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) := by
  have hV := polyaV_simple_and_zeros_of_steadyGrowth hf_pos hf_mono hf_int hf_sg
  let k : ℕ := Nat.floor (x / Real.pi)
  have hk_le : (k : ℝ) * Real.pi ≤ x :=
    (le_div_iff₀ Real.pi_pos).mp (Nat.floor_le (div_nonneg hx.le Real.pi_pos.le))
  have hk_lt : x < ((k : ℝ) + 1) * Real.pi :=
    (div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one (x / Real.pi))
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · rw [hk0] at hk_lt
    simp only [Nat.cast_zero, zero_add, one_mul] at hk_lt
    exact False.elim (hV.2.2.2.1 x ⟨hx, hk_lt⟩ hFx)
  · rcases eq_or_lt_of_le hk_le with heq | hlt
    · have hgrid := szegoW_ne_zero_at_grid (Real.pi / 2) hf_pos hf_mono hf_int hf_sg (k : ℤ)
        (by rw [← heq]; push_cast; ring) hx.ne'
      rw [szegoW_pi_div_two] at hgrid
      exact False.elim (hgrid hFx)
    · exact ⟨k, hk_pos, hlt, hk_lt⟩

private lemma polyaV_neg_zero_mem_Ioo {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f)
    {x : ℝ} (hx : x < 0) (hFx : polyaV f x = 0) :
    ∃ k : ℕ, 1 ≤ k ∧ x ∈ Set.Ioo (-(((k : ℝ) + 1) * Real.pi)) (-((k : ℝ) * Real.pi)) := by
  have hneg : polyaV f ((-x : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_neg, polyaV_neg, neg_eq_zero]
    exact hFx
  obtain ⟨k, hk, hmem⟩ := polyaV_pos_zero_mem_Ioo hf_pos hf_mono hf_int hf_sg (neg_pos.mpr hx) hneg
  exact ⟨k, hk, by linarith [hmem.2], by linarith [hmem.1]⟩

private lemma polyaU_pos_zero_mem_Ioo {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f)
    {x : ℝ} (hx : 0 < x) (hFx : polyaU f x = 0) :
    ∃ k : ℕ, x ∈ Set.Ioo ((2 * (k : ℝ) + 1) * Real.pi / 2)
      ((2 * (k : ℝ) + 3) * Real.pi / 2) := by
  have hU := polyaU_simple_and_zeros_of_steadyGrowth hf_pos hf_mono hf_int hf_sg
  have hpi2 : Real.pi / 2 < x := by
    by_contra hle
    push Not at hle
    exact hU.2.1 x ⟨by linarith [hx, Real.pi_pos], hle⟩ hFx
  let u : ℝ := x / Real.pi - 1 / 2
  have hu_pos : 0 < u := by
    have : 1 / 2 < x / Real.pi := (lt_div_iff₀ Real.pi_pos).mpr (by linarith)
    dsimp [u]; linarith
  let k : ℕ := Nat.floor u
  have hk_le : (2 * (k : ℝ) + 1) * Real.pi / 2 ≤ x := by
    have h1 := Nat.floor_le hu_pos.le
    have h2 : (k : ℝ) + 1 / 2 ≤ x / Real.pi := by dsimp [k, u] at h1 ⊢; linarith
    have h3 := (le_div_iff₀ Real.pi_pos).mp h2
    linarith
  have hk_lt : x < (2 * (k : ℝ) + 3) * Real.pi / 2 := by
    have h1 := Nat.lt_floor_add_one u
    have h2 : x / Real.pi < (k : ℝ) + 3 / 2 := by dsimp [k, u] at h1 ⊢; linarith
    have h3 := (div_lt_iff₀ Real.pi_pos).mp h2
    linarith
  rcases eq_or_lt_of_le hk_le with heq | hlt
  · have hgrid := szegoW_ne_zero_at_grid 0 hf_pos hf_mono hf_int hf_sg (k + 1 : ℤ)
      (by rw [← heq]; push_cast; ring) hx.ne'
    rw [szegoW_zero] at hgrid
    exact False.elim (hgrid hFx)
  · exact ⟨k, hlt, hk_lt⟩

private lemma polyaU_neg_zero_mem_Ioo {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f)
    {x : ℝ} (hx : x < 0) (hFx : polyaU f x = 0) :
    ∃ k : ℕ, x ∈ Set.Ioo (-((2 * (k : ℝ) + 3) * Real.pi / 2))
      (-((2 * (k : ℝ) + 1) * Real.pi / 2)) := by
  have hneg : polyaU f ((-x : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_neg, polyaU_neg]; exact hFx
  obtain ⟨k, hmem⟩ := polyaU_pos_zero_mem_Ioo hf_pos hf_mono hf_int hf_sg (neg_pos.mpr hx) hneg
  exact ⟨k, by linarith [hmem.2], by linarith [hmem.1]⟩

private lemma szegoW_center_ne_zero_of_Ioo_zero_half {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi / 2) {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f)
    {x : ℝ} (hx : x ∈ Set.Icc (-(Real.pi / 2) + θ) (Real.pi / 2 + θ)) :
    szegoW θ f x ≠ 0 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx1
  · exact szegoW_ne_zero_at_grid θ hf_pos hf_mono hf_int hf_sg 0
      (by push_cast; ring) (by linarith)
  · rcases eq_or_lt_of_le hx.2 with rfl | hx2
    · exact szegoW_ne_zero_at_grid θ hf_pos hf_mono hf_int hf_sg 1
        (by push_cast; ring) (by linarith [Real.pi_pos])
    · exact ((szegoW_simple_and_zeros_of_steadyGrowth
        ⟨hθ_pos, by linarith [Real.pi_pos]⟩ hf_pos hf_mono hf_int hf_sg).2.2.2.1
        hθ_lt).2 x ⟨hx1, hx2⟩

private lemma szegoW_center_ne_zero_of_Ioo_half_pi {θ : ℝ}
    (hθ_gt : Real.pi / 2 < θ) (hθ_lt : θ < Real.pi) {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f)
    {x : ℝ} (hx : x ∈ Set.Icc (-(3 * Real.pi / 2) + θ) (-(Real.pi / 2) + θ)) :
    szegoW θ f x ≠ 0 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx1
  · exact szegoW_ne_zero_at_grid θ hf_pos hf_mono hf_int hf_sg (-1)
      (by push_cast; ring) (by linarith [Real.pi_pos])
  · rcases eq_or_lt_of_le hx.2 with rfl | hx2
    · exact szegoW_ne_zero_at_grid θ hf_pos hf_mono hf_int hf_sg 0
        (by push_cast; ring) (by linarith)
    · exact ((szegoW_simple_and_zeros_of_steadyGrowth
        ⟨by linarith [Real.pi_pos], hθ_lt⟩ hf_pos hf_mono hf_int hf_sg).2.2.2.2.2.1
        hθ_gt).2 x ⟨hx1, hx2⟩

private lemma szegoW_zero_mem_intervals {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t)
    (hf_mono : MonotoneOn f (Set.Ioo (0 : ℝ) 1))
    (hf_int : IntervalIntegrable f volume 0 1) (hf_sg : SteadyGrowth f)
    {x : ℝ} (hFx : szegoW θ f x = 0) :
    (∃ k : ℤ, (1 ≤ k ∨ k ≤ -2) ∧
      x ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Real.pi + θ) (((k : ℝ) + 1 / 2) * Real.pi + θ)) ∨
    (θ < Real.pi / 2 ∧ x ∈ Set.Ioo (-(3 * Real.pi / 2) + θ) (-(Real.pi / 2) + θ)) ∨
    (θ = Real.pi / 2 ∧ x = 0) ∨
    (Real.pi / 2 < θ ∧ x ∈ Set.Ioo (-(Real.pi / 2) + θ) (Real.pi / 2 + θ)) := by
  let k : ℤ := Int.floor ((x - θ) / Real.pi + 1 / 2)
  have hk_le : ((k : ℝ) - 1 / 2) * Real.pi + θ ≤ x := by
    have := Int.floor_le ((x - θ) / Real.pi + 1 / 2)
    nlinarith [Real.pi_pos, mul_div_cancel₀ (x - θ) Real.pi_ne_zero]
  have hk_lt : x < ((k : ℝ) + 1 / 2) * Real.pi + θ := by
    have := Int.lt_floor_add_one ((x - θ) / Real.pi + 1 / 2)
    nlinarith [Real.pi_pos, mul_div_cancel₀ (x - θ) Real.pi_ne_zero]
  by_cases hk_out : 1 ≤ k ∨ k ≤ -2
  · have hne : ((k : ℝ) - 1 / 2) * Real.pi + θ ≠ 0 := by
      rcases hk_out with hk1 | hk2
      · have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        nlinarith [hθ.1, Real.pi_pos]
      · have hk2r : (k : ℝ) ≤ -2 := by exact_mod_cast hk2
        nlinarith [hθ.2, Real.pi_pos]
    rcases eq_or_lt_of_le hk_le with heq | hlt
    · exact False.elim (szegoW_ne_zero_at_grid θ hf_pos hf_mono hf_int hf_sg k heq.symm
        (by rw [← heq]; exact hne) hFx)
    · exact Or.inl ⟨k, hk_out, hlt, hk_lt⟩
  · have hk_mid : k = -1 ∨ k = 0 := by omega
    have hlo : -(3 * Real.pi / 2) + θ < x := by
      have hge : -(3 * Real.pi / 2) + θ ≤ x := by
        rcases hk_mid with hk1 | hk0
        · rw [hk1, Int.cast_neg, Int.cast_one] at hk_le; linarith
        · rw [hk0, Int.cast_zero] at hk_le; linarith [Real.pi_pos]
      refine lt_of_le_of_ne hge fun heq ↦ szegoW_ne_zero_at_grid θ hf_pos hf_mono hf_int hf_sg
        (-1) (by rw [← heq]; push_cast; ring) (by linarith [hθ.2, Real.pi_pos]) hFx
    have hhi : x < Real.pi / 2 + θ := by
      rcases hk_mid with hk1 | hk0
      · rw [hk1, Int.cast_neg, Int.cast_one] at hk_lt; linarith [Real.pi_pos]
      · rw [hk0, Int.cast_zero] at hk_lt; linarith
    rcases lt_trichotomy x (-(Real.pi / 2) + θ) with hx_lt | hx_eq | hx_gt
    · have hlt_half : θ < Real.pi / 2 := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heqθ | hgt
        · rw [← heqθ] at hFx
          have hS := szegoW_simple_and_zeros_of_steadyGrowth (θ := Real.pi / 2)
            ⟨by positivity, by linarith [Real.pi_pos]⟩ hf_pos hf_mono hf_int hf_sg
          exact (hS.2.2.2.2.1 rfl).2.1 x ⟨by linarith, by linarith⟩ hFx
        · rcases eq_or_lt_of_le hθ.2 with heqπ | hθ_lt
          · have hU := polyaU_simple_and_zeros_of_steadyGrowth hf_pos hf_mono hf_int hf_sg
            have heqπ' : szegoW θ f x = -polyaU f x := by
              rw [heqπ]
              simpa using szegoW_add_int_mul_pi 0 1 f x
            rw [heqπ', neg_eq_zero] at hFx
            exact hU.2.1 x ⟨by linarith, by linarith⟩ hFx
          · exact szegoW_center_ne_zero_of_Ioo_half_pi hgt hθ_lt hf_pos hf_mono hf_int hf_sg
              ⟨hlo.le, hx_lt.le⟩ hFx
      exact Or.inr (Or.inl ⟨hlt_half, hlo, hx_lt⟩)
    · by_cases hθh : θ = Real.pi / 2
      · exact Or.inr (Or.inr (Or.inl ⟨hθh, by linarith⟩))
      · exact False.elim (szegoW_ne_zero_at_grid θ hf_pos hf_mono hf_int hf_sg 0
          (by rw [hx_eq]; push_cast; ring) (by intro h0; apply hθh; linarith) hFx)
    · have hgt_half : Real.pi / 2 < θ := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heqθ | hlt
        · rw [heqθ] at hFx
          have hS := szegoW_simple_and_zeros_of_steadyGrowth (θ := Real.pi / 2)
            ⟨by positivity, by linarith [Real.pi_pos]⟩ hf_pos hf_mono hf_int hf_sg
          exact (hS.2.2.2.2.1 rfl).2.2 x ⟨by linarith, by linarith⟩ hFx
        · rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
          · have hU := polyaU_simple_and_zeros_of_steadyGrowth hf_pos hf_mono hf_int hf_sg
            rw [szegoW_zero] at hFx
            exact hU.2.1 x ⟨by linarith, by linarith⟩ hFx
          · exact szegoW_center_ne_zero_of_Ioo_zero_half hθ_pos hlt hf_pos hf_mono hf_int hf_sg
              ⟨hx_gt.le, hhi.le⟩ hFx
      exact Or.inr (Or.inr (Or.inr ⟨hgt_half, hx_gt, hhi⟩))

/-! ### 2. Corollary `\ref{cor0}` (`Lommel.tex:254-256`) -/

/-- Exact identification `s_{0,ν}(z) = polyaV (lommelKernel 0 ν) z` on all of `ℂ` whenever
`LommelAdmissible 0 ν`. -/
theorem lommelS_zero_eq_polyaV {ν : ℝ} (hadm : LommelAdmissible 0 ν) (z : ℂ) :
    lommelS 0 ν z = polyaV (lommelKernel 0 ν) z := by
  have h := lommelSReduced_mul_eq_integral_sin (μ := 0) (by norm_num) hadm z
  have hs : lommelS 0 ν z = z * lommelSReduced 0 ν z := by
    rw [lommelS_def, Complex.ofReal_zero, zero_add, Complex.cpow_one]
  rw [hs, h, polyaV_def]
  exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _

/-- **Repaired Corollary `\ref{cor0}` (`Lommel.tex:254-256`)**: for `|ν| < 1`, all complex zeros
of `s_{0,ν}` are real and simple, `s_{0,ν}(0) = 0`, `(-π, 0) ∪ (0, π)` is zero-free (indeed
`0 < (s_{0,ν}(x)).re` on `(0, π)`), and each interval `(kπ, (k+1)π)` (`k ≥ 1`) and
`(-(k+1)π, -kπ)` (`k ≥ 1`) contains a unique zero. -/
theorem cor0_repaired {ν : ℝ} (hν : |ν| < 1) :
    (∀ w : ℂ, lommelS 0 ν w = 0 →
      w.im = 0 ∧ analyticOrderNatAt (lommelS 0 ν) w = 1 ∧ deriv (lommelS 0 ν) w ≠ 0) ∧
    lommelS 0 ν 0 = 0 ∧
    (∀ x ∈ Set.Ioo (-Real.pi) 0, lommelS 0 ν x ≠ 0) ∧
    (∀ x ∈ Set.Ioo 0 Real.pi, 0 < (lommelS 0 ν x).re ∧ lommelS 0 ν x ≠ 0) ∧
    (∀ k : ℕ, 1 ≤ k →
      ∃! x : ℝ, x ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) ∧
        lommelS 0 ν x = 0) ∧
    (∀ k : ℕ, 1 ≤ k →
      ∃! x : ℝ, x ∈ Set.Ioo (-(((k : ℝ) + 1) * Real.pi)) (-((k : ℝ) * Real.pi)) ∧
        lommelS 0 ν x = 0) ∧
    (∀ x : ℝ, 0 < x → lommelS 0 ν x = 0 →
      ∃ k : ℕ, 1 ≤ k ∧ x ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)) ∧
    (∀ x : ℝ, x < 0 → lommelS 0 ν x = 0 →
      ∃ k : ℕ, 1 ≤ k ∧ x ∈ Set.Ioo (-(((k : ℝ) + 1) * Real.pi)) (-((k : ℝ) * Real.pi))) := by
  have hadm : LommelAdmissible 0 ν :=
    lommelAdmissible_of_lt_half_band_pos (by simp) (by simpa using hν)
  have hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < lommelKernel 0 ν t := fun t ht ↦ by
    have h1 := one_lt_lommelKernel_of_lt_half (μ := 0) (ν := ν) (by norm_num) (by norm_num)
      (by simp) (by simpa using hν) ht
    linarith
  have hf_mono : MonotoneOn (lommelKernel 0 ν) (Set.Ioo 0 1) :=
    (strictMonoOn_lommelKernel_of_lt_half (μ := 0) (ν := ν) (by norm_num) (by norm_num)
      (by simp) (by simpa using hν)).monotoneOn.mono Set.Ioo_subset_Ico_self
  have hf_int := intervalIntegrable_lommelKernel (μ := 0) (by norm_num) ν
  have hf_sg := steadyGrowth_lommelKernel_of_lt_half (μ := 0) (ν := ν) (by norm_num) (by norm_num)
    (by simp) (by simpa using hν)
  obtain ⟨hreal, h0, hneg0, hpos0, hpos_k, hneg_k, _, _⟩ :=
    polyaV_simple_and_zeros_of_steadyGrowth hf_pos hf_mono hf_int hf_sg
  have heq : lommelS 0 ν = polyaV (lommelKernel 0 ν) := funext (lommelS_zero_eq_polyaV hadm)
  refine ⟨fun w hw ↦ ?_, ?_, fun x hx h0x ↦ ?_, fun x hx ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_,
    fun x hx h0x ↦ polyaV_pos_zero_mem_Ioo hf_pos hf_mono hf_int hf_sg hx (heq ▸ h0x),
    fun x hx h0x ↦ polyaV_neg_zero_mem_Ioo hf_pos hf_mono hf_int hf_sg hx (heq ▸ h0x)⟩
  · simpa [heq] using hreal w (heq ▸ hw)
  · rw [heq]; exact h0
  · exact hneg0 x hx (heq ▸ h0x)
  · have hp := polyaV_pos_on_Ioo_pi hf_pos hf_int hx
    refine ⟨by simpa [heq] using hp, fun h0x ↦ hpos0 x hx (heq ▸ h0x)⟩
  · simpa [heq] using hpos_k k hk
  · simpa [heq] using hneg_k k hk

/-- **Disproof of literal Corollary `\ref{cor0}` (`Lommel.tex:254-256`)**:
for every `|ν| < 1` (and specifically at the witness `ν = 0`), the `k = 0` interval `(0, π)`
contains no zero of `s_{0,ν}` while the non-negative zero `z = 0` lies outside every open
interval `(kπ, (k+1)π)` (`k : ℕ`). -/
theorem cor0_literal_disproof :
    (∀ ν : ℝ, |ν| < 1 →
      (¬ ∀ k : ℕ, ∃! x : ℝ, x ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) ∧
          lommelS 0 ν x = 0) ∧
      (lommelS 0 ν 0 = 0 ∧
        (0 : ℝ) ∉ ⋃ k : ℕ, Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi))) ∧
    (|(0 : ℝ)| < 1 ∧ (∀ x ∈ Set.Ioo 0 Real.pi, lommelS 0 0 x ≠ 0) ∧ lommelS 0 0 0 = 0) := by
  have hgen : ∀ ν : ℝ, |ν| < 1 →
      (¬ ∀ k : ℕ, ∃! x : ℝ, x ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) ∧
          lommelS 0 ν x = 0) ∧
      (lommelS 0 ν 0 = 0 ∧
        (0 : ℝ) ∉ ⋃ k : ℕ, Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)) := by
    intro ν hν
    obtain ⟨_, h0, _, hpos0, _, _⟩ := cor0_repaired hν
    refine ⟨fun hall ↦ ?_, h0, fun hmem ↦ ?_⟩
    · obtain ⟨x, ⟨hx, hzx⟩, _⟩ := hall 0
      simp only [Nat.cast_zero, zero_mul, zero_add, one_mul] at hx
      exact (hpos0 x hx).2 hzx
    · rcases Set.mem_iUnion.mp hmem with ⟨k, hk1, _⟩
      have hk0 : (0 : ℝ) ≤ (k : ℝ) * Real.pi := mul_nonneg (Nat.cast_nonneg k) Real.pi_pos.le
      linarith
  obtain ⟨_, h00, _, hpos00, _, _⟩ := cor0_repaired (ν := 0) (by norm_num)
  exact ⟨hgen, ⟨by norm_num, fun x hx ↦ (hpos00 x hx).2, h00⟩⟩

/-! ### 3. Corollaries `\ref{cor1}` and `\ref{cor2}` (`Lommel.tex:399-405`) -/

/-- **Corollary `\ref{cor1}` (`Lommel.tex:399-401`)**: for `μ ∈ (-1/2, 1/2)` and
`|μ| ≤ |ν| < μ + 1` (covering both the open band `(|μ|, μ + 1)` and the boundary `|ν| = |μ|`),
all nonzero complex zeros of `s_{μ,ν}` are real and simple, `(-π, 0) ∪ (0, π)` is zero-free,
and each `(kπ, (k+1)π)` (`k ≥ 1`) and `(-(k+1)π, -kπ)` (`k ≥ 1`) contains a unique zero. -/
theorem cor1_lommelS {μ ν : ℝ} (hμ_lo : -1 / 2 < μ) (hμ_hi : μ < 1 / 2)
    (hν_lo : |μ| ≤ |ν|) (hν_hi : |ν| < μ + 1) :
    (∀ w : ℂ, w ≠ 0 → lommelS μ ν w = 0 →
      w.im = 0 ∧ analyticOrderNatAt (lommelSReduced μ ν) w = 1 ∧
        deriv (lommelSReduced μ ν) w ≠ 0) ∧
    (∀ x : ℝ, 0 < x → lommelS μ ν x = 0 →
      analyticOrderNatAt (lommelS μ ν) x = 1 ∧ deriv (lommelS μ ν) x ≠ 0) ∧
    (∀ x ∈ Set.Ioo (-Real.pi) 0, lommelS μ ν x ≠ 0) ∧
    (∀ x ∈ Set.Ioo 0 Real.pi, 0 < (lommelS μ ν x).re ∧ lommelS μ ν x ≠ 0) ∧
    (∀ k : ℕ, 1 ≤ k →
      ∃! x : ℝ, x ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) ∧
        lommelS μ ν x = 0) ∧
    (∀ k : ℕ, 1 ≤ k →
      ∃! x : ℝ, x ∈ Set.Ioo (-(((k : ℝ) + 1) * Real.pi)) (-((k : ℝ) * Real.pi)) ∧
        lommelS μ ν x = 0) ∧
    (∀ x : ℝ, 0 < x → lommelS μ ν x = 0 →
      ∃ k : ℕ, 1 ≤ k ∧ x ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)) ∧
    (∀ x : ℝ, x < 0 → lommelS μ ν x = 0 →
      ∃ k : ℕ, 1 ≤ k ∧ x ∈ Set.Ioo (-(((k : ℝ) + 1) * Real.pi)) (-((k : ℝ) * Real.pi))) := by
  have hadm := lommelAdmissible_of_lt_half_band_pos hν_lo hν_hi
  have hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < lommelKernel μ ν t := fun t ht ↦
    by linarith [one_lt_lommelKernel_of_lt_half hμ_lo hμ_hi hν_lo hν_hi ht]
  have hf_mono : MonotoneOn (lommelKernel μ ν) (Set.Ioo 0 1) :=
    (strictMonoOn_lommelKernel_of_lt_half hμ_lo hμ_hi hν_lo hν_hi).monotoneOn.mono
      Set.Ioo_subset_Ico_self
  have hf_int := intervalIntegrable_lommelKernel hμ_lo ν
  have hf_sg := steadyGrowth_lommelKernel_of_lt_half hμ_lo hμ_hi hν_lo hν_hi
  obtain ⟨hreal, _, hneg0, hpos0, hpos_k, hneg_k, _, _⟩ :=
    polyaV_simple_and_zeros_of_steadyGrowth hf_pos hf_mono hf_int hf_sg
  have hmul : ∀ z : ℂ, z * lommelSReduced μ ν z = 1 * polyaV (lommelKernel μ ν) z := fun z ↦ by
    rw [one_mul, lommelSReduced_mul_eq_integral_sin hμ_lo hadm z, polyaV_def]
    exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  have hiff : ∀ {z : ℂ}, z ≠ 0 → (lommelS μ ν z = 0 ↔ polyaV (lommelKernel μ ν) z = 0) := by
    intro z hz
    rw [lommelS_eq_zero_iff hz]
    have h0 := hmul z
    rw [one_mul] at h0
    constructor
    · intro hG; rw [← h0, hG, mul_zero]
    · intro hP; rw [hP] at h0; exact (mul_eq_zero.mp h0).resolve_left hz
  have hred : ∀ w : ℂ, w ≠ 0 → lommelS μ ν w = 0 →
      w.im = 0 ∧ analyticOrderNatAt (lommelSReduced μ ν) w = 1 ∧
        deriv (lommelSReduced μ ν) w ≠ 0 := by
    intro w hw hSw
    have hPw : polyaV (lommelKernel μ ν) w = 0 := (hiff hw).mp hSw
    obtain ⟨him, _, hPd⟩ := hreal w hPw
    have hsimp := simple_of_mul_eq_const_mul
      ((analyticOnNhd_lommelSReduced hadm w (Set.mem_univ _)))
      ((analyticOnNhd_polyaV hf_int w (Set.mem_univ _))) hmul one_ne_zero
      ((lommelS_eq_zero_iff hw).mp hSw) hPd
    exact ⟨him, hsimp⟩
  refine ⟨hred, fun x hx hSx ↦ ?_, fun x hx hSx ↦ ?_, fun x hx ↦ ?_, fun k hk ↦ ?_,
      fun k hk ↦ ?_, fun x hx hSx ↦ ?_, fun x hx hSx ↦ ?_⟩
  · have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hslit : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
    have hred_x := hred (x : ℂ) hxc hSx
    exact simple_cpow_mul_of_slitPlane hslit (fun z _ ↦ lommelS_def μ ν z)
      (analyticOnNhd_lommelSReduced hadm _ (Set.mem_univ _))
      ((lommelS_eq_zero_iff hxc).mp hSx) hred_x.2.2
  · have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.2.ne
    exact hneg0 x hx ((hiff hxc).mp hSx)
  · have hslit : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx.1
    have hs := lommelS_eq_integral_sin hμ_lo hadm hslit
    have hcpow : ((x : ℂ) ^ (μ : ℂ)) = ((x ^ μ : ℝ) : ℂ) := by
      simpa using (Complex.ofReal_cpow hx.1.le μ).symm
    have hpol : polyaV (lommelKernel μ ν) x = ((polyaV (lommelKernel μ ν) x).re : ℂ) :=
      Complex.ext rfl (by simp)
    have hmul_int : lommelS μ ν x =
        (((x ^ μ * (polyaV (lommelKernel μ ν) x).re : ℝ) : ℂ)) := by
      rw [hs, hcpow]
      have hint_eq : ∫ t in (0 : ℝ)..1, Complex.sin ((x : ℂ) * t) * (lommelKernel μ ν t : ℂ) =
          polyaV (lommelKernel μ ν) x := by
        rw [polyaV_def]; exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
      rw [hint_eq, hpol]
      push_cast; rfl
    have hre_pos : 0 < x ^ μ * (polyaV (lommelKernel μ ν) x).re :=
      mul_pos (Real.rpow_pos_of_pos hx.1 μ) (polyaV_pos_on_Ioo_pi hf_pos hf_int hx)
    refine ⟨?_, fun h0x ↦ hpos0 x hx ((hiff (Complex.ofReal_ne_zero.mpr hx.1.ne')).mp h0x)⟩
    rw [hmul_int, Complex.ofReal_re]
    exact hre_pos
  · obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, huniq⟩ := hpos_k k hk
    have hpi : 0 < (k : ℝ) * Real.pi := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [Real.pi_pos]
    refine ⟨x₀, ⟨hx₀1, (hiff (Complex.ofReal_ne_zero.mpr (hpi.trans hx₀1.1).ne')).mpr hx₀2⟩,
      fun y ⟨hy1, hy2⟩ ↦ huniq y ⟨hy1, ?_⟩⟩
    exact (hiff (Complex.ofReal_ne_zero.mpr (hpi.trans hy1.1).ne')).mp hy2
  · obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, huniq⟩ := hneg_k k hk
    have hpi : -((k : ℝ) * Real.pi) < 0 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [Real.pi_pos]
    refine ⟨x₀, ⟨hx₀1, (hiff (Complex.ofReal_ne_zero.mpr (hx₀1.2.trans hpi).ne)).mpr hx₀2⟩,
      fun y ⟨hy1, hy2⟩ ↦ huniq y ⟨hy1, ?_⟩⟩
    exact (hiff (Complex.ofReal_ne_zero.mpr (hy1.2.trans hpi).ne)).mp hy2
  · exact polyaV_pos_zero_mem_Ioo hf_pos hf_mono hf_int hf_sg hx
      ((hiff (Complex.ofReal_ne_zero.mpr hx.ne')).mp hSx)
  · exact polyaV_neg_zero_mem_Ioo hf_pos hf_mono hf_int hf_sg hx
      ((hiff (Complex.ofReal_ne_zero.mpr hx.ne)).mp hSx)

/-- Non-vacuity witness for Corollary `\ref{cor1}` at `(μ, ν) = (0, 1 / 2)`. -/
theorem cor1_nonvacuous :
    -1 / 2 < (0 : ℝ) ∧ (0 : ℝ) < 1 / 2 ∧ |(0 : ℝ)| < |(1 / 2 : ℝ)| ∧ |(1 / 2 : ℝ)| < 0 + 1 := by
  norm_num

/-- **Corollary `\ref{cor2}` (`Lommel.tex:403-405`)**: for `μ > 1 / 2` and `|ν| ≤ μ`, `s_{μ,ν}`
is strictly positive on `(0, ∞)` and has no nonzero real zeros. -/
theorem cor2_lommelS {μ ν : ℝ} (hμ : 1 / 2 < μ) (hν : |ν| ≤ μ) :
    (∀ x : ℝ, 0 < x → (lommelS μ ν x).im = 0 ∧ 0 < (lommelS μ ν x).re) ∧
    (∀ w : ℂ, w ≠ 0 → lommelS μ ν w = 0 → w.im ≠ 0) := by
  have hμ_gt : -1 / 2 < μ := by linarith
  have hadm := lommelAdmissible_of_cor2_regime hμ hν
  have hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < lommelKernel μ ν t := fun t ht ↦
    lommelKernel_pos_of_gt_half hμ hν ⟨ht.1.le, ht.2⟩
  have hf_santi : StrictAntiOn (lommelKernel μ ν) (Set.Ioo 0 1) :=
    (strictAntiOn_lommelKernel_of_gt_half hμ hν).mono Set.Ioo_subset_Ico_self
  have hf_int := intervalIntegrable_lommelKernel hμ_gt ν
  have hpos : ∀ x : ℝ, 0 < x → (lommelS μ ν x).im = 0 ∧ 0 < (lommelS μ ν x).re := fun x hx ↦ by
    have hslit : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
    have hs := lommelS_eq_integral_sin hμ_gt hadm hslit
    have hcpow : ((x : ℂ) ^ (μ : ℂ)) = ((x ^ μ : ℝ) : ℂ) := by
      simpa using (Complex.ofReal_cpow hx.le μ).symm
    have hpol_eq : ∫ t in (0 : ℝ)..1, Complex.sin ((x : ℂ) * t) * (lommelKernel μ ν t : ℂ) =
        polyaV (lommelKernel μ ν) x := by
      rw [polyaV_def]; exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
    have hpol_im : (polyaV (lommelKernel μ ν) x).im = 0 := polyaV_ofReal_im _ x
    have hpol_pos : 0 < (polyaV (lommelKernel μ ν) x).re :=
      polyaV_strictly_pos_of_strictAnti_pos hf_pos hf_santi hf_int hx
    have hpol : polyaV (lommelKernel μ ν) x = ((polyaV (lommelKernel μ ν) x).re : ℂ) :=
      Complex.ext rfl hpol_im
    rw [hs, hcpow, hpol_eq, hpol, ← Complex.ofReal_mul, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, mul_pos (Real.rpow_pos_of_pos hx μ) hpol_pos⟩
  refine ⟨hpos, fun w hw hSw him ↦ ?_⟩
  have hw_eq : w = (w.re : ℂ) := Complex.ext rfl him
  have hw_re_ne : w.re ≠ 0 := fun h0 ↦ hw (by rw [hw_eq, h0, Complex.ofReal_zero])
  have hred0 : lommelSReduced μ ν w.re = 0 :=
    (lommelS_eq_zero_iff (Complex.ofReal_ne_zero.mpr hw_re_ne)).mp (hw_eq ▸ hSw)
  have hred_abs : lommelSReduced μ ν ((|w.re| : ℝ) : ℂ) = 0 := by
    rcases lt_or_gt_of_ne hw_re_ne with hlt | hgt
    · rw [abs_of_neg hlt, Complex.ofReal_neg, lommelSReduced_neg]; exact hred0
    · rw [abs_of_pos hgt]; exact hred0
  have hS_abs : lommelS μ ν ((|w.re| : ℝ) : ℂ) = 0 := by
    rw [lommelS_def, hred_abs, mul_zero]
  have hpos_abs := (hpos |w.re| (abs_pos.mpr hw_re_ne)).2
  rw [hS_abs, Complex.zero_re] at hpos_abs
  exact lt_irrefl 0 hpos_abs

/-! ### 4. Corollary `\ref{corv1}` (`Lommel.tex:418-420`) -/

private lemma integral_sin_complex_mul (z : ℂ) (hz : z ≠ 0) :
    ∫ t in (0 : ℝ)..1, Complex.sin (z * (t : ℂ)) = (1 - Complex.cos z) / z := by
  let G : ℝ → ℂ := fun t ↦ -Complex.cos (z * (t : ℂ)) / z
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (Complex.sin (z * (t : ℂ))) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z t :=
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z).congr_deriv (by simp)
    have hcos := ((Complex.hasDerivAt_cos (z * (t : ℂ))).scomp t hlin).neg.div_const z
    refine hcos.congr_deriv ?_
    simp only [smul_eq_mul]
    field_simp [hz]
  have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.sin (z * (t : ℂ))) volume 0 1 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc]
  simp only [G, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.cos_zero]
  field_simp [hz]
  ring

/-- Exact representation `V_{μ,ν}(z) = z ^ μ * polyaV (c - f_{μ,ν}) z` for all `z ≠ 0`
(`Lommel.tex:415`). -/
theorem lommelVAlt_eq_cpow_mul_polyaV (c : ℝ) {μ ν : ℝ} (hμ : -1 / 2 < μ)
    (hadm : LommelAdmissible μ ν) {z : ℂ} (hz : z ≠ 0) :
    lommelVAlt c μ ν z = z ^ (μ : ℂ) * polyaV (fun t ↦ c - lommelKernel μ ν t) z := by
  have hsin := integral_sin_complex_mul z hz
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (c : ℂ) * Complex.sin (z * (t : ℂ))) volume 0 1 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have h2 : IntervalIntegrable (fun t : ℝ ↦
      (lommelKernel μ ν t : ℂ) * Complex.sin (z * (t : ℂ))) volume 0 1 := by
    have hfc : IntervalIntegrable (fun t : ℝ ↦ (lommelKernel μ ν t : ℂ)) volume 0 1 :=
      ⟨Complex.ofRealCLM.integrableOn_comp (intervalIntegrable_lommelKernel hμ ν).1,
       Complex.ofRealCLM.integrableOn_comp (intervalIntegrable_lommelKernel hμ ν).2⟩
    exact hfc.mul_continuousOn (Continuous.continuousOn (by fun_prop))
  have hpol : polyaV (fun t ↦ c - lommelKernel μ ν t) z =
      (c : ℂ) * ((1 - Complex.cos z) / z) -
        ∫ t in (0 : ℝ)..1, Complex.sin (z * (t : ℂ)) * (lommelKernel μ ν t : ℂ) := by
    rw [polyaV_def]
    have hsub : (fun t : ℝ ↦ ((c - lommelKernel μ ν t : ℝ) : ℂ) * Complex.sin (z * (t : ℂ))) =
        fun t : ℝ ↦ (c : ℂ) * Complex.sin (z * (t : ℂ)) -
          (lommelKernel μ ν t : ℂ) * Complex.sin (z * (t : ℂ)) := by
      ext t; push_cast; ring
    rw [hsub, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul, hsin]
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  have hcpow : z ^ ((μ : ℂ) - 1) = z ^ (μ : ℂ) * z⁻¹ := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hz, Complex.cpow_neg_one]
  rw [hpol, mul_sub, ← lommelS_eq_integral_sin_of_ne_zero hμ hadm hz, lommelVAlt_def, hcpow]
  ring

/-- **Corollary `\ref{corv1}` (`Lommel.tex:418-420`)**: for `c ≥ 1`, `μ ∈ (-1/2, 1/2)`, and
`μ + 1 < |ν| ≤ μ + 2`, all nonzero zeros of `V_{μ,ν}` are real and simple, `(-π, 0) ∪ (0, π)`
is zero-free, and each `(kπ, (k+1)π)` (`k ≥ 1`) and `(-(k+1)π, -kπ)` (`k ≥ 1`) contains a
unique zero. -/
theorem corv1_lommelVAlt {c μ ν : ℝ} (hc : 1 ≤ c) (hμ_lo : -1 / 2 < μ) (hμ_hi : μ < 1 / 2)
    (hν_lo : μ + 1 < |ν|) (hν_hi : |ν| ≤ μ + 2) :
    (∀ w : ℂ, w ≠ 0 → lommelVAlt c μ ν w = 0 →
      w.im = 0 ∧ analyticOrderNatAt (polyaV (fun t ↦ c - lommelKernel μ ν t)) w = 1 ∧
        deriv (polyaV (fun t ↦ c - lommelKernel μ ν t)) w ≠ 0) ∧
    (∀ x : ℝ, 0 < x → lommelVAlt c μ ν x = 0 →
      analyticOrderNatAt (lommelVAlt c μ ν) x = 1 ∧ deriv (lommelVAlt c μ ν) x ≠ 0) ∧
    (∀ x ∈ Set.Ioo (-Real.pi) 0, lommelVAlt c μ ν x ≠ 0) ∧
    (∀ x ∈ Set.Ioo 0 Real.pi, lommelVAlt c μ ν x ≠ 0) ∧
    (∀ k : ℕ, 1 ≤ k →
      ∃! x : ℝ, x ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi) ∧
        lommelVAlt c μ ν x = 0) ∧
    (∀ k : ℕ, 1 ≤ k →
      ∃! x : ℝ, x ∈ Set.Ioo (-(((k : ℝ) + 1) * Real.pi)) (-((k : ℝ) * Real.pi)) ∧
        lommelVAlt c μ ν x = 0) ∧
    (∀ x : ℝ, 0 < x → lommelVAlt c μ ν x = 0 →
      ∃ k : ℕ, 1 ≤ k ∧ x ∈ Set.Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi)) ∧
    (∀ x : ℝ, x < 0 → lommelVAlt c μ ν x = 0 →
      ∃ k : ℕ, 1 ≤ k ∧ x ∈ Set.Ioo (-(((k : ℝ) + 1) * Real.pi)) (-((k : ℝ) * Real.pi))) := by
  have hadm := lommelAdmissible_of_corv1_regime hμ_lo hν_lo hν_hi
  let f : ℝ → ℝ := fun t ↦ c - lommelKernel μ ν t
  have hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < f t := fun t ht ↦
    pos_sub_lommelKernel_of_ge_one hc hμ_lo hμ_hi hν_lo hν_hi ht
  have hf_mono : MonotoneOn f (Set.Ioo 0 1) :=
    (strictMonoOn_sub_lommelKernel c hμ_lo hμ_hi hν_lo hν_hi).monotoneOn
  have hf_int := intervalIntegrable_sub_lommelKernel c hμ_lo ν
  have hf_sg := steadyGrowth_sub_lommelKernel c hμ_lo hμ_hi hν_lo hν_hi
  obtain ⟨hreal, _, hneg0, hpos0, hpos_k, hneg_k, _, _⟩ :=
    polyaV_simple_and_zeros_of_steadyGrowth hf_pos hf_mono hf_int hf_sg
  have hiff : ∀ {z : ℂ}, z ≠ 0 → (lommelVAlt c μ ν z = 0 ↔ polyaV f z = 0) := by
    intro z hz
    rw [lommelVAlt_eq_cpow_mul_polyaV c hμ_lo hadm hz, mul_eq_zero]
    exact or_iff_right (Complex.cpow_ne_zero_iff.mpr (Or.inl hz))
  refine ⟨fun w hw hVw ↦ hreal w ((hiff hw).mp hVw), fun x hx hVx ↦ ?_,
    fun x hx hVx ↦ hneg0 x hx ((hiff (Complex.ofReal_ne_zero.mpr hx.2.ne)).mp hVx),
    fun x hx hVx ↦ hpos0 x hx ((hiff (Complex.ofReal_ne_zero.mpr hx.1.ne')).mp hVx),
    fun k hk ↦ ?_, fun k hk ↦ ?_, fun x hx hVx ↦ ?_, fun x hx hVx ↦ ?_⟩
  · have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hslit : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
    have hPw := hreal x ((hiff hxc).mp hVx)
    exact simple_cpow_mul_of_slitPlane hslit
      (fun z hz ↦ lommelVAlt_eq_cpow_mul_polyaV c hμ_lo hadm (Complex.slitPlane_ne_zero hz))
      (analyticOnNhd_polyaV hf_int x (Set.mem_univ _)) ((hiff hxc).mp hVx) hPw.2.2
  · obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, huniq⟩ := hpos_k k hk
    have hpi : 0 < (k : ℝ) * Real.pi := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [Real.pi_pos]
    refine ⟨x₀, ⟨hx₀1, (hiff (Complex.ofReal_ne_zero.mpr (hpi.trans hx₀1.1).ne')).mpr hx₀2⟩,
      fun y ⟨hy1, hy2⟩ ↦ huniq y ⟨hy1, ?_⟩⟩
    exact (hiff (Complex.ofReal_ne_zero.mpr (hpi.trans hy1.1).ne')).mp hy2
  · obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, huniq⟩ := hneg_k k hk
    have hpi : -((k : ℝ) * Real.pi) < 0 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [Real.pi_pos]
    refine ⟨x₀, ⟨hx₀1, (hiff (Complex.ofReal_ne_zero.mpr (hx₀1.2.trans hpi).ne)).mpr hx₀2⟩,
      fun y ⟨hy1, hy2⟩ ↦ huniq y ⟨hy1, ?_⟩⟩
    exact (hiff (Complex.ofReal_ne_zero.mpr (hy1.2.trans hpi).ne)).mp hy2
  · exact polyaV_pos_zero_mem_Ioo hf_pos hf_mono hf_int hf_sg hx
      ((hiff (Complex.ofReal_ne_zero.mpr hx.ne')).mp hVx)
  · exact polyaV_neg_zero_mem_Ioo hf_pos hf_mono hf_int hf_sg hx
      ((hiff (Complex.ofReal_ne_zero.mpr hx.ne)).mp hVx)

/-! ### 5. Corollaries `\ref{cor4}` and `\ref{corv2}` (`Lommel.tex:473-490`) -/

/-- **Corollary `\ref{cor4}` (`Lommel.tex:473-475`)**: for `μ ∈ (-3/2, -1/2)` and
`|μ + 1| < |ν| < μ + 2`, all nonzero complex zeros of `s_{μ,ν}` are real and simple,
`[-π/2, π/2]` has no nonzero zeros (and `lommelSReduced μ ν` is zero-free on `[-π/2, π/2]`),
and each `((2k+1)π/2, (2k+3)π/2)` (`k : ℕ`) and its negative reflection contains a unique zero.
-/
theorem cor4_lommelS {μ ν : ℝ} (hμ_lo : -3 / 2 < μ) (hμ_hi : μ < -1 / 2)
    (hν_lo : |μ + 1| < |ν|) (hν_hi : |ν| < μ + 2) :
    (∀ w : ℂ, w ≠ 0 → lommelS μ ν w = 0 →
      w.im = 0 ∧ analyticOrderNatAt (lommelSReduced μ ν) w = 1 ∧
        deriv (lommelSReduced μ ν) w ≠ 0) ∧
    (∀ x : ℝ, 0 < x → lommelS μ ν x = 0 →
      analyticOrderNatAt (lommelS μ ν) x = 1 ∧ deriv (lommelS μ ν) x ≠ 0) ∧
    (∀ x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), lommelSReduced μ ν x ≠ 0) ∧
    (∀ k : ℕ,
      ∃! x : ℝ, x ∈ Set.Ioo ((2 * (k : ℝ) + 1) * Real.pi / 2)
          ((2 * (k : ℝ) + 3) * Real.pi / 2) ∧
        lommelS μ ν x = 0) ∧
    (∀ k : ℕ,
      ∃! x : ℝ, x ∈ Set.Ioo (-((2 * (k : ℝ) + 3) * Real.pi / 2))
          (-((2 * (k : ℝ) + 1) * Real.pi / 2)) ∧
        lommelS μ ν x = 0) ∧
    (∀ x : ℝ, 0 < x → lommelS μ ν x = 0 →
      ∃ k : ℕ,
        x ∈ Set.Ioo ((2 * (k : ℝ) + 1) * Real.pi / 2) ((2 * (k : ℝ) + 3) * Real.pi / 2)) ∧
    (∀ x : ℝ, x < 0 → lommelS μ ν x = 0 →
      ∃ k : ℕ,
        x ∈ Set.Ioo (-((2 * (k : ℝ) + 3) * Real.pi / 2))
          (-((2 * (k : ℝ) + 1) * Real.pi / 2))) := by
  obtain ⟨hadm, hadm1⟩ := lommelAdmissible_of_cor4_regime hν_lo hν_hi
  let g : ℝ → ℝ := fun t ↦ -(lommelAConst (μ + 1) ν)⁻¹ * lommelKernel (μ + 1) ν t
  have hg_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < g t := fun t ht ↦
    neg_inv_lommelAConst_mul_kernel_pos hμ_lo hμ_hi hν_lo hν_hi ht
  have hg_mono : MonotoneOn g (Set.Ioo 0 1) :=
    (strictMonoOn_neg_inv_lommelAConst_mul_kernel hμ_lo hμ_hi hν_lo hν_hi).monotoneOn
  have hg_int := intervalIntegrable_neg_inv_lommelAConst_mul_kernel hμ_lo ν
  have hg_sg := steadyGrowth_neg_inv_lommelAConst_mul_kernel hμ_lo hμ_hi hν_lo hν_hi
  obtain ⟨hreal, hcenter, hpos_k, hneg_k, _, _⟩ :=
    polyaU_simple_and_zeros_of_steadyGrowth hg_pos hg_mono hg_int hg_sg
  have hred_eq : ∀ z : ℂ, lommelSReduced μ ν z = (-1 : ℂ) * polyaU g z := fun z ↦ by
    rw [lommelSReduced_eq_inv_a_integral_cos hμ_lo hadm hadm1 z, polyaU_def,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [g]; push_cast; ring
  have hiff : ∀ {z : ℂ}, z ≠ 0 → (lommelS μ ν z = 0 ↔ polyaU g z = 0) := by
    intro z hz
    rw [lommelS_eq_zero_iff hz, hred_eq, mul_eq_zero]
    exact or_iff_right (by norm_num)
  have hred : ∀ w : ℂ, w ≠ 0 → lommelS μ ν w = 0 →
      w.im = 0 ∧ analyticOrderNatAt (lommelSReduced μ ν) w = 1 ∧
        deriv (lommelSReduced μ ν) w ≠ 0 := by
    intro w hw hSw
    have hPw := (hiff hw).mp hSw
    obtain ⟨him, _, hPd⟩ := hreal w hPw
    exact ⟨him, simple_of_eq_const_mul (analyticOnNhd_lommelSReduced hadm w (Set.mem_univ _))
      (analyticOnNhd_polyaU hg_int w (Set.mem_univ _)) hred_eq (by norm_num)
      ((lommelS_eq_zero_iff hw).mp hSw) hPd⟩
  refine ⟨hred, fun x hx hSx ↦ ?_, fun x hx hRx ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
      fun x hx hSx ↦ ?_, fun x hx hSx ↦ ?_⟩
  · have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hslit : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
    exact simple_cpow_mul_of_slitPlane hslit (fun z _ ↦ lommelS_def μ ν z)
      (analyticOnNhd_lommelSReduced hadm _ (Set.mem_univ _))
      ((lommelS_eq_zero_iff hxc).mp hSx) (hred x hxc hSx).2.2
  · exact hcenter x hx (by rw [hred_eq, neg_one_mul, neg_eq_zero] at hRx; exact hRx)
  · obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, huniq⟩ := hpos_k k
    have hpi : 0 < (2 * (k : ℝ) + 1) * Real.pi / 2 := by positivity
    refine ⟨x₀, ⟨hx₀1, (hiff (Complex.ofReal_ne_zero.mpr (hpi.trans hx₀1.1).ne')).mpr hx₀2⟩,
      fun y ⟨hy1, hy2⟩ ↦ huniq y ⟨hy1, ?_⟩⟩
    exact (hiff (Complex.ofReal_ne_zero.mpr (hpi.trans hy1.1).ne')).mp hy2
  · obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, huniq⟩ := hneg_k k
    have hpi : -((2 * (k : ℝ) + 1) * Real.pi / 2) < 0 := by
      have hpos_pi : 0 < (2 * (k : ℝ) + 1) * Real.pi / 2 := by positivity
      linarith
    refine ⟨x₀, ⟨hx₀1, (hiff (Complex.ofReal_ne_zero.mpr (hx₀1.2.trans hpi).ne)).mpr hx₀2⟩,
      fun y ⟨hy1, hy2⟩ ↦ huniq y ⟨hy1, ?_⟩⟩
    exact (hiff (Complex.ofReal_ne_zero.mpr (hy1.2.trans hpi).ne)).mp hy2
  · exact polyaU_pos_zero_mem_Ioo hg_pos hg_mono hg_int hg_sg hx
      ((hiff (Complex.ofReal_ne_zero.mpr hx.ne')).mp hSx)
  · exact polyaU_neg_zero_mem_Ioo hg_pos hg_mono hg_int hg_sg hx
      ((hiff (Complex.ofReal_ne_zero.mpr hx.ne)).mp hSx)

private lemma integral_cos_complex_mul (z : ℂ) (hz : z ≠ 0) :
    ∫ t in (0 : ℝ)..1, Complex.cos (z * (t : ℂ)) = Complex.sin z / z := by
  let G : ℝ → ℂ := fun t ↦ Complex.sin (z * (t : ℂ)) / z
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (Complex.cos (z * (t : ℂ))) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z t :=
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z).congr_deriv (by simp)
    have hsin := ((Complex.hasDerivAt_sin (z * (t : ℂ))).scomp t hlin).div_const z
    refine hsin.congr_deriv ?_
    simp only [smul_eq_mul]
    field_simp [hz]
  have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.cos (z * (t : ℂ))) volume 0 1 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc]
  simp [G]

/-- Exact representation `U_{μ,ν}(z) = z ^ (μ + 1) * polyaU (c + (1 - f_{μ+1,ν}) / a_{μ+1,ν}) z`
for all `z ≠ 0` (`Lommel.tex:485`). -/
theorem lommelUAlt_eq_cpow_mul_polyaU (c : ℝ) {μ ν : ℝ} (hμ : -3 / 2 < μ)
    (hadm : LommelAdmissible μ ν) (hadm1 : LommelAdmissible (μ + 1) ν)
    {z : ℂ} (hz : z ≠ 0) :
    lommelUAlt c μ ν z =
      z ^ ((μ : ℂ) + 1) *
        polyaU (fun t ↦ c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν) z := by
  have hcos := integral_cos_complex_mul z hz
  have h1 : IntervalIntegrable
      (fun t : ℝ ↦ ((c + (lommelAConst (μ + 1) ν)⁻¹ : ℝ) : ℂ) * Complex.cos (z * (t : ℂ)))
      volume 0 1 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have h2 : IntervalIntegrable
      (fun t : ℝ ↦ ((lommelAConst (μ + 1) ν)⁻¹ : ℂ) *
        (Complex.cos (z * (t : ℂ)) * (lommelKernel (μ + 1) ν t : ℂ))) volume 0 1 := by
    have hfc : IntervalIntegrable (fun t : ℝ ↦ (lommelKernel (μ + 1) ν t : ℂ)) volume 0 1 :=
      ⟨Complex.ofRealCLM.integrableOn_comp (intervalIntegrable_lommelKernel (by linarith) ν).1,
       Complex.ofRealCLM.integrableOn_comp (intervalIntegrable_lommelKernel (by linarith) ν).2⟩
    have h3 : IntervalIntegrable (fun t : ℝ ↦
        Complex.cos (z * (t : ℂ)) * (lommelKernel (μ + 1) ν t : ℂ)) volume 0 1 := by
      simpa only [mul_comm] using hfc.continuousOn_mul (Continuous.continuousOn (by fun_prop))
    exact h3.const_mul _
  have hpol : polyaU (fun t ↦ c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν) z =
      ((c : ℂ) + ((lommelAConst (μ + 1) ν)⁻¹ : ℂ)) * (Complex.sin z / z) -
        lommelSReduced μ ν z := by
    rw [polyaU_def, lommelSReduced_eq_inv_a_integral_cos hμ hadm hadm1 z]
    have hfun :
        (fun t : ℝ ↦ ((c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν : ℝ) : ℂ) *
          Complex.cos (z * (t : ℂ))) =
        fun t : ℝ ↦ ((c + (lommelAConst (μ + 1) ν)⁻¹ : ℝ) : ℂ) * Complex.cos (z * (t : ℂ)) -
          ((lommelAConst (μ + 1) ν)⁻¹ : ℂ) *
            (Complex.cos (z * (t : ℂ)) * (lommelKernel (μ + 1) ν t : ℂ)) := by
      ext t; push_cast; ring
    rw [hfun, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hcos]
    push_cast; rfl
  have hcpow : z ^ ((μ : ℂ) + 1) = z ^ (μ : ℂ) * z := by
    rw [Complex.cpow_add _ _ hz, Complex.cpow_one]
  rw [hpol, mul_sub, ← lommelS_def, lommelUAlt_def, hcpow]
  congr 1
  field_simp [hz]

/-- **Corollary `\ref{corv2}` (`Lommel.tex:488-490`)**: for `c ≥ 0` and either
`(μ ∈ (-3/2, -1/2) ∧ |ν| ∈ (μ+2, μ+3))` or `(μ > -1/2 ∧ |ν| < μ+1)` (covering all `ν` in both
open bands as well as `ν = 0`), all nonzero zeros of `U_{μ,ν}` are real and simple, `[-π/2, π/2]`
has no nonzero zeros, and each `((2k+1)π/2, (2k+3)π/2)` (`k : ℕ`) and its negative reflection
contains a unique zero. -/
theorem corv2_lommelUAlt {c μ ν : ℝ} (hc : 0 ≤ c)
    (hreg : (-3 / 2 < μ ∧ μ < -1 / 2 ∧ μ + 2 < |ν| ∧ |ν| < μ + 3) ∨
      (-1 / 2 < μ ∧ |ν| < μ + 1)) :
    (∀ w : ℂ, w ≠ 0 → lommelUAlt c μ ν w = 0 →
      w.im = 0 ∧
        analyticOrderNatAt
          (polyaU (fun t ↦ c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν)) w = 1 ∧
        deriv
          (polyaU (fun t ↦ c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν)) w ≠ 0) ∧
    (∀ x : ℝ, 0 < x → lommelUAlt c μ ν x = 0 →
      analyticOrderNatAt (lommelUAlt c μ ν) x = 1 ∧ deriv (lommelUAlt c μ ν) x ≠ 0) ∧
    (∀ x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2), x ≠ 0 → lommelUAlt c μ ν x ≠ 0) ∧
    (∀ k : ℕ,
      ∃! x : ℝ, x ∈ Set.Ioo ((2 * (k : ℝ) + 1) * Real.pi / 2)
          ((2 * (k : ℝ) + 3) * Real.pi / 2) ∧
        lommelUAlt c μ ν x = 0) ∧
    (∀ k : ℕ,
      ∃! x : ℝ, x ∈ Set.Ioo (-((2 * (k : ℝ) + 3) * Real.pi / 2))
          (-((2 * (k : ℝ) + 1) * Real.pi / 2)) ∧
        lommelUAlt c μ ν x = 0) ∧
    (∀ x : ℝ, 0 < x → lommelUAlt c μ ν x = 0 →
      ∃ k : ℕ,
        x ∈ Set.Ioo ((2 * (k : ℝ) + 1) * Real.pi / 2) ((2 * (k : ℝ) + 3) * Real.pi / 2)) ∧
    (∀ x : ℝ, x < 0 → lommelUAlt c μ ν x = 0 →
      ∃ k : ℕ,
        x ∈ Set.Ioo (-((2 * (k : ℝ) + 3) * Real.pi / 2))
          (-((2 * (k : ℝ) + 1) * Real.pi / 2))) := by
  have hμ_lo : -3 / 2 < μ := by rcases hreg with h | h <;> linarith
  obtain ⟨hadm, hadm1⟩ := lommelAdmissible_of_corv2_regime hreg
  let g : ℝ → ℝ := fun t ↦ c + (1 - lommelKernel (μ + 1) ν t) / lommelAConst (μ + 1) ν
  have hg_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < g t := fun t ht ↦
    add_one_sub_div_lommelAConst_pos hc hreg ht
  have hg_mono : MonotoneOn g (Set.Ioo 0 1) :=
    (strictMonoOn_add_one_sub_div_lommelAConst c hreg).monotoneOn
  have hg_int := intervalIntegrable_add_one_sub_div_lommelAConst c hμ_lo ν
  have hg_sg := steadyGrowth_add_one_sub_div_lommelAConst c hreg
  obtain ⟨hreal, hcenter, hpos_k, hneg_k, _, _⟩ :=
    polyaU_simple_and_zeros_of_steadyGrowth hg_pos hg_mono hg_int hg_sg
  have hiff : ∀ {z : ℂ}, z ≠ 0 → (lommelUAlt c μ ν z = 0 ↔ polyaU g z = 0) := by
    intro z hz
    rw [lommelUAlt_eq_cpow_mul_polyaU c hμ_lo hadm hadm1 hz, mul_eq_zero]
    exact or_iff_right (Complex.cpow_ne_zero_iff.mpr (Or.inl hz))
  refine ⟨fun w hw hUw ↦ hreal w ((hiff hw).mp hUw), fun x hx hUx ↦ ?_,
    fun x hx hx0 hUx ↦ hcenter x hx ((hiff (Complex.ofReal_ne_zero.mpr hx0)).mp hUx),
    fun k ↦ ?_, fun k ↦ ?_, fun x hx hUx ↦ ?_, fun x hx hUx ↦ ?_⟩
  · have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hslit : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
    have hPw := hreal x ((hiff hxc).mp hUx)
    exact simple_cpow_mul_of_slitPlane hslit
      (fun z hz ↦ lommelUAlt_eq_cpow_mul_polyaU c hμ_lo hadm hadm1 (Complex.slitPlane_ne_zero hz))
      (analyticOnNhd_polyaU hg_int x (Set.mem_univ _)) ((hiff hxc).mp hUx) hPw.2.2
  · obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, huniq⟩ := hpos_k k
    have hpi : 0 < (2 * (k : ℝ) + 1) * Real.pi / 2 := by positivity
    refine ⟨x₀, ⟨hx₀1, (hiff (Complex.ofReal_ne_zero.mpr (hpi.trans hx₀1.1).ne')).mpr hx₀2⟩,
      fun y ⟨hy1, hy2⟩ ↦ huniq y ⟨hy1, ?_⟩⟩
    exact (hiff (Complex.ofReal_ne_zero.mpr (hpi.trans hy1.1).ne')).mp hy2
  · obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, huniq⟩ := hneg_k k
    have hpi : -((2 * (k : ℝ) + 1) * Real.pi / 2) < 0 := by
      have hpos_pi : 0 < (2 * (k : ℝ) + 1) * Real.pi / 2 := by positivity
      linarith
    refine ⟨x₀, ⟨hx₀1, (hiff (Complex.ofReal_ne_zero.mpr (hx₀1.2.trans hpi).ne)).mpr hx₀2⟩,
      fun y ⟨hy1, hy2⟩ ↦ huniq y ⟨hy1, ?_⟩⟩
    exact (hiff (Complex.ofReal_ne_zero.mpr (hy1.2.trans hpi).ne)).mp hy2
  · exact polyaU_pos_zero_mem_Ioo hg_pos hg_mono hg_int hg_sg hx
      ((hiff (Complex.ofReal_ne_zero.mpr hx.ne')).mp hUx)
  · exact polyaU_neg_zero_mem_Ioo hg_pos hg_mono hg_int hg_sg hx
      ((hiff (Complex.ofReal_ne_zero.mpr hx.ne)).mp hUx)

/-! ### 6. Corollary `\ref{corfin}` (`Lommel.tex:504-506`) -/

/-- Szegő angular combination `z^(-μ) * (a_{μ,ν} cos θ s_{μ-1,ν}(z) + sin θ s_{μ,ν}(z))`
(`Lommel.tex:505`). -/
def lommelThetaComb (θ μ ν : ℝ) (z : ℂ) : ℂ :=
  z ^ (-(μ : ℂ)) *
    ((lommelAConst μ ν : ℂ) * Complex.cos (θ : ℂ) * lommelS (μ - 1) ν z +
      Complex.sin (θ : ℂ) * lommelS μ ν z)

/-- Definitional unfolding of `lommelThetaComb`. -/
theorem lommelThetaComb_def (θ μ ν : ℝ) (z : ℂ) :
    lommelThetaComb θ μ ν z =
      z ^ (-(μ : ℂ)) *
        ((lommelAConst μ ν : ℂ) * Complex.cos (θ : ℂ) * lommelS (μ - 1) ν z +
          Complex.sin (θ : ℂ) * lommelS μ ν z) := by
  rfl

private lemma lommelAConst_ne_zero_of_lt_half {μ ν : ℝ}
    (hν_lo : |μ| < |ν|) (hν_hi : |ν| < μ + 1) : lommelAConst μ ν ≠ 0 := by
  have hplus1 : 0 < (μ + 1 + |ν|) / 2 := by have := neg_le_abs μ; linarith
  have hminus1 : 0 < (μ + 1 - |ν|) / 2 := by linarith
  have hplus0 : 0 < (μ + |ν|) / 2 := by have := neg_le_abs μ; linarith
  have hminus0_lo : -1 < (μ - |ν|) / 2 := by linarith
  have hminus0_hi : (μ - |ν|) / 2 < 0 := by have := le_abs_self μ; linarith
  have hg : ∀ x : ℝ, -1 < x → x < 0 → Real.Gamma x ≠ 0 := fun x hx1 hx2 h0 ↦ by
    have hpos := Real.Gamma_pos_of_pos (by linarith : 0 < x + 1)
    rw [Real.Gamma_add_one hx2.ne, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hG4 := hg ((μ - |ν|) / 2) hminus0_lo hminus0_hi
  rw [lommelAConst_def]
  have hsymm : ∀ a : ℝ,
      Real.Gamma ((a + ν) / 2) * Real.Gamma ((a - ν) / 2) =
        Real.Gamma ((a + |ν|) / 2) * Real.Gamma ((a - |ν|) / 2) := fun a ↦ by
    rcases le_or_gt 0 ν with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h]; ring_nf
  rw [hsymm (μ + 1), hsymm μ]
  exact div_ne_zero (mul_ne_zero two_ne_zero
      (mul_ne_zero (Real.Gamma_pos_of_pos hplus1).ne' (Real.Gamma_pos_of_pos hminus1).ne'))
    (mul_ne_zero (Real.Gamma_pos_of_pos hplus0).ne' hG4)

/-- Identification `lommelThetaComb θ μ ν z = szegoW θ (lommelKernel μ ν) z` for all `z ≠ 0`
when `-1 / 2 < μ < 1 / 2` and `|μ| < |ν| < μ + 1`. -/
theorem lommelThetaComb_eq_szegoW (θ : ℝ) {μ ν : ℝ} (hμ_lo : -1 / 2 < μ)
    (hν_lo : |μ| < |ν|) (hν_hi : |ν| < μ + 1) {z : ℂ} (hz : z ≠ 0) :
    lommelThetaComb θ μ ν z = szegoW θ (lommelKernel μ ν) z := by
  have hadm := lommelAdmissible_of_lt_half_band_pos hν_lo.le hν_hi
  have hadm1 := lommelAdmissible_sub_one_of_lt_half hν_lo hν_hi
  have ha_ne : (lommelAConst μ ν : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (lommelAConst_ne_zero_of_lt_half hν_lo hν_hi)
  have hcos_rep := lommelS_eq_inv_a_integral_cos (μ := μ - 1) (by linarith) hadm1
    (by simpa [sub_add_cancel] using hadm) z
  rw [show (μ - 1 : ℝ) + 1 = μ by ring, show ((μ - 1 : ℝ) : ℂ) + 1 = (μ : ℂ) by push_cast; ring]
    at hcos_rep
  have hsin_rep := lommelS_eq_integral_sin_of_ne_zero hμ_lo hadm hz
  have hpow : z ^ (-(μ : ℂ)) * z ^ (μ : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ hz, neg_add_cancel, Complex.cpow_zero]
  have hf_int := intervalIntegrable_lommelKernel hμ_lo ν
  have hU_eq : ∫ t in (0 : ℝ)..1, Complex.cos (z * (t : ℂ)) * (lommelKernel μ ν t : ℂ) =
      polyaU (lommelKernel μ ν) z := by
    rw [polyaU_def]; exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  have hV_eq : ∫ t in (0 : ℝ)..1, Complex.sin (z * (t : ℂ)) * (lommelKernel μ ν t : ℂ) =
      polyaV (lommelKernel μ ν) z := by
    rw [polyaV_def]; exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  rw [lommelThetaComb_def, hcos_rep, hsin_rep, hU_eq, hV_eq]
  have halg : z ^ (-(μ : ℂ)) * ((lommelAConst μ ν : ℂ) * Complex.cos (θ : ℂ) *
        (z ^ (μ : ℂ) / (lommelAConst μ ν : ℂ) * polyaU (lommelKernel μ ν) z) +
      Complex.sin (θ : ℂ) * (z ^ (μ : ℂ) * polyaV (lommelKernel μ ν) z)) =
      (z ^ (-(μ : ℂ)) * z ^ (μ : ℂ)) *
        (Complex.cos (θ : ℂ) * polyaU (lommelKernel μ ν) z +
          Complex.sin (θ : ℂ) * polyaV (lommelKernel μ ν) z) := by
    field_simp [ha_ne]
  rw [halg, hpow, one_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← szegoW_eq_cos_polyaU_add_sin_polyaV θ hf_int z]

/-- **Repaired Corollary `\ref{corfin}` (`Lommel.tex:504-506`)**: for `μ ∈ (-1/2, 1/2)`,
`|μ| < |ν| < μ + 1`, and every `θ ∈ [0, π]`:
1. All nonzero zeros of `lommelThetaComb θ μ ν` (and all zeros of `szegoW θ (lommelKernel μ ν)`)
   are real and simple;
2. Every interval `((k - 1/2)π + θ, (k + 1/2)π + θ)` for `k ≥ 1` or `k ≤ -2` contains a unique
   zero;
3. Across the two middle intervals `k = -1` and `k = 0`: for `θ ∈ [0, π/2)` only `k = -1` has a
   unique zero (`k = 0` is zero-free); for `θ = π/2` neither open interval has a zero (`z = 0` is
   the zero of `szegoW`); for `θ ∈ (π/2, π]` only `k = 0` has a unique zero (`k = -1` is
   zero-free). -/
theorem corfin_repaired {θ μ ν : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hμ_lo : -1 / 2 < μ) (hμ_hi : μ < 1 / 2) (hν_lo : |μ| < |ν|) (hν_hi : |ν| < μ + 1) :
    (∀ w : ℂ, w ≠ 0 → lommelThetaComb θ μ ν w = 0 →
      w.im = 0 ∧ analyticOrderNatAt (szegoW θ (lommelKernel μ ν)) w = 1 ∧
        deriv (szegoW θ (lommelKernel μ ν)) w ≠ 0) ∧
    (∀ x : ℝ, 0 < x → lommelThetaComb θ μ ν x = 0 →
      analyticOrderNatAt (lommelThetaComb θ μ ν) x = 1 ∧ deriv (lommelThetaComb θ μ ν) x ≠ 0) ∧
    (∀ k : ℤ, 1 ≤ k ∨ k ≤ -2 →
      ∃! x : ℝ, x ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Real.pi + θ)
          (((k : ℝ) + 1 / 2) * Real.pi + θ) ∧
        (x : ℂ) ≠ 0 ∧ lommelThetaComb θ μ ν x = 0) ∧
    (θ = 0 →
      (∃! x : ℝ, x ∈ Set.Ioo (-(3 * Real.pi / 2)) (-(Real.pi / 2)) ∧
        (x : ℂ) ≠ 0 ∧ lommelThetaComb 0 μ ν x = 0) ∧
      (∀ x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
        szegoW 0 (lommelKernel μ ν) x ≠ 0 ∧
          ((x : ℂ) ≠ 0 → lommelThetaComb 0 μ ν x ≠ 0))) ∧
    (0 < θ → θ < Real.pi / 2 →
      (∃! x : ℝ, x ∈ Set.Ioo (-(3 * Real.pi / 2) + θ) (-(Real.pi / 2) + θ) ∧
        (x : ℂ) ≠ 0 ∧ lommelThetaComb θ μ ν x = 0) ∧
      (∀ x ∈ Set.Icc (-(Real.pi / 2) + θ) (Real.pi / 2 + θ),
        szegoW θ (lommelKernel μ ν) x ≠ 0 ∧
          ((x : ℂ) ≠ 0 → lommelThetaComb θ μ ν x ≠ 0))) ∧
    (θ = Real.pi / 2 →
      szegoW (Real.pi / 2) (lommelKernel μ ν) 0 = 0 ∧
      (∀ x ∈ Set.Ioo (-Real.pi) 0, lommelThetaComb (Real.pi / 2) μ ν x ≠ 0) ∧
      (∀ x ∈ Set.Ioo 0 Real.pi, lommelThetaComb (Real.pi / 2) μ ν x ≠ 0)) ∧
    (Real.pi / 2 < θ → θ < Real.pi →
      (∃! x : ℝ, x ∈ Set.Ioo (-(Real.pi / 2) + θ) (Real.pi / 2 + θ) ∧
        (x : ℂ) ≠ 0 ∧ lommelThetaComb θ μ ν x = 0) ∧
      (∀ x ∈ Set.Icc (-(3 * Real.pi / 2) + θ) (-(Real.pi / 2) + θ),
        szegoW θ (lommelKernel μ ν) x ≠ 0 ∧
          ((x : ℂ) ≠ 0 → lommelThetaComb θ μ ν x ≠ 0))) ∧
    (θ = Real.pi →
      (∃! x : ℝ, x ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) ∧
        (x : ℂ) ≠ 0 ∧ lommelThetaComb Real.pi μ ν x = 0) ∧
      (∀ x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2),
        szegoW Real.pi (lommelKernel μ ν) x ≠ 0 ∧
          ((x : ℂ) ≠ 0 → lommelThetaComb Real.pi μ ν x ≠ 0))) ∧
    (∀ x : ℝ, szegoW θ (lommelKernel μ ν) x = 0 →
      (∃ k : ℤ, (1 ≤ k ∨ k ≤ -2) ∧
        x ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Real.pi + θ) (((k : ℝ) + 1 / 2) * Real.pi + θ)) ∨
      (θ < Real.pi / 2 ∧ x ∈ Set.Ioo (-(3 * Real.pi / 2) + θ) (-(Real.pi / 2) + θ)) ∨
      (θ = Real.pi / 2 ∧ x = 0) ∨
      (Real.pi / 2 < θ ∧ x ∈ Set.Ioo (-(Real.pi / 2) + θ) (Real.pi / 2 + θ))) ∧
    (∀ x : ℝ, (x : ℂ) ≠ 0 → lommelThetaComb θ μ ν x = 0 →
      (∃ k : ℤ, (1 ≤ k ∨ k ≤ -2) ∧
        x ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Real.pi + θ) (((k : ℝ) + 1 / 2) * Real.pi + θ)) ∨
      (θ < Real.pi / 2 ∧ x ∈ Set.Ioo (-(3 * Real.pi / 2) + θ) (-(Real.pi / 2) + θ)) ∨
      (Real.pi / 2 < θ ∧ x ∈ Set.Ioo (-(Real.pi / 2) + θ) (Real.pi / 2 + θ))) := by
  have hf_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < lommelKernel μ ν t := fun t ht ↦
    by linarith [one_lt_lommelKernel_of_lt_half hμ_lo hμ_hi hν_lo.le hν_hi ht]
  have hf_mono : MonotoneOn (lommelKernel μ ν) (Set.Ioo 0 1) :=
    (strictMonoOn_lommelKernel_of_lt_half hμ_lo hμ_hi hν_lo.le hν_hi).monotoneOn.mono
      Set.Ioo_subset_Ico_self
  have hf_int := intervalIntegrable_lommelKernel hμ_lo ν
  have hf_sg := steadyGrowth_lommelKernel_of_lt_half hμ_lo hμ_hi hν_lo.le hν_hi
  have heq : ∀ {z : ℂ}, z ≠ 0 → lommelThetaComb θ μ ν z = szegoW θ (lommelKernel μ ν) z :=
    fun hz ↦ lommelThetaComb_eq_szegoW θ hμ_lo hν_lo hν_hi hz
  have hreal := szegoW_simple_and_zeros_of_steadyGrowth
    (θ := Real.pi / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩ hf_pos hf_mono hf_int hf_sg
  have hU := polyaU_simple_and_zeros_of_steadyGrowth hf_pos hf_mono hf_int hf_sg
  have hreal_all := szegoW_simple_and_real_of_steadyGrowth θ hf_pos hf_mono hf_int hf_sg
  have hk_aux : ∀ k : ℤ, 1 ≤ k ∨ k ≤ -2 →
      ∃! x : ℝ, x ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Real.pi + θ)
          (((k : ℝ) + 1 / 2) * Real.pi + θ) ∧
        (x : ℂ) ≠ 0 ∧ lommelThetaComb θ μ ν x = 0 := by
    intro k hk
    have h0_not : (0 : ℝ) ∉ Set.Ioo (((k : ℝ) - 1 / 2) * Real.pi + θ)
        (((k : ℝ) + 1 / 2) * Real.pi + θ) := by
      rintro ⟨h1, h2⟩
      rcases hk with hk1 | hk2
      · have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        nlinarith [hθ.1, Real.pi_pos]
      · have hk2r : (k : ℝ) ≤ -2 := by exact_mod_cast hk2
        nlinarith [hθ.2, Real.pi_pos]
    have hW_uniq : ∃! x : ℝ, x ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Real.pi + θ)
        (((k : ℝ) + 1 / 2) * Real.pi + θ) ∧ szegoW θ (lommelKernel μ ν) x = 0 := by
      rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
      · rcases hk with hk1 | hk2
        · obtain ⟨m, hm_ge, rfl⟩ : ∃ m : ℕ, 1 ≤ m ∧ k = (m : ℤ) :=
            ⟨k.toNat, by omega, by omega⟩
          obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = m' + 1 := ⟨m - 1, by omega⟩
          simp_rw [szegoW_zero, add_zero, Int.cast_natCast]
          rw [show (((m' + 1 : ℕ) : ℝ) - 1 / 2) * Real.pi = (2 * (m' : ℝ) + 1) * Real.pi / 2 by
              push_cast; ring,
            show (((m' + 1 : ℕ) : ℝ) + 1 / 2) * Real.pi = (2 * (m' : ℝ) + 3) * Real.pi / 2 by
              push_cast; ring]
          exact hU.2.2.1 m'
        · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) - 2 := ⟨(-k - 2).toNat, by omega⟩
          simp_rw [szegoW_zero, add_zero]
          rw [show (((-(m : ℤ) - 2 : ℤ) : ℝ) - 1 / 2) * Real.pi =
                -((2 * ((m + 1 : ℕ) : ℝ) + 3) * Real.pi / 2) by push_cast; ring,
            show (((-(m : ℤ) - 2 : ℤ) : ℝ) + 1 / 2) * Real.pi =
                -((2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 2) by push_cast; ring]
          exact hU.2.2.2.1 (m + 1)
      · rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
        · have heqπ : ∀ x : ℝ, szegoW Real.pi (lommelKernel μ ν) x =
              -polyaU (lommelKernel μ ν) x := fun x ↦ by
            have h := szegoW_add_int_mul_pi 0 1 (lommelKernel μ ν) x
            simpa using h
          rcases hk with hk1 | hk2
          · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
            simp_rw [heqπ, neg_eq_zero]
            rw [show ((((m : ℤ) + 1 : ℤ) : ℝ) - 1 / 2) * Real.pi + Real.pi =
                  (2 * ((m + 1 : ℕ) : ℝ) + 1) * Real.pi / 2 by push_cast; ring,
              show ((((m : ℤ) + 1 : ℤ) : ℝ) + 1 / 2) * Real.pi + Real.pi =
                  (2 * ((m + 1 : ℕ) : ℝ) + 3) * Real.pi / 2 by push_cast; ring]
            exact hU.2.2.1 (m + 1)
          · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) - 2 := ⟨(-k - 2).toNat, by omega⟩
            simp_rw [heqπ, neg_eq_zero]
            rw [show (((-(m : ℤ) - 2 : ℤ) : ℝ) - 1 / 2) * Real.pi + Real.pi =
                  -((2 * (m : ℝ) + 3) * Real.pi / 2) by push_cast; ring,
              show (((-(m : ℤ) - 2 : ℤ) : ℝ) + 1 / 2) * Real.pi + Real.pi =
                  -((2 * (m : ℝ) + 1) * Real.pi / 2) by push_cast; ring]
            exact hU.2.2.2.1 m
        · exact (szegoW_simple_and_zeros_of_steadyGrowth ⟨hθ_pos, hθ_lt⟩
            hf_pos hf_mono hf_int hf_sg).2.1 k hk
    obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, huniq⟩ := hW_uniq
    have hx₀_ne : (x₀ : ℂ) ≠ 0 :=
      fun h0 ↦ h0_not (by simpa [Complex.ofReal_eq_zero.mp h0] using hx₀1)
    refine ⟨x₀, ⟨hx₀1, hx₀_ne, by rw [heq hx₀_ne]; exact hx₀2⟩, fun y ⟨hy1, hy_ne, hy2⟩ ↦ ?_⟩
    exact huniq y ⟨hy1, by rw [← heq hy_ne]; exact hy2⟩
  have hW_mem : ∀ x : ℝ, szegoW θ (lommelKernel μ ν) x = 0 →
      (∃ k : ℤ, (1 ≤ k ∨ k ≤ -2) ∧
        x ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Real.pi + θ) (((k : ℝ) + 1 / 2) * Real.pi + θ)) ∨
      (θ < Real.pi / 2 ∧ x ∈ Set.Ioo (-(3 * Real.pi / 2) + θ) (-(Real.pi / 2) + θ)) ∨
      (θ = Real.pi / 2 ∧ x = 0) ∨
      (Real.pi / 2 < θ ∧ x ∈ Set.Ioo (-(Real.pi / 2) + θ) (Real.pi / 2 + θ)) :=
    fun x hWx ↦ szegoW_zero_mem_intervals hθ hf_pos hf_mono hf_int hf_sg hWx
  refine ⟨fun w hw hCw ↦ hreal_all w (by rw [← heq hw]; exact hCw), fun x hx hCx ↦ ?_, hk_aux,
    fun hθ0 ↦ ?_, fun hθ_pos hθ_lt ↦ ?_, fun hθπ ↦ ?_, fun hθ_gt hθ_lt ↦ ?_, fun hθpi ↦ ?_,
    hW_mem, fun x hx0 hCx ↦ ?_⟩
  · have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hslit : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
    have hev : lommelThetaComb θ μ ν =ᶠ[𝓝 (x : ℂ)] szegoW θ (lommelKernel μ ν) := by
      filter_upwards [Complex.isOpen_slitPlane.mem_nhds hslit] with z hz
      exact heq (Complex.slitPlane_ne_zero hz)
    have hW0 : szegoW θ (lommelKernel μ ν) x = 0 := by rw [← heq hxc]; exact hCx
    have hWd := (hreal_all x hW0).2.2
    have hAn : AnalyticAt ℂ (lommelThetaComb θ μ ν) x :=
      (analyticOnNhd_szegoW θ hf_int x (Set.mem_univ _)).congr hev.symm
    have hFd : deriv (lommelThetaComb θ μ ν) x ≠ 0 := by
      rwa [Filter.EventuallyEq.deriv_eq hev]
    exact ⟨analyticOrderNatAt_eq_one_of_deriv_ne_zero hAn hCx hFd, hFd⟩
  · subst hθ0
    obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, huniq⟩ := hU.2.2.2.1 0
    have hne0 : (x₀ : ℂ) ≠ 0 := by
      have : x₀ < 0 := by
        have hlt := hx₀1.2
        have hpi : 0 < Real.pi / 2 := by positivity
        linarith
      exact Complex.ofReal_ne_zero.mpr this.ne
    have h1 : ∃! x : ℝ, x ∈ Set.Ioo (-(3 * Real.pi / 2)) (-(Real.pi / 2)) ∧
        (x : ℂ) ≠ 0 ∧ lommelThetaComb 0 μ ν x = 0 := by
      refine ⟨x₀, ⟨by simpa using hx₀1, hne0, ?_⟩, fun y ⟨hy1, hy_ne, hy2⟩ ↦ huniq y ⟨?_, ?_⟩⟩
      · rw [lommelThetaComb_eq_szegoW 0 hμ_lo hν_lo hν_hi hne0, szegoW_zero]; exact hx₀2
      · simpa using hy1
      · rw [← szegoW_zero, ← lommelThetaComb_eq_szegoW 0 hμ_lo hν_lo hν_hi hy_ne]; exact hy2
    refine ⟨h1, fun x hx ↦ ⟨?_, fun hx0 hCx ↦ ?_⟩⟩
    · simpa only [szegoW_zero] using hU.2.1 x hx
    · exact hU.2.1 x hx (by
        rw [← szegoW_zero, ← lommelThetaComb_eq_szegoW 0 hμ_lo hν_lo hν_hi hx0]
        exact hCx)
  · have hS := szegoW_simple_and_zeros_of_steadyGrowth
      ⟨hθ_pos, by linarith [Real.pi_pos]⟩ hf_pos hf_mono hf_int hf_sg
    obtain ⟨⟨x₀, ⟨hx₀1, hx₀2⟩, huniq⟩, _⟩ := hS.2.2.2.1 hθ_lt
    have hx₀_ne : (x₀ : ℂ) ≠ 0 := by
      have : x₀ < 0 := by linarith [hx₀1.2, hθ_lt]
      exact Complex.ofReal_ne_zero.mpr this.ne
    refine ⟨⟨x₀, ⟨hx₀1, hx₀_ne, by rw [heq hx₀_ne]; exact hx₀2⟩, fun y ⟨hy1, hy_ne, hy2⟩ ↦
        huniq y ⟨hy1, by rw [← heq hy_ne]; exact hy2⟩⟩, fun x hx ↦ ?_⟩
    have hzf := szegoW_center_ne_zero_of_Ioo_zero_half hθ_pos hθ_lt hf_pos hf_mono hf_int hf_sg hx
    exact ⟨hzf, fun hx0 hCx ↦ hzf (by rw [← heq hx0]; exact hCx)⟩
  · subst hθπ
    have hS := szegoW_simple_and_zeros_of_steadyGrowth (θ := Real.pi / 2)
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hf_pos hf_mono hf_int hf_sg
    obtain ⟨h0, hneg0, hpos0⟩ := hS.2.2.2.2.1 rfl
    refine ⟨h0, fun x hx hCx ↦ hneg0 x hx ?_, fun x hx hCx ↦ hpos0 x hx ?_⟩
    · rw [← lommelThetaComb_eq_szegoW (Real.pi / 2) hμ_lo hν_lo hν_hi
        (Complex.ofReal_ne_zero.mpr hx.2.ne)]
      exact hCx
    · rw [← lommelThetaComb_eq_szegoW (Real.pi / 2) hμ_lo hν_lo hν_hi
        (Complex.ofReal_ne_zero.mpr hx.1.ne')]
      exact hCx
  · have hS := szegoW_simple_and_zeros_of_steadyGrowth
      ⟨by linarith [Real.pi_pos], hθ_lt⟩ hf_pos hf_mono hf_int hf_sg
    obtain ⟨⟨x₀, ⟨hx₀1, hx₀2⟩, huniq⟩, _⟩ := hS.2.2.2.2.2.1 hθ_gt
    have hx₀_ne : (x₀ : ℂ) ≠ 0 := by
      have : 0 < x₀ := by linarith [hx₀1.1, hθ_gt]
      exact Complex.ofReal_ne_zero.mpr this.ne'
    refine ⟨⟨x₀, ⟨hx₀1, hx₀_ne, by rw [heq hx₀_ne]; exact hx₀2⟩, fun y ⟨hy1, hy_ne, hy2⟩ ↦
        huniq y ⟨hy1, by rw [← heq hy_ne]; exact hy2⟩⟩, fun x hx ↦ ?_⟩
    have hzf := szegoW_center_ne_zero_of_Ioo_half_pi hθ_gt hθ_lt hf_pos hf_mono hf_int hf_sg hx
    exact ⟨hzf, fun hx0 hCx ↦ hzf (by rw [← heq hx0]; exact hCx)⟩
  · subst hθpi
    have heqπ : ∀ x : ℝ, szegoW Real.pi (lommelKernel μ ν) x =
        -polyaU (lommelKernel μ ν) x := fun x ↦ by
      have h := szegoW_add_int_mul_pi 0 1 (lommelKernel μ ν) x
      simpa using h
    obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, huniq⟩ := hU.2.2.1 0
    have hne0 : (x₀ : ℂ) ≠ 0 := by
      have : 0 < x₀ := by linarith [hx₀1.1, Real.pi_pos]
      exact Complex.ofReal_ne_zero.mpr this.ne'
    have h1 : ∃! x : ℝ, x ∈ Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) ∧
        (x : ℂ) ≠ 0 ∧ lommelThetaComb Real.pi μ ν x = 0 := by
      refine ⟨x₀, ⟨by simpa using hx₀1, hne0, ?_⟩, fun y ⟨hy1, hy_ne, hy2⟩ ↦ huniq y ⟨?_, ?_⟩⟩
      · rw [lommelThetaComb_eq_szegoW Real.pi hμ_lo hν_lo hν_hi hne0, heqπ, neg_eq_zero]
        exact hx₀2
      · simpa using hy1
      · rw [← neg_eq_zero, ← heqπ, ← lommelThetaComb_eq_szegoW Real.pi hμ_lo hν_lo hν_hi hy_ne]
        exact hy2
    refine ⟨h1, fun x hx ↦ ⟨fun hW ↦ hU.2.1 x hx (by rw [heqπ, neg_eq_zero] at hW; exact hW),
      fun hx0 hCx ↦ hU.2.1 x hx ?_⟩⟩
    rw [← neg_eq_zero, ← heqπ, ← lommelThetaComb_eq_szegoW Real.pi hμ_lo hν_lo hν_hi hx0]
    exact hCx
  · rcases hW_mem x (by rw [← heq hx0]; exact hCx) with h | h | ⟨_, rfl⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact False.elim (hx0 Complex.ofReal_zero)
    · exact Or.inr (Or.inr h)

/-- For `μ = 0` and `0 < |ν| < 1`, `lommelThetaComb θ 0 ν` extends analytically across `0` and
equals `szegoW θ (lommelKernel 0 ν)` on all of `ℂ`. -/
theorem lommelThetaComb_zero_mu_eq_szegoW (θ : ℝ) {ν : ℝ} (hν_lo : 0 < |ν|) (hν_hi : |ν| < 1)
    (z : ℂ) : lommelThetaComb θ 0 ν z = szegoW θ (lommelKernel 0 ν) z := by
  by_cases hz : z = 0
  · subst hz
    have hadm0 : LommelAdmissible 0 ν :=
      lommelAdmissible_of_lt_half_band_pos (by simp) (by simpa using hν_hi)
    have hadm1 : LommelAdmissible (-1) ν := by
      simpa using lommelAdmissible_sub_one_of_lt_half (μ := 0) (ν := ν) (by simpa using hν_lo)
        (by simpa using hν_hi)
    have hcont_comb : Continuous (lommelThetaComb θ 0 ν) := by
      have hfun : lommelThetaComb θ 0 ν = fun w : ℂ ↦
          (lommelAConst 0 ν : ℂ) * Complex.cos (θ : ℂ) * lommelSReduced (-1) ν w +
            Complex.sin (θ : ℂ) * (w * lommelSReduced 0 ν w) := by
        ext w
        simp [lommelThetaComb_def, lommelS_def]
      rw [hfun]
      have h1 := (differentiable_lommelSReduced hadm1).continuous
      have h2 := (differentiable_lommelSReduced hadm0).continuous
      fun_prop
    have hcont_W : Continuous (szegoW θ (lommelKernel 0 ν)) :=
      (analyticOnNhd_univ_iff_differentiable.mp
        (analyticOnNhd_szegoW θ (intervalIntegrable_lommelKernel (by norm_num) ν))).continuous
    have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
        lommelThetaComb θ 0 ν w = szegoW θ (lommelKernel 0 ν) w :=
      eventually_nhdsWithin_of_forall fun w hw ↦
        lommelThetaComb_eq_szegoW θ (by norm_num) (by simpa using hν_lo) (by simpa using hν_hi) hw
    exact tendsto_nhds_unique
      (hcont_comb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont_W.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hev.mono fun _ h ↦ h.symm))
  · exact lommelThetaComb_eq_szegoW θ (by norm_num) (by simpa using hν_lo)
      (by simpa using hν_hi) hz

/-- **Disproof of literal Corollary `\ref{corfin}` (`Lommel.tex:504-506`)**:
for every `θ ∈ [0, π]` and every `(μ, ν)` with `μ ∈ (-1/2, 1/2)` and `|μ| < |ν| < μ + 1`,
neither `szegoW θ (lommelKernel μ ν)` nor `lommelThetaComb θ μ ν` (on nonzero points, or on all of
`ℝ` at the witness `(μ, ν) = (0, 1 / 2)`) has a zero in every open interval `(\ref{genint})`:
specifically `k = 0` is zero-free for `θ ∈ [0, π/2)`, `k = -1` is zero-free for `θ ∈ (π/2, π]`,
and both `k = -1` and `k = 0` are zero-free for `θ = π/2` (where the unique middle zero sits at
the boundary `z = 0`). -/
theorem corfin_literal_disproof :
    (∀ θ ∈ Set.Icc 0 Real.pi, ∀ μ ν : ℝ, -1 / 2 < μ → μ < 1 / 2 → |μ| < |ν| → |ν| < μ + 1 →
      (¬ ∀ k : ℤ, ∃! x : ℝ,
        x ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Real.pi + θ) (((k : ℝ) + 1 / 2) * Real.pi + θ) ∧
          szegoW θ (lommelKernel μ ν) x = 0) ∧
      (¬ ∀ k : ℤ, ∃! x : ℝ,
        x ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Real.pi + θ) (((k : ℝ) + 1 / 2) * Real.pi + θ) ∧
          (x : ℂ) ≠ 0 ∧ lommelThetaComb θ μ ν x = 0)) ∧
    (∀ θ ∈ Set.Icc 0 Real.pi,
      ¬ ∀ k : ℤ, ∃! x : ℝ,
        x ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Real.pi + θ) (((k : ℝ) + 1 / 2) * Real.pi + θ) ∧
          lommelThetaComb θ 0 (1 / 2) x = 0) := by
  have hgen : ∀ θ ∈ Set.Icc 0 Real.pi, ∀ μ ν : ℝ,
      -1 / 2 < μ → μ < 1 / 2 → |μ| < |ν| → |ν| < μ + 1 →
      ¬ ∀ k : ℤ, ∃! x : ℝ,
        x ∈ Set.Ioo (((k : ℝ) - 1 / 2) * Real.pi + θ) (((k : ℝ) + 1 / 2) * Real.pi + θ) ∧
          szegoW θ (lommelKernel μ ν) x = 0 := by
    intro θ hθ μ ν hμ_lo hμ_hi hν_lo hν_hi hall
    have hc := corfin_repaired hθ hμ_lo hμ_hi hν_lo hν_hi
    rcases lt_trichotomy θ (Real.pi / 2) with hlt | heq | hgt
    · rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
      · obtain ⟨x, ⟨hx1, hx2⟩, _⟩ := hall 0
        simp only [Int.cast_zero, zero_sub, zero_add, add_zero] at hx1
        exact ((hc.2.2.2.1 rfl).2 x ⟨by linarith [hx1.1], by linarith [hx1.2]⟩).1 hx2
      · obtain ⟨x, ⟨hx1, hx2⟩, _⟩ := hall 0
        simp only [Int.cast_zero, zero_sub, zero_add] at hx1
        exact ((hc.2.2.2.2.1 hθ_pos hlt).2 x ⟨by linarith [hx1.1], by linarith [hx1.2]⟩).1 hx2
    · obtain ⟨x, ⟨hx1, hx2⟩, _⟩ := hall 0
      subst heq
      simp only [Int.cast_zero, zero_sub, zero_add] at hx1
      have hx_mem : x ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
      have h0 : lommelThetaComb (Real.pi / 2) μ ν x = 0 := by
        rw [lommelThetaComb_eq_szegoW (Real.pi / 2) hμ_lo hν_lo hν_hi
          (Complex.ofReal_ne_zero.mpr hx_mem.1.ne')]
        exact hx2
      exact (hc.2.2.2.2.2.1 rfl).2.2 x hx_mem h0
    · rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
      · obtain ⟨x, ⟨hx1, hx2⟩, _⟩ := hall (-1)
        have hx_mem : x ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
          simp only [Int.cast_neg, Int.cast_one] at hx1
          exact ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
        exact ((hc.2.2.2.2.2.2.2.1 rfl).2 x hx_mem).1 hx2
      · obtain ⟨x, ⟨hx1, hx2⟩, _⟩ := hall (-1)
        have hx_mem : x ∈ Set.Icc (-(3 * Real.pi / 2) + θ) (-(Real.pi / 2) + θ) := by
          simp only [Int.cast_neg, Int.cast_one] at hx1
          exact ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
        exact ((hc.2.2.2.2.2.2.1 hgt hθ_lt).2 x hx_mem).1 hx2
  refine ⟨fun θ hθ μ ν hμ_lo hμ_hi hν_lo hν_hi ↦ ⟨hgen θ hθ μ ν hμ_lo hμ_hi hν_lo hν_hi,
      fun hall ↦ hgen θ hθ μ ν hμ_lo hμ_hi hν_lo hν_hi fun k ↦ ?_⟩, fun θ hθ hall ↦ ?_⟩
  · obtain ⟨x, ⟨hx1, hx_ne, hx2⟩, huniq⟩ := hall k
    refine ⟨x, ⟨hx1, ?_⟩, fun y ⟨hy1, hy2⟩ ↦ ?_⟩
    · rwa [← lommelThetaComb_eq_szegoW θ hμ_lo hν_lo hν_hi hx_ne]
    · by_cases hy_ne : (y : ℂ) = 0
      · rw [Complex.ofReal_eq_zero] at hy_ne
        subst hy_ne
        have heq := (corfin_repaired hθ hμ_lo hμ_hi hν_lo hν_hi).2.2.2
        rcases lt_trichotomy θ (Real.pi / 2) with hlt | heqθ | hgt
        · rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
          · have hmem : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            exact absurd hy2 ((heq.1 rfl).2 0 hmem).1
          · have hk_mid : k = 0 := by
              have hlt1 : ((k : ℝ) - 1 / 2) * Real.pi < 0 := by linarith [hy1.1, hθ_pos]
              have hlt2 : (0 : ℝ) < ((k : ℝ) + 1) * Real.pi := by linarith [hy1.2, hlt]
              have h1i : k < 1 := by
                exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 1)
              have h2i : -1 < k := by
                exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < k)
              omega
            subst hk_mid
            have hmem : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2) + θ) (Real.pi / 2 + θ) := by
              simp only [Int.cast_zero, zero_sub, zero_add] at hy1
              exact ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
            exact absurd hy2 ((heq.2.1 hθ_pos hlt).2 0 hmem).1
        · subst heqθ
          exact False.elim ((szegoW_pi_div_two_zero_not_in_open_intervals (lommelKernel μ ν)).2
            (Set.mem_iUnion.mpr ⟨k, hy1⟩))
        · rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
          · exact absurd hy2 ((heq.2.2.2.2.1 rfl).2 0
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).1
          · have hmem : (0 : ℝ) ∈ Set.Icc (-(3 * Real.pi / 2) + θ) (-(Real.pi / 2) + θ) :=
              ⟨by linarith [hθ_lt, Real.pi_pos], by linarith [hgt]⟩
            exact absurd hy2 ((heq.2.2.2.1 hgt hθ_lt).2 0 hmem).1
      · exact huniq y ⟨hy1, hy_ne, by
          rwa [lommelThetaComb_eq_szegoW θ hμ_lo hν_lo hν_hi hy_ne]⟩
  · refine hgen θ hθ 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun k ↦ ?_
    simp_rw [← lommelThetaComb_zero_mu_eq_szegoW θ (by norm_num : (0 : ℝ) < |1 / 2|)
      (by norm_num : |(1 / 2 : ℝ)| < 1)]
    exact hall k

end Papers.arxiv_2312_00426

end

