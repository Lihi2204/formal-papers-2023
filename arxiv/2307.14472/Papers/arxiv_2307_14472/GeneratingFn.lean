module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Bialas, Zdzislaw Burda, Desmond A.
   Johnston, "R\'enyi Entropy of Zeta-Urns", arXiv:2307.14472 (v3),
   https://arxiv.org/abs/2307.14472, DOI: https://doi.org/10.1103/PhysRevE.108.064108. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RealPolylog
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generating Function, Critical Density Curve, and Inverse-Density Map

Formalizes the analytic generating function `K_β(α)`, the critical inverse-density curve
`r_c(β)`, and the inverse-density mapping
`rMap β α = -1 / K_β'(α) = Li_β(e^{-α}) / Li_{β-1}(e^{-α})`
from *R\'enyi Entropy of Zeta-Urns* (`arXiv:2307.14472v3`):

* `generatingFun β α := Real.log (Real.polylog β (Real.exp (-α)))` (`Eq. (kalpha)`),
  first derivative `K_β'(α) = -Li_{β-1}(e^{-α}) / Li_β(e^{-α})`, and `α → 0⁺` limit for `β > 1`.
* `critR β` (`r_c(β) = ζ(β)/ζ(β-1)` for `β > 2`, `0` for `β ≤ 2`, `Eq. (rc)`): bounds in `[0, 1)`,
  strict monotonicity, continuity, and strict positivity of `(critR)'(β)` on `(2, ∞)`.
* `rMap β α` (`Eq. (pr1)`): bounds in `(0, 1)`, strict monotonicity in `α` and `β`, strict
  positivity of `∂_α rMap`, limits `rMap β α → critR β` (`α → 0⁺`) and `→ 1` (`α → ∞`), and
  exact image `Set.Ioo (critR β) 1`.

## Main declarations

* `generatingFun`, `generatingFun_def`, `re_riemannZeta_gt_one`, `hasDerivAt_polylog_exp_neg`,
  `hasDerivAt_generatingFun_alpha`, `tendsto_generatingFun_nhdsGT_zero_of_one_lt`.
* `critR`, `critR_of_gt_two`, `critR_of_le_two`, `critR_nonneg`, `critR_pos`, `critR_lt_one`,
  `strictMonoOn_critR`, `hasDerivAt_re_riemannZeta`, `hasDerivAt_critR`, `deriv_critR_pos`,
  `continuousOn_critR`.
* `rMap`, `rMap_def`, `rMap_pos`, `rMap_lt_one`, `rMap_eq_neg_inv_deriv_generatingFun`,
  `strictMonoOn_rMap_alpha`, `strictMono_rMap_beta`, `hasDerivAt_rMap_alpha`,
  `deriv_rMap_alpha_pos`, `tendsto_rMap_atTop`, `tendsto_rMap_nhdsGT_zero`, `image_rMap_Ioi`.

## Source correspondence

* `main.tex` (`arXiv:2307.14472v3`):
  - Eqs. `(\ref{kalpha})`--`(\ref{pr1})` (`L264-L296`): `generatingFun`, `rMap`.
  - Eq. `(\ref{rc})` (`L297-L301`): `critR`, `image_rMap_Ioi`.
  - Section 3 (`L540-L558`) and Appendix (`L572-L600`): `deriv_critR_pos`, `deriv_rMap_alpha_pos`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2307_14472

open scoped BigOperators Finset Topology
open Filter Asymptotics

/-! ### Chebyshev Partial-Sum Helper -/

private lemma chebyshev_prod_sub_eq {M : ℕ} (w a b : ℕ → ℝ) :
    (∑ j ∈ Finset.range M, w j * a j * b j) * (∑ k ∈ Finset.range M, w k) -
      (∑ j ∈ Finset.range M, w j * a j) * (∑ k ∈ Finset.range M, w k * b k) =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
        w j * w k * (a j - a k) * (b j - b k) := by
  have hterm : ∀ j k : ℕ, w j * w k * (a j - a k) * (b j - b k) =
      (w j * a j * b j) * w k + w j * (w k * a k * b k) -
        (w j * a j) * (w k * b k) - (w j * b j) * (w k * a k) := fun j k ↦ by ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  have hcomm : (∑ j ∈ Finset.range M, w j * b j) * (∑ k ∈ Finset.range M, w k * a k) =
      (∑ j ∈ Finset.range M, w j * a j) * (∑ k ∈ Finset.range M, w k * b k) := mul_comm _ _
  linarith

private lemma tsum_chebyshev_pos {w a b : ℕ → ℝ}
    (hw_nonneg : ∀ n, 0 ≤ w n)
    (ha_anti : Antitone a) (hb_anti : Antitone b)
    (hw_sum : Summable w) (hwa_sum : Summable fun n ↦ w n * a n)
    (hwb_sum : Summable fun n ↦ w n * b n) (hwab_sum : Summable fun n ↦ w n * a n * b n)
    (hpos : 0 < w 0 * w 1 * (a 0 - a 1) * (b 0 - b 1)) :
    (∑' n, w n * a n) * (∑' n, w n * b n) <
      (∑' n, w n * a n * b n) * (∑' n, w n) := by
  let c₀ : ℝ := (1 / 2 : ℝ) * (w 0 * w 1 * (a 0 - a 1) * (b 0 - b 1))
  have hc₀ : 0 < c₀ := by positivity
  have hge : ∀ M ≥ 2,
      c₀ ≤ (∑ j ∈ Finset.range M, w j * a j * b j) * (∑ k ∈ Finset.range M, w k) -
        (∑ j ∈ Finset.range M, w j * a j) * (∑ k ∈ Finset.range M, w k * b k) := by
    intro M hM
    rw [chebyshev_prod_sub_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hnonneg : ∀ j ∈ Finset.range M, ∀ k ∈ Finset.range M,
        0 ≤ w j * w k * (a j - a k) * (b j - b k) := by
      intro j _ k _
      have hab : 0 ≤ (a j - a k) * (b j - b k) := by
        rcases le_total j k with hjk | hkj
        · exact mul_nonneg (sub_nonneg.mpr (ha_anti hjk)) (sub_nonneg.mpr (hb_anti hjk))
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (ha_anti hkj)) (sub_nonpos.mpr (hb_anti hkj))
      calc
        0 ≤ w j * w k * ((a j - a k) * (b j - b k)) :=
          mul_nonneg (mul_nonneg (hw_nonneg j) (hw_nonneg k)) hab
        _ = w j * w k * (a j - a k) * (b j - b k) := by ring
    have hmem0 : 0 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    have hmem1 : 1 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    calc
      w 0 * w 1 * (a 0 - a 1) * (b 0 - b 1)
          ≤ ∑ k ∈ Finset.range M, w 0 * w k * (a 0 - a k) * (b 0 - b k) :=
            Finset.single_le_sum (fun k hk ↦ hnonneg 0 hmem0 k hk) hmem1
      _ ≤ ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
            w j * w k * (a j - a k) * (b j - b k) :=
            Finset.single_le_sum (fun j hj ↦ Finset.sum_nonneg fun k hk ↦ hnonneg j hj k hk) hmem0
  have hlim : Tendsto (fun M : ℕ ↦
      (∑ j ∈ Finset.range M, w j * a j * b j) * (∑ k ∈ Finset.range M, w k) -
        (∑ j ∈ Finset.range M, w j * a j) * (∑ k ∈ Finset.range M, w k * b k))
      atTop
      (nhds ((∑' n, w n * a n * b n) * (∑' n, w n) -
        (∑' n, w n * a n) * (∑' n, w n * b n))) :=
    (hwab_sum.hasSum.tendsto_sum_nat.mul hw_sum.hasSum.tendsto_sum_nat).sub
      (hwa_sum.hasSum.tendsto_sum_nat.mul hwb_sum.hasSum.tendsto_sum_nat)
  have hle := ge_of_tendsto hlim (eventually_atTop.mpr ⟨2, hge⟩)
  linarith

private lemma antitone_succ_inv : Antitone (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) :=
  fun _ _ hij ↦ inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)

private lemma antitone_succ_rpow_neg {c : ℝ} (hc : 0 < c) :
    Antitone (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-c)) := fun _ _ hij ↦ by
  dsimp only
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  exact inv_anti₀ (by positivity)
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hij) hc.le)

private lemma rpow_neg_succ_pos {c : ℝ} (hc : 0 < c) :
    (2 : ℝ) ^ (-c) < (1 : ℝ) ^ (-c) := by
  rw [Real.one_rpow, Real.rpow_neg zero_le_two]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hc)

private lemma prod_sub_pos_step {w a b : ℕ → ℝ} (hw0 : 0 < w 0) (hw1 : 0 < w 1)
    (ha : a 1 < a 0) (hb : b 1 < b 0) : 0 < w 0 * w 1 * (a 0 - a 1) * (b 0 - b 1) :=
  mul_pos (mul_pos (mul_pos hw0 hw1) (sub_pos.mpr ha)) (sub_pos.mpr hb)

private lemma rpow_term_shift (z p q : ℝ) (n : ℕ) :
    (z ^ (n + 1) / (n + 1 : ℝ) ^ p) * (n + 1 : ℝ) ^ (-q) =
      z ^ (n + 1) / (n + 1 : ℝ) ^ (p + q) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [div_eq_mul_inv, ← Real.rpow_neg hn.le, mul_assoc, ← Real.rpow_add hn,
    ← neg_add, Real.rpow_neg hn.le, ← div_eq_mul_inv]

private lemma inv_term_shift (z p : ℝ) (n : ℕ) :
    (z ^ (n + 1) / (n + 1 : ℝ) ^ p) * (n + 1 : ℝ)⁻¹ =
      z ^ (n + 1) / (n + 1 : ℝ) ^ (p + 1) := by
  rw [← Real.rpow_neg_one (n + 1 : ℝ), rpow_term_shift]

/-! ### Generating Function `K_β(α)` and Zeta Values -/

/-- Logarithmic generating function `K_β(α) = log Li_β(e^{-α})` (`Eq. (kalpha)`). -/
noncomputable def generatingFun (β α : ℝ) : ℝ :=
  Real.log (Real.polylog β (Real.exp (-α)))

/-- Definitional formula for `generatingFun`. -/
theorem generatingFun_def (β α : ℝ) :
    generatingFun β α = Real.log (Real.polylog β (Real.exp (-α))) := by
  dsimp only [generatingFun]

/-- For `1 < s`, `(riemannZeta (s : ℂ)).re` is strictly greater than `1`. -/
theorem re_riemannZeta_gt_one {s : ℝ} (hs : 1 < s) :
    1 < (riemannZeta (s : ℂ)).re := by
  rw [← Real.polylog_one_right_eq_re_riemannZeta hs, Real.polylog_def]
  simp only [one_pow]
  have hsum : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ s)) := by
    simpa only [one_pow] using (Real.summable_polylog_term_one_iff s).mpr hs
  have h01 : ∑ n ∈ ({0, 1} : Finset ℕ), (1 : ℝ) / ((n + 1 : ℝ) ^ s) ≤
      ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ s) :=
    hsum.sum_le_tsum _ fun n _ ↦ by positivity
  simp only [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), Nat.cast_zero, zero_add,
    Real.one_rpow, div_one, Nat.cast_one, one_add_one_eq_two] at h01
  have h2pos : 0 < (1 : ℝ) / ((2 : ℝ) ^ s) := by positivity
  linarith

/-- Derivative of `α ↦ Real.polylog β (Real.exp (-α))` at `α > 0`. -/
theorem hasDerivAt_polylog_exp_neg (β : ℝ) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (fun a ↦ Real.polylog β (Real.exp (-a)))
      (-Real.polylog (β - 1) (Real.exp (-α))) α := by
  have hexp_pos : 0 < Real.exp (-α) := Real.exp_pos _
  have hexp_lt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hpoly : HasDerivAt (Real.polylog β)
      (Real.polylog (β - 1) (Real.exp (-α)) / Real.exp (-α)) (Real.exp (-α)) :=
    Real.hasDerivAt_polylog β (by rw [abs_of_pos hexp_pos]; exact hexp_lt) hexp_pos.ne'
  have hexp : HasDerivAt (fun a : ℝ ↦ Real.exp (-a)) (-Real.exp (-α)) α := by
    simpa using (hasDerivAt_id α).neg.exp
  refine (hpoly.comp α hexp).congr_deriv ?_
  field_simp [hexp_pos.ne']

/-- Derivative of `generatingFun β` at `α > 0`: `K_β'(α) = -Li_{β-1}(e^{-α}) / Li_β(e^{-α})`. -/
theorem hasDerivAt_generatingFun_alpha (β : ℝ) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (generatingFun β)
      (-Real.polylog (β - 1) (Real.exp (-α)) / Real.polylog β (Real.exp (-α))) α := by
  have hpos : 0 < Real.polylog β (Real.exp (-α)) :=
    Real.polylog_pos β ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩
  have hfun : generatingFun β = fun a ↦ Real.log (Real.polylog β (Real.exp (-a))) :=
    funext (generatingFun_def β)
  rw [hfun]
  simpa [neg_div] using (hasDerivAt_polylog_exp_neg β hα).log hpos.ne'

/-- For `1 < β`, `generatingFun β α → Real.log (riemannZeta (β : ℂ)).re` as `α → 0⁺`. -/
theorem tendsto_generatingFun_nhdsGT_zero_of_one_lt {β : ℝ} (hβ : 1 < β) :
    Tendsto (generatingFun β) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.log (riemannZeta (β : ℂ)).re)) := by
  have hexp : Tendsto (fun α : ℝ ↦ Real.exp (-α)) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 1 (Set.Iio 1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Tendsto (fun α : ℝ ↦ Real.exp (-α)) (nhds 0) (nhds 1) := by
        simpa [Function.comp_def] using (Real.continuous_exp.comp continuous_neg).tendsto (0 : ℝ)
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hpoly : Tendsto (fun α : ℝ ↦ Real.polylog β (Real.exp (-α)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (riemannZeta (β : ℂ)).re) :=
    (Real.tendsto_polylog_nhdsLT_one_of_one_lt hβ).comp hexp
  have hz_pos : (riemannZeta (β : ℂ)).re ≠ 0 := (zero_lt_one.trans (re_riemannZeta_gt_one hβ)).ne'
  exact ((Real.continuousAt_log hz_pos).tendsto.comp hpoly)

/-! ### Critical Inverse Density `r_c(β)` -/

/-- Critical inverse density `r_c(β) = ζ(β)/ζ(β - 1)` for `β > 2`, totalized to `0` for
`β ≤ 2` (`Eq. (rc)`). -/
noncomputable def critR (β : ℝ) : ℝ :=
  if 2 < β then (riemannZeta (β : ℂ)).re / (riemannZeta ((β - 1 : ℝ) : ℂ)).re else 0

/-- Evaluation of `critR β` for `β > 2`. -/
theorem critR_of_gt_two {β : ℝ} (hβ : 2 < β) :
    critR β = (riemannZeta (β : ℂ)).re / (riemannZeta ((β - 1 : ℝ) : ℂ)).re := by
  simp only [critR, hβ, ↓reduceIte]

/-- Evaluation of `critR β` for `β ≤ 2`. -/
theorem critR_of_le_two {β : ℝ} (hβ : β ≤ 2) : critR β = 0 := by
  simp only [critR, not_lt.mpr hβ, ↓reduceIte]

/-- `critR β` is always nonnegative. -/
theorem critR_nonneg (β : ℝ) : 0 ≤ critR β := by
  by_cases hβ : 2 < β
  · rw [critR_of_gt_two hβ]
    have h1 := (zero_lt_one.trans (re_riemannZeta_gt_one (by linarith : 1 < β))).le
    have h2 := (zero_lt_one.trans (re_riemannZeta_gt_one (by linarith : 1 < β - 1))).le
    exact div_nonneg h1 h2
  · rw [critR_of_le_two (not_lt.mp hβ)]

/-- For `β > 2`, `critR β` is strictly positive. -/
theorem critR_pos {β : ℝ} (hβ : 2 < β) : 0 < critR β := by
  rw [critR_of_gt_two hβ]
  exact div_pos (zero_lt_one.trans (re_riemannZeta_gt_one (by linarith : 1 < β)))
    (zero_lt_one.trans (re_riemannZeta_gt_one (by linarith : 1 < β - 1)))

/-- For every `β : ℝ`, `critR β < 1`. -/
theorem critR_lt_one (β : ℝ) : critR β < 1 := by
  by_cases hβ : 2 < β
  · rw [critR_of_gt_two hβ]
    have hden : 0 < (riemannZeta ((β - 1 : ℝ) : ℂ)).re :=
      zero_lt_one.trans (re_riemannZeta_gt_one (by linarith))
    rw [div_lt_one hden, ← Real.polylog_one_right_eq_re_riemannZeta (by linarith : 1 < β),
      ← Real.polylog_one_right_eq_re_riemannZeta (by linarith : 1 < β - 1),
      Real.polylog_def, Real.polylog_def]
    have hs₁ := (Real.summable_polylog_term_one_iff β).mpr (by linarith)
    have hs₂ := (Real.summable_polylog_term_one_iff (β - 1)).mpr (by linarith)
    refine hs₁.tsum_lt_tsum (i := 1) (fun n ↦ ?_) ?_ hs₂
    · have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
    · have h2 : (2 : ℝ) ^ (β - 1) < (2 : ℝ) ^ β :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      simpa [one_add_one_eq_two] using div_lt_div_of_pos_left zero_lt_one (by positivity) h2
  · rw [critR_of_le_two (not_lt.mp hβ)]
    exact zero_lt_one

/-- `critR` is strictly increasing on `(2, ∞)`. -/
theorem strictMonoOn_critR : StrictMonoOn critR (Set.Ioi 2) := by
  intro β₁ hβ₁ β₂ hβ₂ hβ
  rw [Set.mem_Ioi] at hβ₁ hβ₂
  rw [critR_of_gt_two hβ₁, critR_of_gt_two hβ₂]
  have hd₁ : 0 < (riemannZeta ((β₁ - 1 : ℝ) : ℂ)).re :=
    zero_lt_one.trans (re_riemannZeta_gt_one (by linarith))
  have hd₂ : 0 < (riemannZeta ((β₂ - 1 : ℝ) : ℂ)).re :=
    zero_lt_one.trans (re_riemannZeta_gt_one (by linarith))
  rw [div_lt_div_iff₀ hd₁ hd₂,
    ← Real.polylog_one_right_eq_re_riemannZeta (by linarith : 1 < β₁),
    ← Real.polylog_one_right_eq_re_riemannZeta (by linarith : 1 < β₁ - 1),
    ← Real.polylog_one_right_eq_re_riemannZeta (by linarith : 1 < β₂),
    ← Real.polylog_one_right_eq_re_riemannZeta (by linarith : 1 < β₂ - 1)]
  let w : ℕ → ℝ := fun n ↦ (1 : ℝ) ^ (n + 1) / (n + 1 : ℝ) ^ (β₁ - 1)
  let a : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  let b : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) ^ (-(β₂ - β₁))
  have hwa_eq : ∀ n, w n * a n = (1 : ℝ) ^ (n + 1) / (n + 1 : ℝ) ^ β₁ := fun n ↦ by
    dsimp only [w, a]; rw [inv_term_shift, show β₁ - 1 + 1 = β₁ by ring]
  have hwb_eq : ∀ n, w n * b n = (1 : ℝ) ^ (n + 1) / (n + 1 : ℝ) ^ (β₂ - 1) := fun n ↦ by
    dsimp only [w, b]; rw [rpow_term_shift, show β₁ - 1 + (β₂ - β₁) = β₂ - 1 by ring]
  have hwab_eq : ∀ n, w n * a n * b n = (1 : ℝ) ^ (n + 1) / (n + 1 : ℝ) ^ β₂ := fun n ↦ by
    rw [hwa_eq]; dsimp only [b]; rw [rpow_term_shift, show β₁ + (β₂ - β₁) = β₂ by ring]
  have hpos := prod_sub_pos_step (w := w) (a := a) (b := b)
    (by dsimp only [w]; positivity) (by dsimp only [w]; positivity)
    (by norm_num [a]) (by
      dsimp only [b]
      simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_add_one_eq_two]
      exact rpow_neg_succ_pos (sub_pos.mpr hβ))
  have hcheb := tsum_chebyshev_pos (fun n ↦ by positivity)
    antitone_succ_inv (antitone_succ_rpow_neg (sub_pos.mpr hβ))
    ((Real.summable_polylog_term_one_iff (β₁ - 1)).mpr (by linarith))
    (((Real.summable_polylog_term_one_iff β₁).mpr (by linarith)).congr fun n ↦ (hwa_eq n).symm)
    (((Real.summable_polylog_term_one_iff (β₂ - 1)).mpr (by linarith)).congr fun n ↦
      (hwb_eq n).symm)
    (((Real.summable_polylog_term_one_iff β₂).mpr (by linarith)).congr fun n ↦ (hwab_eq n).symm)
    hpos
  have e_w : Real.polylog (β₁ - 1) 1 = ∑' n, w n := Real.polylog_def _ _
  have e_wa : Real.polylog β₁ 1 = ∑' n, w n * a n :=
    (Real.polylog_def _ _).trans (tsum_congr fun n ↦ (hwa_eq n).symm)
  have e_wb : Real.polylog (β₂ - 1) 1 = ∑' n, w n * b n :=
    (Real.polylog_def _ _).trans (tsum_congr fun n ↦ (hwb_eq n).symm)
  have e_wab : Real.polylog β₂ 1 = ∑' n, w n * a n * b n :=
    (Real.polylog_def _ _).trans (tsum_congr fun n ↦ (hwab_eq n).symm)
  rw [e_w, e_wa, e_wb, e_wab]
  linarith

private lemma summable_log_div_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ ↦ Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ s) := by
  let eps : ℝ := (s - 1) / 2
  have heps : 0 < eps := by dsimp only [eps]; linarith
  have hp : Summable (fun n : ℕ ↦ eps⁻¹ * ((1 : ℝ) / (n + 1 : ℝ) ^ ((s + 1) / 2))) :=
    (((Real.summable_polylog_term_one_iff ((s + 1) / 2)).mpr (by linarith)).congr
      (fun n ↦ by simp)).mul_left eps⁻¹
  refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg (Real.log_nonneg (by linarith))
    (by positivity)) (fun n ↦ ?_) hp
  have hn : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith
  have hlog : Real.log (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ eps / eps := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ eps)
    rw [Real.log_rpow (by positivity)] at h
    exact (le_div_iff₀ heps).mpr (by linarith)
  have hn0 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hpow : (n + 1 : ℝ) ^ eps * ((n + 1 : ℝ) ^ s)⁻¹ = ((n + 1 : ℝ) ^ ((s + 1) / 2))⁻¹ := by
    rw [← Real.rpow_neg hn0.le, ← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]
    congr 1; dsimp only [eps]; ring
  calc
    Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ s
        ≤ ((n + 1 : ℝ) ^ eps / eps) / (n + 1 : ℝ) ^ s :=
          div_le_div_of_nonneg_right hlog (by positivity)
    _ = eps⁻¹ * ((1 : ℝ) / (n + 1 : ℝ) ^ ((s + 1) / 2)) := by
          rw [div_eq_mul_inv _ ((n + 1 : ℝ) ^ s), div_eq_mul_inv _ eps,
            mul_right_comm _ eps⁻¹, hpow, ← one_div, mul_comm]

/-- Real derivative of `(riemannZeta (s : ℂ)).re` for `1 < s`. -/
theorem hasDerivAt_re_riemannZeta {s : ℝ} (hs : 1 < s) :
    HasDerivAt (fun b : ℝ ↦ (riemannZeta (b : ℂ)).re)
      (-∑' n : ℕ, Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ s) s := by
  let a : ℝ := (s + 1) / 2
  have has : a < s := by dsimp only [a]; linarith
  let u : ℕ → ℝ := fun n ↦ Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ a
  have hu : Summable u := summable_log_div_rpow (by dsimp only [a]; linarith)
  have htsum : HasDerivAt (fun b : ℝ ↦ ∑' n : ℕ, (1 : ℝ) / (n + 1 : ℝ) ^ b)
      (∑' n : ℕ, -Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ s) s := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) (b : ℝ) ↦ (1 : ℝ) / (n + 1 : ℝ) ^ b)
      (g' := fun (n : ℕ) (b : ℝ) ↦ -Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ b)
      hu isOpen_Ioi (isPreconnected_Ioi : IsPreconnected (Set.Ioi a))
      (fun n b _ ↦ ?_) (fun n b hb ↦ ?_) (Set.mem_Ioi.mpr has)
      (((Real.summable_polylog_term_one_iff s).mpr hs).congr fun n ↦ by rw [one_pow])
      (Set.mem_Ioi.mpr has)
    · have hd : HasDerivAt (fun b : ℝ ↦ (n + 1 : ℝ) ^ (-b))
          (Real.log (n + 1 : ℝ) * (-1) * (n + 1 : ℝ) ^ (-b)) b :=
        ((hasDerivAt_id b).neg).const_rpow (by positivity : (0 : ℝ) < n + 1)
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
      · dsimp only; rw [Real.rpow_neg (by positivity), one_div]
      · rw [Real.rpow_neg (by positivity)]; ring
    · rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith)),
        abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (Set.mem_Ioi.mp hb).le)
  have heq : (fun b : ℝ ↦ ∑' n : ℕ, (1 : ℝ) / (n + 1 : ℝ) ^ b) =ᶠ[nhds s]
      (fun b : ℝ ↦ (riemannZeta (b : ℂ)).re) := by
    filter_upwards [eventually_gt_nhds hs] with b hb
    rw [← Real.polylog_one_right_eq_re_riemannZeta hb, Real.polylog_def]
    exact tsum_congr fun n ↦ by simp
  simp_rw [neg_div] at htsum
  rw [tsum_neg] at htsum
  exact htsum.congr_of_eventuallyEq heq.symm

/-- `critR` is differentiable on `(2, ∞)` with quotient-rule derivative. -/
theorem hasDerivAt_critR {β : ℝ} (hβ : 2 < β) :
    HasDerivAt critR
      (((-∑' n : ℕ, Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ β) *
          (riemannZeta ((β - 1 : ℝ) : ℂ)).re -
        (riemannZeta (β : ℂ)).re *
          (-∑' n : ℕ, Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ (β - 1))) /
        ((riemannZeta ((β - 1 : ℝ) : ℂ)).re) ^ 2) β := by
  have h1 := hasDerivAt_re_riemannZeta (by linarith : 1 < β)
  have h2 := (hasDerivAt_re_riemannZeta (by linarith : 1 < β - 1)).comp β
    ((hasDerivAt_id β).sub_const 1)
  have h2' : HasDerivAt (fun b : ℝ ↦ (riemannZeta ((b - 1 : ℝ) : ℂ)).re)
      (-∑' n : ℕ, Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ (β - 1)) β := by
    simpa [Function.comp_def] using h2
  have hden : (riemannZeta ((β - 1 : ℝ) : ℂ)).re ≠ 0 :=
    (zero_lt_one.trans (re_riemannZeta_gt_one (by linarith))).ne'
  refine (h1.div h2' hden).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hβ] with b hb
  exact critR_of_gt_two hb

/-- `0 < deriv critR β` for every `β > 2`. -/
theorem deriv_critR_pos {β : ℝ} (hβ : 2 < β) : 0 < deriv critR β := by
  rw [(hasDerivAt_critR hβ).deriv]
  refine div_pos ?_ (sq_pos_of_ne_zero (zero_lt_one.trans (re_riemannZeta_gt_one
    (by linarith))).ne')
  let w : ℕ → ℝ := fun n ↦ (1 : ℝ) ^ (n + 1) / (n + 1 : ℝ) ^ (β - 1)
  let a : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  let b : ℕ → ℝ := fun n ↦ -Real.log (n + 1 : ℝ)
  have hwa_eq : ∀ n, w n * a n = (1 : ℝ) ^ (n + 1) / (n + 1 : ℝ) ^ β := fun n ↦ by
    dsimp only [w, a]; rw [inv_term_shift, show β - 1 + 1 = β by ring]
  have hwb_eq : ∀ n, w n * b n = -(Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ (β - 1)) := fun n ↦ by
    dsimp only [w, b]; simp [one_pow]; ring
  have hwab_eq : ∀ n, w n * a n * b n = -(Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ β) := fun n ↦ by
    rw [hwa_eq]; dsimp only [b]; simp [one_pow]; ring
  have hb_anti : Antitone b := fun i j hij ↦
    neg_le_neg (Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ hij))
  have hpos := prod_sub_pos_step (w := w) (a := a) (b := b)
    (by dsimp only [w]; positivity) (by dsimp only [w]; positivity) (by norm_num [a])
    (by dsimp only [b]; norm_num; exact Real.log_pos one_lt_two)
  have hcheb := tsum_chebyshev_pos (fun n ↦ by positivity) antitone_succ_inv hb_anti
    ((Real.summable_polylog_term_one_iff (β - 1)).mpr (by linarith))
    (((Real.summable_polylog_term_one_iff β).mpr (by linarith)).congr fun n ↦ (hwa_eq n).symm)
    ((summable_log_div_rpow (by linarith : 1 < β - 1)).neg.congr fun n ↦ (hwb_eq n).symm)
    ((summable_log_div_rpow (by linarith : 1 < β)).neg.congr fun n ↦ (hwab_eq n).symm)
    hpos
  have e_w : (riemannZeta ((β - 1 : ℝ) : ℂ)).re = ∑' n, w n := by
    rw [← Real.polylog_one_right_eq_re_riemannZeta (by linarith : 1 < β - 1), Real.polylog_def]
  have e_wa : (riemannZeta (β : ℂ)).re = ∑' n, w n * a n := by
    rw [← Real.polylog_one_right_eq_re_riemannZeta (by linarith : 1 < β), Real.polylog_def]
    exact tsum_congr fun n ↦ (hwa_eq n).symm
  have e_wb : (-∑' n : ℕ, Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ (β - 1)) = ∑' n, w n * b n := by
    rw [← tsum_neg]; exact tsum_congr fun n ↦ (hwb_eq n).symm
  have e_wab : (-∑' n : ℕ, Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ^ β) = ∑' n, w n * a n * b n := by
    rw [← tsum_neg]; exact tsum_congr fun n ↦ (hwab_eq n).symm
  rw [e_w, e_wa, e_wb, e_wab]
  linarith

/-- Continuity of `critR` on `(2, ∞)`. -/
theorem continuousOn_critR : ContinuousOn critR (Set.Ioi 2) :=
  fun _ hβ ↦ (hasDerivAt_critR (Set.mem_Ioi.mp hβ)).continuousAt.continuousWithinAt

/-! ### Inverse-Density Map `r(β, α)` -/

/-- Inverse-density map `rMap β α = Li_β(e^{-α}) / Li_{β-1}(e^{-α}) = -1 / K_β'(α)`
(`Eq. (pr1)`). -/
noncomputable def rMap (β α : ℝ) : ℝ :=
  Real.polylog β (Real.exp (-α)) / Real.polylog (β - 1) (Real.exp (-α))

/-- Definitional formula for `rMap`. -/
theorem rMap_def (β α : ℝ) :
    rMap β α = Real.polylog β (Real.exp (-α)) / Real.polylog (β - 1) (Real.exp (-α)) := by
  dsimp only [rMap]

/-- `rMap β α` is strictly positive for every `β : ℝ` and `α > 0`. -/
theorem rMap_pos (β : ℝ) {α : ℝ} (hα : 0 < α) : 0 < rMap β α := by
  have hz : Real.exp (-α) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩
  exact div_pos (Real.polylog_pos β hz) (Real.polylog_pos (β - 1) hz)

/-- `rMap β α < 1` for every `β : ℝ` and `α > 0`. -/
theorem rMap_lt_one (β : ℝ) {α : ℝ} (hα : 0 < α) : rMap β α < 1 := by
  have hz : Real.exp (-α) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩
  rw [rMap_def, div_lt_one (Real.polylog_pos (β - 1) hz)]
  exact Real.strictAnti_polylog_left hz (by linarith)

/-- `rMap β α = -(deriv (generatingFun β) α)⁻¹` for `α > 0` (`Eq. (pr1)`). -/
theorem rMap_eq_neg_inv_deriv_generatingFun (β : ℝ) {α : ℝ} (hα : 0 < α) :
    rMap β α = -(deriv (generatingFun β) α)⁻¹ := by
  rw [(hasDerivAt_generatingFun_alpha β hα).deriv, rMap_def, neg_div, inv_neg, neg_neg, inv_div]

/-- For fixed `β : ℝ`, `rMap β` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_rMap_alpha (β : ℝ) : StrictMonoOn (rMap β) (Set.Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ hα
  rw [Set.mem_Ioi] at hα₁ hα₂
  let z₁ : ℝ := Real.exp (-α₁)
  let z₂ : ℝ := Real.exp (-α₂)
  have hz₁ : z₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα₁)⟩
  have hz₂ : z₂ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα₂)⟩
  have hq : z₂ / z₁ < 1 := (div_lt_one hz₁.1).mpr (Real.exp_lt_exp.mpr (neg_lt_neg hα))
  have hden₁ : 0 < Real.polylog (β - 1) z₁ := Real.polylog_pos _ hz₁
  have hden₂ : 0 < Real.polylog (β - 1) z₂ := Real.polylog_pos _ hz₂
  rw [rMap_def, rMap_def, div_lt_div_iff₀ hden₁ hden₂]
  let w : ℕ → ℝ := fun n ↦ z₁ ^ (n + 1) / ((n + 1 : ℝ) ^ (β - 1))
  let a : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  let b : ℕ → ℝ := fun n ↦ (z₂ / z₁) ^ (n + 1)
  have hwa_eq : ∀ n, w n * a n = z₁ ^ (n + 1) / (n + 1 : ℝ) ^ β := fun n ↦ by
    dsimp only [w, a]; rw [inv_term_shift, show β - 1 + 1 = β by ring]
  have hwb_eq : ∀ n, w n * b n = z₂ ^ (n + 1) / (n + 1 : ℝ) ^ (β - 1) := fun n ↦ by
    dsimp only [w, b]; rw [div_mul_eq_mul_div, ← mul_pow, mul_div_cancel₀ _ hz₁.1.ne']
  have hwab_eq : ∀ n, w n * a n * b n = z₂ ^ (n + 1) / (n + 1 : ℝ) ^ β := fun n ↦ by
    rw [hwa_eq]; dsimp only [b]; rw [div_mul_eq_mul_div, ← mul_pow, mul_div_cancel₀ _ hz₁.1.ne']
  have hb_anti : Antitone b := fun i j hij ↦
    pow_le_pow_of_le_one (div_nonneg hz₂.1.le hz₁.1.le) hq.le (Nat.succ_le_succ hij)
  have hb01 : b 1 < b 0 := by
    dsimp only [b]; simp only [zero_add, pow_one, one_add_one_eq_two, sq]
    nlinarith [div_pos hz₂.1 hz₁.1, hq]
  have hpos := prod_sub_pos_step (w := w) (a := a) (b := b)
    (by dsimp only [w]; positivity) (by dsimp only [w]; positivity) (by norm_num [a]) hb01
  have hcheb := tsum_chebyshev_pos (fun n ↦ by positivity) antitone_succ_inv hb_anti
    (Real.summable_polylog_term (β - 1) (by rw [abs_of_pos hz₁.1]; exact hz₁.2))
    ((Real.summable_polylog_term β (by rw [abs_of_pos hz₁.1]; exact hz₁.2)).congr
      fun n ↦ (hwa_eq n).symm)
    ((Real.summable_polylog_term (β - 1) (by rw [abs_of_pos hz₂.1]; exact hz₂.2)).congr
      fun n ↦ (hwb_eq n).symm)
    ((Real.summable_polylog_term β (by rw [abs_of_pos hz₂.1]; exact hz₂.2)).congr
      fun n ↦ (hwab_eq n).symm)
    hpos
  have e_w : Real.polylog (β - 1) (Real.exp (-α₁)) = ∑' n, w n := Real.polylog_def _ _
  have e_wa : Real.polylog β (Real.exp (-α₁)) = ∑' n, w n * a n :=
    (Real.polylog_def _ _).trans (tsum_congr fun n ↦ (hwa_eq n).symm)
  have e_wb : Real.polylog (β - 1) (Real.exp (-α₂)) = ∑' n, w n * b n :=
    (Real.polylog_def _ _).trans (tsum_congr fun n ↦ (hwb_eq n).symm)
  have e_wab : Real.polylog β (Real.exp (-α₂)) = ∑' n, w n * a n * b n :=
    (Real.polylog_def _ _).trans (tsum_congr fun n ↦ (hwab_eq n).symm)
  rw [e_w, e_wa, e_wb, e_wab]
  linarith

/-- For fixed `α > 0`, `β ↦ rMap β α` is strictly increasing on `ℝ`. -/
theorem strictMono_rMap_beta {α : ℝ} (hα : 0 < α) :
    StrictMono (fun β ↦ rMap β α) := by
  intro β₁ β₂ hβ
  dsimp only
  let z : ℝ := Real.exp (-α)
  have hz : z ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩
  have hden₁ : 0 < Real.polylog (β₁ - 1) z := Real.polylog_pos _ hz
  have hden₂ : 0 < Real.polylog (β₂ - 1) z := Real.polylog_pos _ hz
  rw [rMap_def, rMap_def, div_lt_div_iff₀ hden₁ hden₂]
  let w : ℕ → ℝ := fun n ↦ z ^ (n + 1) / ((n + 1 : ℝ) ^ (β₁ - 1))
  let a : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  let b : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) ^ (-(β₂ - β₁))
  have hwa_eq : ∀ n, w n * a n = z ^ (n + 1) / (n + 1 : ℝ) ^ β₁ := fun n ↦ by
    dsimp only [w, a]; rw [inv_term_shift, show β₁ - 1 + 1 = β₁ by ring]
  have hwb_eq : ∀ n, w n * b n = z ^ (n + 1) / (n + 1 : ℝ) ^ (β₂ - 1) := fun n ↦ by
    dsimp only [w, b]; rw [rpow_term_shift, show β₁ - 1 + (β₂ - β₁) = β₂ - 1 by ring]
  have hwab_eq : ∀ n, w n * a n * b n = z ^ (n + 1) / (n + 1 : ℝ) ^ β₂ := fun n ↦ by
    rw [hwa_eq]; dsimp only [b]; rw [rpow_term_shift, show β₁ + (β₂ - β₁) = β₂ by ring]
  have hpos := prod_sub_pos_step (w := w) (a := a) (b := b)
    (by dsimp only [w]; positivity) (by dsimp only [w]; positivity)
    (by norm_num [a]) (by
      dsimp only [b]
      simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_add_one_eq_two]
      exact rpow_neg_succ_pos (sub_pos.mpr hβ))
  have hcheb := tsum_chebyshev_pos (fun n ↦ by positivity)
    antitone_succ_inv (antitone_succ_rpow_neg (sub_pos.mpr hβ))
    (Real.summable_polylog_term (β₁ - 1) (by rw [abs_of_pos hz.1]; exact hz.2))
    ((Real.summable_polylog_term β₁ (by rw [abs_of_pos hz.1]; exact hz.2)).congr
      fun n ↦ (hwa_eq n).symm)
    ((Real.summable_polylog_term (β₂ - 1) (by rw [abs_of_pos hz.1]; exact hz.2)).congr
      fun n ↦ (hwb_eq n).symm)
    ((Real.summable_polylog_term β₂ (by rw [abs_of_pos hz.1]; exact hz.2)).congr
      fun n ↦ (hwab_eq n).symm)
    hpos
  have e_w : Real.polylog (β₁ - 1) (Real.exp (-α)) = ∑' n, w n := Real.polylog_def _ _
  have e_wa : Real.polylog β₁ (Real.exp (-α)) = ∑' n, w n * a n :=
    (Real.polylog_def _ _).trans (tsum_congr fun n ↦ (hwa_eq n).symm)
  have e_wb : Real.polylog (β₂ - 1) (Real.exp (-α)) = ∑' n, w n * b n :=
    (Real.polylog_def _ _).trans (tsum_congr fun n ↦ (hwb_eq n).symm)
  have e_wab : Real.polylog β₂ (Real.exp (-α)) = ∑' n, w n * a n * b n :=
    (Real.polylog_def _ _).trans (tsum_congr fun n ↦ (hwab_eq n).symm)
  rw [e_w, e_wa, e_wb, e_wab]
  linarith

/-- Derivative of `rMap β` with respect to `α > 0`:
`∂_α r(β, α) = (Li_β(e^{-α}) Li_{β-2}(e^{-α}) - Li_{β-1}(e^{-α})^2) / Li_{β-1}(e^{-α})^2`. -/
theorem hasDerivAt_rMap_alpha (β : ℝ) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (rMap β)
      ((Real.polylog β (Real.exp (-α)) * Real.polylog (β - 2) (Real.exp (-α)) -
          Real.polylog (β - 1) (Real.exp (-α)) ^ 2) /
        Real.polylog (β - 1) (Real.exp (-α)) ^ 2) α := by
  have hz : Real.exp (-α) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩
  have h1 := hasDerivAt_polylog_exp_neg β hα
  have h2 := hasDerivAt_polylog_exp_neg (β - 1) hα
  have hne : Real.polylog (β - 1) (Real.exp (-α)) ≠ 0 := (Real.polylog_pos (β - 1) hz).ne'
  refine (h1.div h2 hne).congr_deriv ?_
  rw [show β - 1 - 1 = β - 2 by ring]
  ring

/-- `0 < deriv (rMap β) α` for all `β : ℝ` and `α > 0`. -/
theorem deriv_rMap_alpha_pos (β : ℝ) {α : ℝ} (hα : 0 < α) : 0 < deriv (rMap β) α := by
  rw [(hasDerivAt_rMap_alpha β hα).deriv]
  have hz : Real.exp (-α) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩
  refine div_pos ?_ (sq_pos_of_ne_zero (Real.polylog_pos (β - 1) hz).ne')
  let z : ℝ := Real.exp (-α)
  let w : ℕ → ℝ := fun n ↦ z ^ (n + 1) / ((n + 1 : ℝ) ^ (β - 2))
  let a : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  have hwa_eq : ∀ n, w n * a n = z ^ (n + 1) / (n + 1 : ℝ) ^ (β - 1) := fun n ↦ by
    dsimp only [w, a]; rw [inv_term_shift, show β - 2 + 1 = β - 1 by ring]
  have hwaa_eq : ∀ n, w n * a n * a n = z ^ (n + 1) / (n + 1 : ℝ) ^ β := fun n ↦ by
    rw [hwa_eq]; dsimp only [a]; rw [inv_term_shift, show β - 1 + 1 = β by ring]
  have hpos := prod_sub_pos_step (w := w) (a := a) (b := a)
    (by dsimp only [w]; positivity) (by dsimp only [w]; positivity)
    (by norm_num [a]) (by norm_num [a])
  have hcheb := tsum_chebyshev_pos (fun n ↦ by positivity)
    antitone_succ_inv antitone_succ_inv
    (Real.summable_polylog_term (β - 2) (by rw [abs_of_pos hz.1]; exact hz.2))
    ((Real.summable_polylog_term (β - 1) (by rw [abs_of_pos hz.1]; exact hz.2)).congr
      fun n ↦ (hwa_eq n).symm)
    ((Real.summable_polylog_term (β - 1) (by rw [abs_of_pos hz.1]; exact hz.2)).congr
      fun n ↦ (hwa_eq n).symm)
    ((Real.summable_polylog_term β (by rw [abs_of_pos hz.1]; exact hz.2)).congr
      fun n ↦ (hwaa_eq n).symm)
    hpos
  have e_w : Real.polylog (β - 2) (Real.exp (-α)) = ∑' n, w n := Real.polylog_def _ _
  have e_wa : Real.polylog (β - 1) (Real.exp (-α)) = ∑' n, w n * a n :=
    (Real.polylog_def _ _).trans (tsum_congr fun n ↦ (hwa_eq n).symm)
  have e_waa : Real.polylog β (Real.exp (-α)) = ∑' n, w n * a n * a n :=
    (Real.polylog_def _ _).trans (tsum_congr fun n ↦ (hwaa_eq n).symm)
  rw [e_w, e_wa, e_waa]
  linarith

/-- As `α → ∞`, `rMap β α → 1` for every `β : ℝ`. -/
theorem tendsto_rMap_atTop (β : ℝ) : Tendsto (rMap β) atTop (nhds 1) := by
  have hexp0 : Tendsto (fun α : ℝ ↦ Real.exp (-α)) atTop (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Real.tendsto_exp_neg_atTop_nhds_zero) (Eventually.of_forall fun α ↦ (Real.exp_pos _).ne')
  have hnum := (Real.tendsto_polylog_div_self_nhdsNE_zero β).comp hexp0
  have hden := (Real.tendsto_polylog_div_self_nhdsNE_zero (β - 1)).comp hexp0
  have hq : Tendsto (fun α : ℝ ↦ (Real.polylog β (Real.exp (-α)) / Real.exp (-α)) /
      (Real.polylog (β - 1) (Real.exp (-α)) / Real.exp (-α))) atTop (nhds (1 / 1)) :=
    hnum.div hden one_ne_zero
  rw [div_one] at hq
  refine hq.congr fun α ↦ ?_
  rw [rMap_def, div_div_div_cancel_right₀ (Real.exp_pos _).ne']

/-- As `α → 0⁺`, `rMap β α → critR β` for every `β : ℝ`. -/
theorem tendsto_rMap_nhdsGT_zero (β : ℝ) :
    Tendsto (rMap β) (nhdsWithin 0 (Set.Ioi 0)) (nhds (critR β)) := by
  have hexp : Tendsto (fun α : ℝ ↦ Real.exp (-α)) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 1 (Set.Iio 1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Tendsto (fun α : ℝ ↦ Real.exp (-α)) (nhds 0) (nhds 1) := by
        simpa [Function.comp_def] using (Real.continuous_exp.comp continuous_neg).tendsto (0 : ℝ)
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  by_cases hgt : 2 < β
  · rw [critR_of_gt_two hgt]
    have hnum := (Real.tendsto_polylog_nhdsLT_one_of_one_lt (by linarith : 1 < β)).comp hexp
    have hden := (Real.tendsto_polylog_nhdsLT_one_of_one_lt (by linarith : 1 < β - 1)).comp hexp
    have hdne : (riemannZeta ((β - 1 : ℝ) : ℂ)).re ≠ 0 :=
      (zero_lt_one.trans (re_riemannZeta_gt_one (by linarith))).ne'
    exact hnum.div hden hdne
  rw [critR_of_le_two (not_lt.mp hgt)]
  by_cases h1 : 1 < β
  · have hnum := (Real.tendsto_polylog_nhdsLT_one_of_one_lt h1).comp hexp
    have hden := (Real.tendsto_polylog_nhdsLT_one_of_le_one (by linarith : β - 1 ≤ 1)).comp hexp
    exact hnum.div_atTop hden
  have hle1 : β ≤ 1 := not_lt.mp h1
  by_cases heq1 : β = 1
  · subst heq1
    have hu : Tendsto (fun α : ℝ ↦ 1 - Real.exp (-α)) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Tendsto (fun α : ℝ ↦ 1 - Real.exp (-α)) (nhds 0) (nhds 0) := by
          simpa using (by fun_prop : Continuous fun α : ℝ ↦ 1 - Real.exp (-α)).tendsto (0 : ℝ)
        exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
        exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))
    have hmul : Tendsto (fun u : ℝ ↦ -(u * Real.log u)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc := Real.continuous_mul_log.fun_neg.continuousAt.tendsto (x := (0 : ℝ))
      simpa using hc.mono_left nhdsWithin_le_nhds
    have hnum_lim : Tendsto (fun α : ℝ ↦ -(1 - Real.exp (-α)) * Real.log (1 - Real.exp (-α)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      (hmul.comp hu).congr fun α ↦ by dsimp [Function.comp_def]; ring
    have hexp1 : Tendsto (fun α : ℝ ↦ Real.exp (-α)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hc : Tendsto (fun α : ℝ ↦ Real.exp (-α)) (nhds 0) (nhds 1) := by
        simpa [Function.comp_def] using (Real.continuous_exp.comp continuous_neg).tendsto (0 : ℝ)
      exact hc.mono_left nhdsWithin_le_nhds
    have hdiv := hnum_lim.div hexp1 one_ne_zero
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have hzabs : |Real.exp (-α)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
    dsimp only [Pi.div_apply]
    rw [rMap_def, show (1 : ℝ) - 1 = 0 by ring, Real.polylog_one_eq hzabs,
      Real.polylog_zero_weight_eq hzabs]
    have hne : 1 - Real.exp (-α) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))).ne'
    field_simp [hne, (Real.exp_pos _).ne']
  have hlt1 : β < 1 := lt_of_le_of_ne hle1 heq1
  have heq_n := (Real.isEquivalent_polylog_nhdsLT_one hlt1).comp_tendsto hexp
  have heq_d := (Real.isEquivalent_polylog_nhdsLT_one (by linarith : β - 1 < 1)).comp_tendsto hexp
  have hdiv_eq : (fun α : ℝ ↦ Real.polylog β (Real.exp (-α)) /
      Real.polylog (β - 1) (Real.exp (-α))) ~[nhdsWithin 0 (Set.Ioi 0)]
      (fun α : ℝ ↦ (Real.Gamma (1 - β) * (-Real.log (Real.exp (-α))) ^ (β - 1)) /
        (Real.Gamma (1 - (β - 1)) * (-Real.log (Real.exp (-α))) ^ (β - 1 - 1))) :=
    heq_n.div heq_d
  have hsimp : (fun α : ℝ ↦ (Real.Gamma (1 - β) * (-Real.log (Real.exp (-α))) ^ (β - 1)) /
      (Real.Gamma (1 - (β - 1)) * (-Real.log (Real.exp (-α))) ^ (β - 1 - 1))) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)] (fun α : ℝ ↦ α / (1 - β)) := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [Real.log_exp, neg_neg]
    have hgam : Real.Gamma (1 - (β - 1)) = (1 - β) * Real.Gamma (1 - β) := by
      rw [show 1 - (β - 1) = (1 - β) + 1 by ring]
      exact Real.Gamma_add_one (sub_ne_zero.mpr hlt1.ne')
    have hgne : Real.Gamma (1 - β) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hlt1)).ne'
    have hpow : α ^ (β - 1) = α ^ (β - 1 - 1) * α := by
      rw [← Real.rpow_add_one hα.ne']; congr 1; ring
    rw [hgam, hpow]
    have hne : α ^ (β - 1 - 1) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
    have h1bne : 1 - β ≠ 0 := (sub_pos.mpr hlt1).ne'
    field_simp [hgne, hne, h1bne]
  have heq_lin := hdiv_eq.trans hsimp.isEquivalent
  have hlin_lim : Tendsto (fun α : ℝ ↦ α / (1 - β)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Tendsto (fun α : ℝ ↦ α / (1 - β)) (nhds 0) (nhds 0) := by
      simpa using (continuous_id.div_const (1 - β)).tendsto (0 : ℝ)
    exact hc.mono_left nhdsWithin_le_nhds
  exact (heq_lin.isBigO.trans_tendsto hlin_lim).congr (fun α ↦ (rMap_def β α).symm)

/-- For every `β : ℝ`, `rMap β` maps `Set.Ioi 0` bijectively onto `Set.Ioo (critR β) 1`. -/
theorem image_rMap_Ioi (β : ℝ) : rMap β '' Set.Ioi 0 = Set.Ioo (critR β) 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨α, hα, rfl⟩
    have hgt : critR β < rMap β α := by
      have hle : critR β ≤ rMap β (α / 2) := by
        refine le_of_tendsto (tendsto_rMap_nhdsGT_zero β) ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos hα)] with t ht
        exact (strictMonoOn_rMap_alpha β).monotoneOn ht.1 (half_pos hα) ht.2.le
      have hhalf : α / 2 < α := half_lt_self hα
      exact hle.trans_lt (strictMonoOn_rMap_alpha β (half_pos hα) hα hhalf)
    exact ⟨hgt, rMap_lt_one β hα⟩
  · intro r hr
    have hcont : ContinuousOn (rMap β) (Set.Ioi 0) :=
      fun _ hα ↦ (hasDerivAt_rMap_alpha β hα).continuousAt.continuousWithinAt
    have hmem1 : ∀ᶠ α in nhdsWithin 0 (Set.Ioi 0), α ∈ Set.Ioi 0 ∧ rMap β α < r :=
      Filter.inter_mem self_mem_nhdsWithin
        ((tendsto_rMap_nhdsGT_zero β).eventually (Iio_mem_nhds hr.1))
    have hmem2 : ∀ᶠ α in atTop, α ∈ Set.Ioi 0 ∧ r < rMap β α :=
      Filter.inter_mem (Ioi_mem_atTop 0) ((tendsto_rMap_atTop β).eventually (Ioi_mem_nhds hr.2))
    obtain ⟨a, ha0, har⟩ := hmem1.exists
    obtain ⟨b, hb0, hrb⟩ := hmem2.exists
    have hab : a ≤ b := by
      by_contra hlt
      push Not at hlt
      have := (strictMonoOn_rMap_alpha β).lt_iff_lt hb0 ha0 |>.mpr hlt
      linarith
    have hivt := intermediate_value_Ioo hab (hcont.mono fun x hx ↦ lt_of_lt_of_le ha0 hx.1)
    obtain ⟨α, hα_mem, hα_eq⟩ := hivt ⟨har, hrb⟩
    exact ⟨α, ha0.trans hα_mem.1, hα_eq⟩

end Papers.arxiv_2307_14472
