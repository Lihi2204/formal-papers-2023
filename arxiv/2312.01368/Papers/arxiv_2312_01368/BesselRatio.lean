module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "HWI
   inequalities in discrete spaces via couplings", arXiv:2312.01368,
   https://arxiv.org/abs/2312.01368, DOI: https://doi.org/10.1214/24-ecp595. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.BesselI
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.Defs

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Turan
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Modified Bessel Function Ratio Bounds

This module formalizes Amos's lower bound on the modified Bessel function ratio
`I_{ν + 1}(t) / I_ν(t)` and the telescoped logarithmic ratio bound `\eqref{bnd_ratio_bessel}`
from Section 4.1 of Courtade–Fathi (`arXiv:2312.01368`).

## Main declarations

* `Papers.arxiv_2312_01368.sqrt_one_add_div_sq_sub_div_lt_besselI_div`,
  `Papers.arxiv_2312_01368.sqrt_one_add_div_sq_sub_div_le_besselI_div`,
  `Papers.arxiv_2312_01368.sqrt_one_add_div_sq_sub_div_le_besselI_natCast_div`: Amos's lower
  bound on the modified Bessel ratio `I_{ν + 1}(t) / I_ν(t)`.
* `Papers.arxiv_2312_01368.besselAuxC`, `Papers.arxiv_2312_01368.besselStepAux`,
  `Papers.arxiv_2312_01368.besselStepAux_nonneg`,
  `Papers.arxiv_2312_01368.neg_add_one_div_le_log_besselI_div`,
  `Papers.arxiv_2312_01368.sub_besselAuxC_le_log_besselI_div`: auxiliary step function,
  monotonicity and limit calculus, and one-step logarithmic Bessel ratio lower bound.
* `Papers.arxiv_2312_01368.besselI_log_ratio_ge`,
  `Papers.arxiv_2312_01368.besselRatioDefect`,
  `Papers.arxiv_2312_01368.besselRatioDefect_sub_left`,
  `Papers.arxiv_2312_01368.besselRatioDefect_nonpos`,
  `Papers.arxiv_2312_01368.besselRatioDefect_nonneg`: telescoped logarithmic Bessel ratio bound
  and odd-symmetry defect analysis around `d / 2`.

## Source correspondence

* `main.tex` (`\label{cor_bessel}` proof, lines 289–320):
  - Lines 290–299, 316–320 (`\eqref{bnd_ratio_bessel}` and odd defect `h(n)`):
    `Papers.arxiv_2312_01368.besselI_log_ratio_ge`,
    `Papers.arxiv_2312_01368.besselRatioDefect`,
    `Papers.arxiv_2312_01368.besselRatioDefect_sub_left`,
    `Papers.arxiv_2312_01368.besselRatioDefect_nonpos`,
    `Papers.arxiv_2312_01368.besselRatioDefect_nonneg`.
  - Lines 305–307 (Amos's Bessel ratio bound):
    `Papers.arxiv_2312_01368.sqrt_one_add_div_sq_sub_div_lt_besselI_div`,
    `Papers.arxiv_2312_01368.sqrt_one_add_div_sq_sub_div_le_besselI_div`,
    `Papers.arxiv_2312_01368.sqrt_one_add_div_sq_sub_div_le_besselI_natCast_div`.
  - Lines 308–315 (auxiliary function `f(t, x)` and `c(x)`):
    `Papers.arxiv_2312_01368.besselAuxC`,
    `Papers.arxiv_2312_01368.besselStepAux`,
    `Papers.arxiv_2312_01368.besselStepAux_eq_sub_besselAuxC`,
    `Papers.arxiv_2312_01368.deriv_besselStepAux_nonneg`,
    `Papers.arxiv_2312_01368.deriv_besselStepAux_zero_nonpos`,
    `Papers.arxiv_2312_01368.tendsto_besselStepAux_zero_atTop`,
    `Papers.arxiv_2312_01368.besselStepAux_nonneg`,
    `Papers.arxiv_2312_01368.neg_add_one_div_le_log_besselI_div`,
    `Papers.arxiv_2312_01368.sub_besselAuxC_le_log_besselI_div`.
-/

public section

noncomputable section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_2312_01368

/-! ### Part 1: Amos's Modified Bessel Ratio Lower Bound -/

private lemma hasDerivAt_sqrt_sq_add_sq (L z : ℝ) (hL : 0 < L) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (y ^ 2 + L ^ 2)) (z / Real.sqrt (z ^ 2 + L ^ 2)) z := by
  have hpos : 0 < z ^ 2 + L ^ 2 := by positivity
  refine (((hasDerivAt_pow 2 z).add_const (L ^ 2)).sqrt hpos.ne').congr_deriv ?_
  have hs : Real.sqrt (z ^ 2 + L ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hs]; ring

private lemma exists_first_zero_deriv_nonneg {g g' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn g (Icc a b)) (hga : g a < 0) (hgb : 0 ≤ g b)
    (hd : ∀ x ∈ Ioc a b, HasDerivAt g (g' x) x) :
    ∃ c ∈ Ioc a b, g c = 0 ∧ 0 ≤ g' c := by
  let S : Set ℝ := Icc a b ∩ g ⁻¹' Ici 0
  have hS_bdd : BddBelow S := ⟨a, fun _ hx ↦ hx.1.1⟩
  let c : ℝ := sInf S
  have hc_mem : c ∈ S :=
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨b, ⟨hab, le_rfl⟩, hgb⟩ hS_bdd
  have hac : a < c := lt_of_le_of_ne hc_mem.1.1 fun h ↦ by
    have hgc0 : 0 ≤ g c := hc_mem.2; rw [← h] at hgc0; linarith
  have hc_ioc : c ∈ Ioc a b := ⟨hac, hc_mem.1.2⟩
  have hlt : ∀ y ∈ Ico a c, g y < 0 := fun y hy ↦ by
    by_contra! hgy
    linarith [hy.2, csInf_le hS_bdd ⟨⟨hy.1, hy.2.le.trans hc_mem.1.2⟩, hgy⟩]
  have hgc : g c = 0 := by
    have htend : Tendsto g (𝓝[<] c) (𝓝 (g c)) :=
      (hd c hc_ioc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_antisymm (le_of_tendsto htend ?_) hc_mem.2
    filter_upwards [Ico_mem_nhdsLT hac] with y hy using (hlt y hy).le
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (g (c + t) - g c)) (𝓝[<] 0) (𝓝 (g' c)) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp (hd c hc_ioc)).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)
  refine ⟨c, hc_ioc, hgc, ge_of_tendsto hslope ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hac)] with t ht
  rw [hgc, sub_zero, ← div_eq_inv_mul]
  exact div_nonneg_of_nonpos (hlt (c + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩).le ht.2.le

private lemma hasDerivAt_mul_besselIRatio_add {ν z : ℝ} (hν : -1 < ν) (hz : 0 < z) :
    HasDerivAt (fun y : ℝ ↦ y * Real.besselIRatio ν y + ν)
      ((z ^ 2 + ν ^ 2 - (z * Real.besselIRatio ν z + ν) ^ 2) / z) z := by
  refine (((hasDerivAt_id' z).mul (Real.hasDerivAt_besselIRatio hν hz.ne')).add_const ν)
    |>.congr_deriv ?_
  field_simp [hz.ne']; ring

private lemma sqrt_sq_add_lt_mul_besselIRatio_add_of_eps {ν x ε : ℝ}
    (hν : 0 ≤ ν) (hx : 0 < x) (hε : 0 < ε) :
    Real.sqrt (x ^ 2 + (ν + (1 + ε)) ^ 2) - (1 + ε) < x * Real.besselIRatio ν x + ν := by
  have hν' : -1 < ν := by linarith
  let r : ℝ := 1 + ε
  let L : ℝ := ν + r
  have hL_pos : 0 < L := by dsimp [L, r]; linarith
  let w : ℝ → ℝ := fun z ↦ z * Real.besselIRatio ν z + ν
  let A : ℝ → ℝ := fun z ↦ Real.sqrt (z ^ 2 + L ^ 2) - r
  let q : ℝ → ℝ := fun z ↦ Real.besselIRatioDiv ν z - 1 / (Real.sqrt (z ^ 2 + L ^ 2) + L)
  have hdiff_eq (z : ℝ) : A z - w z = -z ^ 2 * q z := by
    dsimp [w, A, q, L]; rw [Real.besselIRatio_def]
    have hrat : Real.sqrt (z ^ 2 + (ν + r) ^ 2) - (ν + r) =
        z ^ 2 / (Real.sqrt (z ^ 2 + (ν + r) ^ 2) + (ν + r)) := by
      rw [eq_div_iff (by positivity)]
      linear_combination Real.sq_sqrt (by positivity : 0 ≤ z ^ 2 + (ν + r) ^ 2)
    linear_combination hrat
  have hq_cont : Continuous q :=
    (Real.continuous_besselIRatioDiv hν').sub
      (continuous_const.div (by fun_prop) fun _ ↦ by positivity)
  have hq0 : 0 < q 0 := by
    dsimp [q]
    rw [Real.besselIRatioDiv_zero hν', zero_pow two_ne_zero, zero_add, Real.sqrt_sq hL_pos.le,
      show L + L = 2 * L by ring, one_div]
    exact sub_pos.mpr (inv_strictAnti₀ (by positivity) (by dsimp [L, r]; linarith))
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp (hq_cont.continuousAt.eventually (Ioi_mem_nhds hq0))
  let z₁ : ℝ := min (x / 2) (δ / 2)
  have hz₁_pos : 0 < z₁ := lt_min (half_pos hx) (half_pos hδ_pos)
  have hz₁_lt_x : z₁ < x := (min_le_left _ _).trans_lt (half_lt_self hx)
  have hlt_z₁ : A z₁ - w z₁ < 0 := by
    rw [hdiff_eq z₁]
    refine mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hz₁_pos)) (hδ ?_)
    rw [Real.dist_eq, sub_zero, abs_of_pos hz₁_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  change A x < w x
  by_contra! hge
  let g : ℝ → ℝ := fun z ↦ A z - w z
  let g' : ℝ → ℝ := fun z ↦ z / Real.sqrt (z ^ 2 + L ^ 2) - (z ^ 2 + ν ^ 2 - w z ^ 2) / z
  have hgd : ∀ z > 0, HasDerivAt g (g' z) z := fun z hz ↦
    ((hasDerivAt_sqrt_sq_add_sq L z hL_pos).sub_const r).sub
      (hasDerivAt_mul_besselIRatio_add hν' hz)
  obtain ⟨c, hc_ioc, hgc, hgc'⟩ :=
    exists_first_zero_deriv_nonneg hz₁_lt_x.le
      (fun z hz ↦ (hgd z (hz₁_pos.trans_le hz.1)).continuousAt.continuousWithinAt)
      hlt_z₁ (sub_nonneg.mpr hge) (fun z hz ↦ hgd z (hz₁_pos.trans hz.1))
  have hc_pos : 0 < c := hz₁_pos.trans hc_ioc.1
  have hwc : w c = A c := (sub_eq_zero.mp hgc).symm
  have hS_pos : 0 < Real.sqrt (c ^ 2 + L ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hS_gt : L < Real.sqrt (c ^ 2 + L ^ 2) :=
    (Real.sqrt_sq hL_pos.le).symm.trans_lt
      (Real.sqrt_lt_sqrt (sq_nonneg L) (by linarith [sq_pos_of_pos hc_pos]))
  have hS_sq : Real.sqrt (c ^ 2 + L ^ 2) ^ 2 = c ^ 2 + L ^ 2 := Real.sq_sqrt (by positivity)
  have hg'_val : g' c =
      c / Real.sqrt (c ^ 2 + L ^ 2) -
        (c ^ 2 + ν ^ 2 - (Real.sqrt (c ^ 2 + L ^ 2) - r) ^ 2) / c := by
    dsimp [g']; rw [hwc]
  generalize Real.sqrt (c ^ 2 + L ^ 2) = S at hS_pos hS_gt hS_sq hg'_val
  have hcg' : c * g' c = -((S - L) / S * ((2 * r - 1) * S - L)) := by
    rw [hg'_val, div_mul_eq_mul_div, ← neg_div, eq_div_iff hS_pos.ne']
    have hmul : c * (c / S - (c ^ 2 + ν ^ 2 - (S - r) ^ 2) / c) * S =
        c ^ 2 - (c ^ 2 + ν ^ 2 - (S - r) ^ 2) * S := by field_simp [hc_pos.ne', hS_pos.ne']
    have hc2 : c ^ 2 = S ^ 2 - L ^ 2 := by linarith [hS_sq]
    rw [hmul, hc2]; dsimp only [L, r]; ring
  have h2r : 1 < 2 * r - 1 := by dsimp [r]; linarith
  have hpos_rhs : 0 < (S - L) / S * ((2 * r - 1) * S - L) :=
    mul_pos (div_pos (sub_pos.mpr hS_gt) hS_pos) (by nlinarith)
  linarith [mul_nonneg hc_pos.le hgc']

private lemma sqrt_one_add_div_sq_eq {a t : ℝ} (ht : 0 < t) :
    (Real.sqrt (t ^ 2 + a ^ 2) - a) / t = Real.sqrt (1 + (a / t) ^ 2) - a / t := by
  rw [sub_div]; congr 1
  rw [show Real.sqrt (t ^ 2 + a ^ 2) / t = Real.sqrt ((t ^ 2 + a ^ 2) / t ^ 2) by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq ht.le]]
  congr 1; field_simp [ht.ne']

/-- Amos's lower bound on the modified Bessel ratio: for `0 ≤ ν` and `0 < t`,
`√(1 + ((ν + 1) / t)^2) - (ν + 1) / t ≤ I_{ν + 1}(t) / I_ν(t)`. -/
theorem sqrt_one_add_div_sq_sub_div_le_besselI_div {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) :
    Real.sqrt (1 + ((ν + 1) / t) ^ 2) - (ν + 1) / t ≤
      Real.besselI (ν + 1) t / Real.besselI ν t := by
  rw [← Real.besselIRatio_eq_div ν ht, ← sqrt_one_add_div_sq_eq ht, div_le_iff₀ ht]
  have htend : Tendsto (fun ε : ℝ ↦ Real.sqrt (t ^ 2 + (ν + (1 + ε)) ^ 2) - (1 + ε))
      (𝓝[>] 0) (𝓝 (Real.sqrt (t ^ 2 + (ν + 1) ^ 2) - 1)) := by
    have hcont : Continuous fun ε : ℝ ↦ Real.sqrt (t ^ 2 + (ν + (1 + ε)) ^ 2) - (1 + ε) := by
      fun_prop
    simpa [add_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : Real.sqrt (t ^ 2 + (ν + 1) ^ 2) - 1 ≤ t * Real.besselIRatio ν t + ν := by
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (sqrt_sq_add_lt_mul_besselIRatio_add_of_eps hν ht hε).le
  linarith

/-- Strict form of Amos's lower bound on the modified Bessel ratio: for `0 ≤ ν` and `0 < t`,
`√(1 + ((ν + 1) / t)^2) - (ν + 1) / t < I_{ν + 1}(t) / I_ν(t)`. -/
theorem sqrt_one_add_div_sq_sub_div_lt_besselI_div {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) :
    Real.sqrt (1 + ((ν + 1) / t) ^ 2) - (ν + 1) / t <
      Real.besselI (ν + 1) t / Real.besselI ν t := by
  have hle := sqrt_one_add_div_sq_sub_div_le_besselI_div hν ht
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hν' : -1 < ν := by linarith
  let L : ℝ := ν + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith
  let w : ℝ → ℝ := fun z ↦ z * Real.besselIRatio ν z + ν
  let A₀ : ℝ → ℝ := fun z ↦ Real.sqrt (z ^ 2 + L ^ 2) - 1
  have hw_ge : ∀ z > 0, A₀ z ≤ w z := fun z hz ↦ by
    have hz_le := sqrt_one_add_div_sq_sub_div_le_besselI_div hν hz
    rw [← Real.besselIRatio_eq_div ν hz, ← sqrt_one_add_div_sq_eq hz, div_le_iff₀ hz] at hz_le
    dsimp [A₀, w, L]; linarith
  have hwt : w t = A₀ t := by
    rw [← Real.besselIRatio_eq_div ν ht, ← sqrt_one_add_div_sq_eq ht, div_eq_iff ht.ne'] at heq
    dsimp [A₀, w, L]; linarith
  have hmin : IsLocalMin (fun z ↦ w z - A₀ z) t := by
    filter_upwards [Ioi_mem_nhds ht] with z hz
    rw [hwt, sub_self, sub_nonneg]; exact hw_ge z hz
  have hd : HasDerivAt (fun z ↦ w z - A₀ z)
      ((t ^ 2 + ν ^ 2 - w t ^ 2) / t - t / Real.sqrt (t ^ 2 + L ^ 2)) t :=
    (hasDerivAt_mul_besselIRatio_add hν' ht).sub
      ((hasDerivAt_sqrt_sq_add_sq L t hL_pos).sub_const 1)
  have hd0 := hmin.hasDerivAt_eq_zero hd
  rw [hwt] at hd0
  change (t ^ 2 + ν ^ 2 - (Real.sqrt (t ^ 2 + L ^ 2) - 1) ^ 2) / t -
    t / Real.sqrt (t ^ 2 + L ^ 2) = 0 at hd0
  have hS_pos : 0 < Real.sqrt (t ^ 2 + L ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hS_gt : L < Real.sqrt (t ^ 2 + L ^ 2) :=
    (Real.sqrt_sq hL_pos.le).symm.trans_lt
      (Real.sqrt_lt_sqrt (sq_nonneg L) (by linarith [sq_pos_of_pos ht]))
  have hS_sq : Real.sqrt (t ^ 2 + L ^ 2) ^ 2 = t ^ 2 + L ^ 2 := Real.sq_sqrt (by positivity)
  generalize Real.sqrt (t ^ 2 + L ^ 2) = S at hS_pos hS_gt hS_sq hd0
  have hident : t * ((t ^ 2 + ν ^ 2 - (S - 1) ^ 2) / t - t / S) = (S - L) ^ 2 / S := by
    dsimp only [L] at hS_sq ⊢
    rw [eq_div_iff hS_pos.ne']
    have hmul : t * ((t ^ 2 + ν ^ 2 - (S - 1) ^ 2) / t - t / S) * S =
        (t ^ 2 + ν ^ 2 - (S - 1) ^ 2) * S - t ^ 2 := by field_simp [ht.ne', hS_pos.ne']
    rw [hmul]
    linear_combination (1 - S) * hS_sq
  have hpos_d : 0 < (S - L) ^ 2 / S := div_pos (sq_pos_of_pos (sub_pos.mpr hS_gt)) hS_pos
  linarith [show t * ((t ^ 2 + ν ^ 2 - (S - 1) ^ 2) / t - t / S) = 0 by rw [hd0, mul_zero]]

/-- Natural-order specialization of Amos's lower bound on the modified Bessel ratio: for `n : ℕ`
and `0 < t`, `√(1 + ((n + 1) / t)^2) - (n + 1) / t ≤ I_{n + 1}(t) / I_n(t)`. -/
theorem sqrt_one_add_div_sq_sub_div_le_besselI_natCast_div (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.sqrt (1 + (((n : ℝ) + 1) / t) ^ 2) - ((n : ℝ) + 1) / t ≤
      Real.besselI ((n + 1 : ℕ) : ℝ) t / Real.besselI (n : ℝ) t := by
  simpa [Nat.cast_add, Nat.cast_one] using
    sqrt_one_add_div_sq_sub_div_le_besselI_div (Nat.cast_nonneg n) ht

/-! ### Part 2: Auxiliary Function `f(t, x)` and One-Step Logarithmic Bessel Bound -/

/-- Auxiliary coefficient `c(x) = 2 * (1 - (x + 1)⁻¹)` used in the one-step Bessel ratio bound. -/
def besselAuxC (x : ℝ) : ℝ := 2 * (1 - (x + 1)⁻¹)

/-- Definitional expansion of `besselAuxC`. -/
theorem besselAuxC_def (x : ℝ) : besselAuxC x = 2 * (1 - (x + 1)⁻¹) := by rfl

/-- Vanishing of `besselAuxC` at `0`. -/
@[simp, grind =]
theorem besselAuxC_zero : besselAuxC 0 = 0 := by norm_num [besselAuxC_def]

/-- Evaluation of `besselAuxC x` as `2 * x / (x + 1)` whenever `x + 1 ≠ 0`. -/
theorem besselAuxC_eq_div {x : ℝ} (hx : x + 1 ≠ 0) : besselAuxC x = 2 * x / (x + 1) := by
  rw [besselAuxC_def]; field_simp [hx]; ring

/-- Away from `x = 0` and `x = -1`, `x^2 / besselAuxC x` simplifies to `x * (x + 1) / 2`. -/
theorem sq_div_besselAuxC {x : ℝ} (hx0 : x ≠ 0) (hx1 : x + 1 ≠ 0) :
    x ^ 2 / besselAuxC x = x * (x + 1) / 2 := by
  rw [besselAuxC_eq_div hx1]; field_simp [hx0, hx1]

/-- Auxiliary function `f(t, x) = log(√(1 + ((x + 1) / t)^2) - (x + 1) / t) + (x + 1) / t`
governing the one-step logarithmic modified Bessel ratio bound. -/
def besselStepAux (t x : ℝ) : ℝ :=
  Real.log (Real.sqrt (1 + ((x + 1) / t) ^ 2) - (x + 1) / t) + (x + 1) / t

/-- Definitional expansion of `besselStepAux`. -/
theorem besselStepAux_def (t x : ℝ) :
    besselStepAux t x =
      Real.log (Real.sqrt (1 + ((x + 1) / t) ^ 2) - (x + 1) / t) + (x + 1) / t := by rfl

/-- Vanishing of `besselStepAux t` at `x = -1`. -/
@[simp, grind =]
theorem besselStepAux_neg_one_right (t : ℝ) : besselStepAux t (-1) = 0 := by
  simp [besselStepAux_def]

/-- For `0 < t` and `0 < x`, `besselStepAux t x` coincides with the difference form involving
`besselAuxC x` and `besselAuxC (x + 1)`. -/
theorem besselStepAux_eq_sub_besselAuxC {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    besselStepAux t x =
      Real.log (Real.sqrt (1 + ((x + 1) / t) ^ 2) - (x + 1) / t) -
        (x ^ 2 / (t * besselAuxC x) - (x + 1) ^ 2 / (t * besselAuxC (x + 1))) := by
  have hc1 : x ^ 2 / (t * besselAuxC x) = x * (x + 1) / (2 * t) := by
    rw [div_mul_eq_div_div_swap, sq_div_besselAuxC hx.ne' (by positivity), div_div]
  have hc2 : (x + 1) ^ 2 / (t * besselAuxC (x + 1)) = (x + 1) * (x + 2) / (2 * t) := by
    rw [div_mul_eq_div_div_swap, sq_div_besselAuxC (by positivity) (by positivity),
      show x + 1 + 1 = x + 2 by ring, div_div]
  rw [besselStepAux_def, hc1, hc2]; field_simp [ht.ne']; ring

private lemma sqrt_one_add_sq_sub_pos (u : ℝ) : 0 < Real.sqrt (1 + u ^ 2) - u := by
  refine sub_pos.mpr ?_
  calc u ≤ |u| := le_abs_self u
    _ = Real.sqrt (u ^ 2) := (Real.sqrt_sq_eq_abs u).symm
    _ < Real.sqrt (1 + u ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)

private lemma hasDerivAt_log_sqrt_sub_add (u : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.log (Real.sqrt (1 + y ^ 2) - y) + y)
      (1 - (Real.sqrt (1 + u ^ 2))⁻¹) u := by
  have h1u : 0 < 1 + u ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr h1u
  have hd_sqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + y ^ 2))
      (u / Real.sqrt (1 + u ^ 2)) u := by
    refine (((hasDerivAt_pow 2 u).const_add 1).sqrt h1u.ne').congr_deriv ?_
    field_simp [hs_pos.ne']; ring
  have hd_sub := hd_sqrt.sub (hasDerivAt_id' u)
  have hsub_pos := sqrt_one_add_sq_sub_pos u
  refine ((hd_sub.log hsub_pos.ne').add (hasDerivAt_id' u)).congr_deriv ?_
  dsimp only [Pi.sub_apply]
  field_simp [hs_pos.ne', hsub_pos.ne']; ring

private lemma one_sub_inv_sqrt_one_add_sq_nonneg (u : ℝ) :
    0 ≤ 1 - (Real.sqrt (1 + u ^ 2))⁻¹ := by
  have h1 : 1 ≤ Real.sqrt (1 + u ^ 2) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)

/-- Explicit `x`-derivative of `besselStepAux t` at every `x : ℝ`. -/
theorem hasDerivAt_besselStepAux_right (t x : ℝ) :
    HasDerivAt (besselStepAux t)
      ((1 - (Real.sqrt (1 + ((x + 1) / t) ^ 2))⁻¹) / t) x := by
  have hu : HasDerivAt (fun y : ℝ ↦ (y + 1) / t) (1 / t) x := by
    simpa using ((hasDerivAt_id' x).add_const (1 : ℝ)).div_const t
  refine (((hasDerivAt_log_sqrt_sub_add ((x + 1) / t)).comp x hu).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (besselStepAux_def t y).symm)).congr_deriv (by ring)

/-- For `0 < t`, the partial derivative of `besselStepAux` with respect to `x` is nonnegative at
every `x : ℝ`. -/
theorem deriv_besselStepAux_nonneg {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 ≤ deriv (besselStepAux t) x := by
  rw [(hasDerivAt_besselStepAux_right t x).deriv]
  exact div_nonneg (one_sub_inv_sqrt_one_add_sq_nonneg _) ht.le

/-- Explicit `t`-derivative of `s ↦ besselStepAux s 0` for `0 < t`. -/
theorem hasDerivAt_besselStepAux_zero_left {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ besselStepAux s 0)
      (-(1 - (Real.sqrt (1 + (1 / t) ^ 2))⁻¹) / t ^ 2) t := by
  have hu : HasDerivAt (fun s : ℝ ↦ (0 + 1) / s) (-1 / t ^ 2) t :=
    ((hasDerivAt_const t (0 + 1 : ℝ)).div (hasDerivAt_id' t) ht.ne').congr_deriv (by ring)
  refine (((hasDerivAt_log_sqrt_sub_add ((0 + 1) / t)).comp t hu).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (besselStepAux_def s 0).symm)).congr_deriv ?_
  rw [zero_add]; ring

/-- For `0 < t`, the `t`-derivative of `s ↦ besselStepAux s 0` is nonpositive. -/
theorem deriv_besselStepAux_zero_nonpos {t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ besselStepAux s 0) t ≤ 0 := by
  rw [(hasDerivAt_besselStepAux_zero_left ht).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (one_sub_inv_sqrt_one_add_sq_nonneg _)) (sq_nonneg t)

/-- As `t → ∞`, `besselStepAux t 0` tends to `0`. -/
theorem tendsto_besselStepAux_zero_atTop :
    Tendsto (fun t : ℝ ↦ besselStepAux t 0) atTop (𝓝 0) := by
  let psi : ℝ → ℝ := fun u ↦ Real.log (Real.sqrt (1 + u ^ 2) - u) + u
  have hpsi0 : psi 0 = 0 := by simp [psi]
  have hpsi_cont : ContinuousAt psi 0 := (hasDerivAt_log_sqrt_sub_add 0).continuousAt
  have hinv : Tendsto (fun t : ℝ ↦ (0 + 1) / t) atTop (𝓝 0) := by
    simpa [zero_add, one_div] using tendsto_inv_atTop_zero
  have htend : Tendsto (fun t : ℝ ↦ besselStepAux t 0) atTop (𝓝 (psi 0)) :=
    (hpsi_cont.tendsto.comp hinv).congr fun t ↦ (besselStepAux_def t 0).symm
  simpa only [hpsi0] using htend

/-- For `0 < t` and `0 ≤ x`, `besselStepAux t x` is nonnegative. -/
theorem besselStepAux_nonneg {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    0 ≤ besselStepAux t x := by
  have hmono_x : Monotone (besselStepAux t) :=
    monotone_of_deriv_nonneg (fun y ↦ (hasDerivAt_besselStepAux_right t y).differentiableAt)
      (deriv_besselStepAux_nonneg ht)
  have hanti_t : AntitoneOn (fun s : ℝ ↦ besselStepAux s 0) (Ioi 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun s hs ↦ (hasDerivAt_besselStepAux_zero_left hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Ioi] at hs
        exact (hasDerivAt_besselStepAux_zero_left hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [interior_Ioi] at hs; exact deriv_besselStepAux_zero_nonpos hs)
  have h0_le : 0 ≤ besselStepAux t 0 := by
    refine le_of_tendsto tendsto_besselStepAux_zero_atTop ?_
    filter_upwards [eventually_ge_atTop t] with s hs using hanti_t ht (ht.trans_le hs) hs
  exact h0_le.trans (hmono_x hx)

/-- One-step logarithmic Bessel ratio lower bound: for `n : ℕ` and `0 < t`,
`-(n + 1) / t ≤ log(I_{n + 1}(t) / I_n(t))`. -/
theorem neg_add_one_div_le_log_besselI_div (n : ℕ) {t : ℝ} (ht : 0 < t) :
    -((n : ℝ) + 1) / t ≤ Real.log (Real.besselI ((n + 1 : ℕ) : ℝ) t / Real.besselI (n : ℝ) t) := by
  have hamos := sqrt_one_add_div_sq_sub_div_le_besselI_div (Nat.cast_nonneg n) ht
  have hlog := Real.log_le_log (sqrt_one_add_sq_sub_pos (((n : ℝ) + 1) / t)) hamos
  have hf := besselStepAux_nonneg ht (Nat.cast_nonneg n)
  rw [besselStepAux_def] at hf
  push_cast; rw [neg_div]; linarith

/-- Difference-form one-step logarithmic Bessel ratio lower bound in terms of `besselAuxC` for
`1 ≤ n` and `0 < t`. -/
theorem sub_besselAuxC_le_log_besselI_div {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    (n : ℝ) ^ 2 / (besselAuxC n * t) - ((n : ℝ) + 1) ^ 2 / (besselAuxC ((n : ℝ) + 1) * t) ≤
      Real.log (Real.besselI ((n + 1 : ℕ) : ℝ) t / Real.besselI (n : ℝ) t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hstep := besselStepAux_eq_sub_besselAuxC ht hn_pos
  rw [besselStepAux_def] at hstep
  have hamos := sqrt_one_add_div_sq_sub_div_le_besselI_div (Nat.cast_nonneg n) ht
  have hlog := Real.log_le_log (sqrt_one_add_sq_sub_pos (((n : ℝ) + 1) / t)) hamos
  have hf := besselStepAux_nonneg ht (Nat.cast_nonneg n)
  rw [besselStepAux_def] at hf
  rw [mul_comm (besselAuxC n) t, mul_comm (besselAuxC ((n : ℝ) + 1)) t]
  push_cast; linarith

/-! ### Part 3: Telescoped Bessel Log-Ratio Bound and Odd Defect Function -/

private lemma besselI_natCast_log_telescope (a k : ℕ) {t : ℝ} (ht : 0 < t) :
    ((k : ℝ) * ((k : ℝ) - 1 - 2 * ((a + k : ℕ) : ℝ))) / (2 * t) ≤
      Real.log (Real.besselI ((a + k : ℕ) : ℝ) t / Real.besselI (a : ℝ) t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos_ak : 0 < Real.besselI ((a + k : ℕ) : ℝ) t :=
      Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) (a + k)]) ht
    have hpos_a : 0 < Real.besselI (a : ℝ) t :=
      Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) a]) ht
    have hpos_ak1 : 0 < Real.besselI ((a + (k + 1) : ℕ) : ℝ) t :=
      Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) (a + (k + 1))]) ht
    have h1 := neg_add_one_div_le_log_besselI_div (a + k) ht
    rw [show a + k + 1 = a + (k + 1) by omega] at h1
    have hlog_split :
        Real.log (Real.besselI ((a + (k + 1) : ℕ) : ℝ) t / Real.besselI (a : ℝ) t) =
          Real.log (Real.besselI ((a + (k + 1) : ℕ) : ℝ) t / Real.besselI ((a + k : ℕ) : ℝ) t) +
            Real.log (Real.besselI ((a + k : ℕ) : ℝ) t / Real.besselI (a : ℝ) t) := by
      rw [← Real.log_mul (div_pos hpos_ak1 hpos_ak).ne' (div_pos hpos_ak hpos_a).ne',
        div_mul_div_cancel₀ hpos_ak.ne']
    have halg :
        (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1 - 2 * ((a + (k + 1) : ℕ) : ℝ))) / (2 * t) =
          -(((a + k : ℕ) : ℝ) + 1) / t +
            ((k : ℝ) * ((k : ℝ) - 1 - 2 * ((a + k : ℕ) : ℝ))) / (2 * t) := by
      push_cast; field_simp [ht.ne']; ring
    rw [hlog_split, halg, neg_div]
    rw [neg_div] at h1
    linarith

private lemma besselI_log_ratio_ge_of_le {n d : ℤ} {t : ℝ}
    (hd : 0 ≤ d) (hdn : d ≤ n) (ht : 0 < t) :
    ((d : ℝ) * ((d : ℝ) - 1 - 2 * (n : ℝ))) / (2 * t) ≤
      Real.log (Real.besselI n t / Real.besselI (n - d) t) := by
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hdn)
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hd
  have hn : n = ((a + k : ℕ) : ℤ) := by omega
  subst hn
  have h := besselI_natCast_log_telescope a k ht
  have hb : Real.besselI ((((a + k : ℕ) : ℤ) : ℝ) - ((k : ℤ) : ℝ)) t =
      Real.besselI (a : ℝ) t := by congr 1; push_cast; ring
  rw [hb, Int.cast_natCast, Int.cast_natCast]
  exact h

/-- Telescoped modified Bessel logarithmic ratio lower bound: for `n d : ℤ` and `t : ℝ` with
`0 ≤ d`, `d ≤ 2 * n`, and `0 < t`,
`((1 + d) * (d - 2 * n)) / (2 * t) ≤ log(I_n(t) / I_{n - d}(t))`. -/
theorem besselI_log_ratio_ge {n d : ℤ} {t : ℝ} (hd : 0 ≤ d) (hdn : d ≤ 2 * n) (ht : 0 < t) :
    ((1 + (d : ℝ)) * ((d : ℝ) - 2 * (n : ℝ))) / (2 * t) ≤
      Real.log (Real.besselI n t / Real.besselI (n - d) t) := by
  rcases le_or_gt d n with hle | hgt
  · refine le_trans ?_ (besselI_log_ratio_ge_of_le hd hle ht)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hcast : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    nlinarith
  · set d' : ℤ := 2 * n - d
    have htel := @besselI_log_ratio_ge_of_le n d' t (by dsimp [d']; omega)
      (by dsimp [d']; omega) ht
    have hsymm : Real.besselI ((n : ℝ) - (d' : ℝ)) t = Real.besselI ((n : ℝ) - (d : ℝ)) t := by
      have heq1 : (n : ℝ) - (d' : ℝ) = ((-((n - d : ℤ)) : ℤ) : ℝ) := by
        dsimp [d']; push_cast; ring
      have heq2 : (n : ℝ) - (d : ℝ) = ((n - d : ℤ) : ℝ) := by push_cast; ring
      rw [heq1, heq2, Int.cast_neg, Real.besselI_neg_int]
    have halg : ((d' : ℝ) * ((d' : ℝ) - 1 - 2 * (n : ℝ))) / (2 * t) =
        ((1 + (d : ℝ)) * ((d : ℝ) - 2 * (n : ℝ))) / (2 * t) := by
      dsimp [d']; push_cast; ring
    rwa [hsymm, halg] at htel

/-- Defect function `h(n) = ((1 + d) * (d - 2 * n)) / (2 * t) - log(I_n(t) / I_{n - d}(t))`
measuring the gap in the logarithmic modified Bessel ratio lower bound. -/
def besselRatioDefect (t : ℝ) (d n : ℤ) : ℝ :=
  ((1 + (d : ℝ)) * ((d : ℝ) - 2 * (n : ℝ))) / (2 * t) -
    Real.log (Real.besselI n t / Real.besselI (n - d) t)

/-- Definitional expansion of `besselRatioDefect`. -/
theorem besselRatioDefect_def (t : ℝ) (d n : ℤ) :
    besselRatioDefect t d n =
      ((1 + (d : ℝ)) * ((d : ℝ) - 2 * (n : ℝ))) / (2 * t) -
        Real.log (Real.besselI n t / Real.besselI (n - d) t) := by rfl

/-- Odd reflection antisymmetry of `besselRatioDefect` across `d / 2`: for all `t : ℝ` and all
`d n : ℤ`, `besselRatioDefect t d (d - n) = -besselRatioDefect t d n`. -/
@[simp, grind =]
theorem besselRatioDefect_sub_left (t : ℝ) (d n : ℤ) :
    besselRatioDefect t d (d - n) = -besselRatioDefect t d n := by
  rw [besselRatioDefect_def, besselRatioDefect_def]
  have hb1 : Real.besselI ((d - n : ℤ) : ℝ) t = Real.besselI ((n - d : ℤ) : ℝ) t := by
    rw [show (d - n : ℤ) = -(n - d) by omega, Int.cast_neg, Real.besselI_neg_int]
  have hb2 : Real.besselI (((d - n) - d : ℤ) : ℝ) t = Real.besselI (n : ℝ) t := by
    rw [show ((d - n) - d : ℤ) = -n by omega, Int.cast_neg, Real.besselI_neg_int]
  have hlog :
      Real.log (Real.besselI ((n - d : ℤ) : ℝ) t / Real.besselI (n : ℝ) t) =
        -Real.log (Real.besselI (n : ℝ) t / Real.besselI ((n - d : ℤ) : ℝ) t) := by
    rw [← inv_div, Real.log_inv]
  have hc1 : (n : ℝ) - (d : ℝ) = ((n - d : ℤ) : ℝ) := by push_cast; ring
  have hc2 : ((d - n : ℤ) : ℝ) - (d : ℝ) = (((d - n) - d : ℤ) : ℝ) := by push_cast; ring
  simp only [hc1, hc2, hb1, hb2, hlog]; push_cast; ring

/-- For `0 ≤ d`, `d ≤ 2 * n`, and `0 < t`, `besselRatioDefect t d n ≤ 0`. -/
theorem besselRatioDefect_nonpos {t : ℝ} {d n : ℤ} (hd : 0 ≤ d) (hdn : d ≤ 2 * n) (ht : 0 < t) :
    besselRatioDefect t d n ≤ 0 := by
  rw [besselRatioDefect_def]; linarith [besselI_log_ratio_ge hd hdn ht]

/-- For `0 ≤ d`, `2 * n ≤ d`, and `0 < t`, `0 ≤ besselRatioDefect t d n`. -/
theorem besselRatioDefect_nonneg {t : ℝ} {d n : ℤ} (hd : 0 ≤ d) (hdn : 2 * n ≤ d) (ht : 0 < t) :
    0 ≤ besselRatioDefect t d n := by
  have hnp := besselRatioDefect_nonpos hd (n := d - n) (by omega) ht
  rw [besselRatioDefect_sub_left] at hnp; linarith

end Papers.arxiv_2312_01368

end
