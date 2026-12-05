module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justino Sánchez, "Existence of solutions
   for a $k$-Hessian equation and its connection with self-similar solutions", arXiv:2305.19364,
   https://arxiv.org/abs/2305.19364v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2305_19364.RadialProfileODE

import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Volterra Integral Operators and Coercivity/Contraction Bounds

Signed odd $k$-th root, Volterra integral operators $F(v)$, $G(s)$, and $\mathcal{J}(\varphi)$,
continuity, coercivity, and contraction estimates from the Appendix of
`arXiv:2305.19364`.

## Main declarations

* `Papers.arxiv_2305_19364.oddRoot`: signed $k$-th root $\mathrm{sgn}(x)|x|^{1/k}$ and API.
* `Papers.arxiv_2305_19364.volterraF`, `volterraG`, `volterraOp`: Volterra operators
  , , and .
* `Papers.arxiv_2305_19364.volterraF_coercive_and_upper`, `volterraF_lower_bound_paper`,
  `volterraOp_self_map_bound`, `volterraOp_contraction_bound`: coercivity and contraction bounds.

## Source correspondence

* Appendix (`k-Hessian_similarity_solutions.tex`, lines 551–644): ,
  , , , ,
  , .

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2305_19364

/-! ### 1. Signed Odd $k$-th Root -/

/-- Signed $k$-th root $x \mapsto \mathrm{sgn}(x)|x|^{1/k}$ on $\mathbb{R}$. -/
def oddRoot (k : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then x ^ (1 / (k : ℝ)) else if x < 0 then -((-x) ^ (1 / (k : ℝ))) else 0

/-- Definitional unfolding of `oddRoot`. -/
theorem oddRoot_def (k : ℕ) (x : ℝ) : oddRoot k x =
    if 0 < x then x ^ (1 / (k : ℝ)) else if x < 0 then -((-x) ^ (1 / (k : ℝ))) else 0 := (rfl)

/-- At zero, `oddRoot k 0` vanishes. -/
@[simp, grind =] theorem oddRoot_zero (k : ℕ) : oddRoot k 0 = 0 := by simp [oddRoot]

/-- On nonnegative reals, `oddRoot k x` coincides with `x ^ (1 / k)` for $k \ge 1$. -/
theorem oddRoot_of_nonneg {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    oddRoot k x = x ^ (1 / (k : ℝ)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases hx.eq_or_lt with rfl | hpos
  · simp [oddRoot, Real.zero_rpow (inv_ne_zero hk0)]
  · simp [oddRoot, hpos]

/-- `oddRoot k` is an odd function on $\mathbb{R}$. -/
theorem oddRoot_neg (k : ℕ) (x : ℝ) : oddRoot k (-x) = -oddRoot k x := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · simp [oddRoot, hx, hx.asymm]
  · simp [oddRoot]
  · simp [oddRoot, hx, hx.asymm]

/-- On nonpositive reals, `oddRoot k x = -((-x) ^ (1 / k))` for $k \ge 1$. -/
theorem oddRoot_of_nonpos {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ≤ 0) :
    oddRoot k x = -((-x) ^ (1 / (k : ℝ))) := by
  have h1 := oddRoot_neg k (-x); rwa [neg_neg, oddRoot_of_nonneg hk (neg_nonneg.mpr hx)] at h1

private lemma rpow_one_div_pow_nat {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / (k : ℝ))) ^ k = x := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hk0, Real.rpow_one]

private lemma pow_nat_rpow_one_div {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ k) ^ (1 / (k : ℝ)) = x := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div_cancel hk0, Real.rpow_one]

/-- Raising `oddRoot k x` to an odd power $k$ recovers $x$. -/
theorem oddRoot_pow {k : ℕ} (hk : Odd k) (x : ℝ) : (oddRoot k x) ^ k = x := by
  rcases le_total 0 x with hx | hx
  · rw [oddRoot_of_nonneg hk.pos hx, rpow_one_div_pow_nat hk.pos hx]
  · rw [oddRoot_of_nonpos hk.pos hx, hk.neg_pow,
      rpow_one_div_pow_nat hk.pos (neg_nonneg.mpr hx), neg_neg]

/-- `oddRoot k (x ^ k) = x` for odd $k$. -/
theorem pow_oddRoot {k : ℕ} (hk : Odd k) (x : ℝ) : oddRoot k (x ^ k) = x := by
  rcases le_total 0 x with hx | hx
  · rw [oddRoot_of_nonneg hk.pos (pow_nonneg hx k), pow_nat_rpow_one_div hk.pos hx]
  · rw [show x ^ k = -((-x) ^ k) by rw [hk.neg_pow, neg_neg], oddRoot_neg,
      oddRoot_of_nonneg hk.pos (pow_nonneg (neg_nonneg.mpr hx) k),
      pow_nat_rpow_one_div hk.pos (neg_nonneg.mpr hx), neg_neg]

/-- Equivalence `oddRoot k x = y ↔ x = y ^ k` for odd $k$. -/
theorem oddRoot_eq_iff {k : ℕ} (hk : Odd k) (x y : ℝ) : oddRoot k x = y ↔ x = y ^ k :=
  ⟨by rintro rfl; exact (oddRoot_pow hk x).symm, by rintro rfl; exact pow_oddRoot hk y⟩

/-- Absolute value of `oddRoot k x` for $k \ge 1$. -/
theorem abs_oddRoot {k : ℕ} (hk : 1 ≤ k) (x : ℝ) : |oddRoot k x| = |x| ^ (1 / (k : ℝ)) := by
  rcases le_total 0 x with hx | hx
  · rw [oddRoot_of_nonneg hk hx, abs_of_nonneg (Real.rpow_nonneg hx _), abs_of_nonneg hx]
  · rw [oddRoot_of_nonpos hk hx, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hx) _), abs_of_nonpos hx]

/-- `oddRoot k x ≠ 0 ↔ x ≠ 0` for $k \ge 1$. -/
theorem oddRoot_ne_zero_iff {k : ℕ} (hk : 1 ≤ k) (x : ℝ) : oddRoot k x ≠ 0 ↔ x ≠ 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← abs_ne_zero, abs_oddRoot hk, Real.rpow_ne_zero (abs_nonneg x) (by positivity), abs_ne_zero]

/-- `0 < oddRoot k x ↔ 0 < x` for $k \ge 1$. -/
theorem oddRoot_pos_iff {k : ℕ} (hk : 1 ≤ k) (x : ℝ) : 0 < oddRoot k x ↔ 0 < x := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · rw [oddRoot_of_nonneg hk hx.le]; exact ⟨fun _ ↦ hx, fun _ ↦ Real.rpow_pos_of_pos hx _⟩
  · simp
  · rw [oddRoot_of_nonpos hk hx.le]
    have hp : 0 < (-x) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos (neg_pos.mpr hx) _
    exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- `oddRoot k x < 0 ↔ x < 0` for $k \ge 1$. -/
theorem oddRoot_neg_iff {k : ℕ} (hk : 1 ≤ k) (x : ℝ) : oddRoot k x < 0 ↔ x < 0 := by
  have h := oddRoot_pos_iff hk (-x); rwa [oddRoot_neg, neg_pos, neg_pos] at h

/-- Continuity of `oddRoot k` on $\mathbb{R}$ for $k \ge 1$. -/
theorem continuous_oddRoot {k : ℕ} (hk : 1 ≤ k) : Continuous (oddRoot k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnn : 0 ≤ 1 / (k : ℝ) := by positivity
  rw [continuous_iff_continuousAt]; intro x; rcases lt_trichotomy 0 x with hx | rfl | hx
  · exact ((continuous_id.rpow_const fun _ ↦ Or.inr hnn).continuousAt).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds hx) fun _ (hy : 0 < _) ↦ oddRoot_of_nonneg hk hy.le)
  · rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε ^ (k : ℝ), Real.rpow_pos_of_pos hε _, fun {y} hy ↦ ?_⟩
    rw [oddRoot_zero, Real.dist_eq, sub_zero, abs_oddRoot hk]; rw [Real.dist_eq, sub_zero] at hy
    exact (Real.rpow_lt_rpow (abs_nonneg y) hy (by positivity)).trans_eq
      (by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hk_pos.ne', Real.rpow_one])
  · exact (continuous_id.neg.rpow_const fun _ ↦ Or.inr hnn).neg.continuousAt.congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds hx) fun _ (hy : _ < 0) ↦ oddRoot_of_nonpos hk hy.le)

/-- Derivative of `oddRoot k` away from zero. -/
theorem hasDerivAt_oddRoot {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (oddRoot k) ((1 / (k : ℝ)) * |x| ^ (1 / (k : ℝ) - 1)) x := by
  rcases hx.lt_or_gt with hneg | hpos
  · have h3 := ((Real.hasDerivAt_rpow_const (x := -x) (p := 1 / (k : ℝ))
      (Or.inl (neg_pos.mpr hneg).ne')).comp x (hasDerivAt_id' x).neg).neg
    rw [show -((1 / (k : ℝ)) * (-x) ^ (1 / (k : ℝ) - 1) * (-1)) =
      (1 / (k : ℝ)) * |x| ^ (1 / (k : ℝ) - 1) by rw [abs_of_neg hneg]; ring] at h3
    exact h3.congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds hneg) fun _ (hy : _ < 0) ↦ oddRoot_of_nonpos hk hy.le)
  · rw [abs_of_pos hpos]; exact (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds hpos) fun _ (hy : 0 < _) ↦ oddRoot_of_nonneg hk hy.le)

/-- Smoothness of `oddRoot k` away from zero. -/
theorem contDiffAt_oddRoot {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x ≠ 0) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (oddRoot k) x := by
  rcases hx.lt_or_gt with hneg | hpos
  · exact (((Real.contDiffAt_rpow_const_of_ne (neg_pos.mpr hneg).ne').comp x
      contDiff_id.neg.contDiffAt).neg).congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds hneg) fun _ (hy : _ < 0) ↦ oddRoot_of_nonpos hk hy.le)
  · exact (Real.contDiffAt_rpow_const_of_ne hpos.ne').congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds hpos) fun _ (hy : 0 < _) ↦ oddRoot_of_nonneg hk hy.le)

/-- Uniform Lipschitz bound on `oddRoot k` for inputs of the same sign and magnitude $\ge M > 0$. -/
theorem abs_oddRoot_sub_le {k : ℕ} (hk : 1 ≤ k) {M x y : ℝ}
    (hM : 0 < M) (hx : M ≤ |x|) (hy : M ≤ |y|) (hsign : 0 ≤ x * y) :
    |oddRoot k x - oddRoot k y| ≤ (1 / (k : ℝ)) * M ^ (1 / (k : ℝ) - 1) * |x - y| := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos_case {a b : ℝ} (ha : M ≤ a) (hb : M ≤ b) :
      |oddRoot k a - oddRoot k b| ≤ (1 / (k : ℝ)) * M ^ (1 / (k : ℝ) - 1) * |a - b| := by
    have hexp : 1 / (k : ℝ) - 1 ≤ 0 := by
      linarith [div_le_one_of_le₀ (Nat.one_le_cast.mpr hk) hk_pos.le]
    have hbd : ∀ z ∈ Set.uIcc a b,
        ‖(1 / (k : ℝ)) * |z| ^ (1 / (k : ℝ) - 1)‖ ≤ (1 / (k : ℝ)) * M ^ (1 / (k : ℝ) - 1) := by
      intro z hz; have hMz : M ≤ z := (le_min ha hb).trans hz.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos zero_lt_one hk_pos),
        abs_of_pos (hM.trans_le hMz), abs_of_pos (Real.rpow_pos_of_pos (hM.trans_le hMz) _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hM hMz hexp) (by positivity)
    rw [abs_sub_comm (oddRoot k a), abs_sub_comm a]
    simpa [Real.norm_eq_abs] using (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z (hz : z ∈ Set.uIcc a b) ↦ (hasDerivAt_oddRoot hk
        (hM.trans_le ((le_min ha hb).trans hz.1)).ne').hasDerivWithinAt)
      hbd left_mem_uIcc right_mem_uIcc
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hx; linarith
  have hy0 : y ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hy; linarith
  rcases hx0.lt_or_gt with hxneg | hxpos
  · have hyneg : y < 0 := by
      by_contra hge; push Not at hge
      linarith [mul_neg_of_neg_of_pos hxneg (lt_of_le_of_ne hge hy0.symm)]
    rw [abs_of_neg hxneg] at hx; rw [abs_of_neg hyneg] at hy; have h := hpos_case hx hy
    rwa [oddRoot_neg, oddRoot_neg, neg_sub_neg, abs_sub_comm (oddRoot k y),
      neg_sub_neg, abs_sub_comm y] at h
  · have hypos : 0 < y := by
      by_contra hle; push Not at hle
      linarith [mul_neg_of_pos_of_neg hxpos (lt_of_le_of_ne hle hy0)]
    rw [abs_of_pos hxpos] at hx; rw [abs_of_pos hypos] at hy; exact hpos_case hx hy

/-! ### 2. Volterra Integral Operators and Analytical Helpers -/

/-- Auxiliary integral operator $F(v)(s)$ from . -/
def volterraF (n k : ℕ) (α β : ℝ) (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s = 0 then 0 else s ^ k * ((β / α) * v s +
    (1 - (n : ℝ) * β / α) * s ^ (-(n : ℝ)) * ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * v τ)

/-- Definitional unfolding of `volterraF`. -/
theorem volterraF_def (n k : ℕ) (α β : ℝ) (v : ℝ → ℝ) (s : ℝ) :
    volterraF n k α β v s = if s = 0 then 0 else s ^ k * ((β / α) * v s +
      (1 - (n : ℝ) * β / α) * s ^ (-(n : ℝ)) * ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * v τ) := (rfl)

/-- At $s = 0$, `volterraF` vanishes. -/
@[simp, grind =] theorem volterraF_zero (n k : ℕ) (α β : ℝ) (v : ℝ → ℝ) :
    volterraF n k α β v 0 = 0 := by simp [volterraF]

/-- Evaluation of `volterraF` for $s > 0$ using $(s^n)^{-1}$. -/
theorem volterraF_of_pos (n k : ℕ) (α β : ℝ) (v : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    volterraF n k α β v s = s ^ k * ((β / α) * v s +
      (1 - (n : ℝ) * β / α) * (s ^ n)⁻¹ * ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * v τ) := by
  rw [volterraF, ite_eq_right_iff.mpr fun h ↦ absurd h hs.ne', Real.rpow_neg hs.le,
    Real.rpow_natCast]

/-- Nonlinear root operator $G(s) = \mathrm{oddRoot}_k(\alpha s / c_{n,k})$
from . -/
def volterraG (n k : ℕ) (α s : ℝ) : ℝ := oddRoot k (α * s / hessianRadialConst n k)

/-- Definitional unfolding of `volterraG`. -/
theorem volterraG_def (n k : ℕ) (α s : ℝ) :
    volterraG n k α s = oddRoot k (α * s / hessianRadialConst n k) := (rfl)

/-- At $s = 0$, `volterraG` vanishes. -/
@[simp, grind =] theorem volterraG_zero (n k : ℕ) (α : ℝ) : volterraG n k α 0 = 0 := by
  simp [volterraG]

/-- Volterra fixed-point operator $\mathcal{J}(\varphi)(r) = a - \int_0^r G(F(\varphi)(s))\,ds$
from . -/
def volterraOp (n k : ℕ) (α β a : ℝ) (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  a - ∫ s in (0 : ℝ)..r, volterraG n k α (volterraF n k α β φ s)

/-- Definitional unfolding of `volterraOp`. -/
theorem volterraOp_def (n k : ℕ) (α β a : ℝ) (φ : ℝ → ℝ) (r : ℝ) : volterraOp n k α β a φ r =
    a - ∫ s in (0 : ℝ)..r, volterraG n k α (volterraF n k α β φ s) := (rfl)

/-- At $r = 0$, `volterraOp` evaluates to $a$. -/
@[simp, grind =] theorem volterraOp_zero (n k : ℕ) (α β a : ℝ) (φ : ℝ → ℝ) :
    volterraOp n k α β a φ 0 = a := by simp [volterraOp]

private lemma integral_pow_sub_one {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) = s ^ n / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ by simpa [mul_div_cancel_left₀ _ hn0] using (hasDerivAt_pow n τ).div_const (n : ℝ))
    ((continuous_pow (n - 1)).intervalIntegrable 0 s)]
  simp [zero_pow (by omega : n ≠ 0)]

private lemma eq_const_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) :
    f b = f a := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hf hf'
    rcases div_eq_zero_iff.mp hslope.symm with hsub | hden
    · exact sub_eq_zero.mp hsub
    · linarith

private lemma tendsto_nhdsGT_zero_of_continuousOn {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (Set.Ico 0 R)) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
  (hf 0 ⟨le_rfl, hR⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with _ h1 h2
    exact ⟨h1.le, h2⟩))

private lemma hasDerivAt_integral_of_continuousOn {g : ℝ → ℝ} (R r : ℝ)
    (hg : ContinuousOn g (Set.Icc 0 R)) (hr : r ∈ Set.Ioo 0 R) :
    HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) (g r) r :=
  intervalIntegral.integral_hasDerivAt_right
    ((hg.mono (Set.Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
    ((hg.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
    ((hg r ⟨hr.1.le, hr.2.le⟩).continuousAt (Icc_mem_nhds hr.1 hr.2))

private lemma intervalIntegrable_pow_mul (m : ℕ) {s R : ℝ} (hs0 : 0 ≤ s) (hsR : s ≤ R)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 R)) :
    IntervalIntegrable (fun τ ↦ τ ^ m * h τ) volume 0 s :=
  ((continuous_pow m).continuousOn.mul
    (hh.mono (Set.Icc_subset_Icc_right hsR))).intervalIntegrable_of_Icc hs0

private lemma integral_pow_mul_sub_const {n : ℕ} (hn : 1 ≤ n) {s R : ℝ} (a : ℝ)
    (hs0 : 0 ≤ s) (hsR : s ≤ R) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc 0 R)) :
    ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * (φ τ - a) =
      (∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * φ τ) - a * (s ^ n / (n : ℝ)) := by
  have h1 : ∫ τ in (0 : ℝ)..s, (τ ^ (n - 1) * φ τ - τ ^ (n - 1) * a) =
      (∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * φ τ) - ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * a :=
    intervalIntegral.integral_sub (intervalIntegrable_pow_mul _ hs0 hsR hφ)
      (((continuous_pow (n - 1)).mul continuous_const).intervalIntegrable 0 s)
  simpa only [mul_sub, intervalIntegral.integral_mul_const, integral_pow_sub_one hn s,
    mul_comm (s ^ n / (n : ℝ)) a] using h1

private lemma intervalIntegral_abs_mul_pow_le {n : ℕ} (hn : 1 ≤ n) {s R : ℝ} (B : ℝ)
    (hs0 : 0 ≤ s) (hsR : s ≤ R) {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Icc 0 R)) (hh_bd : ∀ τ ∈ Set.Icc 0 s, |h τ| ≤ B) :
    |∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * h τ| ≤ B * (s ^ n / (n : ℝ)) :=
  (intervalIntegral.abs_integral_le_integral_abs hs0).trans
    ((intervalIntegral.integral_mono_on hs0 (intervalIntegrable_pow_mul _ hs0 hsR hh_cont).abs
      (((continuous_pow (n - 1)).mul continuous_const).intervalIntegrable 0 s) fun τ hτ ↦ by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hτ.1 _)]
        exact mul_le_mul_of_nonneg_left (hh_bd τ hτ) (pow_nonneg hτ.1 _)).trans_eq
      (by dsimp only [Pi.mul_apply]; rw [intervalIntegral.integral_mul_const,
        integral_pow_sub_one hn s, mul_comm]))

private lemma integral_pow_mul_const_bounds {n : ℕ} (hn : 1 ≤ n) {s R a δ : ℝ}
    (hs0 : 0 ≤ s) (hsR : s ≤ R) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc 0 R))
    (hbd : ∀ t ∈ Set.Icc 0 R, |φ t - a| ≤ δ) :
    (a - δ) * (s ^ n / (n : ℝ)) ≤ ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * φ τ ∧
      ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * φ τ ≤ (a + δ) * (s ^ n / (n : ℝ)) := by
  have h1 := intervalIntegral_abs_mul_pow_le hn δ hs0 hsR (hφ.sub continuousOn_const)
    fun τ hτ ↦ hbd τ ⟨hτ.1, hτ.2.trans hsR⟩
  dsimp only [Pi.sub_apply] at h1; rw [integral_pow_mul_sub_const hn a hs0 hsR hφ, abs_le] at h1
  exact ⟨by linarith, by linarith⟩

private lemma integral_abs_le_const_mul_id {g : ℝ → ℝ} {C r : ℝ} (hr : 0 ≤ r)
    (hg : IntervalIntegrable g volume 0 r) (hpt : ∀ s ∈ Set.Icc 0 r, |g s| ≤ C * s) :
    |∫ s in (0 : ℝ)..r, g s| ≤ (1 / 2) * C * r ^ 2 :=
  (intervalIntegral.abs_integral_le_integral_abs hr).trans
    ((intervalIntegral.integral_mono_on hr hg.abs
      ((continuous_const.mul continuous_id).intervalIntegrable 0 r) hpt).trans_eq
      (by dsimp only [Pi.mul_apply, id_eq]; rw [intervalIntegral.integral_const_mul,
        integral_id]; ring))

private lemma integral_abs_le_const_Icc {g : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (hpt : ∀ s ∈ Set.Icc a b, |g s| ≤ C) :
    |∫ s in a..b, g s| ≤ C * (b - a) :=
  (intervalIntegral.abs_integral_le_integral_abs hab).trans
    ((intervalIntegral.integral_mono_on hab hg.abs (continuous_const.intervalIntegrable a b)
      hpt).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]))

private lemma continuousOn_integral_Icc {g : ℝ → ℝ} {ρ : ℝ} (hg : ContinuousOn g (Set.Icc 0 ρ)) :
    ContinuousOn (fun r ↦ ∫ s in (0 : ℝ)..r, g s) (Set.Icc 0 ρ) := by
  have hgi : ∀ u v : ℝ, IntervalIntegrable ((Set.Icc 0 ρ).indicator g) volume u v := fun _ _ ↦
    (hg.integrableOn_Icc.integrable_indicator measurableSet_Icc).intervalIntegrable
  refine (intervalIntegral.continuous_primitive hgi 0).continuousOn.congr fun r hr ↦
    intervalIntegral.integral_congr fun s hs ↦ ?_
  simp only [Set.uIcc_of_le hr.1] at hs
  exact (Set.indicator_of_mem (⟨hs.1, hs.2.trans hr.2⟩ : s ∈ Set.Icc (0 : ℝ) ρ) g).symm

/-- Pointwise bound $|F(\varphi)(s)| \le (|\beta/\alpha| + |1/n - \beta/\alpha|) B s^k$ on
$[0, \rho]$ when $|\varphi| \le B$. -/
theorem volterraF_abs_le (n k : ℕ) (hn : 1 ≤ n) (α β : ℝ) {φ : ℝ → ℝ} {ρ B : ℝ}
    (hB : 0 ≤ B) (hφ_cont : ContinuousOn φ (Set.Icc 0 ρ))
    (hφ_bd : ∀ t ∈ Set.Icc 0 ρ, |φ t| ≤ B) {s : ℝ} (hs : s ∈ Set.Icc 0 ρ) :
    |volterraF n k α β φ s| ≤ (|β / α| + |(1 : ℝ) / (n : ℝ) - β / α|) * B * s ^ k := by
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · rw [volterraF_zero, abs_zero]; positivity
  · rw [volterraF_of_pos n k α β φ hs_pos, abs_mul, abs_of_pos (pow_pos hs_pos k), mul_comm (s ^ k)]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hs_pos.le k)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h_int := intervalIntegral_abs_mul_pow_le hn B hs_pos.le hs.2 hφ_cont
      fun τ hτ ↦ hφ_bd τ ⟨hτ.1, hτ.2.trans hs.2⟩
    have hcoeff : |(1 - (n : ℝ) * β / α) * (s ^ n)⁻¹| * (B * (s ^ n / (n : ℝ))) =
        |(1 : ℝ) / (n : ℝ) - β / α| * B := by
      have h1 : (1 - (n : ℝ) * β / α) * (n : ℝ)⁻¹ = (1 : ℝ) / (n : ℝ) - β / α := by
        field_simp [hn_pos.ne']
      rw [abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hs_pos n)), div_eq_mul_inv,
        ← h1, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      calc |1 - (n : ℝ) * β / α| * (s ^ n)⁻¹ * (B * (s ^ n * (n : ℝ)⁻¹))
          = |1 - (n : ℝ) * β / α| * (n : ℝ)⁻¹ * B * ((s ^ n)⁻¹ * s ^ n) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero n hs_pos.ne'), mul_one]
    have htri := abs_add_le ((β / α) * φ s)
      ((1 - (n : ℝ) * β / α) * (s ^ n)⁻¹ * ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * φ τ)
    rw [abs_mul, abs_mul] at htri
    linarith [mul_le_mul_of_nonneg_left (hφ_bd s hs) (abs_nonneg (β / α)),
      mul_le_mul_of_nonneg_left h_int (abs_nonneg ((1 - (n : ℝ) * β / α) * (s ^ n)⁻¹))]

/-- Continuity of `volterraF n k α β φ` on $[0, \rho]$. -/
theorem continuousOn_volterraF {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (α β : ℝ)
    {φ : ℝ → ℝ} {ρ : ℝ} (hφ : ContinuousOn φ (Set.Icc 0 ρ)) :
    ContinuousOn (volterraF n k α β φ) (Set.Icc 0 ρ) := by
  intro s hs; rcases hs.1.eq_or_lt with rfl | hs_pos
  · by_cases hρ : ρ = 0
    · subst hρ; rw [Set.Icc_self]; exact continuousWithinAt_singleton
    · obtain ⟨M, hM⟩ :=
        (ConditionallyCompleteLinearOrder.isCompact_Icc (0 : ℝ) ρ).exists_bound_of_continuousOn hφ
      set C : ℝ := (|β / α| + |(1 : ℝ) / (n : ℝ) - β / α|) * max M 0
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      refine ⟨min ρ ((ε / (C + 1)) ^ (1 / (k : ℝ))),
        lt_min (lt_of_le_of_ne hs.2 (Ne.symm hρ)) (Real.rpow_pos_of_pos (by positivity) _),
        fun {t} ht hdist ↦ ?_⟩
      rw [volterraF_zero, Real.dist_eq, sub_zero] at *; rw [abs_of_nonneg ht.1] at hdist
      have hpow : t ^ k < ε / (C + 1) :=
        (pow_lt_pow_left₀ (lt_of_lt_of_le hdist (min_le_right _ _)) ht.1 (by omega)).trans_eq
          (rpow_one_div_pow_nat hk (by positivity))
      calc |volterraF n k α β φ t| ≤ C * t ^ k :=
            volterraF_abs_le n k hn α β (le_max_right M 0) hφ
              (fun u hu ↦ (Real.norm_eq_abs _ ▸ hM u hu).trans (le_max_left M 0)) ht
        _ ≤ (C + 1) * t ^ k := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht.1 k)
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hpow (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
  · have hF_aux : ContinuousWithinAt (fun t ↦ t ^ k * ((β / α) * φ t +
        (1 - (n : ℝ) * β / α) * (t ^ n)⁻¹ * ∫ τ in (0 : ℝ)..t, τ ^ (n - 1) * φ τ))
        (Set.Icc 0 ρ) s :=
      ((continuous_pow k).continuousWithinAt).mul ((continuousWithinAt_const.mul (hφ s hs)).add
        ((continuousWithinAt_const.mul
          ((continuous_pow n).continuousWithinAt.inv₀ (pow_ne_zero n hs_pos.ne'))).mul
          (continuousOn_integral_Icc ((continuous_pow (n - 1)).continuousOn.mul hφ) s hs)))
    have hev : volterraF n k α β φ =ᶠ[𝓝[Set.Icc 0 ρ] s] _ :=
      Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs_pos))
        fun _ ht ↦ volterraF_of_pos n k α β φ ht
    exact hF_aux.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hs)

/-- Continuity of $s \mapsto G(F(\varphi)(s))$ on $[0, \rho]$. -/
theorem continuousOn_volterraG_comp {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (α β : ℝ)
    {φ : ℝ → ℝ} {ρ : ℝ} (hφ : ContinuousOn φ (Set.Icc 0 ρ)) :
    ContinuousOn (fun s ↦ volterraG n k α (volterraF n k α β φ s)) (Set.Icc 0 ρ) :=
  ((continuous_oddRoot hk).comp
    ((continuous_const.mul continuous_id).div_const _)).comp_continuousOn
    (continuousOn_volterraF hk hn α β hφ)

private lemma intervalIntegrable_volterraGF {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (α β : ℝ)
    {φ : ℝ → ℝ} {ρ r : ℝ} (hφ : ContinuousOn φ (Set.Icc 0 ρ)) (hr0 : 0 ≤ r) (hrρ : r ≤ ρ) :
    IntervalIntegrable (fun s ↦ volterraG n k α (volterraF n k α β φ s)) volume 0 r :=
  ((continuousOn_volterraG_comp hk hn α β hφ).mono
    (Set.Icc_subset_Icc_right hrρ)).intervalIntegrable_of_Icc hr0

/-- Continuity of $\mathcal{J}(\varphi)$ on $[0, \rho]$. -/
theorem continuousOn_volterraOp {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (α β a : ℝ)
    {φ : ℝ → ℝ} {ρ : ℝ} (hφ : ContinuousOn φ (Set.Icc 0 ρ)) :
    ContinuousOn (volterraOp n k α β a φ) (Set.Icc 0 ρ) :=
  (continuousOn_const (c := a)).sub
    (continuousOn_integral_Icc (continuousOn_volterraG_comp hk hn α β hφ))

/-! ### 3. Coercivity and Contraction Estimates -/

/-- Exact decomposition $F(\varphi)(s) - \frac{a}{n} s^k$ around $a$ for $s > 0$ and $n \ge 1$. -/
theorem volterraF_sub_const_eq {n k : ℕ} (hn : 1 ≤ n) (α β a : ℝ)
    {φ : ℝ → ℝ} {ρ : ℝ} (hφ : ContinuousOn φ (Set.Icc 0 ρ))
    {s : ℝ} (hs_pos : 0 < s) (hs_le : s ≤ ρ) :
    volterraF n k α β φ s - (a / (n : ℝ)) * s ^ k =
      s ^ k * ((β / α) * (φ s - a) +
        (1 - (n : ℝ) * β / α) * (s ^ n)⁻¹ * ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * (φ τ - a)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [volterraF_of_pos n k α β φ hs_pos, integral_pow_mul_sub_const hn a hs_pos.le hs_le hφ]
  have hcancel : (s ^ n)⁻¹ * (a * (s ^ n / (n : ℝ))) = a / (n : ℝ) := by
    field_simp [pow_ne_zero n hs_pos.ne', hn0]
  have hlin : (β / α) * a + (1 - (n : ℝ) * β / α) * (a / (n : ℝ)) = a / (n : ℝ) := by
    field_simp [hn0]; ring
  linear_combination s ^ k * (1 - (n : ℝ) * β / α) * hcancel + s ^ k * hlin

/-- Universal positive coercivity and upper bound on $F(\varphi)(s)$. -/
theorem volterraF_coercive_and_upper {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {α β a ρ δ : ℝ}
    (hδ : δ ≤ a / (2 * (1 + 2 * |(n : ℝ) * β / α - 1|)))
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Icc 0 ρ))
    (hφ_bd : ∀ t ∈ Set.Icc 0 ρ, |φ t - a| ≤ δ) {s : ℝ} (hs : s ∈ Set.Icc 0 ρ) :
    (a / (2 * (n : ℝ))) * s ^ k ≤ volterraF n k α β φ s ∧
      volterraF n k α β φ s ≤ (3 * a / (2 * (n : ℝ))) * s ^ k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · simp [zero_pow (by omega : k ≠ 0)]
  · have hδ0 : 0 ≤ δ := (abs_nonneg (φ s - a)).trans (hφ_bd s hs)
    have hdiff := volterraF_abs_le n k hn α β hδ0 (hφ_cont.sub continuousOn_const) hφ_bd hs
    have htri := abs_add_le ((n : ℝ) * β / α - 1) 1
    rw [abs_one, show (n : ℝ) * β / α - 1 + 1 = (n : ℝ) * β / α by ring] at htri
    have h1 : |β / α| = |(n : ℝ) * β / α| / (n : ℝ) := by
      rw [show β / α = ((n : ℝ) * β / α) / (n : ℝ) by field_simp [hn_pos.ne'],
        abs_div, abs_of_pos hn_pos]
    have h2 : |(1 : ℝ) / (n : ℝ) - β / α| = |(n : ℝ) * β / α - 1| / (n : ℝ) := by
      rw [show (1 : ℝ) / (n : ℝ) - β / α = -((n : ℝ) * β / α - 1) / (n : ℝ) by
          field_simp [hn_pos.ne']; ring, abs_div, abs_neg, abs_of_pos hn_pos]
    have hcoeff_le : |β / α| + |(1 : ℝ) / (n : ℝ) - β / α| ≤
        (1 + 2 * |(n : ℝ) * β / α - 1|) / (n : ℝ) := by
      rw [h1, h2, ← add_div]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have hδ_mul : (1 + 2 * |(n : ℝ) * β / α - 1|) * δ ≤ a / 2 := by
      linarith [(le_div_iff₀' (by positivity : 0 < 2 * (1 + 2 * |(n : ℝ) * β / α - 1|))).mp hδ]
    have habs_sub : |volterraF n k α β φ s - (a / (n : ℝ)) * s ^ k| ≤
        (a / (2 * (n : ℝ))) * s ^ k := by
      rw [volterraF_sub_const_eq hn α β a hφ_cont hs_pos hs.2,
        ← volterraF_of_pos n k α β (fun t ↦ φ t - a) hs_pos]
      calc |volterraF n k α β (fun t ↦ φ t - a) s|
          ≤ ((1 + 2 * |(n : ℝ) * β / α - 1|) / (n : ℝ)) * δ * s ^ k := hdiff.trans (by gcongr)
        _ ≤ (a / 2) / (n : ℝ) * s ^ k := by rw [div_mul_eq_mul_div]; gcongr
        _ = (a / (2 * (n : ℝ))) * s ^ k := by ring
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs_sub
    exact ⟨by linarith [show (a / (n : ℝ)) * s ^ k - (a / (2 * (n : ℝ))) * s ^ k =
      (a / (2 * (n : ℝ))) * s ^ k by ring], by linarith [show (a / (n : ℝ)) * s ^ k +
      (a / (2 * (n : ℝ))) * s ^ k = (3 * a / (2 * (n : ℝ))) * s ^ k by ring]⟩

/-- Exact two-branch lower bound  from the Appendix for
$\alpha, \beta > 0$. -/
theorem volterraF_lower_bound_paper {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {α β a ρ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a)
    (hδ : if (n : ℝ) * β / α < 1 then δ < a / 2
      else δ < (a / 2) * (1 / (2 * ((n : ℝ) * β / α) - 1)))
    {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Icc 0 ρ))
    (hφ_bd : ∀ t ∈ Set.Icc 0 ρ, |φ t - a| ≤ δ) {s : ℝ} (hs : s ∈ Set.Icc 0 ρ) :
    (if a < 1 then a ^ 2 / (2 * (n : ℝ))
      else if a = 1 then 1 / (2 * (n : ℝ)) else a / (2 * (n : ℝ))) * s ^ k ≤
      volterraF n k α β φ s := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_le : (if a < 1 then a ^ 2 / (2 * (n : ℝ))
      else if a = 1 then 1 / (2 * (n : ℝ)) else a / (2 * (n : ℝ))) ≤ a / (2 * (n : ℝ)) := by
    split_ifs with h1 h2
    · exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    · subst h2; exact le_rfl
    · exact le_rfl
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · simp [zero_pow (by omega : k ≠ 0)]
  · refine (mul_le_mul_of_nonneg_right hA_le (pow_nonneg hs_pos.le k)).trans ?_
    obtain ⟨hint_lo, hint_hi⟩ := integral_pow_mul_const_bounds hn hs_pos.le hs.2 hφ_cont hφ_bd
    have h1 : a - δ ≤ φ s := by linarith [(abs_le.mp (hφ_bd s hs)).1]
    have hpos1 : 0 < β / α := div_pos hβ hα
    rw [volterraF_of_pos n k α β φ hs_pos, mul_comm (s ^ k)]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hs_pos.le k)
    by_cases hbranch : (n : ℝ) * β / α < 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbranch h] at hδ
      have hpos2 : 0 < (1 - (n : ℝ) * β / α) * (s ^ n)⁻¹ :=
        mul_pos (sub_pos.mpr hbranch) (inv_pos.mpr (pow_pos hs_pos n))
      have hsum : (β / α) * (a - δ) +
          (1 - (n : ℝ) * β / α) * (s ^ n)⁻¹ * ((a - δ) * (s ^ n / (n : ℝ))) =
          (a - δ) / (n : ℝ) := by field_simp [hn_pos.ne', pow_ne_zero n hs_pos.ne']; ring
      have hle1 : a / (2 * (n : ℝ)) ≤ (a - δ) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
      linarith [show (β / α) * (a - δ) +
        (1 - (n : ℝ) * β / α) * (s ^ n)⁻¹ * ((a - δ) * (s ^ n / (n : ℝ))) ≤
        (β / α) * φ s +
          (1 - (n : ℝ) * β / α) * (s ^ n)⁻¹ * ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * φ τ by gcongr]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbranch] at hδ; push Not at hbranch
      have hnonpos2 : (1 - (n : ℝ) * β / α) * (s ^ n)⁻¹ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbranch)
          (inv_nonneg.mpr (pow_nonneg hs_pos.le n))
      have hsum : (β / α) * (a - δ) +
          (1 - (n : ℝ) * β / α) * (s ^ n)⁻¹ * ((a + δ) * (s ^ n / (n : ℝ))) =
          (a - δ * (2 * ((n : ℝ) * β / α) - 1)) / (n : ℝ) := by
        field_simp [hn_pos.ne', pow_ne_zero n hs_pos.ne']; ring
      have hden_pos : 0 < 2 * ((n : ℝ) * β / α) - 1 := by linarith
      have hδ_mul : δ * (2 * ((n : ℝ) * β / α) - 1) < a / 2 := by
        linarith [(lt_div_iff₀ hden_pos).mp (by simpa [one_div, div_eq_mul_inv] using hδ)]
      have hle1 : a / (2 * (n : ℝ)) ≤ (a - δ * (2 * ((n : ℝ) * β / α) - 1)) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
      have hmul2 := mul_le_mul_of_nonpos_left hint_hi hnonpos2
      linarith [show (β / α) * (a - δ) +
        (1 - (n : ℝ) * β / α) * (s ^ n)⁻¹ * ((a + δ) * (s ^ n / (n : ℝ))) ≤
        (β / α) * φ s +
          (1 - (n : ℝ) * β / α) * (s ^ n)⁻¹ * ∫ τ in (0 : ℝ)..s, τ ^ (n - 1) * φ τ by gcongr]

/-- Lipschitz estimate  for $F(\varphi) - F(\psi)$ on $[0, \rho]$. -/
theorem volterraF_sub_abs_le (n k : ℕ) (hn : 1 ≤ n) (α β : ℝ)
    {φ ψ : ℝ → ℝ} {ρ D : ℝ} (hD : 0 ≤ D)
    (hφ : ContinuousOn φ (Set.Icc 0 ρ)) (hψ : ContinuousOn ψ (Set.Icc 0 ρ))
    (hdiff : ∀ t ∈ Set.Icc 0 ρ, |φ t - ψ t| ≤ D) {s : ℝ} (hs : s ∈ Set.Icc 0 ρ) :
    |volterraF n k α β φ s - volterraF n k α β ψ s| ≤
      (|β / α| + |(1 : ℝ) / (n : ℝ) - β / α|) * D * s ^ k := by
  have hlin : volterraF n k α β φ s - volterraF n k α β ψ s =
      volterraF n k α β (fun t ↦ φ t - ψ t) s := by
    by_cases hs0 : s = 0
    · simp [hs0]
    · simp only [volterraF, ite_eq_right_iff.mpr fun h ↦ absurd h hs0, mul_sub]
      rw [intervalIntegral.integral_sub (intervalIntegrable_pow_mul _ hs.1 hs.2 hφ)
        (intervalIntegrable_pow_mul _ hs.1 hs.2 hψ)]; ring
  rw [hlin]; exact volterraF_abs_le n k hn α β hD (hφ.sub hψ) hdiff hs

/-- Invariance bound $|\mathcal{J}(\varphi)(r) - a| \le \frac{1}{2}
\left(\frac{|\alpha| C}{c_{n,k}}\right)^{1/k} r^2$ for $r \in [0, \rho]$. -/
theorem volterraOp_self_map_bound {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {α β a ρ B : ℝ} (hB : 0 ≤ B) {φ : ℝ → ℝ} (hφ_cont : ContinuousOn φ (Set.Icc 0 ρ))
    (hφ_bd : ∀ t ∈ Set.Icc 0 ρ, |φ t| ≤ B) {r : ℝ} (hr : r ∈ Set.Icc 0 ρ) :
    |volterraOp n k α β a φ r - a| ≤
      (1 / 2) * (|α| * ((|β / α| + |(1 : ℝ) / (n : ℝ) - β / α|) * B) /
        hessianRadialConst n k) ^ (1 / (k : ℝ)) * r ^ 2 := by
  have hn : 1 ≤ n := hk.trans hkn
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk hkn
  set C : ℝ := (|β / α| + |(1 : ℝ) / (n : ℝ) - β / α|) * B
  rw [volterraOp, sub_sub_cancel_left, abs_neg]
  refine integral_abs_le_const_mul_id hr.1
    (intervalIntegrable_volterraGF hk hn α β hφ_cont hr.1 hr.2) fun s hs ↦ ?_
  have hF_bd := volterraF_abs_le n k hn α β hB hφ_cont hφ_bd ⟨hs.1, hs.2.trans hr.2⟩
  rw [volterraG, abs_oddRoot hk, abs_div, abs_mul, abs_of_pos hc_pos]
  have hmul_le : |α| * |volterraF n k α β φ s| / hessianRadialConst n k ≤
      (|α| * C / hessianRadialConst n k) * s ^ k := by
    have : |α| * |volterraF n k α β φ s| / hessianRadialConst n k ≤
        |α| * (C * s ^ k) / hessianRadialConst n k := by gcongr
    linarith [show |α| * (C * s ^ k) / hessianRadialConst n k =
      (|α| * C / hessianRadialConst n k) * s ^ k by ring]
  calc (|α| * |volterraF n k α β φ s| / hessianRadialConst n k) ^ (1 / (k : ℝ))
      ≤ ((|α| * C / hessianRadialConst n k) * s ^ k) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hmul_le (by positivity)
    _ = (|α| * C / hessianRadialConst n k) ^ (1 / (k : ℝ)) * s := by
        rw [Real.mul_rpow (by positivity) (pow_nonneg hs.1 k), pow_nat_rpow_one_div hk hs.1]

/-- Contraction bound
on $[0, \rho]$. -/
theorem volterraOp_contraction_bound {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {α β a ρ δ D : ℝ} (hα : α ≠ 0) (ha : 0 < a)
    (hδ : δ ≤ a / (2 * (1 + 2 * |(n : ℝ) * β / α - 1|))) (hD : 0 ≤ D) {φ ψ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc 0 ρ)) (hψ_cont : ContinuousOn ψ (Set.Icc 0 ρ))
    (hφ_bd : ∀ t ∈ Set.Icc 0 ρ, |φ t - a| ≤ δ) (hψ_bd : ∀ t ∈ Set.Icc 0 ρ, |ψ t - a| ≤ δ)
    (hdiff : ∀ t ∈ Set.Icc 0 ρ, |φ t - ψ t| ≤ D) {r : ℝ} (hr : r ∈ Set.Icc 0 ρ) :
    |volterraOp n k α β a φ r - volterraOp n k α β a ψ r| ≤
      (((|β / α| + |(1 : ℝ) / (n : ℝ) - β / α|) / (2 * (k : ℝ))) *
        (|α| * a / (2 * (n : ℝ) * hessianRadialConst n k)) ^ (1 / (k : ℝ) - 1) *
        (|α| / hessianRadialConst n k)) * r ^ 2 * D := by
  have hn : 1 ≤ n := hk.trans hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < hessianRadialConst n k := hessianRadialConst_pos hk hkn
  set C_lip : ℝ := |β / α| + |(1 : ℝ) / (n : ℝ) - β / α|
  set A_low : ℝ := |α| * a / (2 * (n : ℝ) * hessianRadialConst n k)
  have hA_low_pos : 0 < A_low := by positivity
  set K_const : ℝ :=
    (C_lip / (2 * (k : ℝ))) * A_low ^ (1 / (k : ℝ) - 1) * (|α| / hessianRadialConst n k)
  have hint_φ := intervalIntegrable_volterraGF hk hn α β hφ_cont hr.1 hr.2
  have hint_ψ := intervalIntegrable_volterraGF hk hn α β hψ_cont hr.1 hr.2
  rw [show volterraOp n k α β a φ r - volterraOp n k α β a ψ r =
      ∫ s in (0 : ℝ)..r,
        (volterraG n k α (volterraF n k α β ψ s) - volterraG n k α (volterraF n k α β φ s)) by
      simp only [volterraOp]
      rw [sub_sub_sub_cancel_left, ← intervalIntegral.integral_sub hint_ψ hint_φ]]
  refine (integral_abs_le_const_mul_id (C := 2 * K_const * D)
    hr.1 (hint_ψ.sub hint_φ) fun s hs ↦ ?_).trans_eq (by ring)
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · simp
  · have hs_ρ : s ∈ Set.Icc 0 ρ := ⟨hs.1, hs.2.trans hr.2⟩
    have hFφ_lo := (volterraF_coercive_and_upper hk hn hδ hφ_cont hφ_bd hs_ρ).1
    have hFψ_lo := (volterraF_coercive_and_upper hk hn hδ hψ_cont hψ_bd hs_ρ).1
    have hF_diff := volterraF_sub_abs_le n k hn α β hD hφ_cont hψ_cont hdiff hs_ρ
    set M_s : ℝ := A_low * s ^ k
    have hM_s_pos : 0 < M_s := mul_pos hA_low_pos (pow_pos hs_pos k)
    have hA_eq : M_s = |α| * ((a / (2 * (n : ℝ))) * s ^ k) / hessianRadialConst n k := by
      dsimp only [M_s, A_low]; ring
    have hX_mag : M_s ≤ |α * volterraF n k α β φ s / hessianRadialConst n k| := by
      rw [abs_div, abs_mul, abs_of_pos hc_pos,
        abs_of_pos (lt_of_lt_of_le (by positivity) hFφ_lo), hA_eq]; gcongr
    have hY_mag : M_s ≤ |α * volterraF n k α β ψ s / hessianRadialConst n k| := by
      rw [abs_div, abs_mul, abs_of_pos hc_pos,
        abs_of_pos (lt_of_lt_of_le (by positivity) hFψ_lo), hA_eq]; gcongr
    have hsign : 0 ≤ (α * volterraF n k α β φ s / hessianRadialConst n k) *
        (α * volterraF n k α β ψ s / hessianRadialConst n k) := by
      have hF1 : 0 ≤ volterraF n k α β φ s := (by positivity : (0 : ℝ) ≤ _).trans hFφ_lo
      have hF2 : 0 ≤ volterraF n k α β ψ s := (by positivity : (0 : ℝ) ≤ _).trans hFψ_lo
      rw [show (α * volterraF n k α β φ s / hessianRadialConst n k) *
          (α * volterraF n k α β ψ s / hessianRadialConst n k) =
          α ^ 2 * volterraF n k α β φ s * volterraF n k α β ψ s /
            (hessianRadialConst n k) ^ 2 by ring]; positivity
    have hdiff_in : |α * volterraF n k α β φ s / hessianRadialConst n k -
        α * volterraF n k α β ψ s / hessianRadialConst n k| =
        (|α| / hessianRadialConst n k) * |volterraF n k α β φ s - volterraF n k α β ψ s| := by
      rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos hc_pos, mul_div_right_comm]
    have hpow_alg : M_s ^ (1 / (k : ℝ) - 1) * s ^ k = A_low ^ (1 / (k : ℝ) - 1) * s := by
      dsimp only [M_s]; rw [Real.mul_rpow hA_low_pos.le (pow_nonneg hs_pos.le k), mul_assoc]
      congr 1
      calc (s ^ k) ^ (1 / (k : ℝ) - 1) * s ^ k
          = (s ^ k) ^ (1 / (k : ℝ) - 1 + 1) := by
              rw [Real.rpow_add (pow_pos hs_pos k), Real.rpow_one]
        _ = s := by rw [sub_add_cancel, pow_nat_rpow_one_div hk hs_pos.le]
    rw [abs_sub_comm]
    calc |volterraG n k α (volterraF n k α β φ s) - volterraG n k α (volterraF n k α β ψ s)|
        ≤ (1 / (k : ℝ)) * M_s ^ (1 / (k : ℝ) - 1) *
            ((|α| / hessianRadialConst n k) *
              |volterraF n k α β φ s - volterraF n k α β ψ s|) := by
          rw [← hdiff_in]; exact abs_oddRoot_sub_le hk hM_s_pos hX_mag hY_mag hsign
      _ ≤ (1 / (k : ℝ)) * M_s ^ (1 / (k : ℝ) - 1) *
            ((|α| / hessianRadialConst n k) * (C_lip * D * s ^ k)) := by gcongr
      _ = (2 * K_const * D) * s := by
          rw [show (1 / (k : ℝ)) * M_s ^ (1 / (k : ℝ) - 1) *
            ((|α| / hessianRadialConst n k) * (C_lip * D * s ^ k)) =
            (1 / (k : ℝ)) * (|α| / hessianRadialConst n k) * C_lip * D *
              (M_s ^ (1 / (k : ℝ) - 1) * s ^ k) by ring, hpow_alg]; dsimp only [K_const]; ring


end Papers.arxiv_2305_19364
end
