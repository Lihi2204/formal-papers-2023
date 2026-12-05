module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Progress on the union-closed
   conjecture and offsprings in winter 2022-2023", arXiv:2306.12351v1,
   https://arxiv.org/abs/2306.12351. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12351.BoppanaEntropyBound
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Homogeneous Binary Entropy Step and Yuster's Threshold

This module formalizes the Chase–Lovett bivariate real binary entropy inequality
(`NAW.tex:202-203`), the homogeneous binary entropy step $\Delta(a, b)$ with its concavity and
product bounds, and Yuster's $k$-union-closed threshold $\psi_k$ (`NAW.tex:239`) from Sections 3–4
of Stijn Cambie's paper *Progress on the union-closed conjecture and offsprings in winter
2022-2023* (`arXiv:2306.12351v1`).

## Main definitions

* `binEntropyStep`: homogeneous binary entropy step
  $\Delta(a, b) = \mathrm{negMulLog}(a) + \mathrm{negMulLog}(b) - \mathrm{negMulLog}(a + b)$.
* `kUnionClosedThreshold`: Yuster's threshold $\psi_k \in [0, 1]$, defined for $k \ge 1$ as the
  unique root in $[0, 1]$ of $(1 - x)^k = x$ (and $0$ for $k = 0$).

## Main results

* `binEntropy_mul_ge_half_goldenRatio`: Chase–Lovett bivariate real binary entropy inequality
  $\frac{\phi}{2} \bigl(y \, \mathrm{binEntropy}(x) + x \, \mathrm{binEntropy}(y)\bigr) \le
  \mathrm{binEntropy}(x y)$ for all $x, y \in [0, 1]$.
* `binEntropyStep_add_le` and `sum_binEntropyStep_le`: concavity (superadditivity) bounds for
  `binEntropyStep`.
* `binEntropyStep_mul_ge`: product inequality
  $\frac{\phi}{2} \bigl(a_2 \Delta(a_1, b_1) + a_1 \Delta(a_2, b_2)\bigr) \le
  \Delta\bigl(a_1 a_2, (a_1 + b_1)(a_2 + b_2) - a_1 a_2\bigr)$.
* `existsUnique_kUnionClosedThreshold`, `kUnionClosedThreshold_one`, and
  `kUnionClosedThreshold_two`: existence, uniqueness, and base cases $\psi_1 = 1/2$ and
  $\psi_2 = \psi$.

## References

* Stijn Cambie, *Progress on the union-closed conjecture and offsprings in winter 2022-2023*,
  `arXiv:2306.12351v1` (`NAW.tex`).
-/

public section

open scoped Topology
open Set Filter

namespace Papers.arxiv_2306_12351

/-! ### 1. Chase–Lovett Bivariate Binary Entropy Inequality (`NAW.tex:202-203`) -/

private noncomputable def expBinEntropy (t : ℝ) : ℝ :=
  Real.exp t * Real.binEntropy (Real.exp (-t))

private noncomputable def expBinEntropyDeriv (t : ℝ) : ℝ :=
  -Real.exp t * Real.log (1 - Real.exp (-t))

private lemma continuous_expBinEntropy : Continuous expBinEntropy := by
  unfold expBinEntropy; fun_prop

private lemma hasDerivAt_expBinEntropy {t : ℝ} (ht : 0 < t) :
    HasDerivAt expBinEntropy (expBinEntropyDeriv t) t := by
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_lt1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd_neg : HasDerivAt (fun s : ℝ ↦ -s) (-1) t :=
    hasDerivAt_neg t
  have hd_exp_neg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
    (hd_neg.exp).congr_deriv (by ring)
  have hd_ent : HasDerivAt (fun s : ℝ ↦ Real.binEntropy (Real.exp (-s)))
      ((Real.log (1 - Real.exp (-t)) - Real.log (Real.exp (-t))) * (-Real.exp (-t))) t :=
    HasDerivAt.comp (h₂ := Real.binEntropy) (h := fun s : ℝ ↦ Real.exp (-s)) t
      (Real.hasDerivAt_binEntropy hexp_pos.ne' hexp_lt1.ne) hd_exp_neg
  have hd_prod : HasDerivAt expBinEntropy
      (Real.exp t * Real.binEntropy (Real.exp (-t)) +
        Real.exp t *
          ((Real.log (1 - Real.exp (-t)) - Real.log (Real.exp (-t))) * (-Real.exp (-t)))) t :=
    (Real.hasDerivAt_exp t).mul hd_ent
  refine hd_prod.congr_deriv ?_
  rw [expBinEntropyDeriv, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
    Real.negMulLog, Real.log_exp]
  ring

private lemma hasDerivAt_one_sub (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
  refine ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv ?_
  ring

private lemma div_one_sub_add_log_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    0 < z / (1 - z) + Real.log (1 - z) := by
  let u : ℝ → ℝ := fun w ↦ w / (1 - w) + Real.log (1 - w)
  let u' : ℝ → ℝ := fun w ↦ w / (1 - w) ^ 2
  have hu0 : u 0 = 0 := by simp [u]
  have huc : ContinuousOn u (Icc 0 z) := by
    unfold u
    intro w hw
    have : 1 - w ≠ 0 := by linarith [hw.2, hz1]
    fun_prop (disch := assumption)
  have hud : ∀ w ∈ Ioo 0 z, HasDerivAt u (u' w) w := by
    intro w hw
    have h1w : 1 - w ≠ 0 := by linarith [hw.2, hz1]
    have hd_sub := hasDerivAt_one_sub w
    have hd_div : HasDerivAt (fun s : ℝ ↦ s / (1 - s))
        ((1 * (1 - w) - w * (-1)) / (1 - w) ^ 2) w :=
      (hasDerivAt_id w).div hd_sub h1w
    have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - w)) w :=
      hd_sub.log h1w
    refine (hd_div.add hd_log).congr_deriv ?_
    dsimp [u']
    field_simp [h1w]
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u u' hz0 huc hud
  rw [hu0, sub_zero, sub_zero] at hslope
  have huz : u z = u' c * z := by
    rw [hslope, div_mul_cancel₀ _ hz0.ne']
  change 0 < u z
  rw [huz]
  have : 0 < c := hc.1
  have : 0 < 1 - c := by linarith [hc.2, hz1]
  dsimp [u']
  positivity

private lemma neg_log_one_sub_div_strictMonoOn :
    StrictMonoOn (fun z : ℝ ↦ -Real.log (1 - z) / z) (Ioo 0 1) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  let q : ℝ → ℝ := fun z ↦ -Real.log (1 - z) / z
  let q' : ℝ → ℝ := fun z ↦ (z / (1 - z) + Real.log (1 - z)) / z ^ 2
  have hqc : ContinuousOn q (Icc z₁ z₂) := by
    unfold q
    intro w hw
    have hw0 : w ≠ 0 := by linarith [hz₁.1, hw.1]
    have hw1 : 1 - w ≠ 0 := by linarith [hw.2, hz₂.2]
    fun_prop (disch := assumption)
  have hqd : ∀ w ∈ Ioo z₁ z₂, HasDerivAt q (q' w) w := by
    intro w hw
    have hw0 : w ≠ 0 := by linarith [hz₁.1, hw.1]
    have hw1 : 1 - w ≠ 0 := by linarith [hw.2, hz₂.2]
    have hd_sub := hasDerivAt_one_sub w
    have hd_nlog : HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) (-(-1 / (1 - w))) w :=
      (hd_sub.log hw1).neg
    have hd_div : HasDerivAt q
        ((-(-1 / (1 - w)) * w - (-Real.log (1 - w)) * 1) / w ^ 2) w :=
      hd_nlog.div (hasDerivAt_id w) hw0
    refine hd_div.congr_deriv ?_
    dsimp [q']
    field_simp [hw0, hw1]
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope q q' hlt hqc hqd
  have hc0 : 0 < c := hz₁.1.trans hc.1
  have hc1 : c < 1 := hc.2.trans hz₂.2
  have hq'_pos : 0 < q' c := div_pos (div_one_sub_add_log_pos hc0 hc1) (sq_pos_of_pos hc0)
  have hsub_pos : 0 < q z₂ - q z₁ := by
    have : 0 < (q z₂ - q z₁) / (z₂ - z₁) := hslope ▸ hq'_pos
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp this
  linarith

private lemma expBinEntropyDeriv_antitoneOn :
    AntitoneOn expBinEntropyDeriv (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  have hz₂ : Real.exp (-t₂) ∈ Ioo 0 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp ht₂])⟩
  have hz₁ : Real.exp (-t₁) ∈ Ioo 0 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith [mem_Ioi.mp ht₁])⟩
  have hz_lt : Real.exp (-t₂) < Real.exp (-t₁) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hmono := (neg_log_one_sub_div_strictMonoOn hz₂ hz₁ hz_lt).le
  have hrew : ∀ t : ℝ, -Real.log (1 - Real.exp (-t)) / Real.exp (-t) = expBinEntropyDeriv t := by
    intro t
    rw [expBinEntropyDeriv, Real.exp_neg, div_inv_eq_mul]
    ring
  simpa [hrew] using hmono

private lemma expBinEntropy_midpoint_ge {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    expBinEntropy u + expBinEntropy v ≤ 2 * expBinEntropy ((u + v) / 2) := by
  wlog huv : u ≤ v generalizing u v
  · simpa [add_comm] using this hv hu (le_of_not_ge huv)
  rcases eq_or_lt_of_le huv with rfl | hlt
  · have hmid_eq : (u + u) / 2 = u := by ring
    rw [hmid_eq]
    linarith
  · let m := (u + v) / 2
    have hum : u < m := by dsimp [m]; linarith
    have hmv : m < v := by dsimp [m]; linarith
    obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope expBinEntropy expBinEntropyDeriv hum
      continuous_expBinEntropy.continuousOn
      (fun t ht ↦ hasDerivAt_expBinEntropy (hu.trans_lt ht.1))
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope expBinEntropy expBinEntropyDeriv hmv
      continuous_expBinEntropy.continuousOn
      (fun t ht ↦ hasDerivAt_expBinEntropy ((hu.trans_lt hum).trans ht.1))
    have hc₁_pos : 0 < c₁ := hu.trans_lt hc₁.1
    have hc₁₂ : c₁ ≤ c₂ := (hc₁.2.trans hc₂.1).le
    have hanti : expBinEntropyDeriv c₂ ≤ expBinEntropyDeriv c₁ :=
      expBinEntropyDeriv_antitoneOn hc₁_pos (hc₁_pos.trans_le hc₁₂) hc₁₂
    have hstep1 : expBinEntropy m - expBinEntropy u = expBinEntropyDeriv c₁ * (m - u) := by
      rw [hslope₁, div_mul_cancel₀ _ (sub_ne_zero.mpr hum.ne')]
    have hstep2 : expBinEntropy v - expBinEntropy m = expBinEntropyDeriv c₂ * (v - m) := by
      rw [hslope₂, div_mul_cancel₀ _ (sub_ne_zero.mpr hmv.ne')]
    have hlen : v - m = m - u := by dsimp [m]; ring
    have hmul : expBinEntropyDeriv c₂ * (v - m) ≤ expBinEntropyDeriv c₁ * (m - u) := by
      rw [hlen]
      exact mul_le_mul_of_nonneg_right hanti (sub_nonneg.mpr hum.le)
    linarith

private lemma sqrt_mul_binEntropy_sqrt_ge {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (y * Real.binEntropy x + x * Real.binEntropy y) / 2 ≤
      Real.sqrt (x * y) * Real.binEntropy (Real.sqrt (x * y)) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · simp
  let u := -Real.log x
  let v := -Real.log y
  have hu : 0 ≤ u := neg_nonneg.mpr (Real.log_nonpos hx0 hx1)
  have hv : 0 ≤ v := neg_nonneg.mpr (Real.log_nonpos hy0 hy1)
  have hmid := expBinEntropy_midpoint_ge hu hv
  have hexp_u : expBinEntropy u = Real.binEntropy x / x := by
    dsimp [expBinEntropy, u]
    rw [neg_neg, Real.exp_log hx_pos, Real.exp_neg, Real.exp_log hx_pos, div_eq_inv_mul]
  have hexp_v : expBinEntropy v = Real.binEntropy y / y := by
    dsimp [expBinEntropy, v]
    rw [neg_neg, Real.exp_log hy_pos, Real.exp_neg, Real.exp_log hy_pos, div_eq_inv_mul]
  have hxy_pos : 0 < x * y := mul_pos hx_pos hy_pos
  have hsqrt_pos : 0 < Real.sqrt (x * y) := Real.sqrt_pos.mpr hxy_pos
  have huv_eq : (u + v) / 2 = -Real.log (Real.sqrt (x * y)) := by
    dsimp [u, v]
    rw [Real.log_sqrt hxy_pos.le, Real.log_mul hx_pos.ne' hy_pos.ne']
    ring
  have hexp_mid : expBinEntropy ((u + v) / 2) =
      Real.binEntropy (Real.sqrt (x * y)) / Real.sqrt (x * y) := by
    rw [huv_eq]
    dsimp [expBinEntropy]
    rw [neg_neg, Real.exp_log hsqrt_pos, Real.exp_neg, Real.exp_log hsqrt_pos, div_eq_inv_mul]
  rw [hexp_u, hexp_v, hexp_mid] at hmid
  have hmul := mul_le_mul_of_nonneg_left hmid hxy_pos.le
  have hL : x * y * (Real.binEntropy x / x + Real.binEntropy y / y) =
      y * Real.binEntropy x + x * Real.binEntropy y := by
    field_simp [hx_pos.ne', hy_pos.ne']
  have hR : x * y * (2 * (Real.binEntropy (Real.sqrt (x * y)) / Real.sqrt (x * y))) =
      2 * (Real.sqrt (x * y) * Real.binEntropy (Real.sqrt (x * y))) := by
    have hsq : Real.sqrt (x * y) * Real.sqrt (x * y) = x * y := Real.mul_self_sqrt hxy_pos.le
    calc x * y * (2 * (Real.binEntropy (Real.sqrt (x * y)) / Real.sqrt (x * y)))
      _ = (Real.sqrt (x * y) * Real.sqrt (x * y)) *
          (2 * (Real.binEntropy (Real.sqrt (x * y)) / Real.sqrt (x * y))) := by rw [hsq]
      _ = 2 * (Real.sqrt (x * y) * Real.binEntropy (Real.sqrt (x * y))) := by
          field_simp [hsqrt_pos.ne']
  linarith

/-- **Chase–Lovett bivariate binary entropy inequality (`NAW.tex:202-203`)**:
For all $x, y \in [0, 1]$,
$\frac{\phi}{2} \bigl(y \, \mathrm{binEntropy}(x) + x \, \mathrm{binEntropy}(y)\bigr)
\le \mathrm{binEntropy}(x y)$. -/
theorem binEntropy_mul_ge_half_goldenRatio {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (Real.goldenRatio / 2) * (y * Real.binEntropy x + x * Real.binEntropy y) ≤
      Real.binEntropy (x * y) := by
  have hxy0 : 0 ≤ x * y := mul_nonneg hx0 hy0
  have hxy1 : x * y ≤ 1 := by nlinarith
  have hsqrt0 : 0 ≤ Real.sqrt (x * y) := Real.sqrt_nonneg _
  have hsqrt1 : Real.sqrt (x * y) ≤ 1 := Real.sqrt_le_one.mpr hxy1
  have hlem5 := binEntropy_sq_ge_goldenRatio_mul hsqrt0 hsqrt1
  rw [Real.sq_sqrt hxy0] at hlem5
  have hmid := sqrt_mul_binEntropy_sqrt_ge hx0 hx1 hy0 hy1
  have hφ_pos : 0 ≤ Real.goldenRatio := Real.goldenRatio_pos.le
  calc (Real.goldenRatio / 2) * (y * Real.binEntropy x + x * Real.binEntropy y)
    _ = Real.goldenRatio * ((y * Real.binEntropy x + x * Real.binEntropy y) / 2) := by ring
    _ ≤ Real.goldenRatio * (Real.sqrt (x * y) * Real.binEntropy (Real.sqrt (x * y))) :=
        mul_le_mul_of_nonneg_left hmid hφ_pos
    _ = Real.goldenRatio * Real.sqrt (x * y) * Real.binEntropy (Real.sqrt (x * y)) := by ring
    _ ≤ Real.binEntropy (x * y) := hlem5

/-! ### 2. Homogeneous Binary Entropy Step $\Delta(a, b)$ -/

/-- Homogeneous binary entropy step
$\Delta(a, b) = \mathrm{negMulLog}(a) + \mathrm{negMulLog}(b) - \mathrm{negMulLog}(a + b)
= (a + b) \, \mathrm{binEntropy}\!\left(\frac{a}{a + b}\right)$, providing a division-free
decomposition for binary tree conditional entropies. -/
noncomputable def binEntropyStep (a b : ℝ) : ℝ :=
  Real.negMulLog a + Real.negMulLog b - Real.negMulLog (a + b)

lemma binEntropyStep_def (a b : ℝ) :
    binEntropyStep a b = Real.negMulLog a + Real.negMulLog b - Real.negMulLog (a + b) := by rfl

@[simp]
lemma binEntropyStep_zero_left (b : ℝ) : binEntropyStep 0 b = 0 := by simp [binEntropyStep]

@[simp]
lemma binEntropyStep_zero_right (a : ℝ) : binEntropyStep a 0 = 0 := by simp [binEntropyStep]

lemma binEntropyStep_comm (a b : ℝ) : binEntropyStep a b = binEntropyStep b a := by
  simp only [binEntropyStep, add_comm]

lemma binEntropyStep_eq_add_mul_binEntropy {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    binEntropyStep a b = (a + b) * Real.binEntropy (a / (a + b)) := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · let s := a + b
    let p := a / s
    have ha_eq : a = s * p := (mul_div_cancel₀ a hab).symm
    have hb_eq : b = s * (1 - p) := by
      dsimp [s, p]; field_simp [hab]; ring
    calc binEntropyStep a b
      _ = Real.negMulLog (s * p) + Real.negMulLog (s * (1 - p)) - Real.negMulLog s := by
          rw [binEntropyStep, ← ha_eq, ← hb_eq]
      _ = s * (Real.negMulLog p + Real.negMulLog (1 - p)) := by
          rw [Real.negMulLog_mul, Real.negMulLog_mul]; ring
      _ = (a + b) * Real.binEntropy (a / (a + b)) := by
          rw [← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

lemma binEntropyStep_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ binEntropyStep a b := by
  rw [binEntropyStep_eq_add_mul_binEntropy ha hb]
  by_cases hab : a + b = 0
  · simp [hab]
  · have hs : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    exact mul_nonneg hs.le
      (Real.binEntropy_nonneg (div_nonneg ha hs.le) ((div_le_one hs).mpr (by linarith)))

lemma binEntropyStep_add_le {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) :
    binEntropyStep a₁ b₁ + binEntropyStep a₂ b₂ ≤ binEntropyStep (a₁ + a₂) (b₁ + b₂) := by
  by_cases hs₁ : a₁ + b₁ = 0
  · have ha₁0 : a₁ = 0 := by linarith
    have hb₁0 : b₁ = 0 := by linarith
    simp [ha₁0, hb₁0]
  by_cases hs₂ : a₂ + b₂ = 0
  · have ha₂0 : a₂ = 0 := by linarith
    have hb₂0 : b₂ = 0 := by linarith
    simp [ha₂0, hb₂0]
  have hs₁_pos : 0 < a₁ + b₁ := lt_of_le_of_ne (add_nonneg ha₁ hb₁) (Ne.symm hs₁)
  have hs₂_pos : 0 < a₂ + b₂ := lt_of_le_of_ne (add_nonneg ha₂ hb₂) (Ne.symm hs₂)
  let s₁ := a₁ + b₁
  let s₂ := a₂ + b₂
  let s := s₁ + s₂
  have hs_pos : 0 < s := add_pos hs₁_pos hs₂_pos
  have hR : (a₁ + a₂) + (b₁ + b₂) = s := by dsimp [s, s₁, s₂]; ring
  let w₁ := s₁ / s
  let w₂ := s₂ / s
  let p₁ := a₁ / s₁
  let p₂ := a₂ / s₂
  have hp₁ : p₁ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha₁ hs₁_pos.le, (div_le_one hs₁_pos).mpr (by linarith)⟩
  have hp₂ : p₂ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha₂ hs₂_pos.le, (div_le_one hs₂_pos).mpr (by linarith)⟩
  have hw₁ : 0 ≤ w₁ := div_nonneg hs₁_pos.le hs_pos.le
  have hw₂ : 0 ≤ w₂ := div_nonneg hs₂_pos.le hs_pos.le
  have hw12 : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂, s]; rw [← add_div, div_self hs_pos.ne']
  have hconc := Real.strictConcave_binEntropy.concaveOn.2 hp₁ hp₂ hw₁ hw₂ hw12
  have hcomb : w₁ • p₁ + w₂ • p₂ = (a₁ + a₂) / ((a₁ + a₂) + (b₁ + b₂)) := by
    rw [hR]
    change s₁ / s * (a₁ / s₁) + s₂ / s * (a₂ / s₂) = (a₁ + a₂) / s
    calc s₁ / s * (a₁ / s₁) + s₂ / s * (a₂ / s₂)
      _ = a₁ / s₁ * (s₁ / s) + a₂ / s₂ * (s₂ / s) := by ring
      _ = a₁ / s + a₂ / s := by
          rw [div_mul_div_cancel₀ hs₁_pos.ne', div_mul_div_cancel₀ hs₂_pos.ne']
      _ = (a₁ + a₂) / s := by rw [add_div]
  rw [hcomb] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hs_pos.le
  rw [binEntropyStep_eq_add_mul_binEntropy ha₁ hb₁,
    binEntropyStep_eq_add_mul_binEntropy ha₂ hb₂,
    binEntropyStep_eq_add_mul_binEntropy (add_nonneg ha₁ ha₂) (add_nonneg hb₁ hb₂)]
  have hL : s * (w₁ • Real.binEntropy p₁ + w₂ • Real.binEntropy p₂) =
      s₁ * Real.binEntropy p₁ + s₂ * Real.binEntropy p₂ := by
    change s * (w₁ * Real.binEntropy p₁ + w₂ * Real.binEntropy p₂) =
      s₁ * Real.binEntropy p₁ + s₂ * Real.binEntropy p₂
    dsimp [w₁, w₂]
    field_simp [hs_pos.ne']
  rw [hL, ← hR] at hmul
  exact hmul

lemma sum_binEntropyStep_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, binEntropyStep (a i) (b i) ≤ binEntropyStep (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      have haj : 0 ≤ a j := ha j (Finset.mem_insert_self j s)
      have hbj : 0 ≤ b j := hb j (Finset.mem_insert_self j s)
      have has : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
      have hbs : ∀ i ∈ s, 0 ≤ b i := fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
      exact (add_le_add_right (ih has hbs) _).trans
        (binEntropyStep_add_le haj hbj (Finset.sum_nonneg has) (Finset.sum_nonneg hbs))

lemma binEntropyStep_mul_ge {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) :
    (Real.goldenRatio / 2) * (a₂ * binEntropyStep a₁ b₁ + a₁ * binEntropyStep a₂ b₂) ≤
      binEntropyStep (a₁ * a₂) ((a₁ + b₁) * (a₂ + b₂) - a₁ * a₂) := by
  by_cases hs₁ : a₁ + b₁ = 0
  · have ha₁0 : a₁ = 0 := by linarith
    have hb₁0 : b₁ = 0 := by linarith
    simp [ha₁0, hb₁0]
  by_cases hs₂ : a₂ + b₂ = 0
  · have ha₂0 : a₂ = 0 := by linarith
    have hb₂0 : b₂ = 0 := by linarith
    simp [ha₂0, hb₂0]
  have hs₁_pos : 0 < a₁ + b₁ := lt_of_le_of_ne (add_nonneg ha₁ hb₁) (Ne.symm hs₁)
  have hs₂_pos : 0 < a₂ + b₂ := lt_of_le_of_ne (add_nonneg ha₂ hb₂) (Ne.symm hs₂)
  let s₁ := a₁ + b₁
  let s₂ := a₂ + b₂
  let x := a₁ / s₁
  let y := a₂ / s₂
  have hx0 : 0 ≤ x := div_nonneg ha₁ hs₁_pos.le
  have hx1 : x ≤ 1 := (div_le_one hs₁_pos).mpr (by linarith)
  have hy0 : 0 ≤ y := div_nonneg ha₂ hs₂_pos.le
  have hy1 : y ≤ 1 := (div_le_one hs₂_pos).mpr (by linarith)
  have hbiv := binEntropy_mul_ge_half_goldenRatio hx0 hx1 hy0 hy1
  have hmul := mul_le_mul_of_nonneg_left hbiv (mul_pos hs₁_pos hs₂_pos).le
  have hrem_nonneg : 0 ≤ (a₁ + b₁) * (a₂ + b₂) - a₁ * a₂ := by
    have : (a₁ + b₁) * (a₂ + b₂) - a₁ * a₂ = a₁ * b₂ + b₁ * a₂ + b₁ * b₂ := by ring
    rw [this]; positivity
  rw [binEntropyStep_eq_add_mul_binEntropy ha₁ hb₁,
    binEntropyStep_eq_add_mul_binEntropy ha₂ hb₂,
    binEntropyStep_eq_add_mul_binEntropy (mul_nonneg ha₁ ha₂) hrem_nonneg]
  have hsum_eq : a₁ * a₂ + ((a₁ + b₁) * (a₂ + b₂) - a₁ * a₂) = s₁ * s₂ := by
    dsimp [s₁, s₂]; ring
  have hprod_eq : (a₁ * a₂) / (s₁ * s₂) = x * y :=
    (div_mul_div_comm a₁ s₁ a₂ s₂).symm
  rw [hsum_eq, hprod_eq]
  have hL : s₁ * s₂ *
      ((Real.goldenRatio / 2) * (y * Real.binEntropy x + x * Real.binEntropy y)) =
      (Real.goldenRatio / 2) *
        (a₂ * (s₁ * Real.binEntropy x) + a₁ * (s₂ * Real.binEntropy y)) := by
    calc s₁ * s₂ * ((Real.goldenRatio / 2) * (y * Real.binEntropy x + x * Real.binEntropy y))
      _ = (Real.goldenRatio / 2) *
          ((s₂ * y) * (s₁ * Real.binEntropy x) + (s₁ * x) * (s₂ * Real.binEntropy y)) := by ring
      _ = (Real.goldenRatio / 2) *
          (a₂ * (s₁ * Real.binEntropy x) + a₁ * (s₂ * Real.binEntropy y)) := by
          dsimp [x, y]
          rw [mul_div_cancel₀ a₂ hs₂_pos.ne', mul_div_cancel₀ a₁ hs₁_pos.ne']
  exact hL ▸ hmul

/-! ### 3. Yuster's $k$-Union-Closed Threshold $\psi_k$ (`NAW.tex:239`) -/

private lemma strictAntiOn_one_sub_pow_sub_self (k : ℕ) :
    StrictAntiOn (fun x : ℝ ↦ (1 - x) ^ k - x) (Icc 0 1) := by
  intro x _ y hy hxy
  have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  have h1xy : 1 - y < 1 - x := sub_lt_sub_left hxy 1
  have hpow : (1 - y) ^ k ≤ (1 - x) ^ k := pow_le_pow_left₀ h1y h1xy.le k
  linarith

/-- **Yuster's $k$-union-closed threshold existence and uniqueness (`NAW.tex:239`)**:
For every $k \ge 1$, there exists a unique real root $\psi_k \in [0, 1]$ of $(1 - x)^k = x$. -/
theorem existsUnique_kUnionClosedThreshold {k : ℕ} (hk : 1 ≤ k) :
    ∃! x : ℝ, x ∈ Icc (0 : ℝ) 1 ∧ (1 - x) ^ k = x := by
  have hk0 : k ≠ 0 := by omega
  let g : ℝ → ℝ := fun x ↦ (1 - x) ^ k - x
  have hgc : ContinuousOn g (Icc 0 1) := by unfold g; fun_prop
  have hg0 : g 0 = 1 := by simp [g]
  have hg1 : g 1 = -1 := by simp [g, zero_pow hk0]
  have h0_mem : (0 : ℝ) ∈ Icc (g 1) (g 0) := ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hgc h0_mem
  have hr_eq : (1 - r) ^ k = r := sub_eq_zero.mp hgr
  refine ⟨r, ⟨hr, hr_eq⟩, ?_⟩
  rintro y ⟨hy, hgy⟩
  have hgy0 : g y = 0 := sub_eq_zero.mpr hgy
  exact (strictAntiOn_one_sub_pow_sub_self k).injOn hy hr (hgy0.trans hgr.symm)

/-- Yuster's threshold $\psi_k \in [0, 1]$, defined for $k \ge 1$ as the unique root in $[0, 1]$
of $(1 - x)^k = x$ (and $0$ for $k = 0$, `NAW.tex:239`). -/
noncomputable def kUnionClosedThreshold (k : ℕ) : ℝ :=
  if hk : 1 ≤ k then (existsUnique_kUnionClosedThreshold hk).choose else 0

lemma kUnionClosedThreshold_def (k : ℕ) :
    kUnionClosedThreshold k =
      if hk : 1 ≤ k then (existsUnique_kUnionClosedThreshold hk).choose else 0 := by rfl

lemma kUnionClosedThreshold_mem_Icc {k : ℕ} (hk : 1 ≤ k) :
    kUnionClosedThreshold k ∈ Icc (0 : ℝ) 1 := by
  simp only [kUnionClosedThreshold, hk, ↓reduceDIte]
  exact (existsUnique_kUnionClosedThreshold hk).choose_spec.1.1

lemma one_sub_kUnionClosedThreshold_pow {k : ℕ} (hk : 1 ≤ k) :
    (1 - kUnionClosedThreshold k) ^ k = kUnionClosedThreshold k := by
  simp only [kUnionClosedThreshold, hk, ↓reduceDIte]
  exact (existsUnique_kUnionClosedThreshold hk).choose_spec.1.2

lemma kUnionClosedThreshold_eq_iff {k : ℕ} (hk : 1 ≤ k) {x : ℝ} :
    kUnionClosedThreshold k = x ↔ x ∈ Icc (0 : ℝ) 1 ∧ (1 - x) ^ k = x := by
  constructor
  · rintro rfl
    exact ⟨kUnionClosedThreshold_mem_Icc hk, one_sub_kUnionClosedThreshold_pow hk⟩
  · intro hx
    simp only [kUnionClosedThreshold, hk, ↓reduceDIte]
    exact ((existsUnique_kUnionClosedThreshold hk).choose_spec.2 x hx).symm

@[simp]
lemma kUnionClosedThreshold_one : kUnionClosedThreshold 1 = 1 / 2 := by
  rw [kUnionClosedThreshold_eq_iff (by norm_num)]
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

@[simp]
lemma kUnionClosedThreshold_two : kUnionClosedThreshold 2 = gilmerThreshold := by
  rw [kUnionClosedThreshold_eq_iff (by norm_num)]
  exact ⟨⟨gilmerThreshold_pos.le, gilmerThreshold_le_one⟩, one_sub_gilmerThreshold_sq⟩

end Papers.arxiv_2306_12351
