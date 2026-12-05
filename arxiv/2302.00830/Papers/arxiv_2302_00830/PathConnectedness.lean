module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Xin, Bingzhe Hou, "A note on
   connectedness of Blaschke products", arXiv:2302.00830, https://arxiv.org/abs/2302.00830v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00830.NestoridisPath

import PaperLib.Analysis.CoronaCauchyBeltrami.StolzBlaschkeDivisor
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Right-Half-Plane Strip Argument-Series Bounds (`Propositions 3.3 & 3.4`)

This module formalizes the right-half-plane strip argument-series bounds (`Propositions 3.3 & 3.4`
at vertex $\xi = 1$) under standard Lean axioms for Yue Xin and Bingzhe Hou, *"A note on
connectedness of Blaschke products"* (`arXiv:2302.00830v1`):

- `strip_convex_comb_arg_tsum_le`: unified right-half-plane strip Lipschitz series bound along
  convex combinations $\Omega_n(t) = (1 - t) W_n + t W_{n+1}$ in $SL(\frac{\pi}{2} - \theta,
  c_1, c_2)$.
- `prop2_arg_cayley_sub_tsum_le` (`Proposition 3.3` at $\xi = 1$): uniform imaginary-axis Lipschitz
  bound $\sup_{y \in \mathbb{R}} \sum_{k=0}^\infty
    \left|\mathrm{arg}\frac{\varphi(\alpha_{k + N_2}(t)) - i y}
      {\varphi(\alpha_{k + N_2}(t')) - i y}\right| \le K_2 |t' - t|$.
- `prop3_arg_one_sub_ratio_tsum_le` (`Proposition 3.4` tail at $\xi = 1$): unit-translated strip
  corollary $\sum_{k=0}^\infty \left|\mathrm{arg}\frac{1 - \alpha_{k + N_3}(t)}
    {1 - \alpha_{k + N_3}(t')}\right| \le K_3 |t' - t|$.

## Main declarations

- `Papers.arxiv_2302_00830.strip_convex_comb_arg_tsum_le`
- `Papers.arxiv_2302_00830.prop2_arg_cayley_sub_tsum_le`
- `Papers.arxiv_2302_00830.prop3_arg_one_sub_ratio_tsum_le`

## Source correspondence

- Proposition 3.3 (`\label{prop2}`, pp. 13–15): `strip_convex_comb_arg_tsum_le`,
  `prop2_arg_cayley_sub_tsum_le`.
- Proposition 3.4 (`\label{prop3}`, pp. 15–16): `prop3_arg_one_sub_ratio_tsum_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_00830

open Set Metric Filter MeasureTheory Topology
open scoped ComplexConjugate

/-! ### 1. Right-Half-Plane Strip Argument-Series Bounds (`Propositions 3.3 & 3.4`) -/

private lemma abs_arg_div_symm (x y : ℂ) : |Complex.arg (x / y)| = |Complex.arg (y / x)| := by
  rw [← inv_div y x]
  by_cases hz : (y / x) = 0
  · rw [hz]; simp
  · rw [Complex.arg_inv]; split_ifs with hpi
    · rw [hpi]
    · rw [abs_neg]

/-- Point-to-line distance in $\mathbb{R}^2$ from $(0, y)$ to a strip $w.\mathrm{im} - m \cdot
w.\mathrm{re} \in \mathrm{uIcc}(c_1, c_2)$ when $|c_1 - c_2| < \min(|y - c_1|, |y - c_2|)$:
$$\frac{\min(|y - c_1|, |y - c_2|)}{\sqrt{1 + m^2}} \le \|w - i y\|.$$ -/
private lemma norm_sub_I_mul_ge_of_mem_strip_outside (m c₁ c₂ : ℝ) {w : ℂ}
    (hw : w.im - m * w.re ∈ Set.uIcc c₁ c₂) {y : ℝ}
    (hy_out : |c₁ - c₂| < min |y - c₁| |y - c₂|) :
    min |y - c₁| |y - c₂| / Real.sqrt (1 + m ^ 2) ≤ ‖w - Complex.I * (y : ℂ)‖ := by
  set c := w.im - m * w.re
  have hw_c : c ∈ Set.uIcc c₁ c₂ := hw
  have hy_lt₁ : |c₁ - c₂| < |y - c₁| := hy_out.trans_le (min_le_left _ _)
  have hy_lt₂ : |c₁ - c₂| < |y - c₂| := hy_out.trans_le (min_le_right _ _)
  have hc_ge : min |y - c₁| |y - c₂| ≤ |y - c| := by
    rcases Set.mem_uIcc.mp hw_c with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hc12 : |c₁ - c₂| = c₂ - c₁ := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      rcases lt_or_ge y c₁ with hy_lo | hy_ge₁
      · calc min |y - c₁| |y - c₂| ≤ |y - c₁| := min_le_left _ _
          _ = c₁ - y := by rw [abs_of_neg (by linarith)]; ring
          _ ≤ c - y := by linarith
          _ = |y - c| := by rw [abs_of_nonpos (by linarith)]; ring
      · have hy_gt₂ : c₂ < y := by
          have hy1_eq : |y - c₁| = y - c₁ := abs_of_nonneg (by linarith)
          linarith
        calc min |y - c₁| |y - c₂| ≤ |y - c₂| := min_le_right _ _
          _ = y - c₂ := abs_of_pos (by linarith)
          _ ≤ y - c := by linarith
          _ = |y - c| := (abs_of_nonneg (by linarith)).symm
    · have hc21 : |c₁ - c₂| = c₁ - c₂ := abs_of_nonneg (by linarith)
      rcases lt_or_ge y c₂ with hy_lo | hy_ge₂
      · calc min |y - c₁| |y - c₂| ≤ |y - c₂| := min_le_right _ _
          _ = c₂ - y := by rw [abs_of_neg (by linarith)]; ring
          _ ≤ c - y := by linarith
          _ = |y - c| := by rw [abs_of_nonpos (by linarith)]; ring
      · have hy_gt₁ : c₁ < y := by
          have hy2_eq : |y - c₂| = y - c₂ := abs_of_nonneg (by linarith)
          linarith
        calc min |y - c₁| |y - c₂| ≤ |y - c₁| := min_le_left _ _
          _ = y - c₁ := abs_of_pos (by linarith)
          _ ≤ y - c := by linarith
          _ = |y - c| := (abs_of_nonneg (by linarith)).symm
  have hsqrt_pos : 0 < Real.sqrt (1 + m ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcs_sq : (y - c) ^ 2 ≤ (1 + m ^ 2) * ‖w - Complex.I * (y : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, mul_zero, sub_zero]
    dsimp only [c]
    have hlag : (1 + m ^ 2) * (w.re * w.re + (w.im - y) * (w.im - y)) -
        (y - (w.im - m * w.re)) ^ 2 = (w.re + m * (w.im - y)) ^ 2 := by ring
    nlinarith [sq_nonneg (w.re + m * (w.im - y))]
  rw [div_le_iff₀ hsqrt_pos]
  have habs_le : |y - c| ≤ ‖w - Complex.I * (y : ℂ)‖ * Real.sqrt (1 + m ^ 2) := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow,
      Real.sq_sqrt (by positivity), mul_comm]
    exact hcs_sq
  exact hc_ge.trans habs_le

/-- General right-half-plane strip argument-series lemma: suppose $W : \mathbb{N} \to \mathbb{C}$
lies in the strip $SL(\frac{\pi}{2} - \theta, c_1, c_2)$ ($\theta \in (0, \pi)$), with
$\mathrm{Re}\,W_n$ strictly increasing to $+\infty$, $\sum_n \frac{1}{\mathrm{Re}\,W_n} < \infty$,
and $0 < D_1 \le \frac{\mathrm{Re}\,W_n}{\mathrm{Re}\,W_{n+1}} \le D_2 < 1$ for all $n$.
Let $\Omega_n(t) = (1 - t) W_n + t W_{n+1}$ for $t \in [0, 1]$. Then there exists $K > 0$ such
that for all $t, t' \in [0, 1]$ and all $y \in \mathbb{R}$,
$$\sum_{n=0}^\infty
  \left|\mathrm{arg}\frac{\Omega_n(t) - i y}{\Omega_n(t') - i y}\right|
  \le K |t' - t|.$$ -/
theorem strip_convex_comb_arg_tsum_le {W : ℕ → ℂ} {θ c₁ c₂ D₁ D₂ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hstrip : ∀ n, W n ∈ stripRegion (Real.pi / 2 - θ) c₁ c₂)
    (hmono : StrictMono (fun n ↦ (W n).re))
    (htop : Tendsto (fun n ↦ (W n).re) atTop atTop)
    (hsum_inv : Summable (fun n ↦ 1 / (W n).re))
    (hD₁_pos : 0 < D₁) (hD₁₂ : D₁ ≤ D₂) (hD₂_lt1 : D₂ < 1)
    (hrat : ∀ n, D₁ ≤ (W n).re / (W (n + 1)).re ∧ (W n).re / (W (n + 1)).re ≤ D₂) :
    ∃ K : ℝ, 0 < K ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ,
        Summable (fun n : ℕ ↦ |Complex.arg
          ((((1 - t : ℝ) : ℂ) * W n + (t : ℂ) * W (n + 1) - Complex.I * (y : ℂ)) /
            (((1 - t' : ℝ) : ℂ) * W n + (t' : ℂ) * W (n + 1) - Complex.I * (y : ℂ)))|) ∧
        (∑' n : ℕ, |Complex.arg
          ((((1 - t : ℝ) : ℂ) * W n + (t : ℂ) * W (n + 1) - Complex.I * (y : ℂ)) /
            (((1 - t' : ℝ) : ℂ) * W n + (t' : ℂ) * W (n + 1) - Complex.I * (y : ℂ)))|) ≤
          K * |t' - t| := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  set m : ℝ := Real.cot θ
  have hm_eq : Real.tan (Real.pi / 2 - θ) = m := by
    rw [Real.tan_pi_div_two_sub, Real.tan_inv_eq_cot]
  have hsqrt_m : Real.sqrt (1 + m ^ 2) = 1 / Real.sin θ := by
    dsimp only [m]
    rw [Real.cot_eq_cos_div_sin, div_pow, one_add_div (pow_ne_zero 2 hsin_pos.ne'),
      Real.sin_sq_add_cos_sq, Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_sq hsin_pos.le]
  let Ω : ℕ → ℝ → ℂ := fun n t ↦ ((1 - t : ℝ) : ℂ) * W n + (t : ℂ) * W (n + 1)
  have hΩ_strip : ∀ n, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Ω n t ∈ stripRegion (Real.pi / 2 - θ) c₁ c₂ := fun n t ht ↦
    convex_stripRegion _ c₁ c₂ (hstrip n) (hstrip (n + 1)) ht
  have hΩ_re_ge : ∀ n, ∀ t ∈ Set.Icc (0 : ℝ) 1, (W n).re ≤ (Ω n t).re := fun n t ht ↦ by
    dsimp only [Ω]
    simp only [Complex.add_re, Complex.re_ofReal_mul]
    have hlt := hmono (Nat.lt_succ_self n)
    nlinarith [ht.1, ht.2]
  have hW_re_pos : ∀ n, 0 < (W n).re := fun n ↦ (hstrip n).1
  have huIcc_sub_le : ∀ {p q : ℝ}, p ∈ Set.uIcc c₁ c₂ → q ∈ Set.uIcc c₁ c₂ →
      |p - q| ≤ |c₁ - c₂| := by
    intro p q hp hq
    rcases Set.mem_uIcc.mp hp with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
      rcases Set.mem_uIcc.mp hq with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · have hc12 : |c₁ - c₂| = c₂ - c₁ := by
        rw [abs_sub_comm c₁ c₂, abs_of_nonneg (by linarith)]
      rw [hc12]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have heq : c₁ = c₂ := by linarith
      have hpq : p = q := by linarith
      simp [heq, hpq]
    · have heq : c₁ = c₂ := by linarith
      have hpq : p = q := by linarith
      simp [heq, hpq]
    · have hc21 : |c₁ - c₂| = c₁ - c₂ := abs_of_nonneg (by linarith)
      rw [hc21]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  set L_W : ℝ := (|m| + 1) * (1 / D₁) + |c₁ - c₂| / (W 0).re + 1
  have hLW_pos : 0 < L_W := by
    have h0 : 0 < (W 0).re := hW_re_pos 0
    dsimp only [L_W]; positivity
  have hW_diff_le : ∀ n : ℕ, ‖W (n + 1) - W n‖ ≤ L_W * (W n).re := by
    intro n
    have hre_pos_n : 0 < (W n).re := hW_re_pos n
    have hre0_le : (W 0).re ≤ (W n).re := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · exact le_rfl
      · exact (hmono hn_pos).le
    have hre_next : (W (n + 1)).re ≤ (1 / D₁) * (W n).re := by
      have h1 := (hrat n).1
      have hnext_pos : 0 < (W (n + 1)).re := hW_re_pos (n + 1)
      rw [le_div_iff₀ hnext_pos] at h1
      rw [one_div, le_inv_mul_iff₀ hD₁_pos]
      linarith
    have hre_sub_nn : 0 ≤ (W (n + 1)).re - (W n).re :=
      sub_nonneg.mpr (hmono (Nat.lt_succ_self n)).le
    have hre_sub_le : (W (n + 1)).re - (W n).re ≤ (1 / D₁) * (W n).re := by linarith
    have him_sub_le : |(W (n + 1) - W n).im| ≤
        |m| * ((W (n + 1)).re - (W n).re) + |c₁ - c₂| := by
      have hs_n := (hstrip n).2
      have hs_n1 := (hstrip (n + 1)).2
      rw [hm_eq] at hs_n hs_n1
      set d_n := (W n).im - m * (W n).re
      set d_n1 := (W (n + 1)).im - m * (W (n + 1)).re
      have hd_diff : |d_n1 - d_n| ≤ |c₁ - c₂| := huIcc_sub_le hs_n1 hs_n
      have hid : (W (n + 1) - W n).im = m * ((W (n + 1)).re - (W n).re) + (d_n1 - d_n) := by
        simp only [Complex.sub_im]; dsimp only [d_n, d_n1]; ring
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hre_sub_nn]
      linarith
    have htri := Complex.norm_le_abs_re_add_abs_im (W (n + 1) - W n)
    simp only [Complex.sub_re] at htri
    rw [abs_of_nonneg hre_sub_nn] at htri
    have hc_div : |c₁ - c₂| ≤ (|c₁ - c₂| / (W 0).re) * (W n).re := by
      have h0 : 0 < (W 0).re := hW_re_pos 0
      calc |c₁ - c₂| = (|c₁ - c₂| / (W 0).re) * (W 0).re :=
            (div_mul_cancel₀ _ h0.ne').symm
        _ ≤ (|c₁ - c₂| / (W 0).re) * (W n).re :=
            mul_le_mul_of_nonneg_left hre0_le (by positivity)
    calc ‖W (n + 1) - W n‖
        ≤ ((W (n + 1)).re - (W n).re) + (|m| * ((W (n + 1)).re - (W n).re) + |c₁ - c₂|) := by
          linarith
      _ = (|m| + 1) * ((W (n + 1)).re - (W n).re) + |c₁ - c₂| := by ring
      _ ≤ (|m| + 1) * ((1 / D₁) * (W n).re) + (|c₁ - c₂| / (W 0).re) * (W n).re :=
          add_le_add (mul_le_mul_of_nonneg_left hre_sub_le (by positivity)) hc_div
      _ ≤ L_W * (W n).re := by
          have hexpand : (|m| + 1) * ((1 / D₁) * (W n).re) +
              (|c₁ - c₂| / (W 0).re) * (W n).re =
              ((|m| + 1) * (1 / D₁) + |c₁ - c₂| / (W 0).re) * (W n).re := by ring
          rw [hexpand]
          exact mul_le_mul_of_nonneg_right (by dsimp only [L_W]; linarith) hre_pos_n.le
  have hmax_sub_le : ∀ {a b y : ℝ},
      max |y - a| |y - b| ≤ min |y - a| |y - b| + |a - b| := by
    intro a b y
    have h1 : |y - a| ≤ |y - b| + |a - b| := by
      have := abs_add_le (y - b) (b - a)
      rwa [sub_add_sub_cancel, abs_sub_comm b a] at this
    have h2 : |y - b| ≤ |y - a| + |a - b| := by
      have := abs_add_le (y - a) (a - b)
      rwa [sub_add_sub_cancel] at this
    rcases le_total |y - a| |y - b| with hab | hba
    · rw [max_eq_right hab, min_eq_left hab]; exact h2
    · rw [max_eq_left hba, min_eq_right hba]; exact h1
  have hd_le_max : ∀ {d y : ℝ}, d ∈ Set.uIcc c₁ c₂ → |d - y| ≤ max |y - c₁| |y - c₂| := by
    intro d y hd
    rw [abs_sub_comm]
    rcases Set.mem_uIcc.mp hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_le]
      exact ⟨by linarith [neg_abs_le (y - c₂), le_max_right |y - c₁| |y - c₂|],
        by linarith [le_abs_self (y - c₁), le_max_left |y - c₁| |y - c₂|]⟩
    · rw [abs_le]
      exact ⟨by linarith [neg_abs_le (y - c₁), le_max_left |y - c₁| |y - c₂|],
        by linarith [le_abs_self (y - c₂), le_max_right |y - c₁| |y - c₂|]⟩
  have hD₂_pos : 0 < D₂ := hD₁_pos.trans_le hD₁₂
  have hinv_geom : ∀ N k : ℕ, 1 / (W (N + k)).re ≤ D₂ ^ k * (1 / (W N).re) := by
    intro N k
    induction k with
    | zero => simp
    | succ j ih =>
      have hstep : 1 / (W (N + j + 1)).re ≤ D₂ * (1 / (W (N + j)).re) := by
        have h2 := (hrat (N + j)).2
        have hp1 := hW_re_pos (N + j)
        have hp2 := hW_re_pos (N + j + 1)
        have hm := div_le_div_of_nonneg_right h2 hp1.le
        rw [div_div, mul_comm ((W (N + j + 1)).re), ← div_div, div_self hp1.ne'] at hm
        calc 1 / (W (N + j + 1)).re ≤ D₂ / (W (N + j)).re := hm
          _ = D₂ * (1 / (W (N + j)).re) := div_eq_mul_one_div D₂ _
      calc 1 / (W (N + (j + 1))).re
          = 1 / (W (N + j + 1)).re := by rw [Nat.add_assoc]
        _ ≤ D₂ * (1 / (W (N + j)).re) := hstep
        _ ≤ D₂ * (D₂ ^ j * (1 / (W N).re)) := mul_le_mul_of_nonneg_left ih hD₂_pos.le
        _ = D₂ ^ (j + 1) * (1 / (W N).re) := by rw [pow_succ', mul_assoc]
  set S_inv : ℝ := ∑' n : ℕ, 1 / (W n).re
  have hS_inv_nn : 0 ≤ S_inv := tsum_nonneg fun n ↦ div_nonneg zero_le_one (hW_re_pos n).le
  set K_base : ℝ := (Real.pi / 2) *
    (|c₁ - c₂| * S_inv + 2 * |c₁ - c₂| * (1 / D₁) * S_inv +
      4 / (D₁ * Real.sin θ ^ 2) + (1 / D₁) / (1 - D₂)) + 1
  have hK_pos : 0 < K_base := by
    have h1D2 : 0 < 1 - D₂ := sub_pos.mpr hD₂_lt1
    dsimp only [K_base]; positivity
  have hsmall_step : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
      |s' - s| ≤ 1 / (2 * L_W) → ∀ y : ℝ,
        Summable (fun n : ℕ ↦
          |Complex.arg ((Ω n s - Complex.I * (y : ℂ)) / (Ω n s' - Complex.I * (y : ℂ)))|) ∧
        (∑' n : ℕ,
          |Complex.arg ((Ω n s - Complex.I * (y : ℂ)) / (Ω n s' - Complex.I * (y : ℂ)))|) ≤
          K_base * |s' - s| := by
    intro s hs s' hs' hstep y
    have hpt : ∀ n : ℕ,
        |Complex.arg ((Ω n s - Complex.I * (y : ℂ)) / (Ω n s' - Complex.I * (y : ℂ)))| ≤
          (Real.pi / 2) * |s' - s| *
            (|c₁ - c₂| * (1 / (W n).re) +
              max |y - c₁| |y - c₂| * ((W (n + 1)).re - (W n).re) /
                (‖Ω n s - Complex.I * (y : ℂ)‖ * ‖Ω n s' - Complex.I * (y : ℂ)‖)) := by
      intro n
      have hre_pos_n : 0 < (W n).re := hW_re_pos n
      set u := Ω n s - Complex.I * (y : ℂ)
      set v := Ω n s' - Complex.I * (y : ℂ)
      have hu_re : (W n).re ≤ u.re := by
        dsimp only [u]; simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero]
        exact hΩ_re_ge n s hs
      have hv_re : (W n).re ≤ v.re := by
        dsimp only [v]; simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero]
        exact hΩ_re_ge n s' hs'
      have hu_norm_ge : (W n).re ≤ ‖u‖ :=
        hu_re.trans ((le_abs_self u.re).trans (Complex.abs_re_le_norm u))
      have hv_norm_ge : (W n).re ≤ ‖v‖ :=
        hv_re.trans ((le_abs_self v.re).trans (Complex.abs_re_le_norm v))
      have hu_pos : 0 < ‖u‖ := hre_pos_n.trans_le hu_norm_ge
      have hv_pos : 0 < ‖v‖ := hre_pos_n.trans_le hv_norm_ge
      have hu_ne : u ≠ 0 := norm_pos_iff.mp hu_pos
      have hv_ne : v ≠ 0 := norm_pos_iff.mp hv_pos
      have huv_eq : u - v = ((s - s' : ℝ) : ℂ) * (W (n + 1) - W n) := by
        dsimp only [u, v, Ω]; push_cast; ring
      have huv_close : ‖u - v‖ < ‖v‖ := by
        rw [huv_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        calc |s' - s| * ‖W (n + 1) - W n‖
            ≤ (1 / (2 * L_W)) * (L_W * (W n).re) :=
              mul_le_mul hstep (hW_diff_le n) (norm_nonneg _) (by positivity)
          _ = (1 / 2) * (W n).re := by field_simp [hLW_pos.ne']
          _ < (W n).re := by linarith
          _ ≤ ‖v‖ := hv_norm_ge
      have hre_pos : 0 < (u * starRingEnd ℂ v).re := by
        have hid : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u * starRingEnd ℂ v).re := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re,
            Complex.conj_im]
          ring
        have hsq_lt : ‖u - v‖ ^ 2 < ‖v‖ ^ 2 :=
          pow_lt_pow_left₀ huv_close (norm_nonneg _) two_ne_zero
        nlinarith [sq_nonneg ‖u‖]
      set d_n := (W n).im - m * (W n).re
      set d_n1 := (W (n + 1)).im - m * (W (n + 1)).re
      have him_cross : (u * starRingEnd ℂ v).im =
          (s - s') * ((d_n1 - d_n) * (W n).re - (d_n - y) * ((W (n + 1)).re - (W n).re)) := by
        have h1 : (u * starRingEnd ℂ v).im = ((u - v) * starRingEnd ℂ v).im := by
          have hsub : (u - v) * starRingEnd ℂ v = u * starRingEnd ℂ v - v * starRingEnd ℂ v :=
            sub_mul u v (starRingEnd ℂ v)
          have hvv : (v * starRingEnd ℂ v).im = 0 := by
            rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_im]
          rw [hsub, Complex.sub_im, hvv, sub_zero]
        rw [h1, huv_eq]
        dsimp only [v, Ω, d_n, d_n1]
        simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.mul_re]
        ring
      have hd_n_mem : d_n ∈ Set.uIcc c₁ c₂ := by
        have h := (hstrip n).2; rwa [hm_eq] at h
      have hd_n1_mem : d_n1 ∈ Set.uIcc c₁ c₂ := by
        have h := (hstrip (n + 1)).2; rwa [hm_eq] at h
      have hd_diff_le : |d_n1 - d_n| ≤ |c₁ - c₂| := huIcc_sub_le hd_n1_mem hd_n_mem
      have hd_y_le : |d_n - y| ≤ max |y - c₁| |y - c₂| := hd_le_max hd_n_mem
      have hre_diff_nn : 0 ≤ (W (n + 1)).re - (W n).re :=
        sub_nonneg.mpr (hmono (Nat.lt_succ_self n)).le
      have him_abs_le : |(u * starRingEnd ℂ v).im| ≤
          |s' - s| * (|c₁ - c₂| * (W n).re +
            max |y - c₁| |y - c₂| * ((W (n + 1)).re - (W n).re)) := by
        rw [him_cross, abs_mul, abs_sub_comm s s']
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_pos hre_pos_n]
          exact mul_le_mul_of_nonneg_right hd_diff_le hre_pos_n.le
        · rw [abs_mul, abs_of_nonneg hre_diff_nn]
          exact mul_le_mul_of_nonneg_right hd_y_le hre_diff_nn
      have hjord := abs_arg_div_le_pi_div_two_mul_abs_im_of_re_pos hu_ne hv_ne hre_pos
      refine hjord.trans ?_
      have hdiv_le : |(u * starRingEnd ℂ v).im| / (‖u‖ * ‖v‖) ≤
          |s' - s| * (|c₁ - c₂| * (1 / (W n).re) +
            max |y - c₁| |y - c₂| * ((W (n + 1)).re - (W n).re) / (‖u‖ * ‖v‖)) := by
        calc |(u * starRingEnd ℂ v).im| / (‖u‖ * ‖v‖)
            ≤ (|s' - s| * (|c₁ - c₂| * (W n).re +
                max |y - c₁| |y - c₂| * ((W (n + 1)).re - (W n).re))) / (‖u‖ * ‖v‖) :=
              div_le_div_of_nonneg_right him_abs_le (by positivity)
          _ = |s' - s| * ((|c₁ - c₂| * (W n).re) / (‖u‖ * ‖v‖) +
                max |y - c₁| |y - c₂| * ((W (n + 1)).re - (W n).re) / (‖u‖ * ‖v‖)) := by ring
          _ ≤ |s' - s| * ((|c₁ - c₂| * (W n).re) / ((W n).re * (W n).re) +
                max |y - c₁| |y - c₂| * ((W (n + 1)).re - (W n).re) / (‖u‖ * ‖v‖)) := by
              refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (abs_nonneg _)
              exact div_le_div₀ (mul_nonneg (abs_nonneg _) hre_pos_n.le) le_rfl
                (mul_pos hre_pos_n hre_pos_n)
                (mul_le_mul hu_norm_ge hv_norm_ge hre_pos_n.le hu_pos.le)
          _ = |s' - s| * (|c₁ - c₂| * (1 / (W n).re) +
                max |y - c₁| |y - c₂| * ((W (n + 1)).re - (W n).re) / (‖u‖ * ‖v‖)) := by
              congr 2; field_simp [hre_pos_n.ne']
      calc (Real.pi / 2) * (|(u * starRingEnd ℂ v).im| / (‖u‖ * ‖v‖))
          ≤ (Real.pi / 2) * (|s' - s| * (|c₁ - c₂| * (1 / (W n).re) +
              max |y - c₁| |y - c₂| * ((W (n + 1)).re - (W n).re) / (‖u‖ * ‖v‖))) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = (Real.pi / 2) * |s' - s| * (|c₁ - c₂| * (1 / (W n).re) +
              max |y - c₁| |y - c₂| * ((W (n + 1)).re - (W n).re) / (‖u‖ * ‖v‖)) := by ring
    have hre_diff_div_le : ∀ n : ℕ,
        ((W (n + 1)).re - (W n).re) /
            (‖Ω n s - Complex.I * (y : ℂ)‖ * ‖Ω n s' - Complex.I * (y : ℂ)‖) ≤
          (1 / D₁) * (1 / (W n).re) := by
      intro n
      have hre_next : (W (n + 1)).re ≤ (1 / D₁) * (W n).re := by
        have h1 := (hrat n).1
        rw [le_div_iff₀ (hW_re_pos (n + 1))] at h1
        rw [one_div, le_inv_mul_iff₀ hD₁_pos]; linarith
      have hre_pos_n : 0 < (W n).re := hW_re_pos n
      have hre_sub_le : (W (n + 1)).re - (W n).re ≤ (1 / D₁) * (W n).re := by linarith
      have hu_ge : (W n).re ≤ ‖Ω n s - Complex.I * (y : ℂ)‖ := by
        calc (W n).re ≤ (Ω n s).re := hΩ_re_ge n s hs
          _ = (Ω n s - Complex.I * (y : ℂ)).re := by simp
          _ ≤ |(Ω n s - Complex.I * (y : ℂ)).re| := le_abs_self _
          _ ≤ ‖Ω n s - Complex.I * (y : ℂ)‖ := Complex.abs_re_le_norm _
      have hv_ge : (W n).re ≤ ‖Ω n s' - Complex.I * (y : ℂ)‖ := by
        calc (W n).re ≤ (Ω n s').re := hΩ_re_ge n s' hs'
          _ = (Ω n s' - Complex.I * (y : ℂ)).re := by simp
          _ ≤ |(Ω n s' - Complex.I * (y : ℂ)).re| := le_abs_self _
          _ ≤ ‖Ω n s' - Complex.I * (y : ℂ)‖ := Complex.abs_re_le_norm _
      calc ((W (n + 1)).re - (W n).re) /
              (‖Ω n s - Complex.I * (y : ℂ)‖ * ‖Ω n s' - Complex.I * (y : ℂ)‖)
          ≤ ((1 / D₁) * (W n).re) / ((W n).re * (W n).re) :=
            div_le_div₀ (mul_nonneg (by positivity) hre_pos_n.le) hre_sub_le
              (mul_pos hre_pos_n hre_pos_n)
              (mul_le_mul hu_ge hv_ge hre_pos_n.le (hre_pos_n.le.trans hu_ge))
        _ = (1 / D₁) * (1 / (W n).re) := by field_simp [hre_pos_n.ne']
    have hsum_arg : Summable (fun n : ℕ ↦
        |Complex.arg ((Ω n s - Complex.I * (y : ℂ)) / (Ω n s' - Complex.I * (y : ℂ)))|) := by
      set C_y := (Real.pi / 2) * |s' - s| * (|c₁ - c₂| + max |y - c₁| |y - c₂| * (1 / D₁))
      refine (hsum_inv.mul_left C_y).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun n ↦ ?_
      refine (hpt n).trans ?_
      dsimp only [C_y]
      rw [mul_assoc ((Real.pi / 2) * |s' - s|), add_mul]
      refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
      rw [mul_assoc (max |y - c₁| |y - c₂|), mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hre_diff_div_le n) (by positivity)
    refine ⟨hsum_arg, ?_⟩
    rcases le_or_gt (min |y - c₁| |y - c₂|) |c₁ - c₂| with hcase1 | hcase2
    · have hmax_le : max |y - c₁| |y - c₂| ≤ 2 * |c₁ - c₂| := by
        linarith [hmax_sub_le (a := c₁) (b := c₂) (y := y)]
      have hpt1 : ∀ n : ℕ,
          |Complex.arg ((Ω n s - Complex.I * (y : ℂ)) / (Ω n s' - Complex.I * (y : ℂ)))| ≤
            ((Real.pi / 2) * |s' - s| * (|c₁ - c₂| + 2 * |c₁ - c₂| * (1 / D₁))) *
              (1 / (W n).re) := fun n ↦ by
        refine (hpt n).trans ?_
        have hB : max |y - c₁| |y - c₂| * ((W (n + 1)).re - (W n).re) /
            (‖Ω n s - Complex.I * (y : ℂ)‖ * ‖Ω n s' - Complex.I * (y : ℂ)‖) ≤
            (2 * |c₁ - c₂| * (1 / D₁)) * (1 / (W n).re) := by
          rw [mul_div_assoc]
          calc max |y - c₁| |y - c₂| *
                  (((W (n + 1)).re - (W n).re) /
                    (‖Ω n s - Complex.I * (y : ℂ)‖ * ‖Ω n s' - Complex.I * (y : ℂ)‖))
              ≤ (2 * |c₁ - c₂|) * ((1 / D₁) * (1 / (W n).re)) :=
                mul_le_mul hmax_le (hre_diff_div_le n)
                  (div_nonneg (sub_nonneg.mpr (hmono (Nat.lt_succ_self n)).le) (by positivity))
                  (by positivity)
            _ = (2 * |c₁ - c₂| * (1 / D₁)) * (1 / (W n).re) := by ring
        have hadd := mul_le_mul_of_nonneg_left
          (add_le_add_right hB (|c₁ - c₂| * (1 / (W n).re)))
          (by positivity : 0 ≤ (Real.pi / 2) * |s' - s|)
        exact hadd.trans_eq (by ring)
      calc (∑' n : ℕ,
              |Complex.arg ((Ω n s - Complex.I * (y : ℂ)) / (Ω n s' - Complex.I * (y : ℂ)))|)
          ≤ ∑' n : ℕ, ((Real.pi / 2) * |s' - s| * (|c₁ - c₂| + 2 * |c₁ - c₂| * (1 / D₁))) *
              (1 / (W n).re) :=
            hsum_arg.tsum_le_tsum hpt1 (hsum_inv.mul_left _)
        _ = ((Real.pi / 2) * |s' - s| * (|c₁ - c₂| + 2 * |c₁ - c₂| * (1 / D₁))) * S_inv :=
            tsum_mul_left
        _ = ((Real.pi / 2) * (|c₁ - c₂| * S_inv + 2 * |c₁ - c₂| * (1 / D₁) * S_inv)) *
            |s' - s| := by ring
        _ ≤ K_base * |s' - s| := by
            have h1D2 : 0 < 1 - D₂ := sub_pos.mpr hD₂_lt1
            have hpos_extra : 0 ≤ (Real.pi / 2) *
                (4 / (D₁ * Real.sin θ ^ 2) + (1 / D₁) / (1 - D₂)) + 1 := by positivity
            have hK_ge : (Real.pi / 2) *
                (|c₁ - c₂| * S_inv + 2 * |c₁ - c₂| * (1 / D₁) * S_inv) ≤ K_base := by
              dsimp only [K_base]; linarith
            exact mul_le_mul_of_nonneg_right hK_ge (abs_nonneg _)
    · set m_y := min |y - c₁| |y - c₂|
      set M_y := max |y - c₁| |y - c₂|
      have hmy_pos : 0 < m_y := (abs_nonneg _).trans_lt hcase2
      have hMy_pos : 0 < M_y := hmy_pos.trans_le min_le_max
      have hMy_le_2my : M_y ≤ 2 * m_y := by
        linarith [hmax_sub_le (a := c₁) (b := c₂) (y := y)]
      classical
      have hex_N : ∃ n : ℕ, M_y ≤ (W n).re :=
        let ⟨N₀, hN₀⟩ := eventually_atTop.mp (htop.eventually_ge_atTop M_y)
        ⟨N₀, hN₀ N₀ le_rfl⟩
      let N_y : ℕ := Nat.find hex_N
      have hNy_ge : M_y ≤ (W N_y).re := Nat.find_spec hex_N
      have hNy_min : ∀ k < N_y, (W k).re < M_y := fun k hk ↦ not_le.mp (Nat.find_min hex_N hk)
      rw [← hsum_arg.sum_add_tsum_nat_add N_y]
      have hhead : (∑ n ∈ Finset.range N_y,
          |Complex.arg ((Ω n s - Complex.I * (y : ℂ)) / (Ω n s' - Complex.I * (y : ℂ)))|) ≤
          (Real.pi / 2) * |s' - s| *
            (|c₁ - c₂| * (∑ n ∈ Finset.range N_y, 1 / (W n).re) +
              4 / (D₁ * Real.sin θ ^ 2)) := by
        have hdist_u : ∀ n, m_y * Real.sin θ ≤ ‖Ω n s - Complex.I * (y : ℂ)‖ := fun n ↦ by
          have hs_mem := (hΩ_strip n s hs).2
          rw [hm_eq] at hs_mem
          have h := norm_sub_I_mul_ge_of_mem_strip_outside m c₁ c₂ hs_mem hcase2
          rwa [hsqrt_m, one_div, div_inv_eq_mul] at h
        have hdist_v : ∀ n, m_y * Real.sin θ ≤ ‖Ω n s' - Complex.I * (y : ℂ)‖ := fun n ↦ by
          have hs_mem := (hΩ_strip n s' hs').2
          rw [hm_eq] at hs_mem
          have h := norm_sub_I_mul_ge_of_mem_strip_outside m c₁ c₂ hs_mem hcase2
          rwa [hsqrt_m, one_div, div_inv_eq_mul] at h
        have hsum1 := Finset.sum_le_sum fun n (_ : n ∈ Finset.range N_y) ↦ hpt n
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
        refine hsum1.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity))
        have hterm_head : ∀ n ∈ Finset.range N_y,
            M_y * ((W (n + 1)).re - (W n).re) /
                (‖Ω n s - Complex.I * (y : ℂ)‖ * ‖Ω n s' - Complex.I * (y : ℂ)‖) ≤
              (2 / (m_y * Real.sin θ ^ 2)) * ((W (n + 1)).re - (W n).re) := by
          intro n _
          have hre_nn : 0 ≤ (W (n + 1)).re - (W n).re :=
            sub_nonneg.mpr (hmono (Nat.lt_succ_self n)).le
          calc M_y * ((W (n + 1)).re - (W n).re) /
                  (‖Ω n s - Complex.I * (y : ℂ)‖ * ‖Ω n s' - Complex.I * (y : ℂ)‖)
              ≤ ((2 * m_y) * ((W (n + 1)).re - (W n).re)) /
                  ((m_y * Real.sin θ) * (m_y * Real.sin θ)) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hMy_le_2my hre_nn)
                  (by positivity)
                  (mul_le_mul (hdist_u n) (hdist_v n) (by positivity)
                    ((by positivity : 0 ≤ m_y * Real.sin θ).trans (hdist_u n)))
            _ = (2 / (m_y * Real.sin θ ^ 2)) * ((W (n + 1)).re - (W n).re) := by
                field_simp [hmy_pos.ne', hsin_pos.ne']
        have hsum_head := Finset.sum_le_sum hterm_head
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun n ↦ (W n).re) N_y] at hsum_head
        refine hsum_head.trans ?_
        rcases Nat.eq_zero_or_pos N_y with hNy0 | hNy_pos
        · rw [hNy0, sub_self, mul_zero]; positivity
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hNy_pos.ne'
          have hk_lt : k < N_y := by omega
          have hWk_lt : (W k).re < M_y := hNy_min k hk_lt
          have hWNy_le : (W N_y).re ≤ (2 / D₁) * m_y := by
            have h1 := (hrat k).1
            rw [le_div_iff₀ (hW_re_pos (k + 1))] at h1
            have hnext : (W (k + 1)).re ≤ (1 / D₁) * (W k).re := by
              rw [one_div, le_inv_mul_iff₀ hD₁_pos]; linarith
            rw [hk]
            calc (W (k + 1)).re ≤ (1 / D₁) * (W k).re := hnext
              _ ≤ (1 / D₁) * M_y := mul_le_mul_of_nonneg_left hWk_lt.le (by positivity)
              _ ≤ (1 / D₁) * (2 * m_y) := mul_le_mul_of_nonneg_left hMy_le_2my (by positivity)
              _ = (2 / D₁) * m_y := by ring
          calc (2 / (m_y * Real.sin θ ^ 2)) * ((W N_y).re - (W 0).re)
              ≤ (2 / (m_y * Real.sin θ ^ 2)) * ((2 / D₁) * m_y) :=
                mul_le_mul_of_nonneg_left (by linarith [hW_re_pos 0]) (by positivity)
            _ = 4 / (D₁ * Real.sin θ ^ 2) := by
                field_simp [hmy_pos.ne', hsin_pos.ne', hD₁_pos.ne']; ring
      have htail : (∑' k : ℕ,
          |Complex.arg ((Ω (k + N_y) s - Complex.I * (y : ℂ)) /
            (Ω (k + N_y) s' - Complex.I * (y : ℂ)))|) ≤
          (Real.pi / 2) * |s' - s| *
            (|c₁ - c₂| * (∑' k : ℕ, 1 / (W (k + N_y)).re) +
              (1 / D₁) / (1 - D₂)) := by
        have hgeom_sum : Summable (fun k : ℕ ↦ D₂ ^ k) :=
          summable_geometric_of_lt_one hD₂_pos.le hD₂_lt1
        have hinv_tail : Summable (fun k : ℕ ↦ 1 / (W (k + N_y)).re) :=
          (summable_nat_add_iff N_y).mpr hsum_inv
        have hmaj_sum : Summable (fun k : ℕ ↦
            (Real.pi / 2) * |s' - s| *
              (|c₁ - c₂| * (1 / (W (k + N_y)).re) + (1 / D₁) * D₂ ^ k)) :=
          ((hinv_tail.mul_left |c₁ - c₂|).add (hgeom_sum.mul_left (1 / D₁))).mul_left _
        have hterm_tail : ∀ k : ℕ,
            |Complex.arg ((Ω (k + N_y) s - Complex.I * (y : ℂ)) /
              (Ω (k + N_y) s' - Complex.I * (y : ℂ)))| ≤
            (Real.pi / 2) * |s' - s| *
              (|c₁ - c₂| * (1 / (W (k + N_y)).re) + (1 / D₁) * D₂ ^ k) := by
          intro k
          refine (hpt (k + N_y)).trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _)
            (by positivity))
          have h1 : 1 / (W (k + N_y)).re ≤ D₂ ^ k * (1 / M_y) := by
            rw [Nat.add_comm k N_y]
            exact (hinv_geom N_y k).trans <|
              mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hMy_pos hNy_ge) (by positivity)
          rw [mul_div_assoc]
          calc M_y * (((W (k + N_y + 1)).re - (W (k + N_y)).re) /
                  (‖Ω (k + N_y) s - Complex.I * (y : ℂ)‖ *
                    ‖Ω (k + N_y) s' - Complex.I * (y : ℂ)‖))
              ≤ M_y * ((1 / D₁) * (1 / (W (k + N_y)).re)) :=
                mul_le_mul_of_nonneg_left (hre_diff_div_le (k + N_y)) hMy_pos.le
            _ ≤ M_y * ((1 / D₁) * (D₂ ^ k * (1 / M_y))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hMy_pos.le
            _ = (1 / D₁) * D₂ ^ k := by field_simp [hMy_pos.ne']
        have htsum_le := ((summable_nat_add_iff N_y).mpr hsum_arg).tsum_le_tsum
          hterm_tail hmaj_sum
        refine htsum_le.trans_eq ?_
        rw [tsum_mul_left,
          (hinv_tail.mul_left |c₁ - c₂|).tsum_add (hgeom_sum.mul_left (1 / D₁)),
          tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hD₂_pos.le hD₂_lt1]
        ring
      have hsplit_inv := hsum_inv.sum_add_tsum_nat_add N_y
      change (∑ n ∈ Finset.range N_y, 1 / (W n).re) +
        (∑' k : ℕ, 1 / (W (k + N_y)).re) = S_inv at hsplit_inv
      have hsum_ht : (∑ n ∈ Finset.range N_y,
          |Complex.arg ((Ω n s - Complex.I * (y : ℂ)) / (Ω n s' - Complex.I * (y : ℂ)))|) +
        (∑' k : ℕ, |Complex.arg ((Ω (k + N_y) s - Complex.I * (y : ℂ)) /
          (Ω (k + N_y) s' - Complex.I * (y : ℂ)))|) ≤
        ((Real.pi / 2) * (|c₁ - c₂| * S_inv + 4 / (D₁ * Real.sin θ ^ 2) +
          (1 / D₁) / (1 - D₂))) * |s' - s| := by
        have h1 := add_le_add hhead htail
        have hrhs : (Real.pi / 2) * |s' - s| *
              (|c₁ - c₂| * (∑ n ∈ Finset.range N_y, 1 / (W n).re) + 4 / (D₁ * Real.sin θ ^ 2)) +
            (Real.pi / 2) * |s' - s| *
              (|c₁ - c₂| * (∑' k : ℕ, 1 / (W (k + N_y)).re) + (1 / D₁) / (1 - D₂)) =
            (Real.pi / 2) * (|c₁ - c₂| *
                ((∑ n ∈ Finset.range N_y, 1 / (W n).re) + (∑' k : ℕ, 1 / (W (k + N_y)).re)) +
              4 / (D₁ * Real.sin θ ^ 2) + (1 / D₁) / (1 - D₂)) * |s' - s| := by ring
        rw [hrhs, hsplit_inv] at h1
        exact h1
      refine hsum_ht.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      have hpos_c12 : 0 ≤ (Real.pi / 2) * (2 * |c₁ - c₂| * (1 / D₁) * S_inv) + 1 := by positivity
      dsimp only [K_base]; linarith
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (2 * L_W)
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hM_gt; linarith
  have hM_pos_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  refine ⟨K_base, hK_pos, fun t ht t' ht' y ↦ ?_⟩
  let τ : ℕ → ℝ := fun j ↦ t + ((j : ℝ) / (M : ℝ)) * (t' - t)
  have hτ_mem : ∀ j ≤ M, τ j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j hj
    have hθ_j : 0 ≤ (j : ℝ) / (M : ℝ) ∧ (j : ℝ) / (M : ℝ) ≤ 1 :=
      ⟨by positivity, (div_le_one hM_pos_r).mpr (Nat.cast_le.mpr hj)⟩
    have hconv : τ j = (1 - (j : ℝ) / (M : ℝ)) * t + ((j : ℝ) / (M : ℝ)) * t' := by
      dsimp only [τ]; ring
    rw [hconv]
    exact ⟨by nlinarith [ht.1, ht'.1], by nlinarith [ht.2, ht'.2]⟩
  have hτ_step : ∀ j < M, |τ (j + 1) - τ j| = |t' - t| / (M : ℝ) := fun j _ ↦ by
    have hdiff : τ (j + 1) - τ j = (t' - t) / (M : ℝ) := by
      dsimp only [τ]; push_cast; field_simp [hM_pos_r.ne']; ring
    rw [hdiff, abs_div, abs_of_pos hM_pos_r]
  have hτ_small : ∀ j < M, |τ (j + 1) - τ j| ≤ 1 / (2 * L_W) := fun j hj ↦ by
    rw [hτ_step j hj]
    have ht_le1 : |t' - t| ≤ 1 :=
      abs_le.mpr ⟨by linarith [ht.1, ht.2, ht'.1, ht'.2],
        by linarith [ht.1, ht.2, ht'.1, ht'.2]⟩
    calc |t' - t| / (M : ℝ) ≤ 1 / (M : ℝ) := div_le_div_of_nonneg_right ht_le1 hM_pos_r.le
      _ ≤ 1 / (2 * L_W) := one_div_le_one_div_of_le (by positivity) hM_gt.le
  have hpt_M : ∀ n : ℕ,
      |Complex.arg ((Ω n t - Complex.I * (y : ℂ)) / (Ω n t' - Complex.I * (y : ℂ)))| ≤
        ∑ j ∈ Finset.range M,
          |Complex.arg ((Ω n (τ j) - Complex.I * (y : ℂ)) /
            (Ω n (τ (j + 1)) - Complex.I * (y : ℂ)))| := by
    intro n
    have hne : ∀ j ≤ M, Ω n (τ j) - Complex.I * (y : ℂ) ≠ 0 := fun j hj h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, Complex.zero_re] at hre
      linarith [hW_re_pos n, hΩ_re_ge n (τ j) (hτ_mem j hj)]
    have hind : ∀ k ≤ M,
        |Complex.arg ((Ω n (τ 0) - Complex.I * (y : ℂ)) /
          (Ω n (τ k) - Complex.I * (y : ℂ)))| ≤
          ∑ j ∈ Finset.range k,
            |Complex.arg ((Ω n (τ j) - Complex.I * (y : ℂ)) /
              (Ω n (τ (j + 1)) - Complex.I * (y : ℂ)))| := by
      intro k hk
      induction k with
      | zero => simp [hne 0 (Nat.zero_le M)]
      | succ j ih =>
        rw [Finset.sum_range_succ]
        have hdiv : (Ω n (τ 0) - Complex.I * (y : ℂ)) /
            (Ω n (τ (j + 1)) - Complex.I * (y : ℂ)) =
          ((Ω n (τ 0) - Complex.I * (y : ℂ)) / (Ω n (τ j) - Complex.I * (y : ℂ))) *
            ((Ω n (τ j) - Complex.I * (y : ℂ)) /
              (Ω n (τ (j + 1)) - Complex.I * (y : ℂ))) :=
          (div_mul_div_cancel₀ (hne j (by omega))).symm
        rw [hdiv]
        exact (abs_arg_mul_le (div_ne_zero (hne 0 (Nat.zero_le M)) (hne j (by omega)))
          (div_ne_zero (hne j (by omega)) (hne (j + 1) hk))).trans
          (add_le_add_left (ih (by omega)) _)
    have hτ0 : τ 0 = t := by simp [τ]
    have hτM : τ M = t' := by dsimp only [τ]; rw [div_self hM_pos_r.ne']; ring
    simpa only [hτ0, hτM] using hind M le_rfl
  have hsum_j : ∀ j ∈ Finset.range M, Summable (fun n : ℕ ↦
      |Complex.arg ((Ω n (τ j) - Complex.I * (y : ℂ)) /
        (Ω n (τ (j + 1)) - Complex.I * (y : ℂ)))|) := fun j hj ↦ by
    have hlt := Finset.mem_range.mp hj
    exact (hsmall_step (τ j) (hτ_mem j hlt.le) (τ (j + 1)) (hτ_mem (j + 1) hlt)
      (hτ_small j hlt) y).1
  have hsum_tot_maj : Summable (fun n : ℕ ↦ ∑ j ∈ Finset.range M,
      |Complex.arg ((Ω n (τ j) - Complex.I * (y : ℂ)) /
        (Ω n (τ (j + 1)) - Complex.I * (y : ℂ)))|) :=
    summable_sum hsum_j
  have hsum_main : Summable (fun n : ℕ ↦
      |Complex.arg ((Ω n t - Complex.I * (y : ℂ)) / (Ω n t' - Complex.I * (y : ℂ)))|) :=
    hsum_tot_maj.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt_M
  refine ⟨hsum_main, ?_⟩
  calc (∑' n : ℕ,
          |Complex.arg ((Ω n t - Complex.I * (y : ℂ)) / (Ω n t' - Complex.I * (y : ℂ)))|)
      ≤ ∑' n : ℕ, ∑ j ∈ Finset.range M,
          |Complex.arg ((Ω n (τ j) - Complex.I * (y : ℂ)) /
            (Ω n (τ (j + 1)) - Complex.I * (y : ℂ)))| :=
        hsum_main.tsum_le_tsum hpt_M hsum_tot_maj
    _ = ∑ j ∈ Finset.range M, ∑' n : ℕ,
          |Complex.arg ((Ω n (τ j) - Complex.I * (y : ℂ)) /
            (Ω n (τ (j + 1)) - Complex.I * (y : ℂ)))| :=
        Summable.tsum_finsetSum hsum_j
    _ ≤ ∑ j ∈ Finset.range M, K_base * (|t' - t| / (M : ℝ)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hlt := Finset.mem_range.mp hj
        rw [← hτ_step j hlt]
        exact (hsmall_step (τ j) (hτ_mem j hlt.le) (τ (j + 1)) (hτ_mem (j + 1) hlt)
          (hτ_small j hlt) y).2
    _ = K_base * |t' - t| := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hM_pos_r.ne']

private lemma summable_inv_re_cayley_of_isFineZeroSeqAtOne {z : ℕ → ℂ} (hz : IsFineZeroSeqAtOne z) :
    Summable (fun n : ℕ ↦ 1 / (cayley (z n)).re) := by
  rcases hz with ⟨θ, T₁, T₂, hθ, _, _, hmem, _, _, _, hsum, _, htop, _⟩
  set c₁ := stripLineIntercept θ T₁
  set c₂ := stripLineIntercept θ T₂
  set M_im : ℝ := max |c₁| |c₂|
  have him_le : ∀ n, |(cayley (z n)).im| ≤ |Real.cot θ| * (cayley (z n)).re + M_im := fun n ↦ by
    have hw := ((mem_stripCone_iff_cayleyAt_mem_stripRegion norm_one hθ T₁ T₂).mp (hmem n)).2
    rw [mem_stripRegion_iff, Real.tan_pi_div_two_sub, Real.tan_inv_eq_cot] at hw
    change 0 < (cayley (z n)).re ∧
      (cayley (z n)).im - Real.cot θ * (cayley (z n)).re ∈ Set.uIcc c₁ c₂ at hw
    have hbd : |(cayley (z n)).im - Real.cot θ * (cayley (z n)).re| ≤ M_im := by
      rcases Set.mem_uIcc.mp hw.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact abs_le.mpr ⟨by dsimp only [M_im]; linarith [neg_abs_le c₁, le_max_left |c₁| |c₂|],
          by dsimp only [M_im]; linarith [le_abs_self c₂, le_max_right |c₁| |c₂|]⟩
      · exact abs_le.mpr ⟨by dsimp only [M_im]; linarith [neg_abs_le c₂, le_max_right |c₁| |c₂|],
          by dsimp only [M_im]; linarith [le_abs_self c₁, le_max_left |c₁| |c₂|]⟩
    have htri := abs_add_le ((cayley (z n)).im - Real.cot θ * (cayley (z n)).re)
      (Real.cot θ * (cayley (z n)).re)
    rw [sub_add_cancel, abs_mul, abs_of_pos hw.1] at htri
    linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htop.eventually_ge_atTop (M_im + 1))
  set R₁ : ℝ := |Real.cot θ| + 3
  rw [← summable_nat_add_iff N₀]
  refine (((summable_nat_add_iff N₀).mpr hsum).mul_left R₁).of_nonneg_of_le
    (fun k ↦ div_nonneg zero_le_one
      ((bijOn_cayleyAt_ball norm_one).mapsTo (hmem (k + N₀)).1).le)
    fun k ↦ ?_
  set n := k + N₀
  have hre_ge : M_im + 1 ≤ (cayley (z n)).re := hN₀ n (Nat.le_add_left N₀ k)
  have hre_pos : 0 < (cayley (z n)).re := by linarith [abs_nonneg c₁, le_max_left |c₁| |c₂|]
  have hzn1_le : ‖cayley (z n) + 1‖ ≤ R₁ * (cayley (z n)).re := by
    have htri := Complex.norm_le_abs_re_add_abs_im (cayley (z n) + 1)
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at htri
    rw [abs_of_pos (by linarith : 0 < (cayley (z n)).re + 1)] at htri
    dsimp only [R₁]; nlinarith [him_le n, abs_nonneg (Real.cot θ)]
  have hzn1_pos : 0 < ‖cayley (z n) + 1‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hre0 := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre0
    linarith
  have h1sub_zn : ‖(1 : ℂ) - z n‖ = 2 / ‖cayley (z n) + 1‖ := by
    have h1 := one_sub_cayleyInterp (hmem n).1 (hmem (n + 1)).1 ⟨le_rfl, zero_le_one⟩
    rw [cayleyInterp_zero (hmem n).1] at h1
    rw [h1, norm_div, Complex.norm_ofNat]
  rw [h1sub_zn]
  calc 1 / (cayley (z n)).re
      ≤ 2 / (cayley (z n)).re := div_le_div_of_nonneg_right one_le_two hre_pos.le
    _ = R₁ * (2 / (R₁ * (cayley (z n)).re)) := by
        have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; positivity
        field_simp [hR₁_pos.ne']
    _ ≤ R₁ * (2 / ‖cayley (z n) + 1‖) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_two le_rfl hzn1_pos hzn1_le)
          (by dsimp only [R₁]; positivity)

/-- **Uniform Imaginary-Axis Cayley Argument Series Bound**: for any fine zero sequence $z$ in
$SC(1, \theta, T_1, T_2)$, there exist $N_2 \in \mathbb{N}$ and $K_2 > 0$ such that for all
$t, t' \in [0, 1]$ and all $y \in \mathbb{R}$,
$$\sum_{k=0}^\infty \left|\mathrm{arg}\frac{\varphi(\alpha_{k + N_2}(t)) - i y}
  {\varphi(\alpha_{k + N_2}(t')) - i y}\right| \le K_2 |t' - t|.$$ -/
theorem prop2_arg_cayley_sub_tsum_le {z : ℕ → ℂ} (hz : IsFineZeroSeqAtOne z) :
    ∃ (N₂ : ℕ) (K₂ : ℝ), 0 < K₂ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ,
        Summable (fun k : ℕ ↦ |Complex.arg
          ((cayley (cayleyInterp (z (k + N₂)) (z (k + N₂ + 1)) t) - Complex.I * (y : ℂ)) /
            (cayley (cayleyInterp (z (k + N₂)) (z (k + N₂ + 1)) t') - Complex.I * (y : ℂ)))|) ∧
        (∑' k : ℕ, |Complex.arg
          ((cayley (cayleyInterp (z (k + N₂)) (z (k + N₂ + 1)) t) - Complex.I * (y : ℂ)) /
            (cayley (cayleyInterp (z (k + N₂)) (z (k + N₂ + 1)) t') - Complex.I * (y : ℂ)))|) ≤
          K₂ * |t' - t| := by
  have hsum_inv := summable_inv_re_cayley_of_isFineZeroSeqAtOne hz
  rcases hz with ⟨θ, T₁, T₂, hθ, _, _, hmem, _, _, _, _, hmono, htop,
    ⟨Ct₁, Ct₂, hCt₁, hCt₁₂, hCt₂, hct⟩⟩
  have hball : ∀ n, z n ∈ ball (0 : ℂ) 1 := fun n ↦ (hmem n).1
  have hstrip : ∀ n, cayley (z n) ∈
      stripRegion (Real.pi / 2 - θ) (stripLineIntercept θ T₁) (stripLineIntercept θ T₂) :=
    fun n ↦ ((mem_stripCone_iff_cayleyAt_mem_stripRegion norm_one hθ T₁ T₂).mp (hmem n)).2
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := strip_convex_comb_arg_tsum_le hθ hstrip hmono htop hsum_inv
    hCt₁ hCt₁₂ hCt₂ hct
  refine ⟨0, K₂, hK₂_pos, fun t ht t' ht' y ↦ ?_⟩
  have hspec := hK₂ t ht t' ht' y
  have heq : (fun k : ℕ ↦ |Complex.arg
      ((cayley (cayleyInterp (z (k + 0)) (z (k + 0 + 1)) t) - Complex.I * (y : ℂ)) /
        (cayley (cayleyInterp (z (k + 0)) (z (k + 0 + 1)) t') - Complex.I * (y : ℂ)))|) =
      fun k : ℕ ↦ |Complex.arg
        ((((1 - t : ℝ) : ℂ) * cayley (z k) + (t : ℂ) * cayley (z (k + 1)) - Complex.I * (y : ℂ)) /
          (((1 - t' : ℝ) : ℂ) * cayley (z k) + (t' : ℂ) * cayley (z (k + 1)) -
            Complex.I * (y : ℂ)))| := by
    ext k
    simp only [Nat.add_zero, cayley_cayleyInterp (hball k) (hball (k + 1)) ht,
      cayley_cayleyInterp (hball k) (hball (k + 1)) ht']
  rw [heq]
  exact hspec

/-- **Boundary-Complement Argument Series Bound**: for any fine zero sequence $z$ in
$SC(1, \theta, T_1, T_2)$, there exist $N_3 \in \mathbb{N}$ and $K_3 > 0$ such that for all
$t, t' \in [0, 1]$,
$$\sum_{k=0}^\infty \left|\mathrm{arg}\frac{1 - \alpha_{k + N_3}(t)}
  {1 - \alpha_{k + N_3}(t')}\right| \le K_3 |t' - t|.$$ -/
theorem prop3_arg_one_sub_ratio_tsum_le {z : ℕ → ℂ} (hz : IsFineZeroSeqAtOne z) :
    ∃ (N₃ : ℕ) (K₃ : ℝ), 0 < K₃ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
        Summable (fun k : ℕ ↦ |Complex.arg
          (((1 : ℂ) - cayleyInterp (z (k + N₃)) (z (k + N₃ + 1)) t) /
            ((1 : ℂ) - cayleyInterp (z (k + N₃)) (z (k + N₃ + 1)) t'))|) ∧
        (∑' k : ℕ, |Complex.arg
          (((1 : ℂ) - cayleyInterp (z (k + N₃)) (z (k + N₃ + 1)) t) /
            ((1 : ℂ) - cayleyInterp (z (k + N₃)) (z (k + N₃ + 1)) t'))|) ≤
          K₃ * |t' - t| := by
  have hsum_inv := summable_inv_re_cayley_of_isFineZeroSeqAtOne hz
  rcases hz with ⟨θ, T₁, T₂, hθ, _, _, hmem, _, _, _, _, hmono, htop,
    ⟨Ct₁, Ct₂, hCt₁, hCt₁₂, hCt₂, hct⟩⟩
  have hball : ∀ n, z n ∈ ball (0 : ℂ) 1 := fun n ↦ (hmem n).1
  have h1Ct2_pos : 0 < 1 - Ct₂ := sub_pos.mpr hCt₂
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (htop.eventually_ge_atTop (2 / (1 - Ct₂) + 1))
  let W : ℕ → ℂ := fun k ↦ cayley (z (k + N₃)) + 1
  set c₁ := stripLineIntercept θ T₁
  set c₂ := stripLineIntercept θ T₂
  set m := Real.tan (Real.pi / 2 - θ)
  set c₁' := min c₁ c₂ - |m|
  set c₂' := max c₁ c₂ + |m|
  have hW_strip : ∀ k, W k ∈ stripRegion (Real.pi / 2 - θ) c₁' c₂' := by
    intro k
    have hw := ((mem_stripCone_iff_cayleyAt_mem_stripRegion norm_one hθ T₁ T₂).mp
      (hmem (k + N₃))).2
    rw [mem_stripRegion_iff] at hw ⊢
    change 0 < (cayley (z (k + N₃))).re ∧
      (cayley (z (k + N₃))).im - m * (cayley (z (k + N₃))).re ∈ Set.uIcc c₁ c₂ at hw
    refine ⟨by simp only [W, Complex.add_re, Complex.one_re]; linarith [hw.1], ?_⟩
    simp only [W, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
    have hlin : (cayley (z (k + N₃))).im - m * ((cayley (z (k + N₃))).re + 1) =
        ((cayley (z (k + N₃))).im - m * (cayley (z (k + N₃))).re) - m := by ring
    have hc_le : c₁' ≤ c₂' := by
      have hmin_max : min c₁ c₂ ≤ max c₁ c₂ := min_le_max
      dsimp only [c₁', c₂']
      linarith [abs_nonneg m]
    rw [hlin, Set.uIcc_of_le hc_le, Set.mem_Icc]
    have hmem_Icc : min c₁ c₂ ≤ (cayley (z (k + N₃))).im - m * (cayley (z (k + N₃))).re ∧
        (cayley (z (k + N₃))).im - m * (cayley (z (k + N₃))).re ≤ max c₁ c₂ := by
      rcases Set.mem_uIcc.mp hw.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(min_le_left c₁ c₂).trans h1, h2.trans (le_max_right c₁ c₂)⟩
      · exact ⟨(min_le_right c₁ c₂).trans h1, h2.trans (le_max_left c₁ c₂)⟩
    exact ⟨by dsimp only [c₁']; linarith [hmem_Icc.1, le_abs_self m],
      by dsimp only [c₂']; linarith [hmem_Icc.2, neg_abs_le m]⟩
  have hW_mono : StrictMono (fun k ↦ (W k).re) := fun i j hij ↦ by
    change (cayley (z (i + N₃))).re + 1 < (cayley (z (j + N₃))).re + 1
    have hlt : (cayley (z (i + N₃))).re < (cayley (z (j + N₃))).re :=
      hmono (Nat.add_lt_add_right hij N₃)
    linarith
  have hW_top : Tendsto (fun k ↦ (W k).re) atTop atTop := by
    have h1 : (fun k ↦ (W k).re) = fun k ↦ (cayley (z (k + N₃))).re + 1 := by
      ext k; simp [W]
    rw [h1]
    exact tendsto_atTop_add_const_right atTop 1 (htop.comp (tendsto_add_atTop_nat N₃))
  have hW_inv : Summable (fun k ↦ 1 / (W k).re) := by
    refine ((summable_nat_add_iff N₃).mpr hsum_inv).of_nonneg_of_le
      (fun k ↦ div_nonneg zero_le_one (hW_strip k).1.le) fun k ↦ ?_
    have hpos : 0 < (cayley (z (k + N₃))).re :=
      (bijOn_cayleyAt_ball norm_one).mapsTo (hball (k + N₃))
    exact one_div_le_one_div_of_le hpos
      (by simp only [W, Complex.add_re, Complex.one_re]; linarith)
  set D₂ : ℝ := (1 + Ct₂) / 2
  have hW_rat : ∀ k, Ct₁ ≤ (W k).re / (W (k + 1)).re ∧ (W k).re / (W (k + 1)).re ≤ D₂ := by
    intro k
    set xn := (cayley (z (k + N₃))).re
    set xn1 := (cayley (z (k + N₃ + 1))).re
    have hxn_ge : 2 / (1 - Ct₂) + 1 ≤ xn := hN₃ (k + N₃) (Nat.le_add_left N₃ k)
    have hxn_pos : 0 < xn := (bijOn_cayleyAt_ball norm_one).mapsTo (hball (k + N₃))
    have hxn_lt : xn < xn1 := hmono (Nat.lt_succ_self (k + N₃))
    have hxn1_pos : 0 < xn1 := hxn_pos.trans hxn_lt
    have hct_k := hct (k + N₃)
    have h1 : (W k).re = xn + 1 := by simp [W, xn]
    have h2 : (W (k + 1)).re = xn1 + 1 := by
      dsimp only [W, xn1]; rw [Nat.add_right_comm]; simp
    rw [h1, h2]
    constructor
    · calc Ct₁ ≤ xn / xn1 := hct_k.1
        _ ≤ (xn + 1) / (xn1 + 1) := by
            rw [div_le_div_iff₀ hxn1_pos (by linarith)]; linarith
    · have hxn_le_ct : xn ≤ Ct₂ * xn1 := (div_le_iff₀ hxn1_pos).mp hct_k.2
      have hxn1_ge : 2 / (1 - Ct₂) ≤ xn1 := by linarith
      have hkey : 2 ≤ (1 - Ct₂) * xn1 := (div_le_iff₀' h1Ct2_pos).mp hxn1_ge
      rw [div_le_iff₀ (by linarith)]
      dsimp only [D₂]
      linarith
  obtain ⟨K₃, hK₃_pos, hK₃⟩ := strip_convex_comb_arg_tsum_le hθ hW_strip hW_mono hW_top hW_inv
    hCt₁ (by dsimp only [D₂]; linarith) (by dsimp only [D₂]; linarith) hW_rat
  refine ⟨N₃, K₃, hK₃_pos, fun t ht t' ht' ↦ ?_⟩
  have hspec := hK₃ t ht t' ht' 0
  have heq : (fun k : ℕ ↦ |Complex.arg
      (((1 : ℂ) - cayleyInterp (z (k + N₃)) (z (k + N₃ + 1)) t) /
        ((1 : ℂ) - cayleyInterp (z (k + N₃)) (z (k + N₃ + 1)) t'))|) =
      fun k : ℕ ↦ |Complex.arg
        ((((1 - t : ℝ) : ℂ) * W k + (t : ℂ) * W (k + 1) - Complex.I * ((0 : ℝ) : ℂ)) /
          (((1 - t' : ℝ) : ℂ) * W k + (t' : ℂ) * W (k + 1) - Complex.I * ((0 : ℝ) : ℂ)))| := by
    ext k
    have hWk_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ((1 - s : ℝ) : ℂ) * W k + (s : ℂ) * W (k + 1) - Complex.I * ((0 : ℝ) : ℂ) =
          cayley (cayleyInterp (z (k + N₃)) (z (k + N₃ + 1)) s) + 1 := by
      intro s hs
      rw [cayley_cayleyInterp (hball (k + N₃)) (hball (k + N₃ + 1)) hs]
      dsimp only [W]
      rw [Nat.add_right_comm k 1 N₃]
      push_cast; ring
    rw [hWk_eq t ht, hWk_eq t' ht',
      one_sub_cayleyInterp (hball (k + N₃)) (hball (k + N₃ + 1)) ht,
      one_sub_cayleyInterp (hball (k + N₃)) (hball (k + N₃ + 1)) ht']
    set A := cayley (cayleyInterp (z (k + N₃)) (z (k + N₃ + 1)) t) + 1
    set B := cayley (cayleyInterp (z (k + N₃)) (z (k + N₃ + 1)) t') + 1
    have hA_ne : A ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      have hpos : 0 < (cayley (cayleyInterp (z (k + N₃)) (z (k + N₃ + 1)) t)).re :=
        (bijOn_cayleyAt_ball norm_one).mapsTo
          (cayleyInterp_mem_ball (hball (k + N₃)) (hball (k + N₃ + 1)) ht)
      dsimp only [A] at hre
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
      linarith
    have hB_ne : B ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      have hpos : 0 < (cayley (cayleyInterp (z (k + N₃)) (z (k + N₃ + 1)) t')).re :=
        (bijOn_cayleyAt_ball norm_one).mapsTo
          (cayleyInterp_mem_ball (hball (k + N₃)) (hball (k + N₃ + 1)) ht')
      dsimp only [B] at hre
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
      linarith
    have hdiv : (2 / A) / (2 / B) = B / A := by field_simp [hA_ne, hB_ne]
    rw [hdiv, abs_arg_div_symm]
  rw [heq]
  exact hspec

end Papers.arxiv_2302_00830
