module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Yu. Glazyrina, Yu. S. Goryacheva, Sz.
   Gy. Révész, "The growth order of the optimal constants in Tur\'{a}n-Er\H{o}d type
   inequalities in $L^q(K,\mu)$", arXiv:2306.14315, https://arxiv.org/abs/2306.14315. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14315.Defs

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Geometric Containment and Strip Selection Lemmas for `arXiv:2306.14315`

Elementary circle bounds, rectangle containment (Lemma 1), and width-scale strip pigeonhole
selection (Lemma 2) for normalized sets $K \subset \mathbb{C}$ of diameter $2$ with
$-1, 1 \in K$.

## Main declarations

- **Normalized circle bounds**: `isBounded_of_diam_eq_two`, `norm_sub_neg_one_le_of_diam_le`,
  `norm_sub_one_le_of_diam_le`, `one_add_re_sq_add_im_sq_le_four`,
  `one_sub_re_sq_add_im_sq_le_four`, `mem_closedBall_of_diam_two`,
  `im_sq_le_four_sub_one_add_re_sq`, `norm_one_sub_sq_le_of_diam_two`,
  `norm_one_sub_le_one_of_diam_two`.
- **Rectangle containment (`Lemma 1`)**: `lemma1_im_le_width`, `lemma1_subset_rectangle`.
- **Strip selection (`Lemma 2`)**: `lemma2_exists_strip`, `lemma2_exists_strip_ennreal`,
  `lemma2_strip_endpoints_mem`, `image_neg_strip`.

## Source correspondence

Source paper: `arXiv:2306.14315`, `main.tex`:
- Lines 352–370 (`\label{lemma1}`): `lemma1_im_le_width`, `lemma1_subset_rectangle`.
- Lines 375–408 (`\label{lemma2}`): `lemma2_exists_strip`, `lemma2_exists_strip_ennreal`
  (generalizing the source hypotheses by omitting the unused compactness, normalization, and
  upper parameter bounds once $K_\delta$ is written as `kSlice K (-1) 1 δ`).
  In the proof of Lemma 2 (line 405), the endpoint formula for $\ell_0 \le 0$ uses
  $(\ell_0 - 1)w$ in place of the source's $-\ell_0 w$ so that
  $[(\ell_0 - 1)w, \ell_0 w] \cap [-\delta, \delta] \subseteq [A - w, A]$ holds with
  $-\delta \le A - w < 0$.
- Lines 970–974 (circle estimate on $K_2$): `mem_closedBall_of_diam_two`,
  `im_sq_le_four_sub_one_add_re_sq`, `norm_one_sub_sq_le_of_diam_two`,
  `norm_one_sub_le_one_of_diam_two`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2306_14315

/-! ### 1. Normalized circle bounds -/

/-- Any set $K \subset \mathbb{C}$ with `diam K = 2` is bounded. -/
theorem isBounded_of_diam_eq_two {K : Set ℂ} (hd : diam K = 2) : Bornology.IsBounded K := by
  by_contra h
  have h0 : diam K = 0 := by rw [diam_def, Metric.diam_eq_zero_of_unbounded h]
  linarith

/-- If $K \subset \mathbb{C}$ is bounded with $\mathrm{diam}(K) \le 2$ and $-1 \in K$, then every
$z \in K$ satisfies $\|z - (-1)\| \le 2$. -/
theorem norm_sub_neg_one_le_of_diam_le {K : Set ℂ} (hK : Bornology.IsBounded K)
    (hd : diam K ≤ 2) (hneg : (-1 : ℂ) ∈ K) {z : ℂ} (hz : z ∈ K) :
    ‖z - (-1 : ℂ)‖ ≤ 2 := by
  rw [← dist_eq_norm]
  rw [diam_def] at hd
  exact (Metric.dist_le_diam_of_mem hK hz hneg).trans hd

/-- If $K \subset \mathbb{C}$ is bounded with $\mathrm{diam}(K) \le 2$ and $1 \in K$, then every
$z \in K$ satisfies $\|z - 1\| \le 2$. -/
theorem norm_sub_one_le_of_diam_le {K : Set ℂ} (hK : Bornology.IsBounded K)
    (hd : diam K ≤ 2) (hpos : (1 : ℂ) ∈ K) {z : ℂ} (hz : z ∈ K) :
    ‖z - (1 : ℂ)‖ ≤ 2 := by
  rw [← dist_eq_norm]
  rw [diam_def] at hd
  exact (Metric.dist_le_diam_of_mem hK hz hpos).trans hd

/-- Coordinate form of $\|z - (-1)\| \le 2$: $(1 + \mathrm{Re}(z))^2 + \mathrm{Im}(z)^2 \le 4$. -/
theorem one_add_re_sq_add_im_sq_le_four {z : ℂ} (h : ‖z - (-1 : ℂ)‖ ≤ 2) :
    (1 + z.re) ^ 2 + z.im ^ 2 ≤ 4 := by
  have hsq : ‖z - (-1 : ℂ)‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (z - (-1 : ℂ))]
  rw [sub_neg_eq_add, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at hsq
  linarith

/-- Coordinate form of $\|z - 1\| \le 2$: $(1 - \mathrm{Re}(z))^2 + \mathrm{Im}(z)^2 \le 4$. -/
theorem one_sub_re_sq_add_im_sq_le_four {z : ℂ} (h : ‖z - (1 : ℂ)‖ ≤ 2) :
    (1 - z.re) ^ 2 + z.im ^ 2 ≤ 4 := by
  have hsq : ‖z - (1 : ℂ)‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (z - (1 : ℂ))]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hsq
  linarith

/-- If $K \subset \mathbb{C}$ is bounded with $\mathrm{diam}(K) \le 2$ and $-1, 1 \in K$, then
every $z \in K$ satisfies $\|z - (-1)\| \le 2$, $\|z - 1\| \le 2$, and
$\mathrm{Re}(z) \in [-1, 1]$. -/
theorem mem_closedBall_of_diam_two {K : Set ℂ} (hK : Bornology.IsBounded K)
    (hd : diam K ≤ 2) (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K) {z : ℂ} (hz : z ∈ K) :
    ‖z - (-1 : ℂ)‖ ≤ 2 ∧ ‖z - (1 : ℂ)‖ ≤ 2 ∧ z.re ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1 := norm_sub_neg_one_le_of_diam_le hK hd hneg hz
  have h2 := norm_sub_one_le_of_diam_le hK hd hpos hz
  have hs1 := one_add_re_sq_add_im_sq_le_four h1
  have hs2 := one_sub_re_sq_add_im_sq_le_four h2
  have hre_le : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
  have hre_ge : -1 ≤ z.re := by nlinarith [sq_nonneg z.im]
  exact ⟨h1, h2, ⟨hre_ge, hre_le⟩⟩

/-- Under $\mathrm{diam}(K) \le 2$ with $-1 \in K$, any $z \in K$ satisfies
$\mathrm{Im}(z)^2 \le 4 - (1 + \mathrm{Re}(z))^2$. -/
theorem im_sq_le_four_sub_one_add_re_sq {K : Set ℂ} (hK : Bornology.IsBounded K)
    (hd : diam K ≤ 2) (hneg : (-1 : ℂ) ∈ K) {z : ℂ} (hz : z ∈ K) :
    z.im ^ 2 ≤ 4 - (1 + z.re) ^ 2 := by
  linarith [one_add_re_sq_add_im_sq_le_four (norm_sub_neg_one_le_of_diam_le hK hd hneg hz)]

/-- Under $\mathrm{diam}(K) \le 2$ with $-1 \in K$, any $z \in K$ satisfies
$\|1 - z\|^2 \le 4 - 4\,\mathrm{Re}(z)$. -/
theorem norm_one_sub_sq_le_of_diam_two {K : Set ℂ} (hK : Bornology.IsBounded K)
    (hd : diam K ≤ 2) (hneg : (-1 : ℂ) ∈ K) {z : ℂ} (hz : z ∈ K) :
    ‖(1 : ℂ) - z‖ ^ 2 ≤ 4 - 4 * z.re := by
  have hy := im_sq_le_four_sub_one_add_re_sq hK hd hneg hz
  have hsq : ‖(1 : ℂ) - z‖ ^ 2 = (1 - z.re) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    ring
  linarith

/-- Under $\mathrm{diam}(K) \le 2$ with $-1 \in K$, any $z \in K$ with
$\frac{3}{4} \le \mathrm{Re}(z)$ satisfies $\|1 - z\| \le 1$. -/
theorem norm_one_sub_le_one_of_diam_two {K : Set ℂ} (hK : Bornology.IsBounded K)
    (hd : diam K ≤ 2) (hneg : (-1 : ℂ) ∈ K) {z : ℂ} (hz : z ∈ K) (hre : (3 : ℝ) / 4 ≤ z.re) :
    ‖(1 : ℂ) - z‖ ≤ 1 := by
  have hsq : ‖(1 : ℂ) - z‖ ^ 2 ≤ 1 := by
    linarith [norm_one_sub_sq_le_of_diam_two hK hd hneg hz]
  nlinarith [norm_nonneg ((1 : ℂ) - z)]

/-! ### 2. Rectangle containment (Lemma 1) -/

private lemma abs_re_sub_mul_exp_le_dirWidth {K : Set ℂ} (hK : Bornology.IsBounded K)
    {a b : ℂ} (ha : a ∈ K) (hb : b ∈ K) (γ : ℝ) :
    |((a - b) * Complex.exp (Complex.I * γ)).re| ≤ dirWidth K γ := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  let f : ℂ → ℝ := fun w ↦ (w * Complex.exp (Complex.I * γ)).re
  have hle : ∀ w ∈ K, |f w| ≤ R := fun w hw ↦
    (Complex.abs_re_le_norm _).trans <| by
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hR w hw
  have hbddA : BddAbove (f '' K) := ⟨R, fun _ ⟨w, hw, h⟩ ↦ h ▸ (le_abs_self _).trans (hle w hw)⟩
  have hbddB : BddBelow (f '' K) := ⟨-R, fun _ ⟨w, hw, h⟩ ↦ h ▸ neg_le_of_abs_le (hle w hw)⟩
  have hsub : ∀ u ∈ K, ∀ v ∈ K, f u - f v ≤ dirWidth K γ := fun u hu v hv ↦ by
    rw [dirWidth_def]
    exact sub_le_sub (le_csSup hbddA ⟨u, hu, rfl⟩) (csInf_le hbddB ⟨v, hv, rfl⟩)
  rw [abs_le, sub_mul, Complex.sub_re]
  exact ⟨by linarith [hsub b hb a ha], hsub a ha b hb⟩

private lemma abs_le_of_circle_angle {x y c s : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1)
    (hcirc : (1 + x) ^ 2 + y ^ 2 ≤ 4) (hcs : c ^ 2 + s ^ 2 = 1)
    (hc : 2 * |c| ≤ |y|) (hsign : 0 ≤ c * y * s) :
    |y| ≤ |(x - 1) * c - y * s| := by
  have hx_nonneg : 0 ≤ 1 - x := sub_nonneg.mpr hx2
  have h1x_nonneg : 0 ≤ 1 + x := by linarith
  have hs_sq : (1 + x) ^ 2 ≤ (2 * |s|) ^ 2 := by
    have hcy : (2 * |c|) ^ 2 ≤ y ^ 2 := by nlinarith [abs_nonneg c, abs_nonneg y, sq_abs y]
    calc (1 + x) ^ 2 ≤ 4 - y ^ 2 := by linarith
      _ ≤ 4 - (2 * |c|) ^ 2 := by linarith
      _ = 4 * (1 - c ^ 2) := by rw [mul_pow, sq_abs]; ring
      _ = 4 * s ^ 2 := by linarith
      _ = (2 * |s|) ^ 2 := by rw [mul_pow, sq_abs]; ring
  have h2s : 1 + x ≤ 2 * |s| := by
    have h := sq_le_sq.mp hs_sq
    rwa [abs_of_nonneg h1x_nonneg, abs_of_nonneg (by positivity)] at h
  have h1s_pos : 0 < 1 + |s| := by linarith [abs_nonneg s]
  have h1s_lower : (3 + x) / 2 ≤ 1 + |s| := by linarith
  have hy_sq : y ^ 2 ≤ (1 - x) * (3 + x) := by nlinarith
  have hcore : |y| * (1 - |s|) ≤ (1 - x) * |c| := by
    have hyc : |y| * |c| ≤ y ^ 2 / 2 := by nlinarith [abs_nonneg y, sq_abs y]
    refine le_of_mul_le_mul_right ?_ h1s_pos
    calc (|y| * (1 - |s|)) * (1 + |s|)
        = |y| * (1 - |s| ^ 2) := by ring
      _ = |y| * c ^ 2 := by rw [sq_abs]; linear_combination -|y| * hcs
      _ = |c| * (|y| * |c|) := by rw [← sq_abs c]; ring
      _ ≤ |c| * (y ^ 2 / 2) := mul_le_mul_of_nonneg_left hyc (abs_nonneg c)
      _ ≤ |c| * ((1 - x) * (3 + x) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
      _ = ((1 - x) * |c|) * ((3 + x) / 2) := by ring
      _ ≤ ((1 - x) * |c|) * (1 + |s|) :=
          mul_le_mul_of_nonneg_left h1s_lower (mul_nonneg hx_nonneg (abs_nonneg c))
  have habs : (1 - x) * |c| + |y| * |s| ≤ |(x - 1) * c - y * s| := by
    have hcys : |c| * |y| * |s| = c * y * s := by
      rw [← abs_mul, ← abs_mul, abs_of_nonneg hsign]
    have hsq : ((1 - x) * |c| + |y| * |s|) ^ 2 = ((x - 1) * c - y * s) ^ 2 := by
      calc ((1 - x) * |c| + |y| * |s|) ^ 2
          = (1 - x) ^ 2 * |c| ^ 2 + 2 * (1 - x) * (|c| * |y| * |s|) + |y| ^ 2 * |s| ^ 2 := by
            ring
        _ = (1 - x) ^ 2 * c ^ 2 + 2 * (1 - x) * (c * y * s) + y ^ 2 * s ^ 2 := by
            rw [sq_abs c, sq_abs y, sq_abs s, hcys]
        _ = ((x - 1) * c - y * s) ^ 2 := by ring
    have h := sq_le_sq.mp hsq.le
    rwa [abs_of_nonneg (by positivity)] at h
  linarith

/-- If $K \subset \mathbb{C}$ is bounded with $\mathrm{diam}(K) = 2$ and $-1, 1 \in K$, then
every $z \in K$ satisfies $|\mathrm{Im}(z)| \le w(K)$. -/
theorem lemma1_im_le_width {K : Set ℂ} (hK : Bornology.IsBounded K) (hd : diam K = 2)
    (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K) {z : ℂ} (hz : z ∈ K) :
    |z.im| ≤ width K := by
  have hball := mem_closedBall_of_diam_two hK hd.le hneg hpos hz
  have h1 := one_add_re_sq_add_im_sq_le_four hball.1
  have h2 := one_sub_re_sq_add_im_sq_le_four hball.2.1
  have hx1 : -1 ≤ z.re := hball.2.2.1
  have hx2 : z.re ≤ 1 := hball.2.2.2
  rw [width_def]
  refine le_csInf ⟨dirWidth K 0, 0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, rfl⟩ ?_
  rintro _ ⟨γ, -, rfl⟩
  let c : ℝ := Real.cos γ
  let s : ℝ := Real.sin γ
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq γ
  have hre_exp : ∀ w : ℂ, (w * Complex.exp (Complex.I * γ)).re = w.re * c - w.im * s := fun w ↦ by
    rw [Complex.mul_re]
    have hre : (Complex.exp (Complex.I * γ)).re = c := by
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    have him : (Complex.exp (Complex.I * γ)).im = s := by
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
  have hdiam_dir : 2 * |c| ≤ dirWidth K γ := by
    have h := abs_re_sub_mul_exp_le_dirWidth hK hpos hneg γ
    rw [hre_exp] at h
    have heq : |((1 : ℂ) - (-1 : ℂ)).re * c - ((1 : ℂ) - (-1 : ℂ)).im * s| = 2 * |c| := by
      have hre : ((1 : ℂ) - (-1 : ℂ)).re = 2 := by norm_num
      have him : ((1 : ℂ) - (-1 : ℂ)).im = 0 := by norm_num
      rw [hre, him, zero_mul, sub_zero, abs_mul, abs_of_nonneg (by norm_num)]
    exact heq ▸ h
  have hzneg_dir : |(z.re + 1) * c - z.im * s| ≤ dirWidth K γ := by
    have h := abs_re_sub_mul_exp_le_dirWidth hK hz hneg γ
    rw [hre_exp] at h
    simpa using h
  have hzpos_dir : |(z.re - 1) * c - z.im * s| ≤ dirWidth K γ := by
    have h := abs_re_sub_mul_exp_le_dirWidth hK hz hpos γ
    rw [hre_exp] at h
    simpa using h
  by_cases hc : 2 * |c| ≤ |z.im|
  · rcases le_total 0 (c * z.im * s) with hsign | hsign
    · exact (abs_le_of_circle_angle hx1 hx2 h1 hcs hc hsign).trans hzpos_dir
    · have h' := abs_le_of_circle_angle (x := -z.re) (y := z.im) (c := -c) (s := s)
        (by linarith) (by linarith) (by simpa [sub_eq_add_neg, add_comm] using h2)
        (by simpa using hcs) (by simpa using hc) (by linarith)
      have heq : |(-z.re - 1) * (-c) - z.im * s| = |(z.re + 1) * c - z.im * s| := by
        congr 1; ring
      exact (heq ▸ h').trans hzneg_dir
  · linarith

/-- If $K \subset \mathbb{C}$ is bounded with $\mathrm{diam}(K) = 2$ and $-1, 1 \in K$, then
$K$ lies in the rectangle $[-1, 1] \times [-i w(K), i w(K)]$. -/
theorem lemma1_subset_rectangle {K : Set ℂ} (hK : Bornology.IsBounded K) (hd : diam K = 2)
    (hneg : (-1 : ℂ) ∈ K) (hpos : (1 : ℂ) ∈ K) :
    K ⊆ {z : ℂ | z.re ∈ Set.Icc (-1 : ℝ) 1 ∧ z.im ∈ Set.Icc (-width K) (width K)} :=
  fun _ hz ↦ ⟨(mem_closedBall_of_diam_two hK hd.le hneg hpos hz).2.2,
    abs_le.mp (lemma1_im_le_width hK hd hneg hpos hz)⟩

/-! ### 3. Strip selection (Lemma 2) -/

/-- For any set $K \subset \mathbb{C}$ with $w(K) > 0$, a measure $\mu$ with $\mu(K) < \infty$,
and parameters $\theta \in \mathbb{R}$, $\delta > 0$ satisfying $w(K) + \delta < 1$ and
$\theta\,\mu(K) \le \mu(K_\delta)$ (with $K_\delta$ taken relative to $-1, 1$), there exists
$A \in \mathbb{R}$ with $0 < A \le \delta$ or $-\delta \le A - w(K) < 0$ such that the strip
$\{z \in K \mid A - w(K) \le \mathrm{Re}(z) \le A\}$ has measure at least
$\frac{w(K)}{2}\theta\,\mu(K)$. -/
theorem lemma2_exists_strip {K : Set ℂ} (hw : 0 < width K) {μ : Measure ℂ} (hμ_fin : μ K ≠ ⊤)
    {θ δ : ℝ} (hδ0 : 0 < δ) (hwδ : width K + δ < 1)
    (hμ_slice : θ * (μ K).toReal ≤ (μ (kSlice K (-1) 1 δ)).toReal) :
    ∃ A : ℝ, ((0 < A ∧ A ≤ δ) ∨ (-δ ≤ A - width K ∧ A - width K < 0)) ∧
      width K / 2 * θ * (μ K).toReal ≤ (μ {z ∈ K | z.re ∈ Set.Icc (A - width K) A}).toReal := by
  let w : ℝ := width K
  let L : ℕ := Nat.ceil (δ / w)
  have hL_pos : 1 ≤ L := Nat.ceil_pos.mpr (div_pos hδ0 hw)
  have hδ_le_Lw : δ ≤ (L : ℝ) * w := (div_le_iff₀ hw).mp (Nat.le_ceil (δ / w))
  have hLw_lt_one : (L : ℝ) * w < 1 := by
    have hL_lt : (L : ℝ) < δ / w + 1 := Nat.ceil_lt_add_one (div_pos hδ0 hw).le
    have h1 : (L : ℝ) * w < (δ / w + 1) * w := mul_lt_mul_of_pos_right hL_lt hw
    have h2 : (δ / w + 1) * w = δ + w := by rw [add_mul, div_mul_cancel₀ _ hw.ne', one_mul]
    linarith
  have h2L_le : 2 * (L : ℝ) ≤ 2 / w := by
    rw [le_div_iff₀ hw]
    linarith
  let I : Finset ℤ := Finset.Icc (-(L : ℤ) + 1) (L : ℤ)
  have hI_ne : I.Nonempty := ⟨(L : ℤ), Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  have hI_card : I.card = 2 * L := by
    simp only [I, Int.card_Icc]
    omega
  let Q : ℤ → Set ℂ := fun ℓ ↦
    {z ∈ K | z.re ∈ Set.Icc (((ℓ : ℝ) - 1) * w) ((ℓ : ℝ) * w) ∩ Set.Icc (-δ) δ}
  have hcover : kSlice K (-1) 1 δ ⊆ ⋃ ℓ ∈ I, Q ℓ := by
    intro z hz
    rw [kSlice_neg_one_one] at hz
    rcases hz with ⟨hzK, hz_lo, hz_hi⟩
    let ℓ : ℤ := max (-(L : ℤ) + 1) (Int.ceil (z.re / w))
    have hceil_le : Int.ceil (z.re / w) ≤ (L : ℤ) := by
      refine Int.ceil_le.mpr ?_
      have hz_div : z.re / w ≤ (L : ℝ) := (div_le_iff₀ hw).mpr (hz_hi.trans hδ_le_Lw)
      exact_mod_cast hz_div
    have hℓ_mem : ℓ ∈ I := Finset.mem_Icc.mpr ⟨le_max_left _ _, max_le (by omega) hceil_le⟩
    have hre_hi : z.re ≤ (ℓ : ℝ) * w := by
      have hceil : z.re / w ≤ (Int.ceil (z.re / w) : ℝ) := Int.le_ceil (z.re / w)
      have hle : (Int.ceil (z.re / w) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast le_max_right _ _
      exact (div_le_iff₀ hw).mp (hceil.trans hle)
    have hre_lo : ((ℓ : ℝ) - 1) * w ≤ z.re := by
      rcases le_total (-(L : ℤ) + 1) (Int.ceil (z.re / w)) with hcmp | hcmp
      · have hℓ_eq : ℓ = Int.ceil (z.re / w) := max_eq_right hcmp
        have hlt : (Int.ceil (z.re / w) : ℝ) - 1 < z.re / w := by
          linarith [Int.ceil_lt_add_one (z.re / w)]
        have hlt' : ((ℓ : ℝ) - 1) < z.re / w := by
          rw [hℓ_eq]
          exact hlt
        exact le_of_lt ((lt_div_iff₀ hw).mp hlt')
      · have hℓ_eq : ℓ = -(L : ℤ) + 1 := max_eq_left hcmp
        have hLw : ((ℓ : ℝ) - 1) * w = -(L : ℝ) * w := by
          rw [hℓ_eq]
          push_cast
          ring
        rw [hLw]
        linarith
    exact mem_biUnion hℓ_mem ⟨hzK, ⟨hre_lo, hre_hi⟩, ⟨hz_lo, hz_hi⟩⟩
  obtain ⟨ℓ₀, hℓ₀_mem, hℓ₀_max⟩ := Finset.exists_max_image I (fun ℓ ↦ μ (Q ℓ)) hI_ne
  have hQ_sub : ∀ ℓ : ℤ, Q ℓ ⊆ K := fun _ _ hz ↦ hz.1
  have hQ_fin : μ (Q ℓ₀) ≠ ⊤ := ne_top_of_le_ne_top hμ_fin (measure_mono (hQ_sub ℓ₀))
  have hsum_le : μ (kSlice K (-1) 1 δ) ≤ (2 * L : ℕ) * μ (Q ℓ₀) := by
    calc μ (kSlice K (-1) 1 δ)
        ≤ μ (⋃ ℓ ∈ I, Q ℓ) := measure_mono hcover
      _ ≤ ∑ ℓ ∈ I, μ (Q ℓ) := measure_biUnion_finset_le I Q
      _ ≤ ∑ _ ∈ I, μ (Q ℓ₀) := Finset.sum_le_sum fun ℓ hℓ ↦ hℓ₀_max ℓ hℓ
      _ = I.card * μ (Q ℓ₀) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * L : ℕ) * μ (Q ℓ₀) := by rw [hI_card]
  have htoReal_le : (μ (kSlice K (-1) 1 δ)).toReal ≤ 2 * (L : ℝ) * (μ (Q ℓ₀)).toReal := by
    have hfin_rhs : ((2 * L : ℕ) : ℝ≥0∞) * μ (Q ℓ₀) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hQ_fin
    have h := ENNReal.toReal_mono hfin_rhs hsum_le
    simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_assoc] using h
  have hQ_lower : w / 2 * θ * (μ K).toReal ≤ (μ (Q ℓ₀)).toReal := by
    have h1 : θ * (μ K).toReal ≤ (2 / w) * (μ (Q ℓ₀)).toReal := by
      calc θ * (μ K).toReal
          ≤ (μ (kSlice K (-1) 1 δ)).toReal := hμ_slice
        _ ≤ (2 * (L : ℝ)) * (μ (Q ℓ₀)).toReal := htoReal_le
        _ ≤ (2 / w) * (μ (Q ℓ₀)).toReal :=
            mul_le_mul_of_nonneg_right h2L_le ENNReal.toReal_nonneg
    have h2 : (w / 2) * (θ * (μ K).toReal) ≤ (w / 2) * ((2 / w) * (μ (Q ℓ₀)).toReal) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hcancel : w / 2 * (2 / w) = 1 := by
      rw [div_mul_div_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), div_self hw.ne']
    rw [← mul_assoc (w / 2) (2 / w), hcancel, one_mul] at h2
    linarith
  have hℓ₀_sub : ∀ A : ℝ, Q ℓ₀ ⊆ {z ∈ K | z.re ∈ Set.Icc (A - w) A} →
      w / 2 * θ * (μ K).toReal ≤ (μ {z ∈ K | z.re ∈ Set.Icc (A - w) A}).toReal := by
    intro A hsub
    have hfin_strip : μ {z ∈ K | z.re ∈ Set.Icc (A - w) A} ≠ ⊤ :=
      ne_top_of_le_ne_top hμ_fin (measure_mono fun _ hz ↦ hz.1)
    exact hQ_lower.trans (ENNReal.toReal_mono hfin_strip (measure_mono hsub))
  by_cases hpos_ℓ : 0 < ℓ₀
  · let A : ℝ := min ((ℓ₀ : ℝ) * w) δ
    refine ⟨A, Or.inl ⟨lt_min (mul_pos (by exact_mod_cast hpos_ℓ) hw) hδ0, min_le_right _ _⟩,
      hℓ₀_sub A ?_⟩
    rintro z ⟨hzK, ⟨hz_lo, hz_hi⟩, ⟨_, hz_δ⟩⟩
    have hA_lo : A - w ≤ ((ℓ₀ : ℝ) - 1) * w := by
      have : A ≤ (ℓ₀ : ℝ) * w := min_le_left _ _
      linarith
    exact ⟨hzK, hA_lo.trans hz_lo, le_min hz_hi hz_δ⟩
  · let A : ℝ := w + max (((ℓ₀ : ℝ) - 1) * w) (-δ)
    have hℓ₀_nonpos : ℓ₀ ≤ 0 := le_of_not_gt hpos_ℓ
    have hA_sub : A - w = max (((ℓ₀ : ℝ) - 1) * w) (-δ) := by ring
    have hneg_lo : -δ ≤ A - w := hA_sub ▸ le_max_right _ _
    have hneg_hi : A - w < 0 := by
      rw [hA_sub]
      have h1 : ((ℓ₀ : ℝ) - 1) * w < 0 := by
        have hℓ1 : (ℓ₀ : ℝ) - 1 ≤ -1 := by
          have : (ℓ₀ : ℝ) ≤ 0 := by exact_mod_cast hℓ₀_nonpos
          linarith
        nlinarith
      exact max_lt h1 (by linarith)
    refine ⟨A, Or.inr ⟨hneg_lo, hneg_hi⟩, hℓ₀_sub A ?_⟩
    rintro z ⟨hzK, ⟨hz_lo, hz_hi⟩, ⟨hz_δlo, _⟩⟩
    have hz_lo' : A - w ≤ z.re := hA_sub ▸ max_le hz_lo hz_δlo
    have hz_hi' : z.re ≤ A := by
      have hle : ((ℓ₀ : ℝ) - 1) * w ≤ A - w := hA_sub ▸ le_max_left _ _
      linarith
    exact ⟨hzK, hz_lo', hz_hi'⟩

/-- `ENNReal` version of `lemma2_exists_strip`: for $K \subset \mathbb{C}$ with $w(K) > 0$, a
measure $\mu$ with $\mu(K) < \infty$, and parameters $\theta \ge 0$, $\delta > 0$ satisfying
$w(K) + \delta < 1$ and `ENNReal.ofReal θ * μ K ≤ μ (kSlice K (-1) 1 δ)`, there exists a strip
endpoint `A` with `0 < A ≤ δ` or `-δ ≤ A - width K < 0` such that
`ENNReal.ofReal (width K / 2 * θ) * μ K ≤ μ {z ∈ K | z.re ∈ Set.Icc (A - width K) A}`. -/
theorem lemma2_exists_strip_ennreal {K : Set ℂ} (hw : 0 < width K)
    {μ : Measure ℂ} (hμ_fin : μ K ≠ ⊤) {θ δ : ℝ} (hθ0 : 0 ≤ θ) (hδ0 : 0 < δ)
    (hwδ : width K + δ < 1)
    (hμ_slice : ENNReal.ofReal θ * μ K ≤ μ (kSlice K (-1) 1 δ)) :
    ∃ A : ℝ, ((0 < A ∧ A ≤ δ) ∨ (-δ ≤ A - width K ∧ A - width K < 0)) ∧
      ENNReal.ofReal (width K / 2 * θ) * μ K ≤
        μ {z ∈ K | z.re ∈ Set.Icc (A - width K) A} := by
  have hslice_real : θ * (μ K).toReal ≤ (μ (kSlice K (-1) 1 δ)).toReal := by
    have hfin_s : μ (kSlice K (-1) 1 δ) ≠ ⊤ :=
      ne_top_of_le_ne_top hμ_fin (measure_mono (kSlice_subset K (-1) 1 δ))
    have h := ENNReal.toReal_mono hfin_s hμ_slice
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ0] using h
  obtain ⟨A, hA_mem, hA_le⟩ := lemma2_exists_strip hw hμ_fin hδ0 hwδ hslice_real
  refine ⟨A, hA_mem, ?_⟩
  have hnonneg : 0 ≤ width K / 2 * θ := by positivity
  have hfin_strip : μ {z ∈ K | z.re ∈ Set.Icc (A - width K) A} ≠ ⊤ :=
    ne_top_of_le_ne_top hμ_fin
      (measure_mono fun _ (hz : _ ∈ {z ∈ K | z.re ∈ Set.Icc (A - width K) A}) ↦ hz.1)
  rw [← ENNReal.ofReal_toReal hμ_fin, ← ENNReal.ofReal_mul hnonneg,
    ENNReal.ofReal_le_iff_le_toReal hfin_strip]
  exact hA_le

/-- Any strip endpoint $A$ satisfying `0 < A ≤ δ` or `-δ ≤ A - w < 0` with `0 < w` and
`w + δ < 1` puts both `A - w` and `A` strictly inside `(-1, 1)`. -/
theorem lemma2_strip_endpoints_mem {w δ A : ℝ} (hw : 0 < w) (hwδ : w + δ < 1)
    (hA : (0 < A ∧ A ≤ δ) ∨ (-δ ≤ A - w ∧ A - w < 0)) :
    A - w ∈ Set.Ioo (-1 : ℝ) 1 ∧ A ∈ Set.Ioo (-1 : ℝ) 1 := by
  rcases hA with ⟨hA0, hAδ⟩ | ⟨hlo, hhi⟩
  · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Image of a vertical strip under the reflection `affineMap (-1 : ℂ) 0` (`z ↦ -z`). -/
theorem image_neg_strip (K : Set ℂ) (a b : ℝ) :
    affineMap (-1 : ℂ) 0 '' {z ∈ K | z.re ∈ Set.Icc a b} =
      {z ∈ affineMap (-1 : ℂ) 0 '' K | z.re ∈ Set.Icc (-b) (-a)} := by
  ext w
  simp only [mem_image, mem_sep_iff, Set.mem_Icc, affineMap_apply, sub_zero, neg_one_mul]
  constructor
  · rintro ⟨z, ⟨hzK, hlo, hhi⟩, rfl⟩
    exact ⟨⟨z, hzK, rfl⟩, by simp only [Complex.neg_re]; linarith,
      by simp only [Complex.neg_re]; linarith⟩
  · rintro ⟨⟨z, hzK, rfl⟩, hlo, hhi⟩
    simp only [Complex.neg_re] at hlo hhi
    exact ⟨z, ⟨hzK, by linarith, by linarith⟩, rfl⟩

end Papers.arxiv_2306_14315
