module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, "Generalized Bohr
   inequalities for certain classes of functions and their applications", arXiv:2308.13188 (v1),
   https://arxiv.org/abs/2308.13188. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrInequality.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy
import Papers.arxiv_2308_13188.AnalyticBohr
import Papers.arxiv_2308_13188.AnalyticBounds

/-!
# Improved Area-Weighted and Squared-Term Bohr Inequalities for $\mathcal{B}$

Formalizes Section 2.1(II) (improved Bohr inequalities involving the planar Dirichlet integral
$S_r(f)/\pi$ and $|a_k|^2 r^k$) of Molla Basir Ahamed, *Generalized Bohr inequalities for certain
classes of functions and their applications*, `arXiv:2308.13188v1`, under standard Lean axioms.

## Main declarations

- `app_II_i_a_improved`, `app_II_i_a_sharp`: Kayumov–Ponnusamy Theorem 1(a)
  ($\sum_{k=0}^\infty |a_k| r^k + \frac{16}{9} \frac{S_r(f)}{\pi} \le 1$ for $0 \le r \le 1/3$,
  sharp in both $1/3$ and $16/9$).
- `app_II_i_b_improved`, `app_II_i_b_sharp`: Kayumov–Ponnusamy Theorem 1(b)
  ($|a_0|^2 + \sum_{k=1}^\infty |a_k| r^k + \frac{9}{8} \frac{S_r(f)}{\pi} \le 1$ for
  $0 \le r \le 1/2$, sharp in both $1/2$ and $9/8$).
- `app_II_ii_improved`, `app_II_ii_sharp`: Kayumov–Ponnusamy Theorem 2
  ($|a_0| + \sum_{k=1}^\infty (|a_k| + \frac{1}{2}|a_k|^2) r^k \le 1$ for $0 \le r \le 1/3$,
  sharp in both $1/3$ and $1/2$).
- `app_II_iii_a_improved`, `app_II_iii_a_sharp`: Liu–Liu–Ponnusamy Theorem 4(a)
  (refined Bohr inequality plus $\frac{8}{9} \frac{S_r(f)}{\pi} \le 1$ for $0 \le r \le 1/3$,
  sharp in both $1/3$ and $8/9$).
- `app_II_iii_b_improved`, `app_II_iii_b_const_sharp`, `app_II_iii_b_not_sharp_at_zero`:
  Liu–Liu–Ponnusamy Theorem 4(b) for $0 \le r \le 1 / (3 - |a_0|)$ with sharp constant $9/8$,
  together with the extension strictly beyond $1 / (3 - |a_0|)$ when $f(0) = 0$.

## Source correspondence

- `main.tex`: Section 2.1(II)(i)(a)–(b), (ii), and (iii)(a)–(b)
  (lines 390–442).

## Formalization notes

- Section 2.1 `(II)(iii)(b)` (`main.tex:440`): the constant $9/8$ is sharp
  (`app_II_iii_b_const_sharp`), whereas for fixed $|a_0| < 1$ (e.g., $f(0) = 0$, where
  $1 / (3 - |a_0|) = 1/3$) the inequality continues to hold strictly past $1 / (3 - |a_0|)$
  (`app_II_iii_b_not_sharp_at_zero`, valid on $[0, 2/5]$).
-/

public section

open Filter Metric Set Topology
open scoped Real BigOperators

namespace Papers.arxiv_2308_13188

section ImprovedApplications

private lemma exists_moebius_param_near_one {Q : ℝ → ℝ}
    (hQ_cont : ContinuousAt Q 1) (hQ1 : 0 < Q 1) :
    ∃ a ∈ Ioo (0 : ℝ) 1, 0 < Q a ∧ Complex.IsUnitDiscSelfMap (Complex.bohrExtremal a) := by
  obtain ⟨a, haQ, ha_mem⟩ :=
    ((hQ_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hQ1) |>.and
      (Ioo_mem_nhdsLT zero_lt_one)).exists
  exact ⟨a, ha_mem, haQ,
    Complex.isUnitDiscSelfMap_bohrExtremal (abs_lt.mpr ⟨by linarith [ha_mem.1], ha_mem.2⟩)⟩

private lemma carlson_pvw_bohrExtremal_eq {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ * r ^ (k + 1)) +
        (1 / (1 + a) + r / (1 - r)) *
          (∑' k : ℕ,
            ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 *
              r ^ (2 * (k + 1))) =
      (1 - a ^ 2) * (r / (1 - r)) := by
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith, ha1⟩
  have hr2_le : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1.le
  have hlin := Complex.tsum_norm_taylorCoeffAtZero_succ_mul_pow_bohrExtremal ⟨ha0, ha1⟩ hr0 hr1
  have hsq := Complex.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_bohrExtremal ha_abs
    (sq_nonneg r) hr2_le
  have hsq_eq :
      (∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 *
        r ^ (2 * (k + 1))) = r ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r ^ 2) := by
    rw [tsum_congr fun k ↦ by rw [pow_mul]]
    exact hsq
  rw [hlin, hsq_eq]
  have h1a : 1 + a ≠ 0 := by linarith
  have h1r : 1 - r ≠ 0 := by linarith
  have h1ra : 1 - r * a ≠ 0 := by nlinarith
  have h1ra_p : 1 + r * a ≠ 0 := by nlinarith
  have h1a2r2 : 1 - a ^ 2 * r ^ 2 = (1 - r * a) * (1 + r * a) := by ring
  rw [h1a2r2]
  field_simp [h1a, h1r, h1ra, h1ra_p]
  ring

private lemma add_div_add_div_eq (c p₁ : ℝ) {d₁ : ℝ} (p₂ : ℝ) {d₂ : ℝ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    c + p₁ / d₁ + p₂ / d₂ = (c * d₁ * d₂ + p₁ * d₂ + p₂ * d₁) / (d₁ * d₂) := by
  rw [eq_div_iff (mul_ne_zero hd₁ hd₂)]
  calc (c + p₁ / d₁ + p₂ / d₂) * (d₁ * d₂)
      = c * d₁ * d₂ + (p₁ / d₁ * d₁) * d₂ + (p₂ / d₂ * d₂) * d₁ := by ring
    _ = c * d₁ * d₂ + p₁ * d₂ + p₂ * d₁ := by
        rw [div_mul_cancel₀ _ hd₁, div_mul_cancel₀ _ hd₂]

private lemma sub_add_div_add_div_eq (c p₁ : ℝ) {d₁ : ℝ} (p₂ : ℝ) {d₂ : ℝ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    c - (p₁ / d₁ + p₂ / d₂) = (c * d₁ * d₂ - p₁ * d₂ - p₂ * d₁) / (d₁ * d₂) := by
  rw [eq_div_iff (mul_ne_zero hd₁ hd₂)]
  calc (c - (p₁ / d₁ + p₂ / d₂)) * (d₁ * d₂)
      = c * d₁ * d₂ - (p₁ / d₁ * d₁) * d₂ - (p₂ / d₂ * d₂) * d₁ := by ring
    _ = c * d₁ * d₂ - p₁ * d₂ - p₂ * d₁ := by
        rw [div_mul_cancel₀ _ hd₁, div_mul_cancel₀ _ hd₂]

private lemma mul_div_sub_div_eq (k p₁ : ℝ) {d₁ : ℝ} (p₂ : ℝ) {d₂ : ℝ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) :
    k * (p₁ / d₁ - p₂ / d₂) = k * (p₁ * d₂ - p₂ * d₁) / (d₁ * d₂) := by
  rw [eq_div_iff (mul_ne_zero hd₁ hd₂)]
  calc k * (p₁ / d₁ - p₂ / d₂) * (d₁ * d₂)
      = k * ((p₁ / d₁ * d₁) * d₂ - (p₂ / d₂ * d₂) * d₁) := by ring
    _ = k * (p₁ * d₂ - p₂ * d₁) := by
        rw [div_mul_cancel₀ _ hd₁, div_mul_cancel₀ _ hd₂]

private lemma combine_moebius_sharp {c p₁ d₁ p₂ d₂ k q₁ q₂ : ℝ}
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (hpoly : (c * d₁ * d₂ + p₁ * d₂ + p₂ * d₁) * (d₂ * d₁) =
      k * (q₁ * d₁ - q₂ * d₂) * (d₁ * d₂)) :
    c + p₁ / d₁ + p₂ / d₂ = k * (q₁ / d₂ - q₂ / d₁) := by
  rw [add_div_add_div_eq _ _ _ hd₁ hd₂, mul_div_sub_div_eq _ _ _ hd₂ hd₁,
    div_eq_div_iff (mul_ne_zero hd₁ hd₂) (mul_ne_zero hd₂ hd₁)]
  exact hpoly

private lemma area_moebius_third {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (1 / 3 : ℝ) ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * (1 / 3 : ℝ) ^ 2) ^ 2 =
      9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 := by
  rw [div_eq_div_iff (by nlinarith) (by nlinarith)]; ring

private lemma tail_moebius_third {a : ℝ} (ha1 : a < 1) :
    (1 - a ^ 2) * (1 / 3 : ℝ) / (1 - a * (1 / 3 : ℝ)) = (1 - a ^ 2) / (3 - a) := by
  rw [div_eq_div_iff (by linarith) (by linarith)]; ring

private lemma area_moebius_half {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (1 / 2 : ℝ) ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * (1 / 2 : ℝ) ^ 2) ^ 2 =
      4 * (1 - a ^ 2) ^ 2 / (4 - a ^ 2) ^ 2 := by
  rw [div_eq_div_iff (by nlinarith) (by nlinarith)]; ring

private lemma tail_moebius_half {a : ℝ} (ha1 : a < 1) :
    (1 / 2 : ℝ) * (1 - a ^ 2) / (1 - (1 / 2 : ℝ) * a) = (1 - a ^ 2) / (2 - a) := by
  rw [div_eq_div_iff (by linarith) (by linarith)]; ring

private lemma div_one_sub_inv_three_sub {a : ℝ} (ha1 : a < 1) :
    (1 / (3 - a)) / (1 - 1 / (3 - a)) = 1 / (2 - a) := by
  set u : ℝ := 1 / (3 - a)
  have h3a : 3 - a ≠ 0 := by linarith
  have hu_ne : u ≠ 0 := one_div_ne_zero h3a
  have hu : u * (3 - a) = 1 := one_div_mul_cancel h3a
  have hden : 1 - u = u * (2 - a) := by
    calc 1 - u = u * (3 - a) - u := by rw [hu]
      _ = u * (2 - a) := by ring
  rw [hden, show (u : ℝ) / (u * (2 - a)) = (u * 1) / (u * (2 - a)) by rw [mul_one],
    mul_div_mul_left 1 (2 - a) hu_ne]

private lemma area_moebius_inv_three_sub {a : ℝ} (ha1 : a < 1) :
    (1 / (3 - a)) ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * (1 / (3 - a)) ^ 2) ^ 2 =
      (1 - a ^ 2) ^ 2 * (3 - a) ^ 2 / (9 * (3 - 2 * a) ^ 2) := by
  set u : ℝ := 1 / (3 - a)
  have h3a : 3 - a ≠ 0 := by linarith
  have hu_ne : u ≠ 0 := one_div_ne_zero h3a
  have hu : u * (3 - a) = 1 := one_div_mul_cancel h3a
  have hnum : u ^ 2 * (1 - a ^ 2) ^ 2 = u ^ 4 * ((1 - a ^ 2) ^ 2 * (3 - a) ^ 2) := by
    calc u ^ 2 * (1 - a ^ 2) ^ 2
        = u ^ 2 * (u * (3 - a)) ^ 2 * (1 - a ^ 2) ^ 2 := by rw [hu, one_pow, mul_one]
      _ = u ^ 4 * ((1 - a ^ 2) ^ 2 * (3 - a) ^ 2) := by ring
  have hden : (1 - a ^ 2 * u ^ 2) ^ 2 = u ^ 4 * (9 * (3 - 2 * a) ^ 2) := by
    have h1 : 1 - a ^ 2 * u ^ 2 = u ^ 2 * (3 * (3 - 2 * a)) := by
      calc 1 - a ^ 2 * u ^ 2 = (u * (3 - a)) ^ 2 - a ^ 2 * u ^ 2 := by rw [hu, one_pow]
        _ = u ^ 2 * (3 * (3 - 2 * a)) := by ring
    rw [h1]; ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 4 hu_ne)]

/-- **Section 2.1 `(II)(i)(a)`** (`main.tex:403–407`, Kayumov–Ponnusamy Theorem 1(a)):
for $f \in \mathcal{B}$ and $0 \le r \le 1/3$,
$\sum_{k=0}^\infty |a_k| r^k + \frac{16}{9} \left(\frac{S_r(f)}{\pi}\right) \le 1$. -/
theorem app_II_i_a_improved {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3) :
    (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f k‖ * r ^ k) +
      (16 / 9) * (Complex.discSubdiskArea f r / Real.pi) ≤ 1 := by
  have h := hf.bohrMajorant_add_sixteen_div_nine_pi_discSubdiskArea_le_one hr0 hr
  rw [Complex.bohrMajorant_def] at h
  have harea : (16 / 9 : ℝ) * (Complex.discSubdiskArea f r / Real.pi) =
      16 / (9 * Real.pi) * Complex.discSubdiskArea f r := by
    rw [← div_div, mul_div_assoc', mul_comm (16 / 9 : ℝ), mul_div_assoc']
    ring
  linarith

/-- **Sharpness of $1/3$ and $16/9$ in Section 2.1 `(II)(i)(a)`** (`main.tex:407`). -/
theorem app_II_i_a_sharp :
    (∀ r ∈ Ioo (1 / 3 : ℝ) 1, ∃ a ∈ Ioo (0 : ℝ) 1,
      let f := Complex.bohrExtremal a
      Complex.IsUnitDiscSelfMap f ∧
        1 < (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f k‖ * r ^ k) +
          (16 / 9) * (Complex.discSubdiskArea f r / Real.pi)) ∧
    (∀ C > (16 / 9 : ℝ), ∃ a ∈ Ioo (0 : ℝ) 1,
      let f := Complex.bohrExtremal a
      Complex.IsUnitDiscSelfMap f ∧
        1 < (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f k‖ * (1 / 3 : ℝ) ^ k) +
          C * (Complex.discSubdiskArea f (1 / 3) / Real.pi)) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨a, ha_mem, hfB, hmaj⟩ := classical_bohr_ineq_sharp hr.1 hr.2
    refine ⟨a, ha_mem, hfB, ?_⟩
    rw [Complex.bohrMajorant_def] at hmaj
    have hnn : 0 ≤ (16 / 9 : ℝ) * (Complex.discSubdiskArea (Complex.bohrExtremal a) r / Real.pi) :=
      mul_nonneg (by norm_num) (div_nonneg (Complex.discSubdiskArea_nonneg _ _) Real.pi_pos.le)
    linarith
  · intro C hC
    let Q : ℝ → ℝ := fun a ↦ 9 * C * (1 + a) ^ 2 / (9 - a ^ 2) ^ 2 - 2 / (3 - a)
    obtain ⟨a, ⟨ha0, ha1⟩, haQ, hfB⟩ := exists_moebius_param_near_one (Q := Q)
      (by dsimp [Q]; fun_prop (disch := norm_num)) (by dsimp [Q]; linarith)
    refine ⟨a, ⟨ha0, ha1⟩, hfB, ?_⟩
    rw [← Complex.bohrMajorant_def,
      Complex.bohrMajorant_bohrExtremal ⟨ha0.le, ha1⟩ (by norm_num) (by norm_num),
      Complex.discSubdiskArea_bohrExtremal_div_pi
        (abs_lt.mpr ⟨by linarith, ha1⟩) (by norm_num) (by norm_num)]
    have hd3 : 9 - a ^ 2 ≠ 0 := by nlinarith
    have hd4 : 3 - a ≠ 0 := by linarith
    have hid : (a - 1) + (1 - a ^ 2) * (1 / 3 : ℝ) / (1 - a * (1 / 3 : ℝ)) +
        C * ((1 / 3 : ℝ) ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * (1 / 3 : ℝ) ^ 2) ^ 2) =
        (1 - a) ^ 2 * Q a := by
      dsimp [Q]
      rw [tail_moebius_third ha1, area_moebius_third ha0.le ha1, ← mul_div_assoc]
      exact combine_moebius_sharp hd4 (pow_ne_zero 2 hd3) (by ring)
    have hpos : 0 < (1 - a) ^ 2 * Q a := mul_pos (sq_pos_of_pos (by linarith)) haQ
    linarith

/-- **Section 2.1 `(II)(i)(b)`** (`main.tex:408–412`, Kayumov–Ponnusamy Theorem 1(b)):
for $f \in \mathcal{B}$ and $0 \le r \le 1/2$,
$|a_0|^2 + \sum_{k=1}^\infty |a_k| r^k + \frac{9}{8} \left(\frac{S_r(f)}{\pi}\right) \le 1$. -/
theorem app_II_i_b_improved {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 +
        (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
      (9 / 8) * (Complex.discSubdiskArea f r / Real.pi) ≤ 1 := by
  have h := hf.norm_zero_sq_add_tail_add_nine_div_eight_pi_discSubdiskArea_le_one hr0 hr
  rw [← Complex.taylorCoeffAtZero_zero f] at h
  have harea : (9 / 8 : ℝ) * (Complex.discSubdiskArea f r / Real.pi) =
      9 / (8 * Real.pi) * Complex.discSubdiskArea f r := by
    rw [← div_div, mul_div_assoc', mul_comm (9 / 8 : ℝ), mul_div_assoc']
    ring
  linarith

/-- **Sharpness of $1/2$ and $9/8$ in Section 2.1 `(II)(i)(b)`** (`main.tex:412`). -/
theorem app_II_i_b_sharp :
    (∀ r ∈ Ioo (1 / 2 : ℝ) 1, ∃ a ∈ Ioo (0 : ℝ) 1,
      let f := Complex.bohrExtremal a
      Complex.IsUnitDiscSelfMap f ∧
        1 < ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 +
            (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
          (9 / 8) * (Complex.discSubdiskArea f r / Real.pi)) ∧
    (∀ C > (9 / 8 : ℝ), ∃ a ∈ Ioo (0 : ℝ) 1,
      let f := Complex.bohrExtremal a
      Complex.IsUnitDiscSelfMap f ∧
        1 < ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 +
          (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * (1 / 2 : ℝ) ^ (k + 1)) +
          C * (Complex.discSubdiskArea f (1 / 2) / Real.pi)) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    let G : ℝ → ℝ := fun a ↦ (1 + a) * r - 1
    have hG_cont : ContinuousAt G 1 := by dsimp [G]; fun_prop
    have hG1 : 0 < G 1 := by dsimp [G]; linarith [hr.1]
    obtain ⟨a, haG, ha_mem⟩ :=
      ((hG_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hG1) |>.and
        (Ioo_mem_nhdsLT zero_lt_one)).exists
    have ha0 : 0 < a := ha_mem.1
    have ha1 : a < 1 := ha_mem.2
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have hfB := Complex.isUnitDiscSelfMap_bohrExtremal (abs_lt.mpr ⟨by linarith, ha1⟩)
    refine ⟨a, ha_mem, hfB, ?_⟩
    rw [Complex.taylorCoeffAtZero_bohrExtremal_zero, Complex.norm_of_nonneg ha0.le,
      Complex.tsum_norm_taylorCoeffAtZero_succ_mul_pow_bohrExtremal ⟨ha0.le, ha1⟩ hr0 hr.2]
    have h1ar : 0 < 1 - r * a := by nlinarith [hr.2]
    have hid : (a ^ 2 - 1) + r * (1 - a ^ 2) / (1 - r * a) =
        (1 - a ^ 2) * G a / (1 - r * a) := by
      dsimp [G]
      rw [eq_div_iff h1ar.ne', add_mul, div_mul_cancel₀ _ h1ar.ne']
      ring
    have hpos : 0 < (1 - a ^ 2) * G a / (1 - r * a) :=
      div_pos (mul_pos (by nlinarith) haG) h1ar
    have harea_nn : 0 ≤
      (9 / 8 : ℝ) * (Complex.discSubdiskArea (Complex.bohrExtremal a) r / Real.pi) :=
      mul_nonneg (by norm_num) (div_nonneg (Complex.discSubdiskArea_nonneg _ _) Real.pi_pos.le)
    linarith
  · intro C hC
    let Q : ℝ → ℝ := fun a ↦ 4 * C * (1 + a) ^ 2 / (4 - a ^ 2) ^ 2 - (1 + a) / (2 - a)
    obtain ⟨a, ⟨ha0, ha1⟩, haQ, hfB⟩ := exists_moebius_param_near_one (Q := Q)
      (by dsimp [Q]; fun_prop (disch := norm_num)) (by dsimp [Q]; linarith)
    refine ⟨a, ⟨ha0, ha1⟩, hfB, ?_⟩
    rw [Complex.taylorCoeffAtZero_bohrExtremal_zero, Complex.norm_of_nonneg ha0.le,
      Complex.tsum_norm_taylorCoeffAtZero_succ_mul_pow_bohrExtremal
        ⟨ha0.le, ha1⟩ (by norm_num) (by norm_num),
      Complex.discSubdiskArea_bohrExtremal_div_pi
        (abs_lt.mpr ⟨by linarith, ha1⟩) (by norm_num) (by norm_num)]
    have hd3 : 4 - a ^ 2 ≠ 0 := by nlinarith
    have hd4 : 2 - a ≠ 0 := by linarith
    have hid : (a ^ 2 - 1) + (1 / 2 : ℝ) * (1 - a ^ 2) / (1 - (1 / 2 : ℝ) * a) +
        C * ((1 / 2 : ℝ) ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * (1 / 2 : ℝ) ^ 2) ^ 2) =
        (1 - a) ^ 2 * Q a := by
      dsimp [Q]
      rw [tail_moebius_half ha1, area_moebius_half ha0.le ha1, ← mul_div_assoc]
      exact combine_moebius_sharp hd4 (pow_ne_zero 2 hd3) (by ring)
    have hpos : 0 < (1 - a) ^ 2 * Q a := mul_pos (sq_pos_of_pos (by linarith)) haQ
    linarith

/-- **Section 2.1 `(II)(ii)`** (`main.tex:414–418`, Kayumov–Ponnusamy Theorem 2):
for $f \in \mathcal{B}$ and $0 \le r \le 1/3$,
$|a_0| + \sum_{k=1}^\infty \left(|a_k| + \frac{1}{2} |a_k|^2\right) r^k \le 1$. -/
theorem app_II_ii_improved {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3) :
    ‖Complex.taylorCoeffAtZero f 0‖ +
      (∑' k : ℕ, (‖Complex.taylorCoeffAtZero f (k + 1)‖ +
        (1 / 2) * ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2) * r ^ (k + 1)) ≤ 1 := by
  simpa only [Complex.taylorCoeffAtZero_zero] using hf.norm_zero_add_tsum_add_half_sq_le_one hr0 hr

/-- **Sharpness of $1/3$ and $1/2$ in Section 2.1 `(II)(ii)`** (`main.tex:418`). -/
theorem app_II_ii_sharp :
    (∀ r ∈ Ioo (1 / 3 : ℝ) 1, ∃ a ∈ Ioo (0 : ℝ) 1,
      let f := Complex.bohrExtremal a
      Complex.IsUnitDiscSelfMap f ∧
        1 < ‖Complex.taylorCoeffAtZero f 0‖ +
          ∑' k : ℕ, (‖Complex.taylorCoeffAtZero f (k + 1)‖ +
            (1 / 2) * ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2) * r ^ (k + 1)) ∧
    (∀ C > (1 / 2 : ℝ), ∃ a ∈ Ioo (0 : ℝ) 1,
      let f := Complex.bohrExtremal a
      Complex.IsUnitDiscSelfMap f ∧
        1 < ‖Complex.taylorCoeffAtZero f 0‖ +
          ∑' k : ℕ, (‖Complex.taylorCoeffAtZero f (k + 1)‖ +
            C * ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2) * (1 / 3 : ℝ) ^ (k + 1)) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨a, ha_mem, hfB, hmaj⟩ := classical_bohr_ineq_sharp hr.1 hr.2
    have hr0 : 0 ≤ r := by linarith [hr.1]
    rw [Complex.bohrMajorant_eq_norm_zero_add_tsum hfB.differentiableOn
      (abs_lt.mpr ⟨by linarith, hr.2⟩),
      ← Complex.taylorCoeffAtZero_zero (Complex.bohrExtremal a)] at hmaj
    refine ⟨a, ha_mem, hfB, ?_⟩
    have hs1 : Summable fun k : ℕ ↦
        ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ * r ^ (k + 1) :=
      (summable_nat_add_iff 1).mpr
        (Complex.summable_norm_taylorCoeffAtZero_mul_pow hfB.differentiableOn
          (abs_lt.mpr ⟨by linarith, hr.2⟩))
    have hs2 : Summable fun k : ℕ ↦
        (1 / 2 : ℝ) * ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 *
          r ^ (k + 1) :=
      ((hfB.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow hr0 hr.2.le).mul_left
        (1 / 2 : ℝ)).congr fun k ↦ by ring
    have hle : (∑' k : ℕ,
          ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ * r ^ (k + 1)) ≤
        ∑' k : ℕ, (‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ +
          (1 / 2) * ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2) *
          r ^ (k + 1) :=
      Summable.tsum_le_tsum
        (fun k ↦ mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          (pow_nonneg hr0 (k + 1)))
        hs1 ((hs1.add hs2).congr fun k ↦ by ring)
    linarith
  · intro C hC
    let Q : ℝ → ℝ := fun a ↦ C * (1 + a) ^ 2 / (3 - a ^ 2) - 2 / (3 - a)
    obtain ⟨a, ⟨ha0, ha1⟩, haQ, hfB⟩ := exists_moebius_param_near_one (Q := Q)
      (by dsimp [Q]; fun_prop (disch := norm_num)) (by dsimp [Q]; linarith)
    refine ⟨a, ⟨ha0, ha1⟩, hfB, ?_⟩
    rw [Complex.taylorCoeffAtZero_bohrExtremal_zero, Complex.norm_of_nonneg ha0.le]
    have hs1 : Summable fun k : ℕ ↦
        ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ * (1 / 3 : ℝ) ^ (k + 1) :=
      (summable_nat_add_iff 1).mpr
        (Complex.summable_norm_taylorCoeffAtZero_mul_pow hfB.differentiableOn
          (by norm_num : |(1 / 3 : ℝ)| < 1))
    have hs2 : Summable fun k : ℕ ↦
        ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 *
          (1 / 3 : ℝ) ^ (k + 1) :=
      hfB.summable_norm_taylorCoeffAtZero_succ_sq_mul_pow (by norm_num) (by norm_num)
    have hsplit : (∑' k : ℕ, (‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ +
          C * ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2) *
          (1 / 3 : ℝ) ^ (k + 1)) =
        (∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ *
          (1 / 3 : ℝ) ^ (k + 1)) +
          C * ∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 *
            (1 / 3 : ℝ) ^ (k + 1) := by
      rw [← tsum_mul_left, ← hs1.tsum_add (hs2.mul_left C)]
      exact tsum_congr fun k ↦ by ring
    have htail := Complex.tsum_norm_taylorCoeffAtZero_succ_mul_pow_bohrExtremal
      ⟨ha0.le, ha1⟩ (r := 1 / 3) (by norm_num) (by norm_num)
    have hsq_eval := Complex.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_bohrExtremal
      (abs_lt.mpr ⟨by linarith, ha1⟩) (u := 1 / 3) (by norm_num) (by norm_num)
    have hsq_rw : (1 / 3 : ℝ) * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * (1 / 3 : ℝ)) =
        (1 - a ^ 2) ^ 2 / (3 - a ^ 2) := by
      rw [div_eq_div_iff (by nlinarith) (by nlinarith)]; ring
    have htail_rw : (1 / 3 : ℝ) * (1 - a ^ 2) / (1 - (1 / 3 : ℝ) * a) =
        (1 - a ^ 2) * (1 / 3 : ℝ) / (1 - a * (1 / 3 : ℝ)) := by ring
    rw [hsplit, htail, htail_rw, hsq_eval, hsq_rw]
    have hd2 : 3 - a ^ 2 ≠ 0 := by nlinarith
    have hd3 : 3 - a ≠ 0 := by linarith
    have hid : (a - 1) + (1 - a ^ 2) * (1 / 3 : ℝ) / (1 - a * (1 / 3 : ℝ)) +
        C * ((1 - a ^ 2) ^ 2 / (3 - a ^ 2)) = (1 - a) ^ 2 * Q a := by
      dsimp [Q]
      rw [tail_moebius_third ha1, ← mul_div_assoc]
      exact combine_moebius_sharp hd3 hd2 (by ring)
    have hpos : 0 < (1 - a) ^ 2 * Q a := mul_pos (sq_pos_of_pos (by linarith)) haQ
    linarith

/-- **Section 2.1 `(II)(iii)(a)`** (`main.tex:427–430`, Liu–Liu–Ponnusamy Theorem 4(a)):
for $f \in \mathcal{B}$, $a = |a_0|$, and $0 \le r \le 1/3$,
$\sum_{k=0}^\infty |a_k| r^k + \left(\frac{1}{1+a} + \frac{r}{1-r}\right)
\sum_{k=1}^\infty |a_k|^2 r^{2k} + \frac{8}{9} \left(\frac{S_r(f)}{\pi}\right) \le 1$. -/
theorem app_II_iii_a_improved {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3) :
    (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f k‖ * r ^ k) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) +
        (8 / 9) * (Complex.discSubdiskArea f r / Real.pi) ≤ 1 := by
  have hr1 : r < 1 := by linarith
  have hr_sqrt2 : r ≤ 1 / Real.sqrt 2 := by
    have hs2 : Real.sqrt 2 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact hr.trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hs2.le)
  set a : ℝ := ‖Complex.taylorCoeffAtZero f 0‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a < 1 := by simpa [a] using hf.norm_apply_zero_lt_one
  have hs := Complex.summable_norm_taylorCoeffAtZero_mul_pow hf.differentiableOn
    (abs_lt.mpr ⟨by linarith, hr1⟩)
  rw [← hs.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, pow_zero, mul_one]
  have hcpvw := carlson_pvw_series hf hr0 hr1
  have hr_div : r / (1 - r) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hpart1 : a + (1 - a ^ 2) * (r / (1 - r)) ≤ 1 - (1 - a) ^ 2 / 2 := by
    have : (1 - a ^ 2) * (r / (1 - r)) ≤ (1 - a ^ 2) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hr_div (by nlinarith)
    linarith
  have harea := planarAreaSr_le hf hr0 hr_sqrt2
  have harea_third : r ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r ^ 2) ^ 2 ≤
      (1 / 9) * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 / 9) ^ 2 := by
    have hr2 : r ^ 2 ≤ 1 / 9 := (pow_le_pow_left₀ hr0 hr 2).trans_eq (by norm_num)
    have hden1 : 0 < 1 - a ^ 2 / 9 := by nlinarith
    have hden2 : 1 - a ^ 2 / 9 ≤ 1 - a ^ 2 * r ^ 2 := by nlinarith
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right hr2 (sq_nonneg _))
      (sq_pos_of_pos hden1) (pow_le_pow_left₀ hden1.le hden2 2)
  have h89 : (8 / 9) * ((1 / 9) * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 / 9) ^ 2) ≤
      (1 - a) ^ 2 / 2 := by
    have hden : 0 < 9 - a ^ 2 := by nlinarith
    have hrew : (8 / 9) * ((1 / 9) * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 / 9) ^ 2) =
        8 * (1 - a) ^ 2 * (1 + a) ^ 2 / (9 - a ^ 2) ^ 2 := by
      have h1 : 1 - a ^ 2 / 9 ≠ 0 := by linarith
      field_simp [h1, hden.ne']; ring
    rw [hrew, div_le_div_iff₀ (sq_pos_of_pos hden) (by norm_num)]
    have hid : (1 - a) ^ 2 * (9 - a ^ 2) ^ 2 - 8 * (1 - a) ^ 2 * (1 + a) ^ 2 * 2 =
        (1 - a) ^ 3 * (a + 5) * (9 - a ^ 2 + 4 * (1 + a)) := by ring
    nlinarith [pow_nonneg (sub_nonneg.mpr ha1.le) 3]
  linarith

/-- **Sharpness of $1/3$ and $8/9$ in Section 2.1 `(II)(iii)(a)`** (`main.tex:430`). -/
theorem app_II_iii_a_sharp :
    (∀ r ∈ Ioo (1 / 3 : ℝ) 1, ∃ a ∈ Ioo (0 : ℝ) 1,
      let f := Complex.bohrExtremal a
      Complex.IsUnitDiscSelfMap f ∧
        1 < (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f k‖ * r ^ k) +
          (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
            (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) +
          (8 / 9) * (Complex.discSubdiskArea f r / Real.pi)) ∧
    (∀ C > (8 / 9 : ℝ), ∃ a ∈ Ioo (0 : ℝ) 1,
      let f := Complex.bohrExtremal a
      Complex.IsUnitDiscSelfMap f ∧
        1 < (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f k‖ * (1 / 3 : ℝ) ^ k) +
          (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + (1 / 3 : ℝ) / (1 - 1 / 3)) *
            (∑' k : ℕ,
              ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * (1 / 3 : ℝ) ^ (2 * (k + 1))) +
          C * (Complex.discSubdiskArea f (1 / 3) / Real.pi)) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨a, ha_mem, hfB, hmaj⟩ := classical_bohr_ineq_sharp hr.1 hr.2
    refine ⟨a, ha_mem, hfB, ?_⟩
    rw [Complex.bohrMajorant_def] at hmaj
    have hr0 : 0 ≤ r := by linarith [hr.1]
    have hnn1 : 0 ≤ (1 / (1 + ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) 0‖) +
          r / (1 - r)) *
        (∑' k : ℕ,
          ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 *
            r ^ (2 * (k + 1))) :=
      mul_nonneg (add_nonneg (by positivity) (div_nonneg hr0 (by linarith [hr.2])))
        (tsum_nonneg fun _ ↦ by positivity)
    have hnn2 : 0 ≤ (8 / 9 : ℝ) * (Complex.discSubdiskArea (Complex.bohrExtremal a) r / Real.pi) :=
      mul_nonneg (by norm_num) (div_nonneg (Complex.discSubdiskArea_nonneg _ _) Real.pi_pos.le)
    linarith
  · intro C hC
    let Q : ℝ → ℝ := fun a ↦ 9 * C * (1 + a) ^ 2 / (9 - a ^ 2) ^ 2 - 1 / 2
    obtain ⟨a, ⟨ha0, ha1⟩, haQ, hfB⟩ := exists_moebius_param_near_one (Q := Q)
      (by dsimp [Q]; fun_prop (disch := norm_num)) (by dsimp [Q]; linarith)
    refine ⟨a, ⟨ha0, ha1⟩, hfB, ?_⟩
    have hs_full := Complex.summable_norm_taylorCoeffAtZero_mul_pow hfB.differentiableOn
      (by norm_num : |(1 / 3 : ℝ)| < 1)
    rw [← hs_full.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, pow_zero, mul_one,
      Complex.taylorCoeffAtZero_bohrExtremal_zero, Complex.norm_of_nonneg ha0.le]
    rw [add_assoc a, carlson_pvw_bohrExtremal_eq ha0.le ha1 (by norm_num) (by norm_num),
      Complex.discSubdiskArea_bohrExtremal_div_pi
        (abs_lt.mpr ⟨by linarith, ha1⟩) (by norm_num) (by norm_num)]
    have hden2 : 9 - a ^ 2 ≠ 0 := by nlinarith
    have hid_mul : ((a - 1 + (1 - a ^ 2) * ((1 / 3 : ℝ) / (1 - 1 / 3))) +
          C * ((1 / 3 : ℝ) ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * (1 / 3 : ℝ) ^ 2) ^ 2)) *
        (9 - a ^ 2) ^ 2 = ((1 - a) ^ 2 * Q a) * (9 - a ^ 2) ^ 2 := by
      dsimp [Q]
      rw [area_moebius_third ha0.le ha1]
      calc ((a - 1 + (1 - a ^ 2) * ((1 / 3 : ℝ) / (1 - 1 / 3))) +
              C * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2)) * (9 - a ^ 2) ^ 2
          = (a - 1 + (1 - a ^ 2) * ((1 / 3 : ℝ) / (1 - 1 / 3))) * (9 - a ^ 2) ^ 2 +
              C * (9 * (1 - a ^ 2) ^ 2 / (9 - a ^ 2) ^ 2 * (9 - a ^ 2) ^ 2) := by ring
        _ = (a - 1 + (1 - a ^ 2) * ((1 / 3 : ℝ) / (1 - 1 / 3))) * (9 - a ^ 2) ^ 2 +
              C * (9 * (1 - a ^ 2) ^ 2) := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hden2)]
        _ = (1 - a) ^ 2 * (9 * C * (1 + a) ^ 2 - 1 / 2 * (9 - a ^ 2) ^ 2) := by ring
        _ = (1 - a) ^ 2 * (9 * C * (1 + a) ^ 2 / (9 - a ^ 2) ^ 2 * (9 - a ^ 2) ^ 2 -
              1 / 2 * (9 - a ^ 2) ^ 2) := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hden2)]
        _ = ((1 - a) ^ 2 * (9 * C * (1 + a) ^ 2 / (9 - a ^ 2) ^ 2 - 1 / 2)) *
              (9 - a ^ 2) ^ 2 := by ring
    have hid := mul_right_cancel₀ (pow_ne_zero 2 hden2) hid_mul
    have hpos : 0 < (1 - a) ^ 2 * Q a := mul_pos (sq_pos_of_pos (by linarith)) haQ
    linarith

/-- **Section 2.1 `(II)(iii)(b)`** (`main.tex:431–440`, Liu–Liu–Ponnusamy Theorem 4(b)):
for $f \in \mathcal{B}$, $a = |a_0|$, and $0 \le r \le 1 / (3 - a)$,
$a^2 + \sum_{k=1}^\infty |a_k| r^k + \left(\frac{1}{1+a} + \frac{r}{1-r}\right)
\sum_{k=1}^\infty |a_k|^2 r^{2k} + \frac{9}{8} \left(\frac{S_r(f)}{\pi}\right) \le 1$. -/
theorem app_II_iii_b_improved {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / (3 - ‖Complex.taylorCoeffAtZero f 0‖)) :
    ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 +
        (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) +
        (9 / 8) * (Complex.discSubdiskArea f r / Real.pi) ≤ 1 := by
  set a : ℝ := ‖Complex.taylorCoeffAtZero f 0‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a < 1 := by simpa [a] using hf.norm_apply_zero_lt_one
  have h3a_pos : 0 < 3 - a := by linarith
  have hr_half : r ≤ 1 / 2 :=
    hr.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hr1 : r < 1 := by linarith
  have hr_sqrt2 : r ≤ 1 / Real.sqrt 2 := by
    have hs2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact hr_half.trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hs2.le)
  have hcpvw := carlson_pvw_series hf hr0 hr1
  have harea := planarAreaSr_le hf hr0 hr_sqrt2
  set r₀ : ℝ := 1 / (3 - a)
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hr₀_lt : r₀ < 1 := by dsimp [r₀]; rw [div_lt_one h3a_pos]; linarith
  have hden0 : 0 < 1 - a ^ 2 * r₀ ^ 2 := by
    rw [← mul_pow]
    exact sub_pos.mpr (pow_lt_one₀ (mul_nonneg ha0 hr₀_pos.le) (by nlinarith) two_ne_zero)
  have hr_div : r / (1 - r) ≤ r₀ / (1 - r₀) := by
    have h1 : 0 < 1 - r := by linarith
    have h2 : 0 < 1 - r₀ := by linarith
    rw [div_le_div_iff₀ h1 h2]
    linarith
  have harea_mono : r ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r ^ 2) ^ 2 ≤
      r₀ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r₀ ^ 2) ^ 2 := by
    have hr2 : r ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hr0 hr 2
    have hden_le : 1 - a ^ 2 * r₀ ^ 2 ≤ 1 - a ^ 2 * r ^ 2 := by nlinarith
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hr2 (sq_nonneg _))
      (sq_pos_of_pos hden0) (pow_le_pow_left₀ hden0.le hden_le 2)
  have hpart1 : (1 - a ^ 2) * (r / (1 - r)) ≤ (1 - a ^ 2) * (r₀ / (1 - r₀)) :=
    mul_le_mul_of_nonneg_left hr_div (by nlinarith)
  have hd_2a : 0 < 2 - a := by linarith
  have hd_32a : 0 < 3 - 2 * a := by linarith
  have hd9 : 9 * (3 - 2 * a) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hd_32a.ne')
  have hdiff : (1 - a ^ 2) - ((1 - a ^ 2) * (r₀ / (1 - r₀)) +
        (9 / 8) * (r₀ ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r₀ ^ 2) ^ 2)) =
      (1 - a) ^ 3 * (1 + a) * (54 - 39 * a + 6 * a ^ 2 - a ^ 3) /
        (8 * (2 - a) * (3 - 2 * a) ^ 2) := by
    dsimp [r₀]
    rw [div_one_sub_inv_three_sub ha1, mul_one_div, area_moebius_inv_three_sub ha1,
      ← mul_div_assoc, sub_add_div_add_div_eq _ _ _ hd_2a.ne' hd9,
      div_eq_div_iff (mul_ne_zero hd_2a.ne' hd9) (by positivity)]
    ring
  have hpoly_pos : 0 ≤ 54 - 39 * a + 6 * a ^ 2 - a ^ 3 := by
    have ha3 : a ^ 3 ≤ 1 := pow_le_one₀ ha0 ha1.le
    nlinarith [sq_nonneg a]
  have hnn : 0 ≤ (1 - a) ^ 3 * (1 + a) * (54 - 39 * a + 6 * a ^ 2 - a ^ 3) /
      (8 * (2 - a) * (3 - 2 * a) ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)) hpoly_pos)
      (by positivity)
  linarith

/-- **Sharpness of the area weight $9/8$ in Section 2.1 `(II)(iii)(b)`** (`main.tex:440`):
for every $C > 9/8$, there exists $a \in (0, 1)$ such that `Complex.bohrExtremal a` at
$r = 1 / (3 - a)$ exceeds $1$. -/
theorem app_II_iii_b_const_sharp {C : ℝ} (hC : 9 / 8 < C) :
    ∃ a ∈ Ioo (0 : ℝ) 1,
      let f := Complex.bohrExtremal a
      let r := 1 / (3 - a)
      Complex.IsUnitDiscSelfMap f ∧
        1 < ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 +
            (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
          (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
            (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) +
          C * (Complex.discSubdiskArea f r / Real.pi) := by
  let Q : ℝ → ℝ := fun a ↦ C * (1 + a) * (3 - a) ^ 2 / (9 * (3 - 2 * a) ^ 2) - 1 / (2 - a)
  have hQ_cont : ContinuousAt Q 1 := by dsimp [Q]; fun_prop (disch := norm_num)
  have hQ1 : 0 < Q 1 := by dsimp [Q]; linarith
  obtain ⟨a, haQ, ha_mem⟩ :=
    ((hQ_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hQ1) |>.and
      (Ioo_mem_nhdsLT zero_lt_one)).exists
  have ha0 : 0 < a := ha_mem.1
  have ha1 : a < 1 := ha_mem.2
  have hfB := Complex.isUnitDiscSelfMap_bohrExtremal (abs_lt.mpr ⟨by linarith, ha1⟩)
  set r : ℝ := 1 / (3 - a)
  have h3a : 0 < 3 - a := by linarith
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; rw [div_lt_one h3a]; linarith
  refine ⟨a, ha_mem, hfB, ?_⟩
  rw [Complex.taylorCoeffAtZero_bohrExtremal_zero, Complex.norm_of_nonneg ha0.le,
    add_assoc (a ^ 2), carlson_pvw_bohrExtremal_eq ha0.le ha1 hr0 hr1,
    Complex.discSubdiskArea_bohrExtremal_div_pi (abs_lt.mpr ⟨by linarith, ha1⟩) hr0 hr1]
  have hd_2a : 2 - a ≠ 0 := by linarith
  have hd_32a : 3 - 2 * a ≠ 0 := by linarith
  have hd9 : 9 * (3 - 2 * a) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hd_32a)
  have hid : (a ^ 2 - 1) + (1 - a ^ 2) * (r / (1 - r)) +
      C * (r ^ 2 * (1 - a ^ 2) ^ 2 / (1 - a ^ 2 * r ^ 2) ^ 2) =
      (1 - a) ^ 2 * (1 + a) * Q a := by
    dsimp [Q, r]
    rw [div_one_sub_inv_three_sub ha1, mul_one_div, area_moebius_inv_three_sub ha1,
      ← mul_div_assoc]
    exact combine_moebius_sharp hd_2a hd9 (by ring)
  have hpos : 0 < (1 - a) ^ 2 * (1 + a) * Q a :=
    mul_pos (mul_pos (sq_pos_of_pos (by linarith)) (by linarith)) haQ
  linarith

/-- **Non-sharpness of $1 / (3 - |a_0|)$ for fixed $|a_0| < 1$ in Section 2.1 `(II)(iii)(b)`**
(`main.tex:440`): when $f(0) = 0$ (so $1 / (3 - |a_0|) = 1/3$), the inequality of `(II)(iii)(b)`
continues to hold for all $f \in \mathcal{B}$ on the strictly larger closed interval $[0, 2/5]$. -/
theorem app_II_iii_b_not_sharp_at_zero :
    (1 / (3 - (0 : ℝ)) < 2 / 5) ∧
      ∀ f : ℂ → ℂ, Complex.IsUnitDiscSelfMap f → f 0 = 0 → ∀ r ∈ Icc (0 : ℝ) (2 / 5),
        ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 +
            (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
          (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
            (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) +
          (9 / 8) * (Complex.discSubdiskArea f r / Real.pi) ≤ 1 := by
  refine ⟨by norm_num, fun f hf hf0 r hr ↦ ?_⟩
  have ha0_eq : ‖Complex.taylorCoeffAtZero f 0‖ = 0 := by
    simp [Complex.taylorCoeffAtZero_zero, hf0]
  have hr0 : 0 ≤ r := hr.1
  have hr25 : r ≤ 2 / 5 := hr.2
  have hr1 : r < 1 := by linarith
  have hr_sqrt2 : r ≤ 1 / Real.sqrt 2 := by
    have hs2 : Real.sqrt 2 < 5 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h52 : (2 / 5 : ℝ) ≤ 1 / Real.sqrt 2 := by
      simpa using one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hs2.le
    exact hr25.trans h52
  have hcpvw := carlson_pvw_series hf hr0 hr1
  have harea := planarAreaSr_le hf hr0 hr_sqrt2
  rw [ha0_eq] at hcpvw harea ⊢
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, one_pow, mul_one,
    zero_mul, div_one, zero_add] at hcpvw harea ⊢
  have hr_div : r / (1 - r) ≤ 2 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hr_sq : r ^ 2 ≤ 4 / 25 := (pow_le_pow_left₀ hr0 hr25 2).trans_eq (by norm_num)
  linarith

end ImprovedApplications

end Papers.arxiv_2308_13188
