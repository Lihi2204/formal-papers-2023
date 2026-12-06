module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Baysal, Alemdar Hasanov, Alexandre
   Kawano, "Exponential stability of damped Euler-Bernoulli beam controlled by boundary springs
   and dampers", arXiv:2307.06170 (v1), https://arxiv.org/abs/2307.06170v1, DOI:
   https://doi.org/10.1016/j.jmaa.2023.128031. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06170.SpecialCases

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Verified Interval Arithmetic Bounds for the Cantilever Eigenmode Counterexample

This module provides self-contained rational interval enclosures (`InBox`, `InCBox`) for
`exp`, `cosh`, `sinh`, `cos`, `sin`, and the complex cantilever eigenmode quantities evaluated
at wave number `q = 47 / 25 + (1 / 10) i` (`z = i q^2`) used in `MastCounterexample.lean` to
disprove the squared-damper formulation of Theorem 2 (`eq. 20bb`) in `arXiv:2307.06170v1`.

## Main declarations

* `InBox`, `InCBox`: real and complex rational interval enclosure predicates.
* `qC`, `zC`, `A0C`, `B0C`, `WpAC`, `WpBC`, `WppAC`, `WppBC`, `WpppAC`, `WpppBC`,
  `P0C`, `P1C`, `Q0C`, `R0C`, `R1C`, `W1C`, `W3C`, `DC`, `NC`: complex eigenmode parameters
  and boundary-matrix evaluations at `x = 1`.
* `bnd_e_188`, `bnd_e_01`, `bnd_zC`, `bnd_prod_lo`, `bnd_prod_hi`, `bnd_zW1_n2`, `bnd_kv0`,
  `bnd_crossC`, `bnd_trC`, `bnd_W1C`, `bnd_DC`, `bnd_NC`: verified rational enclosures.

## Source correspondence

* `Bound-control_paper_F_2_.tex`:
  * Section 4.3, `Theorem 2`, Eq. `(63)` / source label `(20bb)` (`ll. 450-470`):
    numerical eigenmode enclosures supporting the counterexample in `MastCounterexample.lean`.

## Formalization Notes

* Section 4.3, Theorem 2, eq. `(20bb)` (`p. 10`, l. `467`): these interval bounds establish the
  sign change and positive energy lower bounds for the squared-damper counterexample.
-/

public section
noncomputable section

namespace Papers.arxiv_2307_06170

private lemma mul_const_mem_min_max (u : ℝ) {y c d : ℝ} (hcy : c ≤ y) (hyd : y ≤ d) :
    min (u * c) (u * d) ≤ u * y ∧ u * y ≤ max (u * c) (u * d) := by
  rcases le_total 0 u with hu | hu
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hcy hu),
      (mul_le_mul_of_nonneg_left hyd hu).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hyd hu),
      (mul_le_mul_of_nonpos_left hcy hu).trans (le_max_left _ _)⟩

private lemma mul_mem_min_max {x y a b c d : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (hcy : c ≤ y) (hyd : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  obtain ⟨ha1, ha2⟩ := mul_const_mem_min_max a hcy hyd
  obtain ⟨hb1, hb2⟩ := mul_const_mem_min_max b hcy hyd
  rcases le_total 0 y with hy | hy
  · exact ⟨((min_le_left _ _).trans ha1).trans (mul_le_mul_of_nonneg_right hax hy),
      (mul_le_mul_of_nonneg_right hxb hy).trans (hb2.trans (le_max_right _ _))⟩
  · exact ⟨((min_le_right _ _).trans hb1).trans (mul_le_mul_of_nonpos_right hxb hy),
      (mul_le_mul_of_nonpos_right hax hy).trans (ha2.trans (le_max_left _ _))⟩

private lemma iv_mul_widen {x y a b c d lo hi : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h1 : lo ≤ min (min (a * c) (a * d)) (min (b * c) (b * d)))
    (h2 : max (max (a * c) (a * d)) (max (b * c) (b * d)) ≤ hi) :
    lo ≤ x * y ∧ x * y ≤ hi :=
  let h := mul_mem_min_max hx.1 hx.2 hy.1 hy.2
  ⟨h1.trans h.1, h.2.trans h2⟩

private lemma iv_sq_widen {x a b lo hi : ℝ} (hx : a ≤ x ∧ x ≤ b)
    (h1 : lo ≤ min (min (a * a) (a * b)) (min (b * a) (b * b)))
    (h2 : max (max (a * a) (a * b)) (max (b * a) (b * b)) ≤ hi) :
    lo ≤ x ^ 2 ∧ x ^ 2 ≤ hi := by
  rw [sq]; exact iv_mul_widen hx hx h1 h2

private lemma iv_inv_widen {x a b lo hi : ℝ} (ha : 0 < a) (hx : a ≤ x ∧ x ≤ b)
    (h1 : lo ≤ b⁻¹) (h2 : a⁻¹ ≤ hi) : lo ≤ x⁻¹ ∧ x⁻¹ ≤ hi :=
  ⟨h1.trans (inv_anti₀ (ha.trans_le hx.1) hx.2), (inv_anti₀ ha hx.1).trans h2⟩

private lemma iv_add_widen {x y a b c d lo hi : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h1 : lo ≤ a + c) (h2 : b + d ≤ hi) : lo ≤ x + y ∧ x + y ≤ hi :=
  ⟨h1.trans (add_le_add hx.1 hy.1), (add_le_add hx.2 hy.2).trans h2⟩

private lemma iv_sub_widen {x y a b c d lo hi : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h1 : lo ≤ a - d) (h2 : b - c ≤ hi) : lo ≤ x - y ∧ x - y ≤ hi :=
  ⟨h1.trans (sub_le_sub hx.1 hy.2), (sub_le_sub hx.2 hy.1).trans h2⟩

private lemma iv_neg_widen {x a b lo hi : ℝ} (hx : a ≤ x ∧ x ≤ b) (h1 : lo ≤ -b) (h2 : -a ≤ hi) :
    lo ≤ -x ∧ -x ≤ hi :=
  ⟨h1.trans (neg_le_neg hx.2), (neg_le_neg hx.1).trans h2⟩

/-- Real closed interval enclosure predicate `a ≤ x ∧ x ≤ b`. -/
def InBox (x a b : ℝ) : Prop := a ≤ x ∧ x ≤ b

lemma inBox_def (x a b : ℝ) : InBox x a b ↔ a ≤ x ∧ x ≤ b := Iff.rfl

/-- Complex rectangular interval enclosure `InBox z.re a b ∧ InBox z.im c d`. -/
def InCBox (z : ℂ) (a b c d : ℝ) : Prop := InBox z.re a b ∧ InBox z.im c d

lemma inCBox_def (z : ℂ) (a b c d : ℝ) : InCBox z a b c d ↔ InBox z.re a b ∧ InBox z.im c d :=
  Iff.rfl

/-- Complex wave number `q = 47 / 25 + (1 / 10) i` for the eigenmode counterexample. -/
def qC : ℂ := (47 / 25 : ℝ) + (1 / 10 : ℝ) * Complex.I

/-- Complex temporal exponent `z = i q^2` associated with `qC`. -/
def zC : ℂ := Complex.I * qC ^ 2

lemma qC_def : qC = (47 / 25 : ℝ) + (1 / 10 : ℝ) * Complex.I := (rfl)

lemma zC_def : zC = Complex.I * qC ^ 2 := (rfl)

/-- Basis difference `sinh qC - sin qC` at `x = 1`. -/
def A0C : ℂ := Complex.sinh qC - Complex.sin qC

/-- Basis difference `cosh qC - cos qC` at `x = 1`. -/
def B0C : ℂ := Complex.cosh qC - Complex.cos qC

/-- First spatial derivative of `sinh(q x) - sin(q x)` divided by `q` factor times `q`. -/
def WpAC : ℂ := qC * (Complex.sinh qC + Complex.sin qC)

/-- First spatial derivative of `cosh(q x) - cos(q x)` at `x = 1`. -/
def WpBC : ℂ := qC * B0C

/-- Second spatial derivative of `sinh(q x) - sin(q x)` at `x = 1`. -/
def WppAC : ℂ := qC ^ 2 * (Complex.cosh qC + Complex.cos qC)

/-- Second spatial derivative of `cosh(q x) - cos(q x)` at `x = 1`. -/
def WppBC : ℂ := qC ^ 2 * (Complex.sinh qC + Complex.sin qC)

/-- Third spatial derivative of `sinh(q x) - sin(q x)` at `x = 1`. -/
def WpppAC : ℂ := qC ^ 3 * A0C

/-- Third spatial derivative of `cosh(q x) - cos(q x)` at `x = 1`. -/
def WpppBC : ℂ := qC ^ 3 * (Complex.cosh qC + Complex.cos qC)

/-- Zeroth-order term of `W(1)` as a linear combination in `k_a`. -/
def P0C : ℂ := WppBC * B0C - WppAC * A0C

/-- Linear `k_a` coefficient of `W(1)`. -/
def P1C : ℂ := zC * (WpBC * B0C - WpAC * A0C)

/-- Tip slope `W'(1)` (independent of `k_a`). -/
def Q0C : ℂ := WppBC * WpAC - WppAC * WpBC

/-- Zeroth-order term of `W'''(1)` as a linear combination in `k_a`. -/
def R0C : ℂ := WppBC * WpppAC - WppAC * WpppBC

/-- Linear `k_a` coefficient of `W'''(1)`. -/
def R1C : ℂ := zC * (WpBC * WpppAC - WpAC * WpppBC)

/-- Tip displacement `W(1)` parameterized by normalized rotational damper `k_a`. -/
def W1C (ka : ℝ) : ℂ := P0C + (ka : ℂ) * P1C

/-- Tip third derivative `W'''(1)` parameterized by normalized rotational damper `k_a`. -/
def W3C (ka : ℝ) : ℂ := R0C + (ka : ℂ) * R1C

/-- Mode weight multiplying `cosh(q x) - cos(q x)`. -/
def DC (ka : ℝ) : ℂ := WppBC + (ka : ℂ) * zC * WpBC

/-- Mode weight multiplying `sinh(q x) - sin(q x)`. -/
def NC (ka : ℝ) : ℂ := WppAC + (ka : ℂ) * zC * WpAC

lemma W1C_def (ka : ℝ) : W1C ka = P0C + (ka : ℂ) * P1C := (rfl)
lemma W3C_def (ka : ℝ) : W3C ka = R0C + (ka : ℂ) * R1C := (rfl)
lemma DC_def (ka : ℝ) : DC ka = WppBC + (ka : ℂ) * zC * WpBC := (rfl)
lemma NC_def (ka : ℝ) : NC ka = WppAC + (ka : ℂ) * zC * WpAC := (rfl)

lemma W1C_expand (ka : ℝ) :
    W1C ka = DC ka * (Complex.cosh qC - Complex.cos qC) -
      NC ka * (Complex.sinh qC - Complex.sin qC) := by
  simp only [W1C, DC, NC, P0C, P1C, A0C, B0C, WpAC, WpBC, WppAC, WppBC]; ring

lemma Q0C_expand (ka : ℝ) :
    Q0C = qC * (DC ka * (Complex.sinh qC + Complex.sin qC) -
      NC ka * (Complex.cosh qC - Complex.cos qC)) := by
  simp only [Q0C, DC, NC, WpAC, WpBC, WppAC, WppBC, B0C]; ring

lemma neg_ka_zC_Q0C_expand (ka : ℝ) :
    -(ka : ℂ) * zC * Q0C = qC ^ 2 * (DC ka * (Complex.cosh qC + Complex.cos qC) -
      NC ka * (Complex.sinh qC + Complex.sin qC)) := by
  simp only [Q0C, DC, NC, WpAC, WpBC, WppAC, WppBC, B0C]; ring

lemma W3C_expand (ka : ℝ) :
    W3C ka = qC ^ 3 * (DC ka * (Complex.sinh qC - Complex.sin qC) -
      NC ka * (Complex.cosh qC + Complex.cos qC)) := by
  simp only [W3C, DC, NC, R0C, R1C, A0C, B0C, WpAC, WpBC, WppAC, WppBC, WpppAC, WpppBC]; ring

private lemma box_add {x y a b c d lo hi : ℝ} (hx : InBox x a b) (hy : InBox y c d)
    (h1 : lo ≤ a + c := by norm_num) (h2 : b + d ≤ hi := by norm_num) : InBox (x + y) lo hi :=
  iv_add_widen hx hy h1 h2

private lemma box_sub {x y a b c d lo hi : ℝ} (hx : InBox x a b) (hy : InBox y c d)
    (h1 : lo ≤ a - d := by norm_num) (h2 : b - c ≤ hi := by norm_num) : InBox (x - y) lo hi :=
  iv_sub_widen hx hy h1 h2

private lemma box_neg {x a b lo hi : ℝ} (hx : InBox x a b)
    (h1 : lo ≤ -b := by norm_num) (h2 : -a ≤ hi := by norm_num) : InBox (-x) lo hi :=
  iv_neg_widen hx h1 h2

private lemma box_mul {x y a b c d lo hi : ℝ} (hx : InBox x a b) (hy : InBox y c d)
    (h1 : lo ≤ min (min (a * c) (a * d)) (min (b * c) (b * d)) := by norm_num)
    (h2 : max (max (a * c) (a * d)) (max (b * c) (b * d)) ≤ hi := by norm_num) :
    InBox (x * y) lo hi :=
  iv_mul_widen hx hy h1 h2

private lemma box_sq {x a b lo hi : ℝ} (hx : InBox x a b)
    (h1 : lo ≤ min (min (a * a) (a * b)) (min (b * a) (b * b)) := by norm_num)
    (h2 : max (max (a * a) (a * b)) (max (b * a) (b * b)) ≤ hi := by norm_num) :
    InBox (x ^ 2) lo hi :=
  iv_sq_widen hx h1 h2

private lemma box_inv {x a b lo hi : ℝ} (hx : InBox x a b) (ha : 0 < a := by norm_num)
    (h1 : lo ≤ b⁻¹ := by norm_num) (h2 : a⁻¹ ≤ hi := by norm_num) : InBox x⁻¹ lo hi :=
  iv_inv_widen ha hx h1 h2

private lemma box_half_sum {x y a b c d lo hi : ℝ} (hx : InBox x a b) (hy : InBox y c d)
    (h1 : lo ≤ (a + c) / 2 := by norm_num) (h2 : (b + d) / 2 ≤ hi := by norm_num) :
    InBox ((x + y) / 2) lo hi :=
  ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

private lemma box_half_diff {x y a b c d lo hi : ℝ} (hx : InBox x a b) (hy : InBox y c d)
    (h1 : lo ≤ (a - d) / 2 := by norm_num) (h2 : (b - c) / 2 ≤ hi := by norm_num) :
    InBox ((x - y) / 2) lo hi :=
  ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private lemma cbox_add {w z : ℂ} {a1 a2 b1 b2 c1 c2 d1 d2 r1 r2 i1 i2 : ℝ}
    (hw : InCBox w a1 a2 b1 b2) (hz : InCBox z c1 c2 d1 d2)
    (h1 : r1 ≤ a1 + c1 := by norm_num) (h2 : a2 + c2 ≤ r2 := by norm_num)
    (h3 : i1 ≤ b1 + d1 := by norm_num) (h4 : b2 + d2 ≤ i2 := by norm_num) :
    InCBox (w + z) r1 r2 i1 i2 :=
  ⟨box_add hw.1 hz.1 h1 h2, box_add hw.2 hz.2 h3 h4⟩

private lemma cbox_sub {w z : ℂ} {a1 a2 b1 b2 c1 c2 d1 d2 r1 r2 i1 i2 : ℝ}
    (hw : InCBox w a1 a2 b1 b2) (hz : InCBox z c1 c2 d1 d2)
    (h1 : r1 ≤ a1 - c2 := by norm_num) (h2 : a2 - c1 ≤ r2 := by norm_num)
    (h3 : i1 ≤ b1 - d2 := by norm_num) (h4 : b2 - d1 ≤ i2 := by norm_num) :
    InCBox (w - z) r1 r2 i1 i2 :=
  ⟨box_sub hw.1 hz.1 h1 h2, box_sub hw.2 hz.2 h3 h4⟩

private lemma cbox_mul {w z : ℂ} {a1 a2 b1 b2 c1 c2 d1 d2 r1 r2 i1 i2 : ℝ}
    (hw : InCBox w a1 a2 b1 b2) (hz : InCBox z c1 c2 d1 d2)
    (h1 : r1 ≤ min (min (a1 * c1) (a1 * c2)) (min (a2 * c1) (a2 * c2)) -
      max (max (b1 * d1) (b1 * d2)) (max (b2 * d1) (b2 * d2)) := by norm_num)
    (h2 : max (max (a1 * c1) (a1 * c2)) (max (a2 * c1) (a2 * c2)) -
      min (min (b1 * d1) (b1 * d2)) (min (b2 * d1) (b2 * d2)) ≤ r2 := by norm_num)
    (h3 : i1 ≤ min (min (a1 * d1) (a1 * d2)) (min (a2 * d1) (a2 * d2)) +
      min (min (b1 * c1) (b1 * c2)) (min (b2 * c1) (b2 * c2)) := by norm_num)
    (h4 : max (max (a1 * d1) (a1 * d2)) (max (a2 * d1) (a2 * d2)) +
      max (max (b1 * c1) (b1 * c2)) (max (b2 * c1) (b2 * c2)) ≤ i2 := by norm_num) :
    InCBox (w * z) r1 r2 i1 i2 := by
  refine ⟨?_, ?_⟩
  · rw [Complex.mul_re]
    exact box_sub (box_mul hw.1 hz.1 le_rfl le_rfl) (box_mul hw.2 hz.2 le_rfl le_rfl) h1 h2
  · rw [Complex.mul_im]
    exact box_add (box_mul hw.1 hz.2 le_rfl le_rfl) (box_mul hw.2 hz.1 le_rfl le_rfl) h3 h4

private lemma cbox_real_mul {k : ℝ} {z : ℂ} {k1 k2 c1 c2 d1 d2 r1 r2 i1 i2 : ℝ}
    (hk : InBox k k1 k2) (hz : InCBox z c1 c2 d1 d2)
    (h1 : r1 ≤ min (min (k1 * c1) (k1 * c2)) (min (k2 * c1) (k2 * c2)) := by norm_num)
    (h2 : max (max (k1 * c1) (k1 * c2)) (max (k2 * c1) (k2 * c2)) ≤ r2 := by norm_num)
    (h3 : i1 ≤ min (min (k1 * d1) (k1 * d2)) (min (k2 * d1) (k2 * d2)) := by norm_num)
    (h4 : max (max (k1 * d1) (k1 * d2)) (max (k2 * d1) (k2 * d2)) ≤ i2 := by norm_num) :
    InCBox ((k : ℂ) * z) r1 r2 i1 i2 := by
  refine ⟨?_, ?_⟩
  · simp only [Complex.re_ofReal_mul]; exact box_mul hk hz.1 h1 h2
  · simp only [Complex.im_ofReal_mul]; exact box_mul hk hz.2 h3 h4

private lemma cbox_conj {z : ℂ} {a1 a2 b1 b2 : ℝ} (hz : InCBox z a1 a2 b1 b2) :
    InCBox (star z) a1 a2 (-b2) (-b1) :=
  ⟨by simpa only [Complex.star_def, Complex.conj_re] using hz.1,
   by simpa only [Complex.star_def, Complex.conj_im] using box_neg hz.2 le_rfl le_rfl⟩

private lemma bnd_e_235 : InBox (Real.exp (47 / 200)) (316227 / 250000) (1264909 / 1000000) := by
  have hb := Real.exp_bound (x := (47 / 200 : ℝ)) (by norm_num) (n := 6) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  obtain ⟨h1, h2⟩ := abs_le.1 hb
  exact ⟨by linarith, by linarith⟩

private lemma bnd_e_470 : InBox (Real.exp (47 / 100)) (199999 / 125000) (319999 / 200000) := by
  have hsq : Real.exp (47 / 100) = (Real.exp (47 / 200)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hsq]; exact box_sq bnd_e_235

private lemma bnd_e_940 : InBox (Real.exp (47 / 50)) (1279987 / 500000) (511997 / 200000) := by
  have hsq : Real.exp (47 / 50) = (Real.exp (47 / 100)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hsq]; exact box_sq bnd_e_470

lemma bnd_e_188 : InBox (Real.exp (47 / 25)) (327673 / 50000) (655353 / 100000) := by
  have hsq : Real.exp (47 / 25) = (Real.exp (47 / 50)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hsq]; exact box_sq bnd_e_940

private lemma bnd_em_188 : InBox (Real.exp (-(47 / 25))) (7629 / 50000) (763 / 5000) := by
  rw [Real.exp_neg]; exact box_inv bnd_e_188

private lemma bnd_ch_188 : InBox (Real.cosh (47 / 25)) (167651 / 50000) (335307 / 100000) := by
  rw [Real.cosh_eq]; exact box_half_sum bnd_e_188 bnd_em_188

private lemma bnd_sh_188 : InBox (Real.sinh (47 / 25)) (320043 / 100000) (20003 / 6250) := by
  rw [Real.sinh_eq]; exact box_half_diff bnd_e_188 bnd_em_188

lemma bnd_e_01 : InBox (Real.exp (1 / 10)) (1105161 / 1000000) (276293 / 250000) := by
  have hb := Real.exp_bound (x := (1 / 10 : ℝ)) (by norm_num) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  obtain ⟨h1, h2⟩ := abs_le.1 hb
  exact ⟨by linarith, by linarith⟩

private lemma bnd_em_01 : InBox (Real.exp (-(1 / 10))) (226209 / 250000) (452423 / 500000) := by
  rw [Real.exp_neg]; exact box_inv bnd_e_01

private lemma bnd_ch_01 : InBox (Real.cosh (1 / 10)) (100499 / 100000) (100501 / 100000) := by
  rw [Real.cosh_eq]; exact box_half_sum bnd_e_01 bnd_em_01

private lemma bnd_sh_01 : InBox (Real.sinh (1 / 10)) (2003 / 20000) (10017 / 100000) := by
  rw [Real.sinh_eq]; exact box_half_diff bnd_e_01 bnd_em_01

private lemma bnd_c_01 : InBox (Real.cos (1 / 10)) (99499 / 100000) (99501 / 100000) := by
  have hb := Real.cos_bound (x := (1 / 10 : ℝ)) (by norm_num)
  norm_num at hb
  obtain ⟨h1, h2⟩ := abs_le.1 hb
  exact ⟨by linarith, by linarith⟩

private lemma bnd_s_01 : InBox (Real.sin (1 / 10)) (99833 / 1000000) (49917 / 500000) := by
  have hb := Real.sin_bound (x := (1 / 10 : ℝ)) (by norm_num)
  norm_num at hb
  obtain ⟨h1, h2⟩ := abs_le.1 hb
  exact ⟨by linarith, by linarith⟩

private lemma bnd_c_47_400 : InBox (Real.cos (47 / 400)) (496543 / 500000) (993107 / 1000000) := by
  have hb := Real.cos_bound (x := (47 / 400 : ℝ)) (by norm_num)
  norm_num at hb
  obtain ⟨h1, h2⟩ := abs_le.1 hb
  exact ⟨by linarith, by linarith⟩

private lemma bnd_s_47_400 : InBox (Real.sin (47 / 400)) (117229 / 1000000) (11723 / 100000) := by
  have hb := Real.sin_bound (x := (47 / 400 : ℝ)) (by norm_num)
  norm_num at hb
  obtain ⟨h1, h2⟩ := abs_le.1 hb
  exact ⟨by linarith, by linarith⟩

private lemma bnd_s_47_200 : InBox (Real.sin (47 / 200)) (58209 / 250000) (58211 / 250000) := by
  have heq : Real.sin (47 / 200) = 2 * (Real.sin (47 / 400) * Real.cos (47 / 400)) := by
    have h2 : (47 / 200 : ℝ) = 2 * (47 / 400) := by norm_num
    rw [h2, Real.sin_two_mul]; ring
  rw [heq]
  exact box_mul (x := 2) ⟨le_rfl, le_rfl⟩ (box_mul bnd_s_47_400 bnd_c_47_400 le_rfl le_rfl)

private lemma bnd_c_47_200 : InBox (Real.cos (47 / 200)) (243119 / 250000) (24313 / 25000) := by
  have heq : Real.cos (47 / 200) = Real.cos (47 / 400) ^ 2 - Real.sin (47 / 400) ^ 2 := by
    have h2 : (47 / 200 : ℝ) = 2 * (47 / 400) := by norm_num
    rw [h2, Real.cos_two_mul']
  rw [heq]
  exact box_sub (box_sq bnd_c_47_400 le_rfl le_rfl) (box_sq bnd_s_47_400 le_rfl le_rfl)

private lemma bnd_s_47_100 : InBox (Real.sin (47 / 100)) (226427 / 500000) (113223 / 250000) := by
  have heq : Real.sin (47 / 100) = 2 * (Real.sin (47 / 200) * Real.cos (47 / 200)) := by
    have h2 : (47 / 100 : ℝ) = 2 * (47 / 200) := by norm_num
    rw [h2, Real.sin_two_mul]; ring
  rw [heq]
  exact box_mul (x := 2) ⟨le_rfl, le_rfl⟩ (box_mul bnd_s_47_200 bnd_c_47_200 le_rfl le_rfl)

private lemma bnd_c_47_100 : InBox (Real.cos (47 / 100)) (222873 / 250000) (13931 / 15625) := by
  have heq : Real.cos (47 / 100) = Real.cos (47 / 200) ^ 2 - Real.sin (47 / 200) ^ 2 := by
    have h2 : (47 / 100 : ℝ) = 2 * (47 / 200) := by norm_num
    rw [h2, Real.cos_two_mul']
  rw [heq]
  exact box_sub (box_sq bnd_c_47_200 le_rfl le_rfl) (box_sq bnd_s_47_200 le_rfl le_rfl)

private lemma bnd_s_47_50 : InBox (Real.sin (47 / 50)) (80743 / 100000) (25237 / 31250) := by
  have heq : Real.sin (47 / 50) = 2 * (Real.sin (47 / 100) * Real.cos (47 / 100)) := by
    have h2 : (47 / 50 : ℝ) = 2 * (47 / 100) := by norm_num
    rw [h2, Real.sin_two_mul]; ring
  rw [heq]
  exact box_mul (x := 2) ⟨le_rfl, le_rfl⟩ (box_mul bnd_s_47_100 bnd_c_47_100 le_rfl le_rfl)

private lemma bnd_c_47_50 : InBox (Real.cos (47 / 50)) (117929 / 200000) (589847 / 1000000) := by
  have heq : Real.cos (47 / 50) = Real.cos (47 / 100) ^ 2 - Real.sin (47 / 100) ^ 2 := by
    have h2 : (47 / 50 : ℝ) = 2 * (47 / 100) := by norm_num
    rw [h2, Real.cos_two_mul']
  rw [heq]
  exact box_sub (box_sq bnd_c_47_100 le_rfl le_rfl) (box_sq bnd_s_47_100 le_rfl le_rfl)

private lemma bnd_s_47_25 : InBox (Real.sin (47 / 25)) (47609 / 50000) (11909 / 12500) := by
  have heq : Real.sin (47 / 25) = 2 * (Real.sin (47 / 50) * Real.cos (47 / 50)) := by
    have h2 : (47 / 25 : ℝ) = 2 * (47 / 50) := by norm_num
    rw [h2, Real.sin_two_mul]; ring
  rw [heq]
  exact box_mul (x := 2) ⟨le_rfl, le_rfl⟩ (box_mul bnd_s_47_50 bnd_c_47_50 le_rfl le_rfl)

private lemma bnd_c_47_25 : InBox (Real.cos (47 / 25)) (-7613 / 25000) (-15201 / 50000) := by
  have heq : Real.cos (47 / 25) = Real.cos (47 / 50) ^ 2 - Real.sin (47 / 50) ^ 2 := by
    have h2 : (47 / 25 : ℝ) = 2 * (47 / 50) := by norm_num
    rw [h2, Real.cos_two_mul']
  rw [heq]
  exact box_sub (box_sq bnd_c_47_50 le_rfl le_rfl) (box_sq bnd_s_47_50 le_rfl le_rfl)

private lemma bnd_chq :
    InCBox (Complex.cosh qC) (16681 / 5000) (8341 / 2500) (639 / 2000) (799 / 2500) := by
  have hsplit : qC = ((47 / 25 : ℝ) : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I := rfl
  have heq : Complex.cosh qC =
      (Real.cosh (47 / 25) * Real.cos (1 / 10) : ℝ) +
        ((Real.sinh (47 / 25) * Real.sin (1 / 10) : ℝ) : ℂ) * Complex.I := by
    rw [hsplit, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    push_cast; ring
  rw [heq]
  refine ⟨?_, ?_⟩
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
    exact box_mul bnd_ch_188 bnd_c_01
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re, mul_one, zero_mul, add_zero, zero_add]
    exact box_mul bnd_sh_188 bnd_s_01

private lemma bnd_shq :
    InCBox (Complex.sinh qC) (31843 / 10000) (15923 / 5000) (3347 / 10000) (837 / 2500) := by
  have hsplit : qC = ((47 / 25 : ℝ) : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I := rfl
  have heq : Complex.sinh qC =
      (Real.sinh (47 / 25) * Real.cos (1 / 10) : ℝ) +
        ((Real.cosh (47 / 25) * Real.sin (1 / 10) : ℝ) : ℂ) * Complex.I := by
    rw [hsplit, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
    push_cast; ring
  rw [heq]
  refine ⟨?_, ?_⟩
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
    exact box_mul bnd_sh_188 bnd_c_01
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re, mul_one, zero_mul, add_zero, zero_add]
    exact box_mul bnd_ch_188 bnd_s_01

private lemma bnd_csq :
    InCBox (Complex.cos qC) (-3061 / 10000) (-611 / 2000) (-191 / 2000) (-953 / 10000) := by
  have hsplit : qC = ((47 / 25 : ℝ) : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I := rfl
  have heq : Complex.cos qC =
      (Real.cos (47 / 25) * Real.cosh (1 / 10) : ℝ) +
        ((-(Real.sin (47 / 25) * Real.sinh (1 / 10)) : ℝ) : ℂ) * Complex.I := by
    rw [hsplit, Complex.cos_add_mul_I]; push_cast; ring
  rw [heq]
  refine ⟨?_, ?_⟩
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
    exact box_mul bnd_c_47_25 bnd_ch_01
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re, mul_one, zero_mul, add_zero, zero_add]
    exact box_neg (box_mul bnd_s_47_25 bnd_sh_01 le_rfl le_rfl)

private lemma bnd_snq :
    InCBox (Complex.sin qC) (9569 / 10000) (383 / 400) (-153 / 5000) (-19 / 625) := by
  have hsplit : qC = ((47 / 25 : ℝ) : ℂ) + ((1 / 10 : ℝ) : ℂ) * Complex.I := rfl
  have heq : Complex.sin qC =
      (Real.sin (47 / 25) * Real.cosh (1 / 10) : ℝ) +
        ((Real.cos (47 / 25) * Real.sinh (1 / 10) : ℝ) : ℂ) * Complex.I := by
    rw [hsplit, Complex.sin_add_mul_I]; push_cast; ring
  rw [heq]
  refine ⟨?_, ?_⟩
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]
    exact box_mul bnd_s_47_25 bnd_ch_01
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re, mul_one, zero_mul, add_zero, zero_add]
    exact box_mul bnd_c_47_25 bnd_sh_01

private lemma bnd_qC : InCBox qC (47 / 25) (47 / 25) (1 / 10) (1 / 10) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [qC]

private lemma bnd_q2 : InCBox (qC ^ 2) (8811 / 2500) (8811 / 2500) (47 / 125) (47 / 125) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [qC, sq] <;> norm_num

private lemma bnd_q3 :
    InCBox (qC ^ 3) (411767 / 62500) (411767 / 62500) (26483 / 25000) (26483 / 25000) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [qC, pow_three] <;> norm_num

lemma bnd_zC : InCBox zC (-47 / 125) (-47 / 125) (8811 / 2500) (8811 / 2500) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [zC, qC, sq] <;> norm_num

private lemma bnd_sh_p_sn :
    InCBox (Complex.sinh qC + Complex.sin qC)
      (10353 / 2500) (41421 / 10000) (3041 / 10000) (761 / 2500) :=
  cbox_add bnd_shq bnd_snq

private lemma bnd_ch_p_cs :
    InCBox (Complex.cosh qC + Complex.cos qC)
      (30301 / 10000) (30309 / 10000) (28 / 125) (2243 / 10000) :=
  cbox_add bnd_chq bnd_csq

private lemma bnd_A0C : InCBox A0C (5567 / 2500) (22277 / 10000) (3651 / 10000) (1827 / 5000) :=
  cbox_sub bnd_shq bnd_snq

private lemma bnd_B0C : InCBox B0C (36417 / 10000) (1457 / 400) (1037 / 2500) (4151 / 10000) :=
  cbox_sub bnd_chq bnd_csq

private lemma bnd_WpAC : InCBox WpAC (77549 / 10000) (4848 / 625) (4929 / 5000) (4933 / 5000) :=
  cbox_mul bnd_qC bnd_sh_p_sn

private lemma bnd_WpBC :
    InCBox WpBC (68047 / 10000) (13613 / 2000) (11439 / 10000) (11447 / 10000) :=
  cbox_mul bnd_qC bnd_B0C

private lemma bnd_WppAC :
    InCBox WppAC (26487 / 2500) (5299 / 500) (19287 / 10000) (19303 / 10000) :=
  cbox_mul bnd_q2 bnd_ch_p_cs

private lemma bnd_WppBC :
    InCBox WppBC (144807 / 10000) (72421 / 5000) (26287 / 10000) (1644 / 625) :=
  cbox_mul bnd_q2 bnd_sh_p_sn

private lemma bnd_WpppAC :
    InCBox WpppAC (35709 / 2500) (1429 / 100) (47641 / 10000) (47673 / 10000) :=
  cbox_mul bnd_q3 bnd_A0C

private lemma bnd_WpppBC :
    InCBox WpppBC (98627 / 5000) (12332 / 625) (9371 / 2000) (9377 / 2000) :=
  cbox_mul bnd_q3 bnd_ch_p_cs

private lemma bnd_WppB_B0 :
    InCBox (WppBC * B0C) (64553 / 1250) (129171 / 2500) (77897 / 5000) (155937 / 10000) :=
  cbox_mul bnd_WppBC bnd_B0C

private lemma bnd_WppA_A0 :
    InCBox (WppAC * A0C) (228871 / 10000) (229051 / 10000) (81629 / 10000) (5108 / 625) :=
  cbox_mul bnd_WppAC bnd_A0C

private lemma bnd_P0C :
    InCBox P0C (287373 / 10000) (287813 / 10000) (37033 / 5000) (18577 / 2500) :=
  cbox_sub bnd_WppB_B0 bnd_WppA_A0

private lemma bnd_WpB_B0 :
    InCBox (WpBC * B0C) (121527 / 5000) (243183 / 10000) (34941 / 5000) (1399 / 200) :=
  cbox_mul bnd_WpBC bnd_B0C

private lemma bnd_WpA_A0 :
    InCBox (WpAC * A0C) (4227 / 250) (423 / 25) (6283 / 1250) (50323 / 10000) :=
  cbox_mul bnd_WpAC bnd_A0C

private lemma bnd_P1_sub :
    InCBox (WpBC * B0C - WpAC * A0C) (36927 / 5000) (74103 / 10000) (19559 / 10000) (9843 / 5000) :=
  cbox_sub bnd_WpB_B0 bnd_WpA_A0

private lemma bnd_P1C :
    InCBox P1C (-19449 / 2000) (-48351 / 5000) (252889 / 10000) (50763 / 2000) :=
  cbox_mul bnd_zC bnd_P1_sub

private lemma bnd_WppB_WpA :
    InCBox (WppBC * WpAC) (1097011 / 10000) (548799 / 5000) (346603 / 10000) (346937 / 10000) :=
  cbox_mul bnd_WppBC bnd_WpAC

private lemma bnd_WppA_WpB :
    InCBox (WppAC * WpBC) (698847 / 10000) (699291 / 10000) (50487 / 2000) (126351 / 5000) :=
  cbox_mul bnd_WppAC bnd_WpBC

private lemma bnd_Q0C : InCBox Q0C (9943 / 250) (398751 / 10000) (93901 / 10000) (47251 / 5000) :=
  cbox_sub bnd_WppB_WpA bnd_WppA_WpB

private lemma bnd_WppB_WpppA :
    InCBox (WppBC * WpppAC) (388593 / 2000) (24307 / 125) (1065347 / 10000) (1066391 / 10000) :=
  cbox_mul bnd_WppBC bnd_WpppAC

private lemma bnd_WppA_WpppB :
    InCBox (WppAC * WpppBC) (1999363 / 10000) (250093 / 1250) (438431 / 5000) (10972 / 125) :=
  cbox_mul bnd_WppAC bnd_WpppBC

private lemma bnd_R0C :
    InCBox R0C (-57779 / 10000) (-54803 / 10000) (187587 / 10000) (189529 / 10000) :=
  cbox_sub bnd_WppB_WpppA bnd_WppA_WpppB

private lemma bnd_WpB_WpppA :
    InCBox (WpBC * WpppAC) (114673 / 1250) (918153 / 10000) (121893 / 2500) (97613 / 2000) :=
  cbox_mul bnd_WpBC bnd_WpppAC

private lemma bnd_WpA_WpppB :
    InCBox (WpAC * WpppBC) (370857 / 2500) (1484321 / 10000) (557807 / 10000) (558347 / 10000) :=
  cbox_mul bnd_WpAC bnd_WpppBC

private lemma bnd_R1_sub :
    InCBox (WpBC * WpppAC - WpAC * WpppBC)
      (-566937 / 10000) (-22611 / 400) (-2831 / 400) (-34871 / 5000) :=
  cbox_sub bnd_WpB_WpppA bnd_WpA_WpppB

private lemma bnd_R1C :
    InCBox R1C (458341 / 10000) (462609 / 10000) (-1971891 / 10000) (-1965643 / 10000) :=
  cbox_mul bnd_zC bnd_R1_sub

private lemma bnd_kP1_lo :
    InCBox (((1 / 20 : ℝ) : ℂ) * P1C) (-4863 / 10000) (-967 / 2000) (3161 / 2500) (12691 / 10000) :=
  cbox_real_mul (k := (1 / 20 : ℝ)) ⟨le_rfl, le_rfl⟩ bnd_P1C

private lemma bnd_w1_lo :
    InCBox (W1C (1 / 20)) (28251 / 1000) (141489 / 5000) (8671 / 1000) (86999 / 10000) :=
  cbox_add bnd_P0C bnd_kP1_lo

private lemma bnd_kR1_lo :
    InCBox (((1 / 20 : ℝ) : ℂ) * R1C)
      (22917 / 10000) (23131 / 10000) (-19719 / 2000) (-49141 / 5000) :=
  cbox_real_mul (k := (1 / 20 : ℝ)) ⟨le_rfl, le_rfl⟩ bnd_R1C

private lemma bnd_w3_lo :
    InCBox (W3C (1 / 20)) (-17431 / 5000) (-3959 / 1250) (5562 / 625) (91247 / 10000) :=
  cbox_add bnd_R0C bnd_kR1_lo

private lemma bnd_zw1_lo :
    InCBox (zC * W1C (1 / 20)) (-20651 / 500) (-411823 / 10000) (481483 / 5000) (482363 / 5000) :=
  cbox_mul bnd_zC bnd_w1_lo

lemma bnd_prod_lo :
    InCBox (W3C (1 / 20) * star (zC * W1C (1 / 20)))
      (493697 / 500) (128034 / 125) (-71879 / 1000) (-15083 / 500) :=
  cbox_mul bnd_w3_lo (cbox_conj bnd_zw1_lo)

private lemma bnd_kP1_hi :
    InCBox (((17 / 200 : ℝ) : ℂ) * P1C) (-4133 / 5000) (-8219 / 10000) (4299 / 2000) (863 / 400) :=
  cbox_real_mul (k := (17 / 200 : ℝ)) ⟨le_rfl, le_rfl⟩ bnd_P1C

private lemma bnd_w1_hi :
    InCBox (W1C (17 / 200)) (279107 / 10000) (139797 / 5000) (95561 / 10000) (95883 / 10000) :=
  cbox_add bnd_P0C bnd_kP1_hi

private lemma bnd_kR1_hi :
    InCBox (((17 / 200 : ℝ) : ℂ) * R1C)
      (19479 / 5000) (19661 / 5000) (-167611 / 10000) (-167079 / 10000) :=
  cbox_real_mul (k := (17 / 200 : ℝ)) ⟨le_rfl, le_rfl⟩ bnd_R1C

private lemma bnd_w3_hi :
    InCBox (W3C (17 / 200)) (-18821 / 10000) (-15481 / 10000) (2497 / 1250) (449 / 200) :=
  cbox_add bnd_R0C bnd_kR1_hi

private lemma bnd_zw1_hi :
    InCBox (zC * W1C (17 / 200))
      (-443059 / 10000) (-441739 / 10000) (947631 / 10000) (59342 / 625) :=
  cbox_mul bnd_zC bnd_w1_hi

lemma bnd_prod_hi :
    InCBox (W3C (17 / 200) * star (zC * W1C (17 / 200)))
      (257683 / 1000) (148273 / 500) (9447 / 200) (4523 / 50) :=
  cbox_mul bnd_w3_hi (cbox_conj bnd_zw1_hi)

private lemma bnd_kP1 {ka : ℝ} (hka : InBox ka (1 / 20) (17 / 200)) :
    InCBox ((ka : ℂ) * P1C) (-4133 / 5000) (-967 / 2000) (3161 / 2500) (863 / 400) :=
  cbox_real_mul hka bnd_P1C

lemma bnd_W1C {ka : ℝ} (hka : InBox ka (1 / 20) (17 / 200)) :
    InCBox (W1C ka) (279107 / 10000) (141489 / 5000) (8671 / 1000) (95883 / 10000) :=
  cbox_add bnd_P0C (bnd_kP1 hka)

private lemma bnd_kR1 {ka : ℝ} (hka : InBox ka (1 / 20) (17 / 200)) :
    InCBox ((ka : ℂ) * R1C) (22917 / 10000) (19661 / 5000) (-167611 / 10000) (-49141 / 5000) :=
  cbox_real_mul hka bnd_R1C

private lemma bnd_W3C {ka : ℝ} (hka : InBox ka (1 / 20) (17 / 200)) :
    InCBox (W3C ka) (-17431 / 5000) (-15481 / 10000) (2497 / 1250) (91247 / 10000) :=
  cbox_add bnd_R0C (bnd_kR1 hka)

private lemma bnd_zW1C {ka : ℝ} (hka : InBox ka (1 / 20) (17 / 200)) :
    InCBox (zC * W1C ka) (-444331 / 10000) (-25659 / 625) (947631 / 10000) (482363 / 5000) :=
  cbox_mul bnd_zC (bnd_W1C hka)

lemma bnd_zW1_n2 {ka : ℝ} (hka : InBox ka (1 / 20) (17 / 200)) :
    InBox ((zC * W1C ka).re ^ 2 + (zC * W1C ka).im ^ 2) (2666377 / 250) (1410158 / 125) :=
  box_add (box_sq (bnd_zW1C hka).1 le_rfl le_rfl) (box_sq (bnd_zW1C hka).2 le_rfl le_rfl)

private lemma bnd_prodC {ka : ℝ} (hka : InBox ka (1 / 20) (17 / 200)) :
    InCBox (W3C ka * star (zC * W1C ka))
      (126427 / 500) (1035187 / 1000) (-258737 / 1000) (254313 / 1000) :=
  cbox_mul (bnd_W3C hka) (cbox_conj (bnd_zW1C hka))

lemma bnd_kv0 {ka : ℝ} (hka : InBox ka (1 / 20) (17 / 200)) :
    InBox ((W3C ka * star (zC * W1C ka)).re * ((zC * W1C ka).re ^ 2 + (zC * W1C ka).im ^ 2)⁻¹)
      (111 / 5000) (487 / 5000) :=
  box_mul (bnd_prodC hka).1 (box_inv (bnd_zW1_n2 hka) (by norm_num) le_rfl le_rfl)

private lemma bnd_u1C :
    InCBox (zC * Q0C) (-241497 / 5000) (-240243 / 5000) (1366191 / 10000) (1370053 / 10000) :=
  cbox_mul bnd_zC bnd_Q0C

lemma bnd_crossC {ka : ℝ} (hka : InBox ka (1 / 20) (17 / 200)) :
    InBox ((zC * Q0C).re * (zC * W1C ka).im - (zC * Q0C).im * (zC * W1C ka).re)
      (474623 / 500) (1534337 / 1000) :=
  box_sub (box_mul bnd_u1C.1 (bnd_zW1C hka).2 le_rfl le_rfl)
    (box_mul bnd_u1C.2 (bnd_zW1C hka).1 le_rfl le_rfl)

lemma bnd_trC {ka : ℝ} (hka : InBox ka (1 / 20) (17 / 200)) :
    InBox ((zC * Q0C).re ^ 2 + (zC * Q0C).im ^ 2 + ((zC * W1C ka).re ^ 2 + (zC * W1C ka).im ^ 2))
      31637 32386 :=
  box_add (box_add (box_sq bnd_u1C.1 le_rfl le_rfl) (box_sq bnd_u1C.2 le_rfl le_rfl) le_rfl le_rfl)
    (bnd_zW1_n2 hka)

private lemma bnd_kz {ka : ℝ} (hka : InBox ka (1 / 20) (17 / 200)) :
    InCBox ((ka : ℂ) * zC) (-4 / 125) (-47 / 2500) (881 / 5000) (749 / 2500) :=
  cbox_real_mul hka bnd_zC

private lemma bnd_kzWpB {ka : ℝ} (hka : InBox ka (1 / 20) (17 / 200)) :
    InCBox ((ka : ℂ) * zC * WpBC) (-561 / 1000) (-41 / 125) (1161 / 1000) (2019 / 1000) :=
  cbox_mul (bnd_kz hka) bnd_WpBC

private lemma bnd_kzWpA {ka : ℝ} (hka : InBox ka (1 / 20) (17 / 200)) :
    InCBox ((ka : ℂ) * zC * WpAC) (-109 / 200) (-159 / 500) (667 / 500) (1153 / 500) :=
  cbox_mul (bnd_kz hka) bnd_WpAC

lemma bnd_DC {ka : ℝ} (hka : InBox ka (1 / 20) (17 / 200)) :
    InCBox (DC ka) (13919 / 1000) (14157 / 1000) (3789 / 1000) (93 / 20) :=
  cbox_add bnd_WppBC (bnd_kzWpB hka)

lemma bnd_NC {ka : ℝ} (hka : InBox ka (1 / 20) (17 / 200)) :
    InCBox (NC ka) (10049 / 1000) (257 / 25) (1631 / 500) (4237 / 1000) :=
  cbox_add bnd_WppAC (bnd_kzWpA hka)

end Papers.arxiv_2307_06170
end
