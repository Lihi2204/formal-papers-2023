module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Arndt-Carlitz
   compositions", arXiv:2312.05081 (v1), https://arxiv.org/abs/2312.05081v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic

/-!
# Certified Complex Ball Interval Arithmetic

This module implements certified integer-scaled complex ball arithmetic (`ComplexBall`) at fixed
scale `scaleFactor = 10 ^ 6`, supporting addition, negation, subtraction, multiplication, inversion
`w ↦ (1 - w)⁻¹`, quotient `w ↦ w / (1 - w)`, and power steps `z ↦ z ^ m` with rigorous uniform
error and variation bounds over a subset `Iset ⊆ ℂ` centered at `z₀ ∈ Iset`.

## Main declarations

- `Papers.arxiv_2312_05081.scaleFactor`: integer scaling factor `10 ^ 6`.
- `Papers.arxiv_2312_05081.roundDiv`, `Papers.arxiv_2312_05081.ceilDiv`: rounded and ceiling
  integer division operations.
- `Papers.arxiv_2312_05081.normUb`, `Papers.arxiv_2312_05081.normLb`: certified upper and lower
  bounds on `‖(re : ℂ) + (im : ℂ) * I‖`.
- `Papers.arxiv_2312_05081.ComplexBall`: scaled complex enclosure with center, center error,
  maximum norm bound, and variation radius over `Iset`.
- `Papers.arxiv_2312_05081.ComplexBall.Valid`: invariant certifying a `ComplexBall` encloses `f`
  on `Iset`.
- `Papers.arxiv_2312_05081.ComplexBall.const`, `Papers.arxiv_2312_05081.ComplexBall.add`,
  `Papers.arxiv_2312_05081.ComplexBall.sub`, `Papers.arxiv_2312_05081.ComplexBall.mul`,
  `Papers.arxiv_2312_05081.ComplexBall.invOneSub`,
  `Papers.arxiv_2312_05081.ComplexBall.divOneSub`,
  `Papers.arxiv_2312_05081.stepPow`: certified ball operations and their soundness theorems.

## Source correspondence

Internal numerical certification machinery supporting Section 4 (Rouché pole-isolation certificate
on `‖z‖ = 0.68`) of Helmut Prodinger, *"Arndt-Carlitz compositions"* (`arXiv:2312.05081v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_05081

open Complex Metric Set

/-- Fixed integer scaling factor `10 ^ 6` for `ComplexBall` interval arithmetic. -/
def scaleFactor : ℕ := 10 ^ 6

/-- Definitional unfolding of `scaleFactor`. -/
theorem scaleFactor_def : scaleFactor = 10 ^ 6 := rfl

/-- Nearest-integer division `(2 * a + b) / (2 * b)` for `0 < b`. -/
def roundDiv (a b : ℤ) : ℤ := (2 * a + b) / (2 * b)

/-- Ceiling natural-number division `(a + b - 1) / b` for `0 < b`. -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Fast integer square-root seed used by `normUb` and `normLb`. -/
def fastSqrtAux (n : ℕ) : ℕ :=
  if n == 0 then 0 else
  let x0 :=
    if n < 2 ^ 8 then 2 ^ 4 else if n < 2 ^ 16 then 2 ^ 8 else if n < 2 ^ 24 then 2 ^ 12
    else if n < 2 ^ 32 then 2 ^ 16 else if n < 2 ^ 40 then 2 ^ 20
    else if n < 2 ^ 48 then 2 ^ 24 else if n < 2 ^ 56 then 2 ^ 28 else 2 ^ 32
  let x1 := (x0 + n / x0) / 2; let x2 := (x1 + n / x1) / 2; let x3 := (x2 + n / x2) / 2
  let x4 := (x3 + n / x3) / 2; let x5 := (x4 + n / x4) / 2; let x6 := (x5 + n / x5) / 2
  let x7 := (x6 + n / x6) / 2; let x8 := (x7 + n / x7) / 2; (x8 + n / x8) / 2

/-- Certified integer upper bound on `√(re² + im²)`. -/
def normUb (re im : ℤ) : ℕ :=
  let n := re.natAbs ^ 2 + im.natAbs ^ 2
  let x := fastSqrtAux n
  if n ≤ x * x then x else if n ≤ (x + 1) * (x + 1) then x + 1 else n + 1

/-- Certified integer lower bound on `√(re² + im²)`. -/
def normLb (re im : ℤ) : ℕ :=
  let n := re.natAbs ^ 2 + im.natAbs ^ 2
  let x := fastSqrtAux n
  if x * x ≤ n then x else if (x - 1) * (x - 1) ≤ n then x - 1 else 0

private lemma abs_sub_roundDiv_le (a : ℤ) {b : ℤ} (hb : 0 < b) :
    |(a : ℝ) / b - (roundDiv a b : ℝ)| ≤ 1 / 2 := by
  have h2b : (0 : ℤ) < 2 * b := by lia
  have h0 := Int.emod_nonneg (2 * a + b) h2b.ne'
  have h1 := Int.emod_lt_of_pos (2 * a + b) h2b
  have heq := Int.mul_ediv_add_emod (2 * a + b) (2 * b)
  have hloR : -(b : ℝ) ≤ 2 * (a : ℝ) - 2 * (b : ℝ) * (roundDiv a b : ℝ) := by
    exact_mod_cast (by dsimp only [roundDiv] at *; lia : -b ≤ 2 * a - 2 * b * roundDiv a b)
  have hhiR : 2 * (a : ℝ) - 2 * (b : ℝ) * (roundDiv a b : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast (by dsimp only [roundDiv] at *; lia : 2 * a - 2 * b * roundDiv a b ≤ b)
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [abs_le]; constructor <;> field_simp [hbR.ne'] <;> linarith

/-- Bound on the complex rounding error from rounding real and imaginary parts separately. -/
theorem norm_round_pair_le {xa ya : ℤ} {b : ℤ} (hb : 0 < b) :
    ‖(((xa : ℂ) / b - roundDiv xa b) + ((ya : ℂ) / b - roundDiv ya b) * I)‖ ≤ 1 := by
  have hx := abs_sub_roundDiv_le xa hb
  have hy := abs_sub_roundDiv_le ya hb
  have hre : (((xa : ℂ) / b - roundDiv xa b) + ((ya : ℂ) / b - roundDiv ya b) * I).re =
      (xa : ℝ) / b - roundDiv xa b := by simp
  have him : (((xa : ℂ) / b - roundDiv xa b) + ((ya : ℂ) / b - roundDiv ya b) * I).im =
      (ya : ℝ) / b - roundDiv ya b := by simp
  have hsq : ‖((xa : ℂ) / b - roundDiv xa b) + ((ya : ℂ) / b - roundDiv ya b) * I‖ ^ 2 ≤ 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, ← sq, ← sq]
    linarith [sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2,
      sq_le_sq' (abs_le.mp hy).1 (abs_le.mp hy).2]
  exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2

/-- Upper bound `(a : ℝ) / b ≤ (ceilDiv a b : ℝ)` for `0 < b`. -/
theorem le_ceilDiv (a : ℕ) {b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ (ceilDiv a b : ℝ) := by
  have hlt : a + b - 1 < ceilDiv a b * b + b := by
    rw [ceilDiv, mul_comm]; have := Nat.lt_mul_div_succ (a + b - 1) hb; lia
  have hR : (a : ℝ) ≤ (ceilDiv a b : ℝ) * b := by exact_mod_cast (by lia : a ≤ ceilDiv a b * b)
  exact (div_le_iff₀ (by exact_mod_cast hb)).mpr hR

/-- Upper bound `‖(re : ℂ) + (im : ℂ) * I‖ ≤ normUb re im`. -/
theorem norm_le_normUb (re im : ℤ) : ‖(re : ℂ) + (im : ℂ) * I‖ ≤ (normUb re im : ℝ) := by
  let s : ℕ := re.natAbs ^ 2 + im.natAbs ^ 2
  have hnat : s ≤ normUb re im ^ 2 := by
    dsimp only [normUb]; set x := fastSqrtAux (re.natAbs ^ 2 + im.natAbs ^ 2); split_ifs with h1 h2
    · simpa [Nat.pow_two, s] using h1
    · simpa [Nat.pow_two, s] using h2
    · have : s ≤ s + 1 := Nat.le_succ s; dsimp only [s] at *; rw [Nat.pow_two]; nlinarith
  have hs : (s : ℝ) = (re : ℝ) ^ 2 + (im : ℝ) ^ 2 := by dsimp [s]; push_cast; simp [sq_abs]
  have hsq : ‖(re : ℂ) + (im : ℂ) * I‖ ^ 2 ≤ (normUb re im : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.intCast_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    rw [← sq, ← sq, ← hs]
    exact_mod_cast hnat
  exact (abs_le_of_sq_le_sq' hsq (Nat.cast_nonneg _)).2

private lemma normLb_sq_le (re im : ℤ) : (normLb re im : ℤ) ^ 2 ≤ re * re + im * im := by
  let s : ℕ := re.natAbs ^ 2 + im.natAbs ^ 2
  have h1 : normLb re im * normLb re im ≤ s := by
    dsimp only [normLb]; set x := fastSqrtAux (re.natAbs ^ 2 + im.natAbs ^ 2); split_ifs with h1 h2
    · exact h1
    · exact h2
    · simp
  have h2 : (s : ℤ) = re * re + im * im := by dsimp [s]; push_cast; simp [sq]
  rw [sq, ← h2]; exact_mod_cast h1

/-- Lower bound `normLb re im ≤ ‖(re : ℂ) + (im : ℂ) * I‖`. -/
theorem normLb_le_norm (re im : ℤ) : (normLb re im : ℝ) ≤ ‖(re : ℂ) + (im : ℂ) * I‖ := by
  have hR : (normLb re im : ℝ) ^ 2 ≤ ‖(re : ℂ) + (im : ℂ) * I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hcast : ((normLb re im : ℤ) ^ 2 : ℝ) ≤ ((re * re + im * im : ℤ) : ℝ) := by
      exact_mod_cast normLb_sq_le re im
    simpa [← sq] using hcast
  nlinarith [norm_nonneg ((re : ℂ) + (im : ℂ) * I),
    (Nat.cast_nonneg (normLb re im) : (0 : ℝ) ≤ _)]

/-- Integer-scaled complex enclosure centered at `(re + im * I) / scaleFactor` with error
`err / scaleFactor`, uniform norm bound `maxN / scaleFactor`, and variation bound
`var / scaleFactor`. -/
structure ComplexBall where
  /-- Scaled real part of the center. -/
  re : ℤ
  /-- Scaled imaginary part of the center. -/
  im : ℤ
  /-- Scaled upper bound on `‖f z₀ - center‖`. -/
  err : ℕ
  /-- Scaled upper bound on `‖f z‖` for all `z ∈ Iset`. -/
  maxN : ℕ
  /-- Scaled upper bound on `‖f z - f z₀‖` for all `z ∈ Iset`. -/
  var : ℕ

namespace ComplexBall

/-- Complex center represented by a `ComplexBall`. -/
noncomputable def center (B : ComplexBall) : ℂ :=
  ((B.re : ℂ) + (B.im : ℂ) * I) / scaleFactor

/-- Definitional unfolding of `ComplexBall.center`. -/
theorem center_def (B : ComplexBall) :
    B.center = ((B.re : ℂ) + (B.im : ℂ) * I) / scaleFactor := rfl

/-- Validity invariant asserting that `B` encloses `f` on `Iset` relative to basepoint `z₀`. -/
def Valid (B : ComplexBall) (f : ℂ → ℂ) (Iset : Set ℂ) (z₀ : ℂ) : Prop :=
  z₀ ∈ Iset ∧ ‖f z₀ - B.center‖ ≤ (B.err : ℝ) / scaleFactor ∧
    (∀ z ∈ Iset, ‖f z‖ ≤ (B.maxN : ℝ) / scaleFactor) ∧
    (∀ z ∈ Iset, ‖f z - f z₀‖ ≤ (B.var : ℝ) / scaleFactor)

/-- Transfer `ComplexBall.Valid` along pointwise equality on `Iset`. -/
theorem Valid.congr {B : ComplexBall} {f g : ℂ → ℂ} {Iset : Set ℂ} {z₀ : ℂ}
    (hB : B.Valid f Iset z₀) (hfg : ∀ z ∈ Iset, f z = g z) :
    B.Valid g Iset z₀ := by
  refine ⟨hB.1, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [← hfg z₀ hB.1]; exact hB.2.1
  · rw [← hfg z hz]; exact hB.2.2.1 z hz
  · rw [← hfg z hz, ← hfg z₀ hB.1]; exact hB.2.2.2 z hz

/-- Triangle-inequality upper bound on `‖f z‖` from center error and variation. -/
theorem maxN_of_tri (B : ComplexBall) {f : ℂ → ℂ} {z₀ z : ℂ}
    (herr : ‖f z₀ - B.center‖ ≤ (B.err : ℝ) / scaleFactor)
    (hvar : ‖f z - f z₀‖ ≤ (B.var : ℝ) / scaleFactor) :
    ‖f z‖ ≤ ((normUb B.re B.im + B.err + B.var : ℕ) : ℝ) / scaleFactor := by
  have hSR : (0 : ℝ) < scaleFactor := by norm_num [scaleFactor]
  have hc : ‖B.center‖ ≤ (normUb B.re B.im : ℝ) / scaleFactor := by
    rw [center, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_le_normUb _ _) hSR.le
  have h1 : ‖f z‖ ≤ ‖f z₀‖ + ‖f z - f z₀‖ := by
    calc ‖f z‖ = ‖f z₀ + (f z - f z₀)‖ := by ring_nf
      _ ≤ ‖f z₀‖ + ‖f z - f z₀‖ := norm_add_le _ _
  have h2 : ‖f z₀‖ ≤ ‖B.center‖ + ‖f z₀ - B.center‖ := by
    calc ‖f z₀‖ = ‖B.center + (f z₀ - B.center)‖ := by ring_nf
      _ ≤ ‖B.center‖ + ‖f z₀ - B.center‖ := norm_add_le _ _
  have htri : ‖f z‖ ≤ ‖B.center‖ + ‖f z₀ - B.center‖ + ‖f z - f z₀‖ := by linarith
  push_cast
  linarith [add_div (normUb B.re B.im : ℝ) B.err scaleFactor,
    add_div ((normUb B.re B.im : ℝ) + B.err) B.var scaleFactor]

private lemma min_maxN_valid {B : ComplexBall} {f : ℂ → ℂ} {Iset : Set ℂ} {z₀ : ℂ} {m : ℕ}
    (hz₀ : z₀ ∈ Iset) (herr : ‖f z₀ - B.center‖ ≤ (B.err : ℝ) / scaleFactor)
    (hvar : ∀ z ∈ Iset, ‖f z - f z₀‖ ≤ (B.var : ℝ) / scaleFactor)
    (hm : ∀ z ∈ Iset, ‖f z‖ ≤ (m : ℝ) / scaleFactor) :
    Valid ⟨B.re, B.im, B.err, min m (normUb B.re B.im + B.err + B.var), B.var⟩ f Iset z₀ := by
  refine ⟨hz₀, herr, fun z hz => ?_, hvar⟩
  have hSR : (0 : ℝ) < scaleFactor := by norm_num [scaleFactor]
  have hmin : ‖f z‖ * scaleFactor ≤
      ((min m (normUb B.re B.im + B.err + B.var) : ℕ) : ℝ) := by
    rw [Nat.cast_min]; push_cast
    exact le_min ((le_div_iff₀ hSR).mp (hm z hz))
      (by
        have htri := (le_div_iff₀ hSR).mp (B.maxN_of_tri herr (hvar z hz))
        simpa [Nat.cast_add] using htri)
  exact (le_div_iff₀ hSR).mpr hmin

/-- Constant complex ball representing `((re : ℂ) + (im : ℂ) * I) / scaleFactor`. -/
def const (re im : ℤ) : ComplexBall := ⟨re, im, 0, normUb re im, 0⟩

/-- Soundness of `ComplexBall.const`. -/
theorem const_valid (re im : ℤ) {Iset : Set ℂ} {z₀ : ℂ} (hz₀ : z₀ ∈ Iset) :
    (const re im).Valid (fun _ => ((re : ℂ) + (im : ℂ) * I) / scaleFactor) Iset z₀ := by
  refine ⟨hz₀, by simp [const, center], fun _ _ => ?_, by simp [const]⟩
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_le_normUb re im) (Nat.cast_nonneg _)

/-- Addition of two `ComplexBall` enclosures. -/
def add (a b : ComplexBall) : ComplexBall :=
  let re := a.re + b.re
  let im := a.im + b.im
  let err := a.err + b.err
  let var := a.var + b.var
  ⟨re, im, err, min (a.maxN + b.maxN) (normUb re im + err + var), var⟩

/-- Negation of a `ComplexBall` enclosure. -/
def neg (b : ComplexBall) : ComplexBall := ⟨-b.re, -b.im, b.err, b.maxN, b.var⟩

/-- Subtraction of two `ComplexBall` enclosures. -/
def sub (a b : ComplexBall) : ComplexBall := a.add b.neg

/-- Soundness of `ComplexBall.add`. -/
theorem add_valid {a b : ComplexBall} {f g : ℂ → ℂ} {Iset : Set ℂ} {z₀ : ℂ}
    (ha : a.Valid f Iset z₀) (hb : b.Valid g Iset z₀) :
    (a.add b).Valid (fun z => f z + g z) Iset z₀ := by
  have herr : ‖f z₀ + g z₀ - (a.add b).center‖ ≤ ((a.add b).err : ℝ) / scaleFactor := by
    have hc : (a.add b).center = a.center + b.center := by
      simp only [add, center]; push_cast; ring
    rw [hc, show f z₀ + g z₀ - (a.center + b.center) =
      (f z₀ - a.center) + (g z₀ - b.center) by ring]
    push_cast [add]; rw [add_div]; exact (norm_add_le _ _).trans (add_le_add ha.2.1 hb.2.1)
  have hvar : ∀ z ∈ Iset,
      ‖f z + g z - (f z₀ + g z₀)‖ ≤ ((a.add b).var : ℝ) / scaleFactor :=
    fun z hz => by
      rw [show f z + g z - (f z₀ + g z₀) = (f z - f z₀) + (g z - g z₀) by ring]
      push_cast [add]; rw [add_div]
      exact (norm_add_le _ _).trans (add_le_add (ha.2.2.2 z hz) (hb.2.2.2 z hz))
  refine min_maxN_valid ha.1 herr hvar fun z hz => ?_
  push_cast; rw [add_div]
  exact (norm_add_le _ _).trans (add_le_add (ha.2.2.1 z hz) (hb.2.2.1 z hz))

/-- Soundness of `ComplexBall.sub`. -/
theorem sub_valid {a b : ComplexBall} {f g : ℂ → ℂ} {Iset : Set ℂ} {z₀ : ℂ}
    (ha : a.Valid f Iset z₀) (hb : b.Valid g Iset z₀) :
    (a.sub b).Valid (fun z => f z - g z) Iset z₀ := by
  have hneg : b.neg.Valid (fun z => -g z) Iset z₀ := by
    have hc : b.neg.center = -b.center := by simp only [neg, center]; push_cast; ring
    refine ⟨hb.1, ?_, fun z hz => by simpa [neg] using hb.2.2.1 z hz, fun z hz => ?_⟩
    · rw [hc, show -g z₀ - -b.center = -(g z₀ - b.center) by ring, norm_neg]; exact hb.2.1
    · rw [show -g z - -g z₀ = -(g z - g z₀) by ring, norm_neg]; exact hb.2.2.2 z hz
  change (a.add b.neg).Valid _ Iset z₀
  simpa only [sub_eq_add_neg] using add_valid ha hneg

/-- Multiplication of two `ComplexBall` enclosures. -/
def mul (a b : ComplexBall) : ComplexBall :=
  let re := roundDiv (a.re * b.re - a.im * b.im) scaleFactor
  let im := roundDiv (a.re * b.im + a.im * b.re) scaleFactor
  let ca := normUb a.re a.im; let cb := normUb b.re b.im
  let err := ceilDiv (a.err * (cb + b.err) + ca * b.err) scaleFactor + 1
  let var := ceilDiv (a.var * b.maxN + (ca + a.err) * b.var) scaleFactor
  ⟨re, im, err, min (ceilDiv (a.maxN * b.maxN) scaleFactor) (normUb re im + err + var), var⟩

/-- Soundness of `ComplexBall.mul`. -/
theorem mul_valid {a b : ComplexBall} {f g : ℂ → ℂ} {Iset : Set ℂ} {z₀ : ℂ}
    (ha : a.Valid f Iset z₀) (hb : b.Valid g Iset z₀) :
    (a.mul b).Valid (fun z => f z * g z) Iset z₀ := by
  have hS : (0 : ℤ) < scaleFactor := by norm_num [scaleFactor]
  have hSN : (0 : ℕ) < scaleFactor := by norm_num [scaleFactor]
  have hSR : (0 : ℝ) < scaleFactor := by norm_num [scaleFactor]
  have hca : ‖a.center‖ ≤ (normUb a.re a.im : ℝ) / scaleFactor := by
    rw [center, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_le_normUb _ _) hSR.le
  have hcb : ‖b.center‖ ≤ (normUb b.re b.im : ℝ) / scaleFactor := by
    rw [center, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_le_normUb _ _) hSR.le
  have hfz0 : ‖f z₀‖ ≤ ((normUb a.re a.im + a.err : ℕ) : ℝ) / scaleFactor := by
    have h1 := norm_add_le a.center (f z₀ - a.center); rw [add_sub_cancel] at h1
    push_cast; rw [add_div]; linarith [ha.2.1]
  have hgz0 : ‖g z₀‖ ≤ ((normUb b.re b.im + b.err : ℕ) : ℝ) / scaleFactor := by
    have h1 := norm_add_le b.center (g z₀ - b.center); rw [add_sub_cancel] at h1
    push_cast; rw [add_div]; linarith [hb.2.1]
  have hround : ‖a.center * b.center - (a.mul b).center‖ ≤ 1 / (scaleFactor : ℝ) := by
    let xr := a.re * b.re - a.im * b.im; let yi := a.re * b.im + a.im * b.re
    have hsplit : a.center * b.center - (a.mul b).center =
        (((xr : ℂ) / scaleFactor - roundDiv xr scaleFactor) +
          ((yi : ℂ) / scaleFactor - roundDiv yi scaleFactor) * I) / scaleFactor := by
      apply Complex.ext <;> simp [mul, center, xr, yi, Complex.add_re, Complex.sub_re,
        Complex.mul_re, Complex.add_im, Complex.sub_im, Complex.mul_im] <;> ring
    rw [hsplit, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_round_pair_le hS) hSR.le
  have herr : ‖f z₀ * g z₀ - (a.mul b).center‖ ≤ ((a.mul b).err : ℝ) / scaleFactor := by
    have heq : f z₀ * g z₀ - (a.mul b).center = (f z₀ - a.center) * g z₀ +
        a.center * (g z₀ - b.center) + (a.center * b.center - (a.mul b).center) := by ring
    have htri : ‖f z₀ * g z₀ - (a.mul b).center‖ ≤ ‖f z₀ - a.center‖ * ‖g z₀‖ +
        ‖a.center‖ * ‖g z₀ - b.center‖ + ‖a.center * b.center - (a.mul b).center‖ := by
      rw [heq]; have h1 := norm_add_le ((f z₀ - a.center) * g z₀ + a.center * (g z₀ - b.center))
        (a.center * b.center - (a.mul b).center)
      have h2 := norm_add_le ((f z₀ - a.center) * g z₀) (a.center * (g z₀ - b.center))
      rw [norm_mul, norm_mul] at h2; linarith
    have h1 := mul_le_mul ha.2.1 hgz0 (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul hca hb.2.1 (norm_nonneg _) (by positivity)
    have hceil := div_le_div_of_nonneg_right (le_ceilDiv
      (a.err * (normUb b.re b.im + b.err) + normUb a.re a.im * b.err) hSN) hSR.le
    rw [div_div] at hceil
    have hpow : ((a.err : ℝ) / scaleFactor) *
          (((normUb b.re b.im + b.err : ℕ) : ℝ) / scaleFactor) +
        ((normUb a.re a.im : ℝ) / scaleFactor) * (b.err / scaleFactor) =
        ((a.err * (normUb b.re b.im + b.err) + normUb a.re a.im * b.err : ℕ) : ℝ) /
          (scaleFactor * scaleFactor) := by push_cast; ring
    have hfin : ((a.mul b).err : ℝ) / scaleFactor =
        (ceilDiv (a.err * (normUb b.re b.im + b.err) + normUb a.re a.im * b.err) scaleFactor : ℝ) /
          scaleFactor + 1 / (scaleFactor : ℝ) := by
      simp only [mul, Nat.cast_add, Nat.cast_one, add_div]
    linarith
  have hvar : ∀ z ∈ Iset,
      ‖f z * g z - f z₀ * g z₀‖ ≤ ((a.mul b).var : ℝ) / scaleFactor := fun z hz => by
    have heq : f z * g z - f z₀ * g z₀ = (f z - f z₀) * g z + f z₀ * (g z - g z₀) := by ring
    have htri : ‖f z * g z - f z₀ * g z₀‖ ≤
        ‖f z - f z₀‖ * ‖g z‖ + ‖f z₀‖ * ‖g z - g z₀‖ := by
      rw [heq]; exact (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le (norm_mul _ _).le)
    have h1 := mul_le_mul (ha.2.2.2 z hz) (hb.2.2.1 z hz) (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul hfz0 (hb.2.2.2 z hz) (norm_nonneg _) (by positivity)
    have hceil := div_le_div_of_nonneg_right (le_ceilDiv
      (a.var * b.maxN + (normUb a.re a.im + a.err) * b.var) hSN) hSR.le
    rw [div_div] at hceil
    have hsum : ((a.var : ℝ) / scaleFactor) * (b.maxN / scaleFactor) +
        ((normUb a.re a.im + a.err : ℕ) : ℝ) / scaleFactor * (b.var / scaleFactor) =
        ((a.var * b.maxN + (normUb a.re a.im + a.err) * b.var : ℕ) : ℝ) /
          (scaleFactor * scaleFactor) := by
      push_cast; ring
    dsimp only [mul]; linarith
  refine min_maxN_valid ha.1 herr hvar fun z hz => ?_
  rw [norm_mul]
  have hm := mul_le_mul (ha.2.2.1 z hz) (hb.2.2.1 z hz) (norm_nonneg _) (by positivity)
  have hceil := div_le_div_of_nonneg_right (le_ceilDiv (a.maxN * b.maxN) hSN) hSR.le
  rw [div_div] at hceil
  have hcast : ((a.maxN : ℝ) / scaleFactor) * (b.maxN / scaleFactor) =
      ((a.maxN * b.maxN : ℕ) : ℝ) / (scaleFactor * scaleFactor) := by push_cast; ring
  linarith

/-- Scaled integer lower bound on `‖1 - f z‖` across `Iset`. -/
def invLbZ (a : ComplexBall) : ℤ :=
  max ((normLb ((scaleFactor : ℤ) - a.re) (-a.im) : ℤ) - a.err - a.var)
    ((scaleFactor : ℤ) - a.maxN)

/-- Lower bound on `‖1 - a.center‖ * scaleFactor`. -/
def invC1Lb (a : ComplexBall) : ℕ :=
  normLb ((scaleFactor : ℤ) - a.re) (-a.im)

/-- Midpoint lower bound on `‖1 - f z₀‖ * scaleFactor`. -/
def invLbMid (a : ComplexBall) : ℕ :=
  (max ((a.invC1Lb : ℤ) - a.err) ((scaleFactor : ℤ) - a.maxN)).toNat

/-- Boolean certificate ensuring `1 - f z` stays bounded away from `0` on `Iset`. -/
def invOk (a : ComplexBall) : Bool :=
  0 < a.invLbZ && 0 < a.invC1Lb

/-- Ball enclosure for `z ↦ (1 - f z)⁻¹` when `a.invOk = true`. -/
def invOneSub (a : ComplexBall) : ComplexBall :=
  let re1 : ℤ := (scaleFactor : ℤ) - a.re; let im1 : ℤ := -a.im
  let d2 : ℤ := re1 * re1 + im1 * im1
  let c1Lb : ℕ := a.invC1Lb
  let lbMid : ℕ := a.invLbMid
  let lb : ℕ := a.invLbZ.toNat
  let re := roundDiv ((scaleFactor : ℤ) * scaleFactor * re1) d2
  let im := roundDiv (-(scaleFactor : ℤ) * scaleFactor * im1) d2
  let err := ceilDiv (scaleFactor * scaleFactor * a.err) (lbMid * c1Lb) + 1
  let var := ceilDiv (scaleFactor * scaleFactor * a.var) (lbMid * lb)
  ⟨re, im, err, min (ceilDiv (scaleFactor * scaleFactor) lb) (normUb re im + err + var), var⟩

private lemma invOneSub_lower_bounds {a : ComplexBall} {f : ℂ → ℂ} {Iset : Set ℂ} {z₀ : ℂ}
    (ha : a.Valid f Iset z₀) (hok : a.invOk = true) :
    0 < a.invC1Lb ∧ 0 < a.invLbMid ∧ 0 < a.invLbZ.toNat ∧
      (a.invC1Lb : ℝ) / scaleFactor ≤ ‖1 - a.center‖ ∧
      (a.invLbMid : ℝ) / scaleFactor ≤ ‖1 - f z₀‖ ∧
      ∀ z ∈ Iset, (a.invLbZ.toNat : ℝ) / scaleFactor ≤ ‖1 - f z‖ := by
  have hSR : (0 : ℝ) < scaleFactor := by norm_num [scaleFactor]
  simp only [invOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hlb_pos, hc1_pos⟩ := hok
  let re1 : ℤ := (scaleFactor : ℤ) - a.re; let im1 : ℤ := -a.im
  let lbMidZ : ℤ := max ((a.invC1Lb : ℤ) - a.err) ((scaleFactor : ℤ) - a.maxN)
  have hlb_le_mid : a.invLbZ ≤ lbMidZ := by
    dsimp [invLbZ, lbMidZ, invC1Lb]; exact max_le_max_right _ (by lia)
  have hlbMid_pos : 0 < a.invLbMid := by
    change 0 < lbMidZ.toNat; lia
  have hlb_posN : 0 < a.invLbZ.toNat := by lia
  have h1ca_eq : 1 - a.center = ((re1 : ℂ) + (im1 : ℂ) * I) / scaleFactor := by
    have hSC : (scaleFactor : ℂ) ≠ 0 := by exact_mod_cast hSR.ne'
    simp only [center, re1, im1]; push_cast; field_simp [hSC]; ring
  have hc1_le : (a.invC1Lb : ℝ) / scaleFactor ≤ ‖1 - a.center‖ := by
    rw [h1ca_eq, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (normLb_le_norm re1 im1) hSR.le
  have h1fz0 : (a.invLbMid : ℝ) / scaleFactor ≤ ‖1 - f z₀‖ := by
    rw [show (a.invLbMid : ℝ) = (lbMidZ : ℝ) by
      change (lbMidZ.toNat : ℝ) = (lbMidZ : ℝ); exact_mod_cast Int.toNat_of_nonneg (by lia)]
    have h1 : ((a.invC1Lb : ℝ) - a.err) / scaleFactor ≤ ‖1 - f z₀‖ := by
      have htri := norm_sub_norm_le (1 - a.center) (f z₀ - a.center)
      rw [show (1 - a.center) - (f z₀ - a.center) = 1 - f z₀ by ring] at htri
      linarith [ha.2.1, sub_div (a.invC1Lb : ℝ) a.err scaleFactor]
    have h2 : ((scaleFactor : ℝ) - a.maxN) / scaleFactor ≤ ‖1 - f z₀‖ := by
      have htri := norm_sub_norm_le 1 (f z₀); rw [norm_one] at htri
      have hs := ha.2.2.1 z₀ ha.1; rw [sub_div, div_self hSR.ne']; linarith
    exact (div_le_iff₀ hSR).mpr (by
      push_cast [lbMidZ]; exact max_le ((div_le_iff₀ hSR).mp h1) ((div_le_iff₀ hSR).mp h2))
  have h1fz : ∀ z ∈ Iset, (a.invLbZ.toNat : ℝ) / scaleFactor ≤ ‖1 - f z‖ := fun z hz => by
    rw [show (a.invLbZ.toNat : ℝ) = (a.invLbZ : ℝ) by exact_mod_cast Int.toNat_of_nonneg (by lia)]
    have h1 : ((a.invC1Lb : ℝ) - a.err - a.var) / scaleFactor ≤ ‖1 - f z‖ := by
      have h1' := norm_sub_norm_le (1 - f z₀) (f z - f z₀)
      rw [show (1 - f z₀) - (f z - f z₀) = 1 - f z by ring] at h1'
      have h2' := norm_sub_norm_le (1 - a.center) (f z₀ - a.center)
      rw [show (1 - a.center) - (f z₀ - a.center) = 1 - f z₀ by ring] at h2'
      have hdiv : ((a.invC1Lb : ℝ) - a.err - a.var) / scaleFactor =
          (a.invC1Lb : ℝ) / scaleFactor - a.err / scaleFactor - a.var / scaleFactor := by ring
      linarith [ha.2.1, ha.2.2.2 z hz]
    have h2 : ((scaleFactor : ℝ) - a.maxN) / scaleFactor ≤ ‖1 - f z‖ := by
      have htri := norm_sub_norm_le 1 (f z); rw [norm_one] at htri
      have hs := ha.2.2.1 z hz; rw [sub_div, div_self hSR.ne']; linarith
    exact (div_le_iff₀ hSR).mpr (by
      push_cast [invLbZ, invC1Lb, re1, im1]
      exact max_le ((div_le_iff₀ hSR).mp h1) ((div_le_iff₀ hSR).mp h2))
  exact ⟨hc1_pos, hlbMid_pos, hlb_posN, hc1_le, h1fz0, h1fz⟩

/-- Nonvanishing of `1 - f z` on `Iset` when `a.invOk = true`. -/
theorem one_sub_ne_zero_of_invOk {a : ComplexBall} {f : ℂ → ℂ} {Iset : Set ℂ} {z₀ : ℂ}
    (ha : a.Valid f Iset z₀) (hok : a.invOk = true) {z : ℂ} (hz : z ∈ Iset) :
    1 - f z ≠ 0 := by
  have hSR : (0 : ℝ) < scaleFactor := by norm_num [scaleFactor]
  obtain ⟨_, _, hlb_posN, _, _, h1fz⟩ := invOneSub_lower_bounds ha hok
  have hpos : 0 < ‖1 - f z‖ :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hlb_posN) hSR) (h1fz z hz)
  intro h0
  rw [h0, norm_zero] at hpos
  exact lt_irrefl _ hpos

private lemma inv_norm_le_div {x : ℂ} {k : ℕ} (hk : 0 < k) (hx : 0 < ‖x‖)
    (hle : (k : ℝ) / scaleFactor ≤ ‖x‖) :
    ‖x⁻¹‖ ≤ (scaleFactor : ℝ) / k := by
  have hSR : (0 : ℝ) < scaleFactor := by norm_num [scaleFactor]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [norm_inv, le_div_iff₀ hkR, inv_mul_le_iff₀ hx, mul_comm]
  rw [mul_comm]; exact (div_le_iff₀ hSR).mp hle

/-- Soundness of `ComplexBall.invOneSub`. -/
theorem invOneSub_valid {a : ComplexBall} {f : ℂ → ℂ} {Iset : Set ℂ} {z₀ : ℂ}
    (ha : a.Valid f Iset z₀) (hok : a.invOk = true) :
    a.invOneSub.Valid (fun z => (1 - f z)⁻¹) Iset z₀ := by
  have hSR : (0 : ℝ) < scaleFactor := by norm_num [scaleFactor]
  obtain ⟨hc1_pos, hlbMid_pos, hlb_posN, hc1_le, h1fz0, h1fz⟩ := invOneSub_lower_bounds ha hok
  let re1 : ℤ := (scaleFactor : ℤ) - a.re; let im1 : ℤ := -a.im
  let d2 : ℤ := re1 * re1 + im1 * im1
  have hd2_pos : 0 < d2 := by
    have hsq := normLb_sq_le re1 im1
    have hc1Z : (0 : ℤ) < a.invC1Lb := by exact_mod_cast hc1_pos
    change (a.invC1Lb : ℤ) ^ 2 ≤ d2 at hsq
    nlinarith [sq_pos_of_pos hc1Z]
  have h1ca_eq : 1 - a.center = ((re1 : ℂ) + (im1 : ℂ) * I) / scaleFactor := by
    have hSC : (scaleFactor : ℂ) ≠ 0 := by exact_mod_cast hSR.ne'
    simp only [center, re1, im1]; push_cast; field_simp [hSC]; ring
  have h1fz0_pos : 0 < ‖1 - f z₀‖ :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hlbMid_pos) hSR) h1fz0
  have h1ca_pos : 0 < ‖1 - a.center‖ :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hc1_pos) hSR) hc1_le
  have hinv_eq : (1 - a.center)⁻¹ =
      (((scaleFactor : ℂ) * scaleFactor * re1 / d2) +
        (-(scaleFactor : ℂ) * scaleFactor * im1 / d2) * I) / scaleFactor := by
    have hre1im1 : ((re1 : ℂ) + (im1 : ℂ) * I) * ((re1 : ℂ) - (im1 : ℂ) * I) = (d2 : ℂ) := by
      push_cast [d2]; have hI : I * I = -1 := I_mul_I; linear_combination -(im1 : ℂ) ^ 2 * hI
    have hne : ((re1 : ℂ) + (im1 : ℂ) * I) ≠ 0 := by
      intro h0; rw [h1ca_eq, h0, zero_div, norm_zero] at h1ca_pos; exact lt_irrefl _ h1ca_pos
    have hd2C : (d2 : ℂ) ≠ 0 := by exact_mod_cast hd2_pos.ne'
    rw [h1ca_eq, inv_div]; apply eq_of_sub_eq_zero
    have hdiff : (scaleFactor : ℂ) / ((re1 : ℂ) + (im1 : ℂ) * I) -
        ((scaleFactor : ℂ) * scaleFactor * re1 / d2 +
          (-(scaleFactor : ℂ) * scaleFactor * im1 / d2) * I) / scaleFactor =
        ((scaleFactor : ℂ) *
          (d2 - ((re1 : ℂ) + (im1 : ℂ) * I) * ((re1 : ℂ) - (im1 : ℂ) * I))) /
          (((re1 : ℂ) + (im1 : ℂ) * I) * d2) := by
      field_simp [hne, hd2C, (show (scaleFactor : ℂ) ≠ 0 by exact_mod_cast hSR.ne')]; ring
    rw [hdiff, hre1im1, sub_self, mul_zero, zero_div]
  have hround : ‖(1 - a.center)⁻¹ - a.invOneSub.center‖ ≤ 1 / (scaleFactor : ℝ) := by
    let xr := (scaleFactor : ℤ) * scaleFactor * re1
    let yi := -(scaleFactor : ℤ) * scaleFactor * im1
    have hsplit : (1 - a.center)⁻¹ - a.invOneSub.center =
        (((xr : ℂ) / d2 - roundDiv xr d2) + ((yi : ℂ) / d2 - roundDiv yi d2) * I) /
          scaleFactor := by
      rw [hinv_eq]; simp only [invOneSub, center, xr, yi, re1, im1, d2]; push_cast; ring
    rw [hsplit, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_round_pair_le hd2_pos) hSR.le
  have herr : ‖(1 - f z₀)⁻¹ - a.invOneSub.center‖ ≤ (a.invOneSub.err : ℝ) / scaleFactor := by
    have hne1 : 1 - f z₀ ≠ 0 := fun h => by
      rw [h, norm_zero] at h1fz0_pos; exact lt_irrefl _ h1fz0_pos
    have hne2 : 1 - a.center ≠ 0 := fun h => by
      rw [h, norm_zero] at h1ca_pos; exact lt_irrefl _ h1ca_pos
    have heq : (1 - f z₀)⁻¹ - a.invOneSub.center =
        (f z₀ - a.center) * (1 - f z₀)⁻¹ * (1 - a.center)⁻¹ +
          ((1 - a.center)⁻¹ - a.invOneSub.center) := by field_simp [hne1, hne2]; ring
    have htri : ‖(1 - f z₀)⁻¹ - a.invOneSub.center‖ ≤
        ‖f z₀ - a.center‖ * ‖(1 - f z₀)⁻¹‖ * ‖(1 - a.center)⁻¹‖ +
          ‖(1 - a.center)⁻¹ - a.invOneSub.center‖ := by
      rw [heq]
      have h1 := norm_add_le ((f z₀ - a.center) * (1 - f z₀)⁻¹ * (1 - a.center)⁻¹)
        ((1 - a.center)⁻¹ - a.invOneSub.center)
      rw [norm_mul, norm_mul] at h1; exact h1
    have hinv1 := inv_norm_le_div hlbMid_pos h1fz0_pos h1fz0
    have hinv2 := inv_norm_le_div hc1_pos h1ca_pos hc1_le
    have hprod : ‖f z₀ - a.center‖ * ‖(1 - f z₀)⁻¹‖ * ‖(1 - a.center)⁻¹‖ ≤
        ((scaleFactor * scaleFactor * a.err : ℕ) : ℝ) /
          ((a.invLbMid * a.invC1Lb : ℕ) : ℝ) / scaleFactor := by
      have h1 := mul_le_mul (mul_le_mul ha.2.1 hinv1 (norm_nonneg _) (by positivity)) hinv2
        (norm_nonneg _) (by positivity)
      refine h1.trans_eq ?_; push_cast
      have hlbM : (a.invLbMid : ℝ) ≠ 0 := by positivity
      have hc1R : (a.invC1Lb : ℝ) ≠ 0 := by positivity
      field_simp [hSR.ne', hlbM, hc1R]
    have hceil := div_le_div_of_nonneg_right
      (le_ceilDiv (scaleFactor * scaleFactor * a.err) (Nat.mul_pos hlbMid_pos hc1_pos)) hSR.le
    rw [div_div] at hceil
    have hfin : (a.invOneSub.err : ℝ) / scaleFactor =
        (ceilDiv (scaleFactor * scaleFactor * a.err) (a.invLbMid * a.invC1Lb) : ℝ) / scaleFactor +
          1 / (scaleFactor : ℝ) := by
      simp only [invOneSub, Nat.cast_add, Nat.cast_one, add_div]
    calc ‖(1 - f z₀)⁻¹ - a.invOneSub.center‖
        ≤ ‖f z₀ - a.center‖ * ‖(1 - f z₀)⁻¹‖ * ‖(1 - a.center)⁻¹‖ +
            ‖(1 - a.center)⁻¹ - a.invOneSub.center‖ := htri
      _ ≤ (ceilDiv (scaleFactor * scaleFactor * a.err) (a.invLbMid * a.invC1Lb) : ℝ) /
            scaleFactor + 1 / (scaleFactor : ℝ) :=
          add_le_add (hprod.trans (by simpa [div_div] using hceil)) hround
      _ = (a.invOneSub.err : ℝ) / scaleFactor := hfin.symm
  have hvar : ∀ z ∈ Iset,
      ‖(1 - f z)⁻¹ - (1 - f z₀)⁻¹‖ ≤ (a.invOneSub.var : ℝ) / scaleFactor := by
    intro z hz
    have h1fz_pos : 0 < ‖1 - f z‖ :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast hlb_posN) hSR) (h1fz z hz)
    have hne1 : 1 - f z ≠ 0 := fun h => by
      rw [h, norm_zero] at h1fz_pos; exact lt_irrefl _ h1fz_pos
    have hne2 : 1 - f z₀ ≠ 0 := fun h => by
      rw [h, norm_zero] at h1fz0_pos; exact lt_irrefl _ h1fz0_pos
    have heq : (1 - f z)⁻¹ - (1 - f z₀)⁻¹ = (f z - f z₀) * (1 - f z)⁻¹ * (1 - f z₀)⁻¹ := by
      field_simp [hne1, hne2]; ring
    have hinv1 := inv_norm_le_div hlb_posN h1fz_pos (h1fz z hz)
    have hinv2 := inv_norm_le_div hlbMid_pos h1fz0_pos h1fz0
    have hmul : ‖(1 - f z)⁻¹ - (1 - f z₀)⁻¹‖ ≤
        ((scaleFactor * scaleFactor * a.var : ℕ) : ℝ) /
          ((a.invLbMid * a.invLbZ.toNat : ℕ) : ℝ) / scaleFactor := by
      rw [heq, norm_mul, norm_mul]
      have h1 := mul_le_mul (mul_le_mul (ha.2.2.2 z hz) hinv1 (norm_nonneg _) (by positivity))
        hinv2 (norm_nonneg _) (by positivity)
      refine h1.trans_eq ?_; push_cast
      have hlbM : (a.invLbMid : ℝ) ≠ 0 := by positivity
      have hlbR : (a.invLbZ.toNat : ℝ) ≠ 0 := by positivity
      field_simp [hSR.ne', hlbM, hlbR]
    have hceil := div_le_div_of_nonneg_right
      (le_ceilDiv (scaleFactor * scaleFactor * a.var) (Nat.mul_pos hlbMid_pos hlb_posN)) hSR.le
    rw [div_div] at hceil
    exact hmul.trans (by simpa only [invOneSub, Nat.cast_mul, div_div] using hceil)
  exact min_maxN_valid ha.1 herr hvar fun z hz => by
    have h1fz_pos : 0 < ‖1 - f z‖ :=
      lt_of_lt_of_le (div_pos (by exact_mod_cast hlb_posN) hSR) (h1fz z hz)
    have hinv1 := inv_norm_le_div hlb_posN h1fz_pos (h1fz z hz)
    have hceil := div_le_div_of_nonneg_right
      (le_ceilDiv (scaleFactor * scaleFactor) hlb_posN) hSR.le
    refine hinv1.trans (le_trans (le_of_eq ?_) hceil)
    push_cast
    have hlbR : (a.invLbZ.toNat : ℝ) ≠ 0 := by exact_mod_cast hlb_posN.ne'
    field_simp [hSR.ne', hlbR]

/-- Tighten the maximum norm bound `maxN` of a `ComplexBall`. -/
def tightenMaxN (B : ComplexBall) (m : ℕ) : ComplexBall :=
  ⟨B.re, B.im, B.err, min B.maxN m, B.var⟩

private lemma tightenMaxN_valid {B : ComplexBall} {f : ℂ → ℂ} {Iset : Set ℂ} {z₀ : ℂ} {m : ℕ}
    (hB : B.Valid f Iset z₀) (hm : ∀ z ∈ Iset, ‖f z‖ ≤ (m : ℝ) / scaleFactor) :
    (B.tightenMaxN m).Valid f Iset z₀ := by
  have hSR : (0 : ℝ) < scaleFactor := by norm_num [scaleFactor]
  refine ⟨hB.1, hB.2.1, fun z hz => ?_, hB.2.2.2⟩
  have hmin : ‖f z‖ * scaleFactor ≤ ((min B.maxN m : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    exact le_min ((le_div_iff₀ hSR).mp (hB.2.2.1 z hz)) ((le_div_iff₀ hSR).mp (hm z hz))
  exact (le_div_iff₀ hSR).mpr hmin

/-- Tighten both `maxN` and `var` bounds of a `ComplexBall`. -/
def withBounds (B : ComplexBall) (maxN' var' : ℕ) : ComplexBall :=
  ⟨B.re, B.im, B.err, min B.maxN maxN', min B.var var'⟩

private lemma withBounds_valid {B : ComplexBall} {f : ℂ → ℂ} {Iset : Set ℂ} {z₀ : ℂ}
    {maxN' var' : ℕ} (hB : B.Valid f Iset z₀)
    (hm : ∀ z ∈ Iset, ‖f z‖ ≤ (maxN' : ℝ) / scaleFactor)
    (hv : ∀ z ∈ Iset, ‖f z - f z₀‖ ≤ (var' : ℝ) / scaleFactor) :
    (B.withBounds maxN' var').Valid f Iset z₀ := by
  have hSR : (0 : ℝ) < scaleFactor := by norm_num [scaleFactor]
  refine ⟨hB.1, hB.2.1, fun z hz => ?_, fun z hz => ?_⟩
  · have hmin : ‖f z‖ * scaleFactor ≤ ((min B.maxN maxN' : ℕ) : ℝ) := by
      rw [Nat.cast_min]
      exact le_min ((le_div_iff₀ hSR).mp (hB.2.2.1 z hz)) ((le_div_iff₀ hSR).mp (hm z hz))
    exact (le_div_iff₀ hSR).mpr hmin
  · have hmin : ‖f z - f z₀‖ * scaleFactor ≤ ((min B.var var' : ℕ) : ℝ) := by
      rw [Nat.cast_min]
      exact le_min ((le_div_iff₀ hSR).mp (hB.2.2.2 z hz)) ((le_div_iff₀ hSR).mp (hv z hz))
    exact (le_div_iff₀ hSR).mpr hmin

/-- Ball enclosure for `z ↦ f z / (1 - f z)` when `a.invOk = true`. -/
def divOneSub (a : ComplexBall) : ComplexBall :=
  let inv := a.invOneSub
  (inv.sub (const (scaleFactor : ℤ) 0)).tightenMaxN (ceilDiv (a.maxN * inv.maxN) scaleFactor)

/-- Soundness of `ComplexBall.divOneSub`. -/
theorem divOneSub_valid {a : ComplexBall} {f : ℂ → ℂ} {Iset : Set ℂ} {z₀ : ℂ}
    (ha : a.Valid f Iset z₀) (hok : a.invOk = true) :
    a.divOneSub.Valid (fun z => f z / (1 - f z)) Iset z₀ := by
  have hSR : (0 : ℝ) < scaleFactor := by norm_num [scaleFactor]
  have hSN : (0 : ℕ) < scaleFactor := by norm_num [scaleFactor]
  have hinv := a.invOneSub_valid ha hok
  have hsub := sub_valid hinv (const_valid (scaleFactor : ℤ) 0 ha.1)
  have hcongr : (a.invOneSub.sub (const (scaleFactor : ℤ) 0)).Valid
      (fun z => f z / (1 - f z)) Iset z₀ := by
    refine hsub.congr fun z hz => ?_
    have h1f : 1 - f z ≠ 0 := one_sub_ne_zero_of_invOk ha hok hz
    simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_natCast,
      div_self (by exact_mod_cast hSR.ne' : (scaleFactor : ℂ) ≠ 0)]
    field_simp [h1f]; ring
  refine tightenMaxN_valid hcongr fun z hz => ?_
  rw [show f z / (1 - f z) = f z * (1 - f z)⁻¹ from div_eq_mul_inv _ _, norm_mul]
  have hm := mul_le_mul (ha.2.2.1 z hz) (hinv.2.2.1 z hz) (norm_nonneg _) (by positivity)
  have hceil := div_le_div_of_nonneg_right (le_ceilDiv (a.maxN * a.invOneSub.maxN) hSN) hSR.le
  rw [div_div] at hceil
  linarith [show ((a.maxN : ℝ) / scaleFactor) * (a.invOneSub.maxN / scaleFactor) =
    ((a.maxN * a.invOneSub.maxN : ℕ) : ℝ) / (scaleFactor * scaleFactor) by push_cast; ring]

end ComplexBall

/-- Ball enclosure step for `z ↦ z ^ m` with tightened norm and variation bounds on
`‖z‖ ≤ 17 / 25`. -/
def stepPow (m : ℕ) (zBall prev : ComplexBall) (dz : ℕ) : ComplexBall :=
  (prev.mul zBall).withBounds (ceilDiv (17 ^ m * scaleFactor) (25 ^ m))
    (ceilDiv (m * 17 ^ (m - 1) * dz) (25 ^ (m - 1)))

private lemma pow_sub_pow_norm_le {r : ℝ} (hr0 : 0 ≤ r) {z z₀ : ℂ} (hz : ‖z‖ ≤ r)
    (hz₀ : ‖z₀‖ ≤ r) : ∀ m : ℕ, ‖z ^ m - z₀ ^ m‖ ≤ (m : ℝ) * r ^ (m - 1) * ‖z - z₀‖
  | 0 => by simp
  | m + 1 => by
    have hid : z ^ (m + 1) - z₀ ^ (m + 1) = z * (z ^ m - z₀ ^ m) + (z - z₀) * z₀ ^ m := by ring
    have ih := pow_sub_pow_norm_le hr0 hz hz₀ m
    have htri : ‖z ^ (m + 1) - z₀ ^ (m + 1)‖ ≤
        ‖z‖ * ‖z ^ m - z₀ ^ m‖ + ‖z - z₀‖ * ‖z₀‖ ^ m := by
      rw [hid]; exact (norm_add_le _ _).trans (add_le_add (by rw [norm_mul])
        (by rw [norm_mul, norm_pow]))
    have h1 := mul_le_mul hz ih (norm_nonneg _) hr0
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz₀ m)
      (norm_nonneg (z - z₀))
    rcases m with _ | m
    · simp only [zero_add, Nat.cast_zero, zero_mul, pow_zero] at h1 h2 htri
      simp only [zero_add, pow_one, Nat.cast_one, Nat.sub_self, pow_zero, one_mul]
      linarith
    · calc ‖z ^ (m + 2) - z₀ ^ (m + 2)‖
          ≤ r * ((m + 1 : ℕ) * r ^ m * ‖z - z₀‖) + ‖z - z₀‖ * r ^ (m + 1) := by
            simpa [Nat.add_sub_cancel] using htri.trans (add_le_add h1 h2)
        _ = ((m + 2 : ℕ) : ℝ) * r ^ (m + 1) * ‖z - z₀‖ := by push_cast; rw [pow_succ']; ring

/-- Soundness of `stepPow`. -/
theorem stepPow_valid {m : ℕ} {zBall prev : ComplexBall} {dz : ℕ}
    {Iset : Set ℂ} {z₀ : ℂ} (hI : ∀ z ∈ Iset, ‖z‖ ≤ (17 / 25 : ℝ))
    (hvar : ∀ z ∈ Iset, ‖z - z₀‖ ≤ (dz : ℝ) / scaleFactor)
    (hzB : zBall.Valid id Iset z₀) (hp : prev.Valid (fun z => z ^ m) Iset z₀) :
    (stepPow (m + 1) zBall prev dz).Valid (fun z => z ^ (m + 1)) Iset z₀ := by
  have hSR : (0 : ℝ) < scaleFactor := by norm_num [scaleFactor]
  have hprod := ComplexBall.mul_valid hp hzB
  have heq : (fun z : ℂ => z ^ m * id z) = fun z => z ^ (m + 1) :=
    funext fun z => (pow_succ z m).symm
  rw [heq] at hprod
  refine ComplexBall.withBounds_valid hprod (fun z hz => ?_) (fun z hz => ?_)
  · have hpow : ‖z ^ (m + 1)‖ ≤ (17 / 25 : ℝ) ^ (m + 1) := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hI z hz) _
    have hceil := div_le_div_of_nonneg_right
      (le_ceilDiv (17 ^ (m + 1) * scaleFactor) (pow_pos (by decide : 0 < 25) (m + 1))) hSR.le
    refine hpow.trans (le_trans (le_of_eq ?_) hceil)
    rw [div_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
      mul_div_right_comm, mul_div_cancel_right₀ _ hSR.ne']
  · have hpow := (pow_sub_pow_norm_le (by norm_num) (hI z hz) (hI z₀ hprod.1) (m + 1)).trans
      (mul_le_mul_of_nonneg_left (hvar z hz) (by positivity))
    have hceil := div_le_div_of_nonneg_right
      (le_ceilDiv ((m + 1) * 17 ^ m * dz) (pow_pos (by decide : 0 < 25) m)) hSR.le
    refine hpow.trans (le_trans (le_of_eq ?_) hceil)
    simp only [Nat.add_sub_cancel]
    rw [div_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_ofNat]
    ring

end Papers.arxiv_2312_05081
