module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indrajyoti Gaine, Swadesh Pal, Poulami
   Chatterjee, Malay Banerjee, "Structural sensitivity of chaotic dynamics in Hastings-Powell's
   model", arXiv:2307.09128, https://arxiv.org/abs/2307.09128. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2307.09128/README.md.
-/

public import Papers.arxiv_2307_09128.Bifurcations
public import Papers.arxiv_2307_09128.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Papers.arxiv_2307_09128.Responses

/-!
# Closed Interval Arithmetic and Smooth Branch Derivative Certificates

This module provides closed integer-scaled rational interval arithmetic (`RInt`), `Real.exp_bound`
Taylor enclosures (`expBoundU`, `expNegInt`), computable evaluators for Holling type II and Ivlev
functional responses (`evalHolling`, `evalIvlev`), and the derivative chain evaluator `evalChain`
bridged to `branchP₂`, `branchP₁`, `branchP₀`, `branchDelta`, and `deriv (branchDelta ...)` via
`branch_eq_evalChainR`.

## Main declarations

- `Papers.«arxiv-2307.09128».RInt`, `RInt.rat`, `RInt.span`, `RInt.subBox`, `RInt.add`, `RInt.neg`,
  `RInt.sub`, `RInt.mul`, `RInt.inv`, `RInt.div`, `RInt.pow`
- `Papers.«arxiv-2307.09128».ChainOut`, `ChainR`, `evalHolling`, `evalHollingOk`,
  `evalHolling_sound`, `evalIvlev`, `evalIvlevOk`, `evalIvlev_sound`, `evalChain`, `evalChainOk`,
  `evalChainR`, `evalChain_sound`, `branch_eq_evalChainR`

## Source correspondence

- Supporting computational and differential calculus infrastructure for Section 5
  (`Arxiv_submission.tex`, `\label{NumRes}`, lines 279-375).

## Formalization notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2307_09128

/-! ### 1. Integer-Scaled Interval Arithmetic and `Real.exp_bound` Taylor Certificates -/

/-- Fixed-point denominator scale `10^8` for `RInt`. -/
abbrev scaleM : ℤ := 100000000
/-- Fixed-point denominator scale `10^12` for Taylor exponential enclosures. -/
abbrev scaleT : ℤ := 1000000000000

private lemma scaleM_pos : (0 : ℝ) < (scaleM : ℝ) := by norm_num
private lemma scaleT_pos : (0 : ℝ) < (scaleT : ℝ) := by norm_num

/-- Closed integer-scaled rational interval `[lo / scaleM, hi / scaleM]`. -/
structure RInt where
  /-- Scaled lower endpoint. -/
  lo : ℤ
  /-- Scaled upper endpoint. -/
  hi : ℤ

/-- Membership of a real number `x` in the closed interval `I`. -/
def RInt.mem (I : RInt) (x : ℝ) : Prop :=
  (I.lo : ℝ) / (scaleM : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (scaleM : ℝ)

/-- Rigorous enclosure of the rational number `a / b`. -/
@[expose] def RInt.rat (a b : ℤ) : RInt :=
  ⟨a * scaleM / b, if a * scaleM % b = 0 then a * scaleM / b else a * scaleM / b + 1⟩

lemma RInt.rat_mem {a b : ℤ} (hb : 0 < b) : (RInt.rat a b).mem ((a : ℝ) / b) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  dsimp only [RInt.rat]; refine ⟨?_, ?_⟩
  · have h : ((a * scaleM / b : ℤ) : ℝ) * b ≤ a * scaleM := by
      exact_mod_cast Int.ediv_mul_le _ hb.ne'
    exact (div_le_div_iff₀ scaleM_pos hbR).mpr (by linarith)
  · split_ifs with hmod
    · have h : ((a * scaleM / b : ℤ) : ℝ) * b = a * scaleM := by
        exact_mod_cast Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hmod)
      exact (div_le_div_iff₀ hbR scaleM_pos).mpr (by linarith)
    · have h : (a : ℝ) * scaleM ≤ ((a * scaleM / b + 1 : ℤ) : ℝ) * b := by
        exact_mod_cast (Int.lt_ediv_add_one_mul_self _ hb).le
      exact (div_le_div_iff₀ hbR scaleM_pos).mpr (by linarith)

/-- Rigorous enclosure of `[a₁ / b₁, a₂ / b₂]`. -/
@[expose] def RInt.span (a₁ b₁ a₂ b₂ : ℤ) : RInt :=
  ⟨(RInt.rat a₁ b₁).lo, (RInt.rat a₂ b₂).hi⟩

lemma RInt.span_mem {a₁ b₁ a₂ b₂ : ℤ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) {x : ℝ}
    (hx : (a₁ : ℝ) / b₁ ≤ x ∧ x ≤ (a₂ : ℝ) / b₂) : (RInt.span a₁ b₁ a₂ b₂).mem x :=
  ⟨(RInt.rat_mem hb₁).1.trans hx.1, hx.2.trans (RInt.rat_mem hb₂).2⟩

/-- Decidable interval containment check `A ⊆ B`. -/
@[expose] def RInt.subBox (A B : RInt) : Bool := decide (B.lo ≤ A.lo ∧ A.hi ≤ B.hi)

lemma RInt.subBox_mem {A B : RInt} {x : ℝ} (h : A.subBox B = true) (hx : A.mem x) :
    B.mem x := by
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast h1) scaleM_pos.le).trans hx.1,
    hx.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast h2) scaleM_pos.le)⟩

lemma RInt.rat_lt {I : RInt} {x : ℝ} {a b : ℤ} (hb : 0 < b) (hx : I.mem x)
    (hlt : a * scaleM < I.lo * b) : (a : ℝ) / b < x :=
  ((div_lt_div_iff₀ (by exact_mod_cast hb) scaleM_pos).mpr (by exact_mod_cast hlt)).trans_le hx.1

lemma RInt.lt_rat {I : RInt} {x : ℝ} {a b : ℤ} (hb : 0 < b) (hx : I.mem x)
    (hlt : I.hi * b < a * scaleM) : x < (a : ℝ) / b :=
  hx.2.trans_lt ((div_lt_div_iff₀ scaleM_pos (by exact_mod_cast hb)).mpr (by exact_mod_cast hlt))

lemma RInt.zero_lt {I : RInt} {x : ℝ} (h : 0 < I.lo) (hx : I.mem x) : 0 < x :=
  (div_pos (by exact_mod_cast h) scaleM_pos).trans_le hx.1

lemma RInt.lt_zero {I : RInt} {x : ℝ} (h : I.hi < 0) (hx : I.mem x) : x < 0 :=
  hx.2.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast h) scaleM_pos)

/-- Interval addition. -/
@[expose] def RInt.add (A B : RInt) : RInt := ⟨A.lo + B.lo, A.hi + B.hi⟩
/-- Interval negation. -/
@[expose] def RInt.neg (A : RInt) : RInt := ⟨-A.hi, -A.lo⟩
/-- Interval subtraction. -/
@[expose] def RInt.sub (A B : RInt) : RInt := ⟨A.lo - B.hi, A.hi - B.lo⟩

lemma RInt.add_mem {A B : RInt} {x y : ℝ} (hx : A.mem x) (hy : B.mem y) :
    (A.add B).mem (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp only [RInt.add, Int.cast_add, add_div] <;>
    linarith [hx.1, hx.2, hy.1, hy.2]

lemma RInt.neg_mem {A : RInt} {x : ℝ} (hx : A.mem x) : A.neg.mem (-x) := by
  refine ⟨?_, ?_⟩ <;> simp only [RInt.neg, Int.cast_neg, neg_div] <;> linarith [hx.1, hx.2]

lemma RInt.sub_mem {A B : RInt} {x y : ℝ} (hx : A.mem x) (hy : B.mem y) :
    (A.sub B).mem (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp only [RInt.sub, Int.cast_sub, sub_div] <;>
    linarith [hx.1, hx.2, hy.1, hy.2]

/-- Interval multiplication. -/
@[expose] def RInt.mul (A B : RInt) : RInt :=
  let p₁ := A.lo * B.lo; let p₂ := A.lo * B.hi
  let p₃ := A.hi * B.lo; let p₄ := A.hi * B.hi
  ⟨min (min p₁ p₂) (min p₃ p₄) / scaleM, max (max p₁ p₂) (max p₃ p₄) / scaleM + 1⟩

private lemma mul_mem_min_max {u v t w : ℝ} (hu : u ≤ t) (hv : t ≤ v) :
    min (u * w) (v * w) ≤ t * w ∧ t * w ≤ max (u * w) (v * w) := by
  rcases le_total 0 w with hw | hw
  · exact ⟨min_le_of_left_le (by nlinarith), le_max_of_le_right (by nlinarith)⟩
  · exact ⟨min_le_of_right_le (by nlinarith), le_max_of_le_left (by nlinarith)⟩

lemma RInt.mul_mem {A B : RInt} {x y : ℝ} (hx : A.mem x) (hy : B.mem y) :
    (A.mul B).mem (x * y) := by
  have hM := scaleM_pos
  have hx' : (A.lo : ℝ) ≤ x * scaleM ∧ x * scaleM ≤ (A.hi : ℝ) :=
    ⟨(div_le_iff₀ hM).mp hx.1, (le_div_iff₀ hM).mp hx.2⟩
  have hy' : (B.lo : ℝ) ≤ y * scaleM ∧ y * scaleM ≤ (B.hi : ℝ) :=
    ⟨(div_le_iff₀ hM).mp hy.1, (le_div_iff₀ hM).mp hy.2⟩
  have h1 := mul_mem_min_max (w := y * scaleM) hx'.1 hx'.2
  have h2 := mul_mem_min_max (w := (A.lo : ℝ)) hy'.1 hy'.2
  have h3 := mul_mem_min_max (w := (A.hi : ℝ)) hy'.1 hy'.2
  simp_rw [mul_comm _ (A.lo : ℝ)] at h2
  simp_rw [mul_comm _ (A.hi : ℝ)] at h3
  set mZ := min (min (A.lo * B.lo) (A.lo * B.hi)) (min (A.hi * B.lo) (A.hi * B.hi))
  set MZ := max (max (A.lo * B.lo) (A.lo * B.hi)) (max (A.hi * B.lo) (A.hi * B.hi))
  have hmR : (mZ : ℝ) ≤ x * y * ((scaleM : ℝ) * scaleM) := by
    have hm1 : (mZ : ℝ) ≤ min ((A.lo : ℝ) * (y * scaleM)) ((A.hi : ℝ) * (y * scaleM)) := by
      dsimp [mZ]; push_cast; exact le_min (min_le_of_left_le h2.1) (min_le_of_right_le h3.1)
    have hxy : (x * scaleM) * (y * scaleM) = x * y * (scaleM * scaleM) := by ring
    linarith [hm1.trans h1.1]
  have hMR : x * y * ((scaleM : ℝ) * scaleM) ≤ (MZ : ℝ) := by
    have hM1 : max ((A.lo : ℝ) * (y * scaleM)) ((A.hi : ℝ) * (y * scaleM)) ≤ (MZ : ℝ) := by
      dsimp [MZ]; push_cast; exact max_le (le_max_of_le_left h2.2) (le_max_of_le_right h3.2)
    have hxy : (x * scaleM) * (y * scaleM) = x * y * (scaleM * scaleM) := by ring
    linarith [h1.2.trans hM1]
  have hdiv_lo : ((mZ / scaleM : ℤ) : ℝ) * scaleM ≤ (mZ : ℝ) := by
    exact_mod_cast Int.ediv_mul_le _ (by decide)
  have hdiv_hi : (MZ : ℝ) ≤ ((MZ / scaleM + 1 : ℤ) : ℝ) * scaleM := by
    exact_mod_cast (Int.lt_ediv_add_one_mul_self MZ (by decide)).le
  dsimp only [RInt.mul]; refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hM]; nlinarith [hdiv_lo.trans hmR]
  · rw [le_div_iff₀ hM]; nlinarith [hMR.trans hdiv_hi]

/-- Interval reciprocal for strictly positive intervals. -/
@[expose] def RInt.inv (A : RInt) : RInt :=
  ⟨scaleM * scaleM / A.hi, scaleM * scaleM / A.lo + 1⟩

lemma RInt.inv_mem {A : RInt} {x : ℝ} (hpos : 0 < A.lo) (hx : A.mem x) :
    A.inv.mem x⁻¹ := by
  have hM := scaleM_pos
  have hlo : (0 : ℝ) < A.lo := by exact_mod_cast hpos
  have hax : (A.lo : ℝ) ≤ x * scaleM ∧ x * scaleM ≤ (A.hi : ℝ) :=
    ⟨(div_le_iff₀ hM).mp hx.1, (le_div_iff₀ hM).mp hx.2⟩
  have hxpos : 0 < x := by nlinarith
  have hhi_pos : 0 < A.hi := by exact_mod_cast (by linarith : (0 : ℝ) < A.hi)
  have hdiv_lo : ((scaleM * scaleM / A.hi : ℤ) : ℝ) * A.hi ≤ (scaleM : ℝ) * scaleM := by
    exact_mod_cast Int.ediv_mul_le (scaleM * scaleM) hhi_pos.ne'
  have hdiv_hi : (scaleM : ℝ) * scaleM ≤ ((scaleM * scaleM / A.lo + 1 : ℤ) : ℝ) * A.lo := by
    exact_mod_cast (Int.lt_ediv_add_one_mul_self (scaleM * scaleM) hpos).le
  have hlo_nn : (0 : ℝ) ≤ ((scaleM * scaleM / A.hi : ℤ) : ℝ) := by
    exact_mod_cast Int.ediv_nonneg (by decide) hhi_pos.le
  have hhi_nn : (0 : ℝ) ≤ ((scaleM * scaleM / A.lo + 1 : ℤ) : ℝ) := by
    exact_mod_cast Int.add_nonneg (Int.ediv_nonneg (by decide) hpos.le) zero_le_one
  dsimp only [RInt.inv]; refine ⟨?_, ?_⟩
  · rw [inv_eq_one_div, div_le_div_iff₀ hM hxpos, one_mul]
    nlinarith [(mul_le_mul_of_nonneg_left hax.2 hlo_nn).trans hdiv_lo]
  · rw [inv_eq_one_div, div_le_div_iff₀ hxpos hM, one_mul]
    nlinarith [hdiv_hi.trans (mul_le_mul_of_nonneg_left hax.1 hhi_nn)]

/-- Interval division `A / B`. -/
@[expose] def RInt.div (A B : RInt) : RInt := A.mul B.inv

lemma RInt.div_mem {A B : RInt} {x y : ℝ} (hpos : 0 < B.lo) (hx : A.mem x)
    (hy : B.mem y) : (A.div B).mem (x / y) := by
  rw [div_eq_mul_inv]; exact RInt.mul_mem hx (RInt.inv_mem hpos hy)

/-- Interval integer power `A ^ m`. -/
@[expose] def RInt.pow (A : RInt) : ℕ → RInt
  | 0 => RInt.rat 1 1
  | m + 1 => (A.pow m).mul A

lemma RInt.pow_mem {A : RInt} {x : ℝ} (hx : A.mem x) (m : ℕ) :
    (A.pow m).mem (x ^ m) := by
  induction m with
  | zero => simpa [RInt.pow] using RInt.rat_mem (a := 1) (b := 1) one_pos
  | succ m ih => rw [pow_succ]; exact RInt.mul_mem ih hx

/-- Iterative Taylor partial sum and remainder state for `exp (K / (m * scaleM))`. -/
@[expose] def taylorStep (K mM : ℤ) : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (scaleT, scaleT, 0, 0)
  | n + 1 =>
    let (tLo, tHi, sLo, sHi) := taylorStep K mM n
    let den : ℤ := (n + 1 : ℤ) * mM
    (tLo * K / den, tHi * K / den + 1, sLo + tLo, sHi + tHi)

private lemma taylorStep_spec {K : ℤ} {m : ℕ} (hK : 0 ≤ K) (hm : 0 < m) (n : ℕ) :
    let u : ℝ := (K : ℝ) / ((m : ℝ) * scaleM)
    let res := taylorStep K ((m : ℤ) * scaleM) n
    (res.1 : ℝ) ≤ (scaleT : ℝ) * u ^ n / (n.factorial : ℝ) ∧
      (scaleT : ℝ) * u ^ n / (n.factorial : ℝ) ≤ (res.2.1 : ℝ) ∧
      (res.2.2.1 : ℝ) ≤ (scaleT : ℝ) * ∑ j ∈ Finset.range n, u ^ j / (j.factorial : ℝ) ∧
      (scaleT : ℝ) * ∑ j ∈ Finset.range n, u ^ j / (j.factorial : ℝ) ≤ (res.2.2.2 : ℝ) := by
  induction n with
  | zero => simp [taylorStep]
  | succ n ih =>
    rcases ih with ⟨htLo, htHi, hsLo, hsHi⟩
    dsimp only [taylorStep]
    set u : ℝ := (K : ℝ) / ((m : ℝ) * scaleM)
    set den : ℤ := (n + 1 : ℤ) * ((m : ℤ) * scaleM)
    have hdenZ : 0 < den := mul_pos (by positivity) (mul_pos (by exact_mod_cast hm) (by decide))
    have hdenR : (0 : ℝ) < den := by exact_mod_cast hdenZ
    have hKR : (0 : ℝ) ≤ K := by exact_mod_cast hK
    have hrec : ((scaleT : ℝ) * u ^ n / (n.factorial : ℝ)) * (K : ℝ) / (den : ℝ) =
        (scaleT : ℝ) * u ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hf0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [pow_succ, Nat.factorial_succ]; dsimp [u, den]; push_cast
      field_simp [hm0, hf0, scaleM_pos.ne']
    have hlo1 : (((taylorStep K ((m : ℤ) * scaleM) n).1 * K / den : ℤ) : ℝ) * den ≤
        ((taylorStep K ((m : ℤ) * scaleM) n).1 : ℝ) * K := by
      exact_mod_cast Int.ediv_mul_le _ hdenZ.ne'
    have hhi2 : ((taylorStep K ((m : ℤ) * scaleM) n).2.1 : ℝ) * K ≤
        (((taylorStep K ((m : ℤ) * scaleM) n).2.1 * K / den + 1 : ℤ) : ℝ) * den := by
      exact_mod_cast (Int.lt_ediv_add_one_mul_self _ hdenZ).le
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hrec, le_div_iff₀ hdenR]; exact hlo1.trans (mul_le_mul_of_nonneg_right htLo hKR)
    · rw [← hrec, div_le_iff₀ hdenR]; exact (mul_le_mul_of_nonneg_right htHi hKR).trans hhi2
    · rw [Finset.sum_range_succ, mul_add, ← mul_div_assoc]; push_cast; exact add_le_add hsLo htLo
    · rw [Finset.sum_range_succ, mul_add, ← mul_div_assoc]; push_cast; exact add_le_add hsHi htHi

/-- Rigorous `RInt` enclosure for `exp (K / (m * scaleM))` via degree-`n` Taylor series. -/
@[expose] def expBoundU (K : ℤ) (m n : ℕ) : RInt :=
  let (_, tHi, sLo, sHi) := taylorStep K ((m : ℤ) * scaleM) n
  let err := tHi * (n + 1 : ℤ) / n + 1
  ⟨(sLo - err) * scaleM / scaleT, (sHi + err) * scaleM / scaleT + 1⟩

private lemma expBoundU_mem {K : ℤ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hK0 : 0 ≤ K)
    (hKm : K ≤ (m : ℤ) * scaleM) :
    (expBoundU K m n).mem (Real.exp ((K : ℝ) / ((m : ℝ) * scaleM))) := by
  set u : ℝ := (K : ℝ) / ((m : ℝ) * scaleM)
  have hu0 : 0 ≤ u := div_nonneg (by exact_mod_cast hK0) (by positivity)
  have hu1 : u ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hKm)
  have hbd := Real.exp_bound (x := u) (by rw [abs_of_nonneg hu0]; exact hu1) hn
  rw [abs_of_nonneg hu0] at hbd
  obtain ⟨_, htHi, hsLo, hsHi⟩ := taylorStep_spec hK0 hm n
  set res := taylorStep K ((m : ℤ) * scaleM) n
  change (res.2.2.1 : ℝ) ≤ (scaleT : ℝ) * ∑ j ∈ Finset.range n, u ^ j / (j.factorial : ℝ) at hsLo
  change (scaleT : ℝ) * ∑ j ∈ Finset.range n, u ^ j / (j.factorial : ℝ) ≤ (res.2.2.2 : ℝ) at hsHi
  set err : ℤ := res.2.1 * (n + 1 : ℤ) / n + 1
  have herr_Z : (res.2.1 : ℝ) * (n + 1 : ℝ) ≤ (err : ℝ) * n := by
    exact_mod_cast (Int.lt_ediv_add_one_mul_self (res.2.1 * (n + 1 : ℤ))
      (by exact_mod_cast hn)).le
  have herr_R : (scaleT : ℝ) * (u ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n))) ≤ err := by
    have h1 : (scaleT : ℝ) * (u ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n))) =
        ((scaleT : ℝ) * u ^ n / (n.factorial : ℝ)) * (n + 1 : ℝ) / n := by
      rw [Nat.succ_eq_add_one]; push_cast; ring
    rw [h1, div_le_iff₀ (by exact_mod_cast hn)]
    exact (mul_le_mul_of_nonneg_right htHi (by positivity)).trans herr_Z
  obtain ⟨hlow, hhigh⟩ := abs_sub_le_iff.mp hbd
  have hlow' := mul_le_mul_of_nonneg_left hlow scaleT_pos.le
  have hhigh' := mul_le_mul_of_nonneg_left hhigh scaleT_pos.le
  rw [mul_sub] at hlow' hhigh'
  have hT_lo : ((res.2.2.1 - err : ℤ) : ℝ) ≤ (scaleT : ℝ) * Real.exp u := by
    push_cast; linarith [hsLo, herr_R, hhigh']
  have hT_hi : (scaleT : ℝ) * Real.exp u ≤ ((res.2.2.2 + err : ℤ) : ℝ) := by
    push_cast; linarith [hsHi, herr_R, hlow']
  have hdiv_lo : (((res.2.2.1 - err) * scaleM / scaleT : ℤ) : ℝ) * scaleT ≤
      ((res.2.2.1 - err : ℤ) : ℝ) * scaleM := by exact_mod_cast Int.ediv_mul_le _ (by decide)
  have hdiv_hi : ((res.2.2.2 + err : ℤ) : ℝ) * scaleM ≤
      (((res.2.2.2 + err) * scaleM / scaleT + 1 : ℤ) : ℝ) * scaleT := by
    exact_mod_cast (Int.lt_ediv_add_one_mul_self _ (by decide)).le
  change (((res.2.2.1 - err) * scaleM / scaleT : ℤ) : ℝ) / scaleM ≤ Real.exp u ∧
    Real.exp u ≤ (((res.2.2.2 + err) * scaleM / scaleT + 1 : ℤ) : ℝ) / scaleM
  refine ⟨?_, ?_⟩
  · refine (div_le_iff₀ scaleM_pos).mpr (le_of_mul_le_mul_left ?_ scaleT_pos)
    simpa only [mul_comm _ (scaleT : ℝ), mul_assoc] using
      hdiv_lo.trans (mul_le_mul_of_nonneg_right hT_lo scaleM_pos.le)
  · refine (le_div_iff₀ scaleM_pos).mpr (le_of_mul_le_mul_left ?_ scaleT_pos)
    simpa only [mul_comm _ (scaleT : ℝ), mul_assoc] using
      (mul_le_mul_of_nonneg_right hT_hi scaleM_pos.le).trans hdiv_hi

/-- Rigorous `RInt` enclosure for `exp (-x)` over nonnegative intervals `I`. -/
@[expose] def expNegInt (I : RInt) (m n : ℕ) : RInt :=
  ⟨((expBoundU I.hi m n).inv.pow m).lo, ((expBoundU I.lo m n).inv.pow m).hi⟩

private lemma expNegInt_mem {I : RInt} {m n : ℕ} {x : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hx : I.mem x) (h0 : 0 ≤ I.lo) (hm1 : I.hi ≤ (m : ℤ) * scaleM)
    (hposHi : 0 < (expBoundU I.hi m n).lo) (hposLo : 0 < (expBoundU I.lo m n).lo) :
    (expNegInt I m n).mem (Real.exp (-x)) := by
  have hle : I.lo ≤ I.hi := by
    exact_mod_cast (div_le_div_iff_of_pos_right scaleM_pos).mp (hx.1.trans hx.2)
  have h1 := RInt.pow_mem (RInt.inv_mem hposHi (expBoundU_mem hm hn (h0.trans hle) hm1)) m
  have h2 := RInt.pow_mem (RInt.inv_mem hposLo (expBoundU_mem hm hn h0 (hle.trans hm1))) m
  have heq : ∀ K : ℤ, (Real.exp ((K : ℝ) / ((m : ℝ) * scaleM)))⁻¹ ^ m =
      Real.exp (-((K : ℝ) / scaleM)) := fun K ↦ by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'; field_simp [hm0]
  rw [heq] at h1 h2
  exact ⟨h1.1.trans (Real.exp_le_exp.mpr (neg_le_neg hx.2)),
    (Real.exp_le_exp.mpr (neg_le_neg hx.1)).trans h2.2⟩

/-! ### 2. Computable Branch & Derivative Evaluator and Calculus Bridge -/

/-- Interval enclosure bundle for the smooth interior branch and its derivative quantities. -/
structure ChainOut where
  /-- Prey equilibrium density `y`. -/
  y : RInt
  /-- Top-predator mortality `d₂`. -/
  d₂ : RInt
  /-- Top-predator equilibrium density `z`. -/
  z : RInt
  /-- Jacobian `(1, 1)` entry `a₁₁`. -/
  a₁₁ : RInt
  /-- Characteristic polynomial quadratic coefficient `P₂`. -/
  P₂ : RInt
  /-- Characteristic polynomial linear coefficient `P₁`. -/
  P₁ : RInt
  /-- Characteristic polynomial constant coefficient `P₀`. -/
  P₀ : RInt
  /-- Liu Hopf discriminant `Δ = P₁ P₂ - P₀`. -/
  Δ : RInt
  /-- Derivative `dΔ/dx`. -/
  Δ' : RInt

/-- Real-valued bundle corresponding to `ChainOut`. -/
structure ChainR where
  /-- Prey equilibrium density `y`. -/
  y : ℝ
  /-- Top-predator mortality `d₂`. -/
  d₂ : ℝ
  /-- Top-predator equilibrium density `z`. -/
  z : ℝ
  /-- Jacobian `(1, 1)` entry `a₁₁`. -/
  a₁₁ : ℝ
  /-- Characteristic polynomial quadratic coefficient `P₂`. -/
  P₂ : ℝ
  /-- Characteristic polynomial linear coefficient `P₁`. -/
  P₁ : ℝ
  /-- Characteristic polynomial constant coefficient `P₀`. -/
  P₀ : ℝ
  /-- Liu Hopf discriminant `Δ = P₁ P₂ - P₀`. -/
  Δ : ℝ
  /-- Derivative `dΔ/dx`. -/
  Δ' : ℝ

/-- Interval enclosure for Holling type II value, derivative, and second derivative. -/
@[expose] def evalHolling (aN aD bN bD : ℤ) (u : RInt) : RInt × RInt × RInt :=
  let den := (RInt.rat 1 1).add ((RInt.rat bN bD).mul u)
  let den2 := den.mul den
  (((RInt.rat aN aD).mul u).div den, (RInt.rat aN aD).div den2,
   (RInt.rat (-2 * aN * bN) (aD * bD)).div (den2.mul den))

/-- Positivity check for `evalHolling` denominators. -/
@[expose] def evalHollingOk (bN bD : ℤ) (u : RInt) : Bool :=
  let den := (RInt.rat 1 1).add ((RInt.rat bN bD).mul u)
  let den2 := den.mul den
  decide (0 < den.lo ∧ 0 < den2.lo ∧ 0 < (den2.mul den).lo)

lemma evalHolling_sound {aN aD bN bD : ℤ} (haD : 0 < aD) (hbN : 0 < bN) (hbD : 0 < bD)
    {I : RInt} {u : ℝ} (hu0 : 0 ≤ u) (huI : I.mem u) (hok : evalHollingOk bN bD I = true) :
    let a : ℝ := (aN : ℝ) / aD; let b : ℝ := (bN : ℝ) / bD
    let out := evalHolling aN aD bN bD I
    out.1.mem (hollingII a b u) ∧ out.2.1.mem (deriv (hollingII a b) u) ∧
      out.2.2.mem (deriv (deriv (hollingII a b)) u) := by
  intro a b; obtain ⟨hden, hden2, hden3⟩ := of_decide_eq_true hok
  have hbR : 0 < b := div_pos (by exact_mod_cast hbN) (by exact_mod_cast hbD)
  have haI := RInt.rat_mem (a := aN) haD
  have hdenI := RInt.add_mem (by simpa using RInt.rat_mem (a := 1) (b := 1) one_pos)
    (RInt.mul_mem (RInt.rat_mem (a := bN) hbD) huI)
  have hden2I := RInt.mul_mem hdenI hdenI
  dsimp only [evalHolling]; refine ⟨?_, ?_, ?_⟩
  · rw [hollingII_def]; exact RInt.div_mem hden (RInt.mul_mem haI huI) hdenI
  · rw [deriv_hollingII hbR hu0, sq]; exact RInt.div_mem hden2 haI hden2I
  · rw [second_deriv_hollingII_nonneg hbR hu0,
      show (1 + b * u) ^ 3 = (1 + b * u) * (1 + b * u) * (1 + b * u) by ring]
    have hnumI : (RInt.rat (-2 * aN * bN) (aD * bD)).mem (-2 * a * b) := by
      convert RInt.rat_mem (a := -2 * aN * bN) (mul_pos haD hbD) using 1
      push_cast [a, b]; ring
    exact RInt.div_mem hden3 hnumI (RInt.mul_mem hden2I hdenI)

/-- Interval enclosure for Ivlev value, derivative, and second derivative. -/
@[expose] def evalIvlev (aN aD bN bD : ℤ) (m n : ℕ) (u : RInt) : RInt × RInt × RInt :=
  let bu := (RInt.rat bN bD).mul u
  let e := expNegInt bu m n
  ((RInt.rat aN aD).mul ((RInt.rat 1 1).sub e),
   (RInt.rat (aN * bN) (aD * bD)).mul e,
   (RInt.rat (-aN * bN * bN) (aD * bD * bD)).mul e)

/-- Domain and Taylor bound side-condition check for `evalIvlev`. -/
@[expose] def evalIvlevOk (bN bD : ℤ) (m n : ℕ) (u : RInt) : Bool :=
  let bu := (RInt.rat bN bD).mul u
  decide (0 < m ∧ 0 < n ∧ 0 ≤ bu.lo ∧ bu.hi ≤ (m : ℤ) * scaleM ∧
    0 < (expBoundU bu.hi m n).lo ∧ 0 < (expBoundU bu.lo m n).lo)

lemma evalIvlev_sound {aN aD bN bD : ℤ} (haD : 0 < aD) (hbD : 0 < bD)
    {m n : ℕ} {I : RInt} {u : ℝ} (huI : I.mem u) (hok : evalIvlevOk bN bD m n I = true) :
    let a : ℝ := (aN : ℝ) / aD; let b : ℝ := (bN : ℝ) / bD
    let out := evalIvlev aN aD bN bD m n I
    out.1.mem (ivlev a b u) ∧ out.2.1.mem (deriv (ivlev a b) u) ∧
      out.2.2.mem (deriv (deriv (ivlev a b)) u) := by
  intro a b; obtain ⟨hm, hn, h0, hm1, hposHi, hposLo⟩ := of_decide_eq_true hok
  have hbuI := RInt.mul_mem (RInt.rat_mem (a := bN) hbD) huI
  have heI : (expNegInt ((RInt.rat bN bD).mul I) m n).mem (Real.exp (-b * u)) := by
    rw [show -b * u = -(b * u) by ring]; exact expNegInt_mem hm hn hbuI h0 hm1 hposHi hposLo
  dsimp only [evalIvlev]; refine ⟨?_, ?_, ?_⟩
  · rw [ivlev_def]
    exact RInt.mul_mem (RInt.rat_mem (a := aN) haD)
      (RInt.sub_mem (by simpa using RInt.rat_mem (a := 1) (b := 1) one_pos) heI)
  · rw [deriv_ivlev]
    have hab : (RInt.rat (aN * bN) (aD * bD)).mem (a * b) := by
      convert RInt.rat_mem (a := aN * bN) (mul_pos haD hbD) using 1; push_cast [a, b]; ring
    simpa [mul_assoc] using RInt.mul_mem hab heI
  · rw [second_deriv_ivlev]
    have hab2 : (RInt.rat (-aN * bN * bN) (aD * bD * bD)).mem (-a * b ^ 2) := by
      convert RInt.rat_mem (a := -aN * bN * bN) (mul_pos (mul_pos haD hbD) hbD) using 1
      push_cast [a, b]; ring
    simpa [mul_assoc] using RInt.mul_mem hab2 heI

/-- Interval enclosure for the smooth branch quantities and `dΔ/dx`. -/
@[expose] def evalChain (f₁t : RInt × RInt × RInt) (f₂t : RInt × RInt × RInt)
    (d1N d1D : ℤ) (x : RInt) : ChainOut :=
  let (f₁, f₁', f₁'') := f₁t; let (d₂, f₂', f₂'') := f₂t
  let one := RInt.rat 1 1; let two := RInt.rat 2 1; let d1I := RInt.rat d1N d1D
  let y := (x.mul (one.sub x)).div f₁
  let yp := (((one.sub (two.mul x)).mul f₁).sub ((x.mul (one.sub x)).mul f₁')).div (f₁.mul f₁)
  let d₂' := f₂'.mul yp; let f1d1 := f₁.sub d1I
  let z := (y.mul f1d1).div d₂
  let zp :=
    (((yp.mul f1d1).add (y.mul f₁')).mul d₂ |>.sub ((y.mul f1d1).mul d₂')).div (d₂.mul d₂)
  let a₁₁ := (one.sub (two.mul x)).sub (y.mul f₁')
  let a₁₁' := ((RInt.rat (-2) 1).sub (yp.mul f₁')).sub (y.mul f₁'')
  let a₂₂ := f1d1.sub (z.mul f₂')
  let a₂₂' := (f₁'.sub (zp.mul f₂')).sub ((z.mul f₂'').mul yp)
  let b₁ := (y.mul f₁).mul f₁'
  let b₁' := (((yp.mul f₁).mul f₁').add (y.mul (f₁'.mul f₁'))).add ((y.mul f₁).mul f₁'')
  let b₂ := (d₂.mul z).mul f₂'
  let b₂' := (((d₂'.mul z).mul f₂').add ((d₂.mul zp).mul f₂')).add (((d₂.mul z).mul f₂'').mul yp)
  let P₂ := (a₁₁.add a₂₂).neg; let P₂' := (a₁₁'.add a₂₂').neg
  let P₁ := ((a₁₁.mul a₂₂).add b₁).add b₂
  let P₁' := (((a₁₁'.mul a₂₂).add (a₁₁.mul a₂₂')).add b₁').add b₂'
  let P₀ := b₂.neg.mul a₁₁; let P₀' := ((b₂'.mul a₁₁).add (b₂.mul a₁₁')).neg
  ⟨y, d₂, z, a₁₁, P₂, P₁, P₀, (P₁.mul P₂).sub P₀, ((P₁'.mul P₂).add (P₁.mul P₂')).sub P₀'⟩

/-- Positivity check for `evalChain` denominators. -/
@[expose] def evalChainOk (f₁t f₂t : RInt × RInt × RInt) : Bool :=
  decide (0 < f₁t.1.lo ∧ 0 < (f₁t.1.mul f₁t.1).lo ∧ 0 < f₂t.1.lo ∧ 0 < (f₂t.1.mul f₂t.1).lo)

/-- Exact real-valued chain formula corresponding to `evalChain`. -/
@[expose] noncomputable def evalChainR (f₁₀ f₁₁ f₁₂ f₂₀ f₂₁ f₂₂ d₁ x : ℝ) : ChainR :=
  let y := x * (1 - x) / f₁₀
  let yp := ((1 - 2 * x) * f₁₀ - x * (1 - x) * f₁₁) / (f₁₀ * f₁₀)
  let d₂ := f₂₀; let d₂' := f₂₁ * yp; let f1d1 := f₁₀ - d₁
  let z := y * f1d1 / d₂
  let zp := ((yp * f1d1 + y * f₁₁) * d₂ - y * f1d1 * d₂') / (d₂ * d₂)
  let a₁₁ := 1 - 2 * x - y * f₁₁; let a₁₁' := -2 - yp * f₁₁ - y * f₁₂
  let a₂₂ := f1d1 - z * f₂₁; let a₂₂' := f₁₁ - zp * f₂₁ - z * f₂₂ * yp
  let b₁ := y * f₁₀ * f₁₁; let b₁' := yp * f₁₀ * f₁₁ + y * (f₁₁ * f₁₁) + y * f₁₀ * f₁₂
  let b₂ := d₂ * z * f₂₁; let b₂' := d₂' * z * f₂₁ + d₂ * zp * f₂₁ + d₂ * z * f₂₂ * yp
  let P₂ := -(a₁₁ + a₂₂); let P₂' := -(a₁₁' + a₂₂')
  let P₁ := a₁₁ * a₂₂ + b₁ + b₂; let P₁' := a₁₁' * a₂₂ + a₁₁ * a₂₂' + b₁' + b₂'
  let P₀ := -b₂ * a₁₁; let P₀' := -(b₂' * a₁₁ + b₂ * a₁₁')
  ⟨y, d₂, z, a₁₁, P₂, P₁, P₀, P₁ * P₂ - P₀, P₁' * P₂ + P₁ * P₂' - P₀'⟩

lemma evalChain_sound {f₁t f₂t : RInt × RInt × RInt}
    {d1N d1D : ℤ} (hd1D : 0 < d1D) {Ix : RInt} {x f₁₀ f₁₁ f₁₂ f₂₀ f₂₁ f₂₂ : ℝ}
    (hx : Ix.mem x) (hf10 : f₁t.1.mem f₁₀) (hf11 : f₁t.2.1.mem f₁₁) (hf12 : f₁t.2.2.mem f₁₂)
    (hf20 : f₂t.1.mem f₂₀) (hf21 : f₂t.2.1.mem f₂₁) (hf22 : f₂t.2.2.mem f₂₂)
    (hok : evalChainOk f₁t f₂t = true) :
    let out := evalChain f₁t f₂t d1N d1D Ix
    let val := evalChainR f₁₀ f₁₁ f₁₂ f₂₀ f₂₁ f₂₂ ((d1N : ℝ) / d1D) x
    out.d₂.mem val.d₂ ∧ out.z.mem val.z ∧ out.a₁₁.mem val.a₁₁ ∧ out.P₂.mem val.P₂ ∧
      out.P₁.mem val.P₁ ∧ out.P₀.mem val.P₀ ∧ out.Δ.mem val.Δ ∧ out.Δ'.mem val.Δ' := by
  obtain ⟨hf1p, hf1sqp, hd2p, hd2sqp⟩ := of_decide_eq_true hok
  have h1 : (RInt.rat 1 1).mem (1 : ℝ) := by simpa using RInt.rat_mem (a := 1) (b := 1) one_pos
  have h2 : (RInt.rat 2 1).mem (2 : ℝ) := by simpa using RInt.rat_mem (a := 2) (b := 1) one_pos
  have hn2 : (RInt.rat (-2) 1).mem (-2 : ℝ) := by
    simpa using RInt.rat_mem (a := -2) (b := 1) one_pos
  have h1x := RInt.sub_mem h1 hx; have hx1x := RInt.mul_mem hx h1x
  have h12x := RInt.sub_mem h1 (RInt.mul_mem h2 hx)
  have hy := RInt.div_mem hf1p hx1x hf10
  have hyp := RInt.div_mem hf1sqp (RInt.sub_mem (RInt.mul_mem h12x hf10) (RInt.mul_mem hx1x hf11))
    (RInt.mul_mem hf10 hf10)
  have hd2' := RInt.mul_mem hf21 hyp
  have hf1d1 := RInt.sub_mem hf10 (RInt.rat_mem (a := d1N) hd1D)
  have hz := RInt.div_mem hd2p (RInt.mul_mem hy hf1d1) hf20
  have hzp := RInt.div_mem hd2sqp
    (RInt.sub_mem (RInt.mul_mem (RInt.add_mem (RInt.mul_mem hyp hf1d1) (RInt.mul_mem hy hf11)) hf20)
      (RInt.mul_mem (RInt.mul_mem hy hf1d1) hd2')) (RInt.mul_mem hf20 hf20)
  have ha11 := RInt.sub_mem h12x (RInt.mul_mem hy hf11)
  have ha11' := RInt.sub_mem (RInt.sub_mem hn2 (RInt.mul_mem hyp hf11)) (RInt.mul_mem hy hf12)
  have ha22 := RInt.sub_mem hf1d1 (RInt.mul_mem hz hf21)
  have ha22' := RInt.sub_mem (RInt.sub_mem hf11 (RInt.mul_mem hzp hf21))
    (RInt.mul_mem (RInt.mul_mem hz hf22) hyp)
  have hb1 := RInt.mul_mem (RInt.mul_mem hy hf10) hf11
  have hb1' := RInt.add_mem (RInt.add_mem (RInt.mul_mem (RInt.mul_mem hyp hf10) hf11)
    (RInt.mul_mem hy (RInt.mul_mem hf11 hf11))) (RInt.mul_mem (RInt.mul_mem hy hf10) hf12)
  have hb2 := RInt.mul_mem (RInt.mul_mem hf20 hz) hf21
  have hb2' := RInt.add_mem (RInt.add_mem (RInt.mul_mem (RInt.mul_mem hd2' hz) hf21)
    (RInt.mul_mem (RInt.mul_mem hf20 hzp) hf21))
    (RInt.mul_mem (RInt.mul_mem (RInt.mul_mem hf20 hz) hf22) hyp)
  have hP2 := RInt.neg_mem (RInt.add_mem ha11 ha22)
  have hP2' := RInt.neg_mem (RInt.add_mem ha11' ha22')
  have hP1 := RInt.add_mem (RInt.add_mem (RInt.mul_mem ha11 ha22) hb1) hb2
  have hP1' := RInt.add_mem (RInt.add_mem
    (RInt.add_mem (RInt.mul_mem ha11' ha22) (RInt.mul_mem ha11 ha22')) hb1') hb2'
  have hP0 := RInt.mul_mem (RInt.neg_mem hb2) ha11
  have hP0' := RInt.neg_mem (RInt.add_mem (RInt.mul_mem hb2' ha11) (RInt.mul_mem hb2 ha11'))
  exact ⟨hf20, hz, ha11, hP2, hP1, hP0, RInt.sub_mem (RInt.mul_mem hP1 hP2) hP0,
    RInt.sub_mem (RInt.add_mem (RInt.mul_mem hP1' hP2) (RInt.mul_mem hP1 hP2')) hP0'⟩

lemma branch_eq_evalChainR {f₁ f₂ : ℝ → ℝ} {f₁Inf f₂Inf : ℝ}
    (hf₁ : FunctionalResponseHyp f₁ f₁Inf) (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) (_hp₂ : PerCapitaHyp f₂)
    {d₁ x : ℝ} (hx : x ∈ Ioo 0 1) :
    let y := branchY f₁ x
    let val := evalChainR (f₁ x) (deriv f₁ x) (deriv (deriv f₁) x)
      (f₂ y) (deriv f₂ y) (deriv (deriv f₂) y) d₁ x
    y = val.y ∧ branchD2 f₁ f₂ x = val.d₂ ∧ branchZ f₁ f₂ d₁ x = val.z ∧
      1 - 2 * x - y * deriv f₁ x = val.a₁₁ ∧ branchP₂ f₁ f₂ d₁ x = val.P₂ ∧
      branchP₁ f₁ f₂ d₁ x = val.P₁ ∧ branchP₀ f₁ f₂ d₁ x = val.P₀ ∧
      branchDelta f₁ f₂ d₁ x = val.Δ ∧ HasDerivAt (branchDelta f₁ f₂ d₁) val.Δ' x := by
  have hy_pos := branchY_pos hp₁ hx.1.le hx.2; have hf1_pos := hf₁.pos_of_pos hx.1
  have hd2_pos := branchD2_pos hp₁ hf₂ hx.1.le hx.2
  have hy_eq : branchY f₁ x = x * (1 - x) / f₁ x := by
    rw [branchY_def, perCapita_of_ne_zero f₁ hx.1.ne']; field_simp [hx.1.ne', hf1_pos.ne']
  have hz_eq : branchZ f₁ f₂ d₁ x = branchY f₁ x * (f₁ x - d₁) / branchD2 f₁ f₂ x := by
    rw [branchZ_def, branchD2_def, perCapita_of_ne_zero f₂ hy_pos.ne']
    field_simp [hy_pos.ne', (hf₂.pos_of_pos hy_pos).ne']
  have hy_ev : branchY f₁ =ᶠ[𝓝 x] fun t ↦ t * (1 - t) / f₁ t := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    rw [branchY_def, perCapita_of_ne_zero f₁ ht.1.ne']
    field_simp [ht.1.ne', (hf₁.pos_of_pos ht.1).ne']
  have hnum_y : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * x) x :=
    ((hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))).congr_deriv
      (by simp; ring)
  have hf1d := (hf₁.differentiableAt hx.1.le).hasDerivAt
  have hf1'd := (hf₁.deriv_differentiableAt hx.1.le).hasDerivAt
  have hy_deriv : HasDerivAt (branchY f₁)
      (((1 - 2 * x) * f₁ x - x * (1 - x) * deriv f₁ x) / (f₁ x * f₁ x)) x :=
    ((hnum_y.div hf1d hf1_pos.ne').congr_of_eventuallyEq hy_ev).congr_deriv (by rw [sq])
  have hd2_deriv : HasDerivAt (branchD2 f₁ f₂)
      (deriv f₂ (branchY f₁ x) *
        (((1 - 2 * x) * f₁ x - x * (1 - x) * deriv f₁ x) / (f₁ x * f₁ x))) x := by
    rw [funext (branchD2_def f₁ f₂)]
    exact (hf₂.differentiableAt hy_pos.le).hasDerivAt.comp x hy_deriv
  have hz_ev : branchZ f₁ f₂ d₁ =ᶠ[𝓝 x]
      fun t ↦ branchY f₁ t * (f₁ t - d₁) / branchD2 f₁ f₂ t := by
    filter_upwards [hy_deriv.continuousAt.eventually (Ioi_mem_nhds hy_pos),
      Ioo_mem_nhds hx.1 hx.2] with t hyt ht
    rw [branchZ_def, branchD2_def, perCapita_of_ne_zero f₂ hyt.ne']
    field_simp [hyt.ne', (branchD2_pos hp₁ hf₂ ht.1.le ht.2).ne']
  have hz_deriv := ((hy_deriv.mul (hf1d.sub (hasDerivAt_const x d₁))).div hd2_deriv
    hd2_pos.ne').congr_of_eventuallyEq hz_ev
  have hf2'd := (hf₂.deriv_differentiableAt hy_pos.le).hasDerivAt.comp x hy_deriv
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv (by simp)
  let yR := x * (1 - x) / f₁ x
  let yp := ((1 - 2 * x) * f₁ x - x * (1 - x) * deriv f₁ x) / (f₁ x * f₁ x)
  let d₂ := f₂ (branchY f₁ x); let d₂' := deriv f₂ (branchY f₁ x) * yp; let f1d1 := f₁ x - d₁
  let z := yR * f1d1 / d₂
  let zp := ((yp * f1d1 + yR * deriv f₁ x) * d₂ - yR * f1d1 * d₂') / (d₂ * d₂)
  let a₁₁ := 1 - 2 * x - yR * deriv f₁ x
  let a₁₁' := -2 - yp * deriv f₁ x - yR * deriv (deriv f₁) x
  let a₂₂ := f1d1 - z * deriv f₂ (branchY f₁ x)
  let a₂₂' := deriv f₁ x - zp * deriv f₂ (branchY f₁ x) -
    z * deriv (deriv f₂) (branchY f₁ x) * yp
  let b₁ := yR * f₁ x * deriv f₁ x
  let b₁' := yp * f₁ x * deriv f₁ x + yR * (deriv f₁ x * deriv f₁ x) +
    yR * f₁ x * deriv (deriv f₁) x
  let b₂ := d₂ * z * deriv f₂ (branchY f₁ x)
  let b₂' := d₂' * z * deriv f₂ (branchY f₁ x) + d₂ * zp * deriv f₂ (branchY f₁ x) +
    d₂ * z * deriv (deriv f₂) (branchY f₁ x) * yp
  let P₂ := -(a₁₁ + a₂₂); let P₂' := -(a₁₁' + a₂₂')
  let P₁ := a₁₁ * a₂₂ + b₁ + b₂; let P₁' := a₁₁' * a₂₂ + a₁₁ * a₂₂' + b₁' + b₂'
  let P₀ := -b₂ * a₁₁; let P₀' := -(b₂' * a₁₁ + b₂ * a₁₁')
  have hd2_eq : branchD2 f₁ f₂ x = d₂ := branchD2_def f₁ f₂ x
  have hz_eq' : branchZ f₁ f₂ d₁ x = z := by rw [hz_eq, hy_eq, hd2_eq]
  have ha11_eq : 1 - 2 * x - branchY f₁ x * deriv f₁ x = a₁₁ := by rw [hy_eq]
  have ha22_eq : f₁ x - d₁ - branchZ f₁ f₂ d₁ x * deriv f₂ (branchY f₁ x) = a₂₂ := by
    rw [hz_eq']
  have hb2_eq : branchD2 f₁ f₂ x * branchZ f₁ f₂ d₁ x * deriv f₂ (branchY f₁ x) = b₂ := by
    rw [hd2_eq, hz_eq']
  have hz_deriv' : HasDerivAt (branchZ f₁ f₂ d₁) zp x := by
    refine hz_deriv.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply]
    dsimp only [zp, d₂', f1d1, yR]
    rw [hy_eq, hd2_eq, sub_zero, sq]
  have ha11_d : HasDerivAt (fun t ↦ 1 - 2 * t - branchY f₁ t * deriv f₁ t) a₁₁' x :=
    (hlin.sub (hy_deriv.mul hf1'd)).congr_deriv (by rw [hy_eq]; dsimp only [a₁₁']; ring)
  have ha22_d :
      HasDerivAt (fun t ↦ f₁ t - d₁ - branchZ f₁ f₂ d₁ t * deriv f₂ (branchY f₁ t)) a₂₂' x := by
    refine ((hf1d.sub (hasDerivAt_const x d₁)).sub (hz_deriv'.mul hf2'd)).congr_deriv ?_
    simp only [Function.comp_apply, sub_zero]
    rw [hz_eq']; dsimp only [a₂₂']; ring
  have hb1_d : HasDerivAt (fun t ↦ branchY f₁ t * f₁ t * deriv f₁ t) b₁' x := by
    refine ((hy_deriv.mul hf1d).mul hf1'd).congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [hy_eq]; dsimp only [b₁']; ring
  have hb2_d :
      HasDerivAt (fun t ↦ branchD2 f₁ f₂ t * branchZ f₁ f₂ d₁ t * deriv f₂ (branchY f₁ t))
        b₂' x := by
    refine ((hd2_deriv.mul hz_deriv').mul hf2'd).congr_deriv ?_
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [hd2_eq, hz_eq']; dsimp only [b₂']; ring
  have hyR : yR = branchY f₁ x := hy_eq.symm
  have hzR : z = branchZ f₁ f₂ d₁ x := hz_eq'.symm
  have hP2_eq : branchP₂ f₁ f₂ d₁ x = P₂ := by
    simp only [branchP₂_apply, interiorP₂_apply]
    dsimp only [P₂, a₁₁, a₂₂, f1d1]
    rw [hyR, hzR]
    ring
  have hP1_eq : branchP₁ f₁ f₂ d₁ x = P₁ := by
    simp only [branchP₁_apply, interiorP₁_apply]
    dsimp only [P₁, a₁₁, a₂₂, b₁, b₂, f1d1]
    rw [hyR, hzR, hd2_eq]
  have hP0_eq : branchP₀ f₁ f₂ d₁ x = P₀ := by
    simp only [branchP₀_apply, interiorP₀_apply]
    dsimp only [P₀, b₂, a₁₁]
    rw [hyR, hzR, hd2_eq]
    ring
  have hP2_d : HasDerivAt (branchP₂ f₁ f₂ d₁) P₂' x :=
    (ha11_d.add ha22_d).neg.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simp only [branchP₂_apply, interiorP₂_apply, Pi.neg_apply, Pi.add_apply]; ring)
  have hP1_d : HasDerivAt (branchP₁ f₁ f₂ d₁) P₁' x :=
    (((ha11_d.mul ha22_d).add hb1_d).add hb2_d).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
      by simp only [branchP₁_apply, interiorP₁_apply, Pi.add_apply, Pi.mul_apply])
    |>.congr_deriv (by rw [ha11_eq, ha22_eq])
  have hP0_d : HasDerivAt (branchP₀ f₁ f₂ d₁) P₀' x :=
    (hb2_d.neg.mul ha11_d).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simp only [branchP₀_apply, interiorP₀_apply, Pi.neg_apply, Pi.mul_apply]; ring)
    |>.congr_deriv (by simp only [Pi.neg_apply, hb2_eq, ha11_eq]; dsimp only [P₀']; ring)
  have hΔ_d : HasDerivAt (branchDelta f₁ f₂ d₁) (P₁' * P₂ + P₁ * P₂' - P₀') x :=
    ((hP1_d.mul hP2_d).sub hP0_d).congr_of_eventuallyEq
      (Eventually.of_forall (branchDelta_apply f₁ f₂ d₁))
    |>.congr_deriv (by rw [hP1_eq, hP2_eq])
  refine ⟨hy_eq, hd2_eq, hz_eq', ha11_eq, hP2_eq, hP1_eq, hP0_eq,
    by rw [branchDelta_apply, hP1_eq, hP2_eq, hP0_eq]; rfl, hΔ_d⟩

end Papers.arxiv_2307_09128
