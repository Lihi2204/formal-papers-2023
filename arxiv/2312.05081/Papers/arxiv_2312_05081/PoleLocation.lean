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

public import Papers.arxiv_2312_05081.RoucheCertification

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.NormalFamilies

/-!
# Dominant Pole Location, Simplicity, and Derivative Bounds

This module isolates the unique real dominant pole `ρ ∈ (rhoLow, rhoHigh)` (to 30 decimal places,
`ρ ≈ 0.627901008918480937291046192611...`) of the Arndt-Carlitz generating functions inside
`Metric.ball (0 : ℂ) radiusR` (`radiusR = 17 / 25 = 0.68`) from Helmut Prodinger,
*"Arndt-Carlitz compositions"* (`arXiv:2312.05081v1`, Section 4).

Using certified 1D rational-scaled interval arithmetic (`S = 10^40`, `K = 105` series terms plus
explicit geometric tail bounds) and the Intermediate Value Theorem, we prove existence of `ρ`,
combine it with the Rouché zero count from `RoucheCertification` to prove uniqueness and
simplicity (`analyticOrderNatAt denomC ρ = 1`, `deriv denomC ρ ≠ 0`), enclose `deriv denomR ρ` in
`[-18.931495507, -18.931495504]` via Cauchy second-derivative bounds and centered finite
differences, and enclose the numerators `num1R ρ`, `numOddR ρ`, and `numTotalR ρ` to 12 decimal
places.

## Main declarations

- `Papers.arxiv_2312_05081.rhoLow`, `Papers.arxiv_2312_05081.rhoHigh`,
  `Papers.arxiv_2312_05081.rho`: certified dominant pole `ρ ∈ Ioo rhoLow rhoHigh`.
- `Papers.arxiv_2312_05081.denomR_rho`, `Papers.arxiv_2312_05081.denomC_rho`,
  `Papers.arxiv_2312_05081.analyticOrderNatAt_denomC_rho`,
  `Papers.arxiv_2312_05081.deriv_denomC_rho_ne_zero`,
  `Papers.arxiv_2312_05081.rho_unique_ball`: uniqueness and simplicity on
  `Metric.ball 0 radiusR`.
- `Papers.arxiv_2312_05081.deriv_denomR_rho_mem`, `Papers.arxiv_2312_05081.num1R_rho_mem`,
  `Papers.arxiv_2312_05081.numOddR_rho_mem`, `Papers.arxiv_2312_05081.numTotalR_rho_mem`:
  certified derivative and numerator enclosures.
- `Papers.arxiv_2312_05081.paperRho`, `Papers.arxiv_2312_05081.denomR_paperRho_neg`,
  `Papers.arxiv_2312_05081.num1R_paperRho_pos`: exact evaluation bounds at the value
  `0.62790101012637517122` printed in Section 4 of `arXiv:2312.05081v1`.

## Source correspondence

- Section 4 (dominant pole `ρ ≈ 0.62790100891848...` of `F(z, 1)` and odd/total generating
  functions): `rho`, `rho_mem_Ioo`, `rho_unique_ball`, `deriv_denomR_rho_mem`, `num1R_rho_mem`,
  `numOddR_rho_mem`, `numTotalR_rho_mem`, `paperRho`.

## Formalization Notes

1. In Section 4 of `arXiv:2312.05081v1`, the prose writes *"The numerator of $F(z,1)$ has its
   closest zero to the origin at $\rho = .62790101012637517122$"* instead of *"denominator"*;
   in fact `denomR rho = 0` (`denomR_rho`), whereas `0 < num1R rho` (`num1R_rho_pos`) and
   `0 < num1R paperRho` (`num1R_paperRho_pos`).
2. Finite-series truncation in Section 4 produces `paperRho = 0.62790101012637517122`, which
   slightly overshoots the true root `ρ ∈ (rhoLow, rhoHigh)` (`rho_mem_Ioo`), so
   `denomR paperRho < 0` (`denomR_paperRho_neg`).
-/

@[expose] public section

namespace Papers.arxiv_2312_05081

open Complex Metric Set Filter Topology

/-! ### Certified dominant pole bounds -/

/-- Certified lower bound `627901008918480937291046192611 / 10 ^ 30` for the dominant pole `ρ`. -/
noncomputable def rhoLow : ℝ := 627901008918480937291046192611 / 10 ^ 30

/-- Definitional unfolding of `rhoLow`. -/
theorem rhoLow_def : rhoLow = 627901008918480937291046192611 / 10 ^ 30 := rfl

/-- Certified upper bound `627901008918480937291046192612 / 10 ^ 30` for the dominant pole `ρ`. -/
noncomputable def rhoHigh : ℝ := 627901008918480937291046192612 / 10 ^ 30

/-- Definitional unfolding of `rhoHigh`. -/
theorem rhoHigh_def : rhoHigh = 627901008918480937291046192612 / 10 ^ 30 := rfl

/-- Decimal approximation `0.62790101012637517122` printed in Section 4 of
`arXiv:2312.05081v1`. -/
noncomputable def paperRho : ℝ := 62790101012637517122 / 10 ^ 20

/-- Definitional unfolding of `paperRho`. -/
theorem paperRho_def : paperRho = 62790101012637517122 / 10 ^ 20 := rfl

/-! ### 1D scaled interval arithmetic (`S = 10^40`, `K = 105`) -/

private def scale1D : ℤ := 10 ^ 40

private noncomputable def scale1DR : ℝ := (10 : ℝ) ^ 40

private lemma scale1DR_pos : (0 : ℝ) < scale1DR := by rw [scale1DR]; positivity

private lemma scale1D_cast : (scale1D : ℝ) = scale1DR := by
  rw [scale1D, scale1DR]; norm_num

private structure RInt where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

private def RInt.Mem (I : RInt) (x : ℝ) : Prop :=
  (I.lo : ℝ) / scale1DR ≤ x ∧ x ≤ (I.hi : ℝ) / scale1DR

private def rAdd (a b : RInt) : RInt := ⟨a.lo + b.lo, a.hi + b.hi⟩

private def rSub (a b : RInt) : RInt := ⟨a.lo - b.hi, a.hi - b.lo⟩

private lemma rAdd_mem {a b : RInt} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (rAdd a b).Mem (x + y) := by
  refine ⟨?_, ?_⟩
  · dsimp only [rAdd]; push_cast; rw [add_div]; linarith [hx.1, hy.1]
  · dsimp only [rAdd]; push_cast; rw [add_div]; linarith [hx.2, hy.2]

private lemma rSub_mem {a b : RInt} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (rSub a b).Mem (x - y) := by
  refine ⟨?_, ?_⟩
  · dsimp only [rSub]; push_cast; rw [sub_div]; linarith [hx.1, hy.2]
  · dsimp only [rSub]; push_cast; rw [sub_div]; linarith [hx.2, hy.1]

private def scaleN : ℕ := 10000000000000000000000000000000000000000

private def scaleNPred : ℕ := 9999999999999999999999999999999999999999

private lemma scaleN_pos : 0 < scaleN := by decide

private lemma scaleN_cast : (scaleN : ℝ) = scale1DR := by
  rw [scaleN, scale1DR]; norm_num

private structure NInt where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

private def NInt.toRInt (a : NInt) : RInt := ⟨Int.ofNat a.lo, Int.ofNat a.hi⟩

private def NInt.Mem (I : NInt) (x : ℝ) : Prop :=
  (I.lo : ℝ) / scale1DR ≤ x ∧ x ≤ (I.hi : ℝ) / scale1DR

private lemma toRInt_mem {a : NInt} {x : ℝ} : a.toRInt.Mem x ↔ a.Mem x := by
  simp [NInt.toRInt, NInt.Mem, RInt.Mem]

private def nAdd (a b : NInt) : NInt := ⟨Nat.add a.lo b.lo, Nat.add a.hi b.hi⟩

private def nSubOne (a : NInt) : NInt := ⟨Nat.sub scaleN a.hi, Nat.sub scaleN a.lo⟩

private def nMul (a b : NInt) : NInt :=
  ⟨Nat.div (Nat.mul a.lo b.lo) scaleN,
   Nat.div (Nat.add (Nat.mul a.hi b.hi) scaleNPred) scaleN⟩

private def nDiv (a b : NInt) : NInt :=
  ⟨Nat.div (Nat.mul a.lo scaleN) b.hi,
   Nat.div (Nat.add (Nat.mul a.hi scaleN) (Nat.sub b.lo 1)) b.lo⟩

private lemma nAdd_mem {a b : NInt} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (nAdd a b).Mem (x + y) := by
  refine ⟨?_, ?_⟩
  · change ((a.lo + b.lo : ℕ) : ℝ) / scale1DR ≤ x + y
    push_cast; rw [add_div]; linarith [hx.1, hy.1]
  · change x + y ≤ ((a.hi + b.hi : ℕ) : ℝ) / scale1DR
    push_cast; rw [add_div]; linarith [hx.2, hy.2]

private lemma nSubOne_mem {a : NInt} {x : ℝ} (hhi : a.hi ≤ scaleN) (hx : a.Mem x) :
    (nSubOne a).Mem (1 - x) := by
  have hS : (0 : ℝ) < scale1DR := scale1DR_pos
  have hle_R : (a.lo : ℝ) ≤ (a.hi : ℝ) :=
    ((div_le_iff₀ hS).mp hx.1).trans ((le_div_iff₀ hS).mp hx.2)
  have hlo : a.lo ≤ scaleN := le_trans (by exact_mod_cast hle_R) hhi
  refine ⟨?_, ?_⟩
  · change ((scaleN - a.hi : ℕ) : ℝ) / scale1DR ≤ 1 - x
    rw [Nat.cast_sub hhi, scaleN_cast, sub_div, div_self hS.ne']
    linarith [hx.2]
  · change 1 - x ≤ ((scaleN - a.lo : ℕ) : ℝ) / scale1DR
    rw [Nat.cast_sub hlo, scaleN_cast, sub_div, div_self hS.ne']
    linarith [hx.1]

private lemma nMul_mem {a b : NInt} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (nMul a b).Mem (x * y) := by
  have hS : (0 : ℝ) < scale1DR := scale1DR_pos
  have hx0 : 0 ≤ x := le_trans (div_nonneg (Nat.cast_nonneg _) hS.le) hx.1
  have hx' : (a.lo : ℝ) ≤ x * scale1DR ∧ x * scale1DR ≤ (a.hi : ℝ) :=
    ⟨(div_le_iff₀ hS).mp hx.1, (le_div_iff₀ hS).mp hx.2⟩
  have hy' : (b.lo : ℝ) ≤ y * scale1DR ∧ y * scale1DR ≤ (b.hi : ℝ) :=
    ⟨(div_le_iff₀ hS).mp hy.1, (le_div_iff₀ hS).mp hy.2⟩
  refine ⟨?_, ?_⟩
  · change ((a.lo * b.lo / scaleN : ℕ) : ℝ) / scale1DR ≤ x * y
    rw [div_le_iff₀ hS, ← mul_le_mul_iff_left₀ hS]
    have h1 : (a.lo * b.lo / scaleN) * scaleN ≤ a.lo * b.lo := Nat.div_mul_le_self _ _
    have h1R : ((a.lo * b.lo / scaleN : ℕ) : ℝ) * scale1DR ≤ (a.lo : ℝ) * (b.lo : ℝ) := by
      rw [← scaleN_cast]; exact_mod_cast h1
    have h2R : (a.lo : ℝ) * (b.lo : ℝ) ≤ (x * scale1DR) * (y * scale1DR) :=
      mul_le_mul hx'.1 hy'.1 (Nat.cast_nonneg _) (mul_nonneg hx0 hS.le)
    linarith [show (x * scale1DR) * (y * scale1DR) = x * y * scale1DR * scale1DR by ring]
  · change x * y ≤ (((a.hi * b.hi + scaleNPred) / scaleN : ℕ) : ℝ) / scale1DR
    rw [le_div_iff₀ hS, ← mul_le_mul_iff_left₀ hS]
    set m := a.hi * b.hi + scaleNPred
    have hdiv := Nat.div_add_mod m scaleN
    rw [mul_comm] at hdiv
    have hmod := Nat.mod_lt m scaleN_pos
    have hpred : scaleNPred + 1 = scaleN := by decide
    have h1 : a.hi * b.hi ≤ (m / scaleN) * scaleN := by omega
    have h1R : (a.hi : ℝ) * (b.hi : ℝ) ≤ ((m / scaleN : ℕ) : ℝ) * scale1DR := by
      rw [← scaleN_cast]; exact_mod_cast h1
    have h2R : (x * scale1DR) * (y * scale1DR) ≤ (a.hi : ℝ) * (b.hi : ℝ) :=
      mul_le_mul hx'.2 hy'.2 (le_trans (Nat.cast_nonneg _) hy'.1) (Nat.cast_nonneg _)
    linarith [show x * y * scale1DR * scale1DR = (x * scale1DR) * (y * scale1DR) by ring]

private lemma nDiv_mem {a b : NInt} {x y : ℝ} (hb0 : 0 < b.lo) (hx : a.Mem x) (hy : b.Mem y) :
    (nDiv a b).Mem (x / y) := by
  have hS : (0 : ℝ) < scale1DR := scale1DR_pos
  have hb_lo_pos : (0 : ℝ) < (b.lo : ℝ) := by exact_mod_cast hb0
  have hx' : (a.lo : ℝ) ≤ x * scale1DR ∧ x * scale1DR ≤ (a.hi : ℝ) :=
    ⟨(div_le_iff₀ hS).mp hx.1, (le_div_iff₀ hS).mp hx.2⟩
  have hy' : (b.lo : ℝ) ≤ y * scale1DR ∧ y * scale1DR ≤ (b.hi : ℝ) :=
    ⟨(div_le_iff₀ hS).mp hy.1, (le_div_iff₀ hS).mp hy.2⟩
  have hb_hi_pos : (0 : ℝ) < (b.hi : ℝ) := hb_lo_pos.trans_le (hy'.1.trans hy'.2)
  have hy_pos : 0 < y * scale1DR := hb_lo_pos.trans_le hy'.1
  have hy_ne : y ≠ 0 := fun h0 => by rw [h0, zero_mul] at hy_pos; exact lt_irrefl 0 hy_pos
  have hxy : (x / y) * scale1DR = ((x * scale1DR) * scale1DR) / (y * scale1DR) := by
    field_simp [hS.ne', hy_ne]
  refine ⟨?_, ?_⟩
  · change (((a.lo * scaleN) / b.hi : ℕ) : ℝ) / scale1DR ≤ x / y
    rw [div_le_iff₀ hS, hxy]
    have h1 : ((a.lo * scaleN) / b.hi) * b.hi ≤ a.lo * scaleN := Nat.div_mul_le_self _ _
    have h1R : (((a.lo * scaleN) / b.hi : ℕ) : ℝ) ≤ (a.lo : ℝ) * scale1DR / (b.hi : ℝ) := by
      rw [le_div_iff₀ hb_hi_pos, ← scaleN_cast]; exact_mod_cast h1
    exact h1R.trans (div_le_div₀ (mul_nonneg (le_trans (Nat.cast_nonneg _) hx'.1) hS.le)
      (mul_le_mul_of_nonneg_right hx'.1 hS.le) hy_pos hy'.2)
  · change x / y ≤ (((a.hi * scaleN + (b.lo - 1)) / b.lo : ℕ) : ℝ) / scale1DR
    rw [le_div_iff₀ hS, hxy]
    set m := a.hi * scaleN + (b.lo - 1)
    have hdiv := Nat.div_add_mod m b.lo
    rw [mul_comm] at hdiv
    have hmod := Nat.mod_lt m hb0
    have h1 : a.hi * scaleN ≤ (m / b.lo) * b.lo := by omega
    have h1R : (a.hi : ℝ) * scale1DR / (b.lo : ℝ) ≤ ((m / b.lo : ℕ) : ℝ) := by
      rw [div_le_iff₀ hb_lo_pos, ← scaleN_cast]; exact_mod_cast h1
    exact (div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) hS.le)
      (mul_le_mul_of_nonneg_right hx'.2 hS.le) hb_lo_pos hy'.1).trans h1R

private structure Eval1DState where
  xOdd : NInt
  xEven : NInt
  pOdd : NInt
  pEven : NInt
  sa1 : NInt
  sazz : NInt
  sb1 : NInt
  sbzz : NInt
  ok : Bool
  deriving DecidableEq, Repr

private def step1D (x x2 : NInt) (st : Eval1DState) : Eval1DState :=
  let dEven := nSubOne st.xEven
  let dOdd := nSubOne st.xOdd
  let pOddNext := nMul st.pOdd dOdd
  let pEvenNext := nMul st.pEven dEven
  let xOddNext := nMul st.xEven x
  let dOddNext := nSubOne xOddNext
  let denA1 := nMul dEven st.pOdd
  let denAZZ := nMul dOddNext st.pEven
  let okStep :=
    Nat.ble st.xEven.hi scaleN && Nat.ble st.xOdd.hi scaleN && Nat.ble xOddNext.hi scaleN &&
    Nat.blt 0 denA1.lo && Nat.blt 0 denAZZ.lo &&
    Nat.blt 0 pOddNext.lo && Nat.blt 0 pEvenNext.lo
  { xOdd := xOddNext
    xEven := nMul st.xEven x2
    pOdd := pOddNext
    pEven := pEvenNext
    sa1 := nAdd st.sa1 (nDiv st.xEven denA1)
    sazz := nAdd st.sazz (nDiv xOddNext denAZZ)
    sb1 := nAdd st.sb1 (nDiv st.xOdd pOddNext)
    sbzz := nAdd st.sbzz (nDiv st.xEven pEvenNext)
    ok := okStep && st.ok }

private def evalR1D (x : RInt) : RInt × RInt × RInt × RInt × Bool :=
  let one : RInt := ⟨scale1D, scale1D⟩
  let oneN : NInt := ⟨scaleN, scaleN⟩
  let twoN : NInt := ⟨Nat.mul 2 scaleN, Nat.mul 2 scaleN⟩
  let xn : NInt := ⟨x.lo.toNat, x.hi.toNat⟩
  let x2 := nMul xn xn
  let init : Eval1DState :=
    { xOdd := xn, xEven := x2, pOdd := oneN, pEven := oneN,
      sa1 := ⟨0, 0⟩, sazz := ⟨0, 0⟩, sb1 := ⟨0, 0⟩, sbzz := ⟨0, 0⟩,
      ok := decide (0 ≤ x.lo ∧ 0 ≤ x.hi ∧ x.hi ≤ 7 * 10 ^ 39) }
  let st := (List.range 105).foldl (fun s _ => step1D xn x2 s) init
  let dOneX := nSubOne xn
  let okTail :=
    Nat.blt 0 st.pOdd.lo && Nat.blt 0 st.pEven.lo &&
    Nat.ble xn.hi scaleN && Nat.blt 0 dOneX.lo
  let ta1 := nDiv (nMul twoN st.xEven) st.pOdd
  let tazz := nDiv (nMul twoN (nMul st.xEven xn)) st.pEven
  let tb1 := nDiv (nMul twoN st.xOdd) st.pOdd
  let tbzz := nDiv (nMul twoN st.xEven) st.pEven
  let sa1N : NInt := ⟨st.sa1.lo, Nat.add st.sa1.hi ta1.hi⟩
  let sazzN : NInt := ⟨st.sazz.lo, Nat.add st.sazz.hi tazz.hi⟩
  let sb1N : NInt := ⟨st.sb1.lo, Nat.add st.sb1.hi tb1.hi⟩
  let sbzzN : NInt := ⟨st.sbzz.lo, Nat.add st.sbzz.hi tbzz.hi⟩
  let xOverN := nDiv xn dOneX
  let a1N := nMul xOverN sa1N
  let azzN := nMul xOverN sazzN
  let denom :=
    rAdd (rSub (rAdd (rSub one a1N.toRInt) sbzzN.toRInt) (nMul sbzzN a1N).toRInt)
      (nMul azzN sb1N).toRInt
  let num1 := rAdd (rSub a1N.toRInt (nMul azzN sb1N).toRInt) (nMul a1N sbzzN).toRInt
  let numOdd := rSub (nMul xOverN (nAdd oneN sbzzN)).toRInt azzN.toRInt
  let numTot := rAdd num1 numOdd
  (denom, num1, numOdd, numTot, okTail && st.ok)

private lemma seven_tenths_pow_211_le : (7 / 10 : ℝ) ^ 211 ≤ 1 / 100 := by
  have h20 : (7 / 10 : ℝ) ^ 20 ≤ 1 / 100 := by norm_num
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 20 ≤ 211)).trans h20

private lemma prod_105_add_ge {r : ℝ} (hr0 : 0 ≤ r) (hr7 : r ≤ 7 / 10)
    {f : ℕ → ℕ} (hf : ∀ l, 2 * l + 1 ≤ f l) :
    0 < ∏ l ∈ Finset.range 105, (1 - r ^ f l) ∧
      (∀ m ≥ 211, (99 / 100 : ℝ) ≤ 1 - r ^ m) ∧
      ∀ k : ℕ, (∏ l ∈ Finset.range 105, (1 - r ^ f l)) * (99 / 100 : ℝ) ^ k ≤
        ∏ l ∈ Finset.range (105 + k), (1 - r ^ f l) := by
  have h211 : (7 / 10 : ℝ) ^ 211 ≤ 1 / 100 := seven_tenths_pow_211_le
  have hlarge : ∀ m ≥ 211, (99 / 100 : ℝ) ≤ 1 - r ^ m := fun m hm => by
    have h1 := pow_le_pow_left₀ hr0 hr7 m
    have h2 : (7 / 10 : ℝ) ^ m ≤ (7 / 10 : ℝ) ^ 211 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    linarith
  have hP105_pos : 0 < ∏ l ∈ Finset.range 105, (1 - r ^ f l) := by
    refine Finset.prod_pos fun l _ => ?_
    have hfl : 1 ≤ f l := by have := hf l; omega
    have h1 := pow_le_pow_left₀ hr0 hr7 (f l)
    have h2 : (7 / 10 : ℝ) ^ f l ≤ 7 / 10 := by
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 7 / 10) (by norm_num) hfl
    linarith
  refine ⟨hP105_pos, hlarge, fun k => ?_⟩
  induction k with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ k ih =>
    rw [Nat.add_zero, ← Nat.add_assoc 105 k 1, Finset.prod_range_succ _ (105 + k), pow_succ,
      ← mul_assoc]
    have hfk : (99 / 100 : ℝ) ≤ 1 - r ^ f (105 + k) := by
      have := hf (105 + k); exact hlarge (f (105 + k)) (by omega)
    exact mul_le_mul ih hfk (by norm_num) (le_trans (by positivity) ih)

private lemma tail_bound_105 {r : ℝ} (hr0 : 0 ≤ r) (hr7 : r ≤ 7 / 10)
    (f : ℕ → ℕ) (hf : ∀ l, 2 * l + 1 ≤ f l) (p : ℕ) (hp : 211 ≤ p) :
    Summable (fun d : ℕ =>
      r ^ (p + 2 * d) /
        ((1 - r ^ (p + 2 * d)) * ∏ l ∈ Finset.range (105 + d), (1 - r ^ f l))) ∧
      (∑' d : ℕ,
        r ^ (p + 2 * d) /
          ((1 - r ^ (p + 2 * d)) * ∏ l ∈ Finset.range (105 + d), (1 - r ^ f l))) ≤
        2 * r ^ p / ∏ l ∈ Finset.range 105, (1 - r ^ f l) := by
  obtain ⟨hP105_pos, hlarge, hprod_ge⟩ := prod_105_add_ge hr0 hr7 hf
  set P105 := ∏ l ∈ Finset.range 105, (1 - r ^ f l)
  let C : ℝ := r ^ p / ((99 / 100 : ℝ) * P105)
  have hterm : ∀ d : ℕ,
      r ^ (p + 2 * d) /
          ((1 - r ^ (p + 2 * d)) * ∏ l ∈ Finset.range (105 + d), (1 - r ^ f l)) ≤
        C * (49 / 99 : ℝ) ^ d := fun d => by
    have hden1 := hlarge (p + 2 * d) (by omega)
    have hnum : r ^ (p + 2 * d) ≤ r ^ p * (49 / 100 : ℝ) ^ d := by
      rw [pow_add, pow_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg r) (by nlinarith) d) (pow_nonneg hr0 p)
    calc r ^ (p + 2 * d) /
          ((1 - r ^ (p + 2 * d)) * ∏ l ∈ Finset.range (105 + d), (1 - r ^ f l))
        ≤ (r ^ p * (49 / 100 : ℝ) ^ d) / ((99 / 100 : ℝ) * (P105 * (99 / 100 : ℝ) ^ d)) :=
          div_le_div₀ (by positivity) hnum (by positivity)
            (mul_le_mul hden1 (hprod_ge d) (by positivity) (by positivity))
      _ = C * (49 / 99 : ℝ) ^ d := by
          dsimp only [C]
          rw [div_pow (49 : ℝ), div_pow (99 : ℝ), div_pow (49 : ℝ)]
          field_simp [hP105_pos.ne']
  have hgeom : Summable fun d : ℕ => C * (49 / 99 : ℝ) ^ d :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  have hnonneg : ∀ d : ℕ, 0 ≤ r ^ (p + 2 * d) /
      ((1 - r ^ (p + 2 * d)) * ∏ l ∈ Finset.range (105 + d), (1 - r ^ f l)) := fun d =>
    div_nonneg (pow_nonneg hr0 _) (mul_pos
      (lt_of_lt_of_le (by norm_num) (hlarge (p + 2 * d) (by omega)))
      (lt_of_lt_of_le (by positivity) (hprod_ge d))).le
  have hs := Summable.of_nonneg_of_le hnonneg hterm hgeom
  refine ⟨hs, (hs.tsum_le_tsum hterm hgeom).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  dsimp only [C]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hP105_pos]
  nlinarith [pow_nonneg hr0 p]

private lemma tail_bound_beta_105 {r : ℝ} (hr0 : 0 ≤ r) (hr7 : r ≤ 7 / 10)
    (f : ℕ → ℕ) (hf : ∀ l, 2 * l + 1 ≤ f l) (p : ℕ) :
    Summable (fun d : ℕ =>
      r ^ (p + 2 * d) / ∏ l ∈ Finset.range (105 + d + 1), (1 - r ^ f l)) ∧
      (∑' d : ℕ, r ^ (p + 2 * d) / ∏ l ∈ Finset.range (105 + d + 1), (1 - r ^ f l)) ≤
        2 * r ^ p / ∏ l ∈ Finset.range 105, (1 - r ^ f l) := by
  obtain ⟨hP105_pos, _, hprod_ge0⟩ := prod_105_add_ge hr0 hr7 hf
  set P105 := ∏ l ∈ Finset.range 105, (1 - r ^ f l)
  have hprod_ge : ∀ d : ℕ,
      P105 * (99 / 100 : ℝ) ^ (d + 1) ≤ ∏ l ∈ Finset.range (105 + d + 1), (1 - r ^ f l) :=
    fun d => by simpa [Nat.add_assoc] using hprod_ge0 (d + 1)
  let C : ℝ := r ^ p / ((99 / 100 : ℝ) * P105)
  have hterm : ∀ d : ℕ,
      r ^ (p + 2 * d) / ∏ l ∈ Finset.range (105 + d + 1), (1 - r ^ f l) ≤
        C * (49 / 99 : ℝ) ^ d := fun d => by
    have hnum : r ^ (p + 2 * d) ≤ r ^ p * (49 / 100 : ℝ) ^ d := by
      rw [pow_add, pow_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg r) (by nlinarith) d) (pow_nonneg hr0 p)
    calc r ^ (p + 2 * d) / ∏ l ∈ Finset.range (105 + d + 1), (1 - r ^ f l)
        ≤ (r ^ p * (49 / 100 : ℝ) ^ d) / (P105 * (99 / 100 : ℝ) ^ (d + 1)) :=
          div_le_div₀ (by positivity) hnum (by positivity) (hprod_ge d)
      _ = C * (49 / 99 : ℝ) ^ d := by
          dsimp only [C]
          rw [pow_succ', div_pow (49 : ℝ), div_pow (99 : ℝ), div_pow (49 : ℝ)]
          field_simp [hP105_pos.ne']
  have hgeom : Summable fun d : ℕ => C * (49 / 99 : ℝ) ^ d :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  have hnonneg : ∀ d : ℕ,
      0 ≤ r ^ (p + 2 * d) / ∏ l ∈ Finset.range (105 + d + 1), (1 - r ^ f l) := fun d =>
    div_nonneg (pow_nonneg hr0 _) (lt_of_lt_of_le (by positivity) (hprod_ge d)).le
  have hs := Summable.of_nonneg_of_le hnonneg hterm hgeom
  refine ⟨hs, (hs.tsum_le_tsum hterm hgeom).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  dsimp only [C]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hP105_pos]
  nlinarith [pow_nonneg hr0 p]

private lemma evalR1D_sound {x : RInt} {r : ℝ} (hx : x.Mem r)
    (hok : (evalR1D x).2.2.2.2 = true) :
    (evalR1D x).1.Mem (denomR r) ∧ (evalR1D x).2.1.Mem (num1R r) ∧
      (evalR1D x).2.2.1.Mem (numOddR r) ∧ (evalR1D x).2.2.2.1.Mem (numTotalR r) := by
  have hS : (0 : ℝ) < scale1DR := scale1DR_pos
  let one : RInt := ⟨scale1D, scale1D⟩
  have hone : one.Mem 1 := by
    dsimp only [one, RInt.Mem]; rw [scale1D_cast, div_self hS.ne']; exact ⟨le_rfl, le_rfl⟩
  let oneN : NInt := ⟨scaleN, scaleN⟩
  have honeN : oneN.Mem 1 := by
    dsimp only [oneN, NInt.Mem]; rw [scaleN_cast, div_self hS.ne']; exact ⟨le_rfl, le_rfl⟩
  let twoN : NInt := ⟨Nat.mul 2 scaleN, Nat.mul 2 scaleN⟩
  have htwoN : twoN.Mem 2 := by
    dsimp only [twoN, NInt.Mem]
    change ((2 * scaleN : ℕ) : ℝ) / scale1DR ≤ 2 ∧ 2 ≤ ((2 * scaleN : ℕ) : ℝ) / scale1DR
    push_cast; rw [scaleN_cast, mul_div_cancel_right₀ 2 hS.ne']
    exact ⟨le_rfl, le_rfl⟩
  let xn : NInt := ⟨x.lo.toNat, x.hi.toNat⟩
  let x2 := nMul xn xn
  let init : Eval1DState :=
    { xOdd := xn, xEven := x2, pOdd := oneN, pEven := oneN,
      sa1 := ⟨0, 0⟩, sazz := ⟨0, 0⟩, sb1 := ⟨0, 0⟩, sbzz := ⟨0, 0⟩,
      ok := decide (0 ≤ x.lo ∧ 0 ≤ x.hi ∧ x.hi ≤ 7 * 10 ^ 39) }
  let st := (List.range 105).foldl (fun s _ => step1D xn x2 s) init
  let dOneX := nSubOne xn
  let okTail :=
    Nat.blt 0 st.pOdd.lo && Nat.blt 0 st.pEven.lo &&
    Nat.ble xn.hi scaleN && Nat.blt 0 dOneX.lo
  let ta1 := nDiv (nMul twoN st.xEven) st.pOdd
  let tazz := nDiv (nMul twoN (nMul st.xEven xn)) st.pEven
  let tb1 := nDiv (nMul twoN st.xOdd) st.pOdd
  let tbzz := nDiv (nMul twoN st.xEven) st.pEven
  let sa1N : NInt := ⟨st.sa1.lo, Nat.add st.sa1.hi ta1.hi⟩
  let sazzN : NInt := ⟨st.sazz.lo, Nat.add st.sazz.hi tazz.hi⟩
  let sb1N : NInt := ⟨st.sb1.lo, Nat.add st.sb1.hi tb1.hi⟩
  let sbzzN : NInt := ⟨st.sbzz.lo, Nat.add st.sbzz.hi tbzz.hi⟩
  let xOverN := nDiv xn dOneX
  let a1N := nMul xOverN sa1N
  let azzN := nMul xOverN sazzN
  let denom :=
    rAdd (rSub (rAdd (rSub one a1N.toRInt) sbzzN.toRInt) (nMul sbzzN a1N).toRInt)
      (nMul azzN sb1N).toRInt
  let num1 := rAdd (rSub a1N.toRInt (nMul azzN sb1N).toRInt) (nMul a1N sbzzN).toRInt
  let numOdd := rSub (nMul xOverN (nAdd oneN sbzzN)).toRInt azzN.toRInt
  let numTot := rAdd num1 numOdd
  change (okTail && st.ok) = true at hok
  change denom.Mem (denomR r) ∧ num1.Mem (num1R r) ∧
    numOdd.Mem (numOddR r) ∧ numTot.Mem (numTotalR r)
  simp only [okTail, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨hpOdd_pos, hpEven_pos⟩, hxn_le⟩, hdOneX_pos⟩, hst_ok⟩ := hok
  have hinit_ok : init.ok = true := by
    have hle : ∀ (l : List ℕ) (s : Eval1DState),
        (l.foldl (fun st0 _ => step1D xn x2 st0) s).ok = true → s.ok = true := by
      intro l; induction l with
      | nil => intro s hs; exact hs
      | cons _ tl ihl =>
        intro s hs
        have h1 := ihl _ hs
        dsimp only [step1D] at h1
        exact (Bool.and_eq_true _ _ |>.mp h1).2
    exact hle (List.range 105) init hst_ok
  simp only [init, decide_eq_true_eq] at hinit_ok
  have hxn : xn.Mem r := by
    dsimp only [xn, NInt.Mem]
    have hlo : (x.lo.toNat : ℝ) = (x.lo : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hinit_ok.1
    have hhi : (x.hi.toNat : ℝ) = (x.hi : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hinit_ok.2.1
    rw [hlo, hhi]; exact hx
  have hx2 : x2.Mem (r ^ 2) := by rw [sq]; exact nMul_mem hxn hxn
  let Inv (k : ℕ) (s : Eval1DState) : Prop :=
    s.ok = true →
      s.xOdd.Mem (r ^ (2 * k + 1)) ∧
      s.xEven.Mem (r ^ (2 * k + 2)) ∧
      s.pOdd.Mem (∏ l ∈ Finset.range k, (1 - r ^ (2 * l + 1))) ∧
      s.pEven.Mem (∏ l ∈ Finset.range k, (1 - r ^ (2 * l + 2))) ∧
      s.sa1.Mem (∑ i ∈ Finset.range k, alpha1TermR r i) ∧
      s.sazz.Mem (∑ i ∈ Finset.range k, alphaZZTermR r i) ∧
      s.sb1.Mem (∑ i ∈ Finset.range k, (-beta1TermR r i)) ∧
      s.sbzz.Mem (∑ i ∈ Finset.range k, (-betaZZTermR r i))
  have hinit : Inv 0 init := by
    intro _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hxn
    · simpa using hx2
    · simpa using honeN
    · simpa using honeN
    · simp [init, NInt.Mem]
    · simp [init, NInt.Mem]
    · simp [init, NInt.Mem]
    · simp [init, NInt.Mem]
  have hstep : ∀ k s, Inv k s → Inv (k + 1) (step1D xn x2 s) := by
    intro k s ih hok_s
    dsimp only [step1D] at hok_s ⊢
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok_s
    obtain ⟨⟨⟨⟨⟨⟨⟨hxE_le, hxO_le⟩, hxOn_le⟩, hden1⟩, hden2⟩, hpo⟩, hpe⟩, hok0⟩ := hok_s
    obtain ⟨hxO, hxE, hpO, hpE, hsa1, hsazz, hsb1, hsbzz⟩ := ih hok0
    have hdEven : (nSubOne s.xEven).Mem (1 - r ^ (2 * k + 2)) := nSubOne_mem hxE_le hxE
    have hdOdd : (nSubOne s.xOdd).Mem (1 - r ^ (2 * k + 1)) := nSubOne_mem hxO_le hxO
    have hpOddNext : (nMul s.pOdd (nSubOne s.xOdd)).Mem
        (∏ l ∈ Finset.range (k + 1), (1 - r ^ (2 * l + 1))) := by
      rw [Finset.prod_range_succ]; exact nMul_mem hpO hdOdd
    have hpEvenNext : (nMul s.pEven (nSubOne s.xEven)).Mem
        (∏ l ∈ Finset.range (k + 1), (1 - r ^ (2 * l + 2))) := by
      rw [Finset.prod_range_succ]; exact nMul_mem hpE hdEven
    have hxOddNext : (nMul s.xEven xn).Mem (r ^ (2 * (k + 1) + 1)) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, pow_succ]; exact nMul_mem hxE hxn
    have hdOddNext : (nSubOne (nMul s.xEven xn)).Mem (1 - r ^ (2 * k + 3)) := by
      have : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      rw [← this]; exact nSubOne_mem hxOn_le hxOddNext
    have hxEvenNext : (nMul s.xEven x2).Mem (r ^ (2 * (k + 1) + 2)) := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, pow_add]; exact nMul_mem hxE hx2
    refine ⟨hxOddNext, hxEvenNext, hpOddNext, hpEvenNext, ?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ, alpha1TermR_def]
      exact nAdd_mem hsa1 (nDiv_mem hden1 hxE (nMul_mem hdEven hpO))
    · rw [Finset.sum_range_succ, alphaZZTermR_def]
      have hx3 : (nMul s.xEven xn).Mem (r ^ (2 * k + 3)) := by
        rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, pow_succ]; exact nMul_mem hxE hxn
      exact nAdd_mem hsazz (nDiv_mem hden2 hx3 (nMul_mem hdOddNext hpE))
    · rw [Finset.sum_range_succ, beta1TermR_def, neg_neg]
      exact nAdd_mem hsb1 (nDiv_mem hpo hxO hpOddNext)
    · rw [Finset.sum_range_succ, betaZZTermR_def, neg_neg]
      exact nAdd_mem hsbzz (nDiv_mem hpe hxE hpEvenNext)
  have hfold : ∀ m : ℕ, Inv m ((List.range m).foldl (fun s _ => step1D xn x2 s) init) := by
    intro m; induction m with
    | zero => simpa using hinit
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hstep m _ ih
  have hr0 : 0 ≤ r := le_trans (div_nonneg (by exact_mod_cast hinit_ok.1) hS.le) hx.1
  have hr7 : r ≤ 7 / 10 := by
    refine hx.2.trans ?_
    rw [scale1DR, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (x.hi : ℝ) ≤ (7 * 10 ^ 39 : ℝ) := by exact_mod_cast hinit_ok.2.2
    linarith
  have h1mr_pos : ∀ m : ℕ, 1 ≤ m → 0 < 1 - r ^ m := by
    intro m hm
    have h1 : r ^ m ≤ (7 / 10 : ℝ) ^ m := pow_le_pow_left₀ hr0 hr7 m
    have h2 : (7 / 10 : ℝ) ^ m ≤ (7 / 10 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    linarith
  obtain ⟨hxO105, hxE105, hpO105, hpE105, hsa1_105, hsazz_105, hsb1_105, hsbzz_105⟩ :=
    hfold 105 hst_ok
  obtain ⟨hs_a1_t, hbd_a1_t⟩ :=
    tail_bound_105 hr0 hr7 (fun l => 2 * l + 1) (fun _ => le_rfl) 212 (by omega)
  obtain ⟨hs_azz_t, hbd_azz_t⟩ :=
    tail_bound_105 hr0 hr7 (fun l => 2 * l + 2) (fun _ => by omega) 213 (by omega)
  obtain ⟨hs_b1_t, hbd_b1_t⟩ :=
    tail_bound_beta_105 hr0 hr7 (fun l => 2 * l + 1) (fun _ => le_rfl) 211
  obtain ⟨hs_bzz_t, hbd_bzz_t⟩ :=
    tail_bound_beta_105 hr0 hr7 (fun l => 2 * l + 2) (fun _ => by omega) 212
  have ht_a1_mem : ta1.Mem
      (2 * r ^ (2 * 105 + 2) / ∏ l ∈ Finset.range 105, (1 - r ^ (2 * l + 1))) :=
    nDiv_mem hpOdd_pos (nMul_mem htwoN hxE105) hpO105
  have ht_azz_mem : tazz.Mem
      (2 * (r ^ (2 * 105 + 2) * r) / ∏ l ∈ Finset.range 105, (1 - r ^ (2 * l + 2))) :=
    nDiv_mem hpEven_pos (nMul_mem htwoN (nMul_mem hxE105 hxn)) hpE105
  have ht_b1_mem : tb1.Mem
      (2 * r ^ (2 * 105 + 1) / ∏ l ∈ Finset.range 105, (1 - r ^ (2 * l + 1))) :=
    nDiv_mem hpOdd_pos (nMul_mem htwoN hxO105) hpO105
  have ht_bzz_mem : tbzz.Mem
      (2 * r ^ (2 * 105 + 2) / ∏ l ∈ Finset.range 105, (1 - r ^ (2 * l + 2))) :=
    nDiv_mem hpEven_pos (nMul_mem htwoN hxE105) hpE105
  have hsum_a1 : sa1N.Mem (∑' k, alpha1TermR r k) := by
    have hs_full : Summable (alpha1TermR r) :=
      (summable_nat_add_iff 105).mp (hs_a1_t.congr fun d => by
        simp only [alpha1TermR_def]; ring_nf)
    rw [← hs_full.sum_add_tsum_nat_add 105]
    have htail_nn : 0 ≤ ∑' d, alpha1TermR r (d + 105) := by
      refine tsum_nonneg fun d => ?_
      rw [alpha1TermR_def]
      have hd1 : 0 < 1 - r ^ (2 * (d + 105) + 2) := h1mr_pos _ (by omega)
      have hd2 : 0 < ∏ l ∈ Finset.range (d + 105), (1 - r ^ (2 * l + 1)) :=
        Finset.prod_pos fun l _ => h1mr_pos _ (by omega)
      exact div_nonneg (pow_nonneg hr0 _) (mul_pos hd1 hd2).le
    refine ⟨?_, ?_⟩
    · dsimp only [sa1N]; linarith [hsa1_105.1, htail_nn]
    · change ∑ i ∈ Finset.range 105, alpha1TermR r i + ∑' d, alpha1TermR r (d + 105) ≤
        ((st.sa1.hi + ta1.hi : ℕ) : ℝ) / scale1DR
      push_cast; rw [add_div]
      have hts_eq : (∑' d : ℕ, alpha1TermR r (d + 105)) =
          ∑' d : ℕ, r ^ (212 + 2 * d) /
            ((1 - r ^ (212 + 2 * d)) *
              ∏ l ∈ Finset.range (105 + d), (1 - r ^ (2 * l + 1))) := by
        congr 1; ext d; simp only [alpha1TermR_def]; ring_nf
      rw [hts_eq]
      linarith [hsa1_105.2, hbd_a1_t, ht_a1_mem.2]
  have hsum_azz : sazzN.Mem (∑' k, alphaZZTermR r k) := by
    have hs_full : Summable (alphaZZTermR r) :=
      (summable_nat_add_iff 105).mp (hs_azz_t.congr fun d => by
        simp only [alphaZZTermR_def]; ring_nf)
    rw [← hs_full.sum_add_tsum_nat_add 105]
    have htail_nn : 0 ≤ ∑' d, alphaZZTermR r (d + 105) := by
      refine tsum_nonneg fun d => ?_
      rw [alphaZZTermR_def]
      have hd1 : 0 < 1 - r ^ (2 * (d + 105) + 3) := h1mr_pos _ (by omega)
      have hd2 : 0 < ∏ l ∈ Finset.range (d + 105), (1 - r ^ (2 * l + 2)) :=
        Finset.prod_pos fun l _ => h1mr_pos _ (by omega)
      exact div_nonneg (pow_nonneg hr0 _) (mul_pos hd1 hd2).le
    refine ⟨?_, ?_⟩
    · dsimp only [sazzN]; linarith [hsazz_105.1, htail_nn]
    · change ∑ i ∈ Finset.range 105, alphaZZTermR r i + ∑' d, alphaZZTermR r (d + 105) ≤
        ((st.sazz.hi + tazz.hi : ℕ) : ℝ) / scale1DR
      push_cast; rw [add_div]
      have hts_eq : (∑' d : ℕ, alphaZZTermR r (d + 105)) =
          ∑' d : ℕ, r ^ (213 + 2 * d) /
            ((1 - r ^ (213 + 2 * d)) *
              ∏ l ∈ Finset.range (105 + d), (1 - r ^ (2 * l + 2))) := by
        congr 1; ext d; simp only [alphaZZTermR_def]; ring_nf
      rw [hts_eq]
      have hp213 : r ^ (2 * 105 + 2) * r = r ^ 213 := (pow_succ r 212).symm
      rw [hp213] at ht_azz_mem
      linarith [hsazz_105.2, hbd_azz_t, ht_azz_mem.2]
  have hsum_b1 : sb1N.Mem (-beta1R r) := by
    have hs_full : Summable (fun k => -beta1TermR r k) :=
      (summable_nat_add_iff 105).mp (hs_b1_t.congr fun d => by
        simp only [beta1TermR_def, neg_neg]; ring_nf)
    rw [beta1R_def, ← tsum_neg, ← hs_full.sum_add_tsum_nat_add 105]
    have htail_nn : 0 ≤ ∑' d, -beta1TermR r (d + 105) := by
      refine tsum_nonneg fun d => ?_
      rw [beta1TermR_def, neg_neg]
      have hd2 : 0 < ∏ l ∈ Finset.range (d + 105 + 1), (1 - r ^ (2 * l + 1)) :=
        Finset.prod_pos fun l _ => h1mr_pos _ (by omega)
      exact div_nonneg (pow_nonneg hr0 _) hd2.le
    refine ⟨?_, ?_⟩
    · dsimp only [sb1N]; linarith [hsb1_105.1, htail_nn]
    · change ∑ i ∈ Finset.range 105, -beta1TermR r i + ∑' d, -beta1TermR r (d + 105) ≤
        ((st.sb1.hi + tb1.hi : ℕ) : ℝ) / scale1DR
      push_cast; rw [add_div]
      have hts_eq : (∑' d : ℕ, -beta1TermR r (d + 105)) =
          ∑' d : ℕ, r ^ (211 + 2 * d) /
            ∏ l ∈ Finset.range (105 + d + 1), (1 - r ^ (2 * l + 1)) := by
        congr 1; ext d; simp only [beta1TermR_def, neg_neg]; ring_nf
      rw [hts_eq]
      linarith [hsb1_105.2, hbd_b1_t, ht_b1_mem.2]
  have hsum_bzz : sbzzN.Mem (-betaZZR r) := by
    have hs_full : Summable (fun k => -betaZZTermR r k) :=
      (summable_nat_add_iff 105).mp (hs_bzz_t.congr fun d => by
        simp only [betaZZTermR_def, neg_neg]; ring_nf)
    rw [betaZZR_def, ← tsum_neg, ← hs_full.sum_add_tsum_nat_add 105]
    have htail_nn : 0 ≤ ∑' d, -betaZZTermR r (d + 105) := by
      refine tsum_nonneg fun d => ?_
      rw [betaZZTermR_def, neg_neg]
      have hd2 : 0 < ∏ l ∈ Finset.range (d + 105 + 1), (1 - r ^ (2 * l + 2)) :=
        Finset.prod_pos fun l _ => h1mr_pos _ (by omega)
      exact div_nonneg (pow_nonneg hr0 _) hd2.le
    refine ⟨?_, ?_⟩
    · dsimp only [sbzzN]; linarith [hsbzz_105.1, htail_nn]
    · change ∑ i ∈ Finset.range 105, -betaZZTermR r i + ∑' d, -betaZZTermR r (d + 105) ≤
        ((st.sbzz.hi + tbzz.hi : ℕ) : ℝ) / scale1DR
      push_cast; rw [add_div]
      have hts_eq : (∑' d : ℕ, -betaZZTermR r (d + 105)) =
          ∑' d : ℕ, r ^ (212 + 2 * d) /
            ∏ l ∈ Finset.range (105 + d + 1), (1 - r ^ (2 * l + 2)) := by
        congr 1; ext d; simp only [betaZZTermR_def, neg_neg]; ring_nf
      rw [hts_eq]
      linarith [hsbzz_105.2, hbd_bzz_t, ht_bzz_mem.2]
  have hxOver : xOverN.Mem (r / (1 - r)) :=
    nDiv_mem hdOneX_pos hxn (nSubOne_mem hxn_le hxn)
  have ha1 : a1N.Mem (alpha1R r) := by rw [alpha1R_def]; exact nMul_mem hxOver hsum_a1
  have hazz : azzN.Mem (alphaZZR r) := by rw [alphaZZR_def]; exact nMul_mem hxOver hsum_azz
  have hdenom : denom.Mem (denomR r) := by
    have heq : denomR r = 1 - alpha1R r + (-betaZZR r) - (-betaZZR r) * alpha1R r +
        alphaZZR r * (-beta1R r) := by rw [denomR_def]; ring
    rw [heq]
    exact rAdd_mem (rSub_mem (rAdd_mem (rSub_mem hone (toRInt_mem.mpr ha1))
      (toRInt_mem.mpr hsum_bzz)) (toRInt_mem.mpr (nMul_mem hsum_bzz ha1)))
      (toRInt_mem.mpr (nMul_mem hazz hsum_b1))
  have hnum1 : num1.Mem (num1R r) := by
    have heq : num1R r = alpha1R r - alphaZZR r * (-beta1R r) + alpha1R r * (-betaZZR r) := by
      rw [num1R_def]; ring
    rw [heq]
    exact rAdd_mem (rSub_mem (toRInt_mem.mpr ha1) (toRInt_mem.mpr (nMul_mem hazz hsum_b1)))
      (toRInt_mem.mpr (nMul_mem ha1 hsum_bzz))
  have hnumOdd : numOdd.Mem (numOddR r) := by
    have heq : numOddR r = (r / (1 - r)) * (1 + (-betaZZR r)) - alphaZZR r := by
      rw [numOddR_def]; ring
    rw [heq]
    exact rSub_mem (toRInt_mem.mpr (nMul_mem hxOver (nAdd_mem honeN hsum_bzz)))
      (toRInt_mem.mpr hazz)
  exact ⟨hdenom, hnum1, hnumOdd, rAdd_mem hnum1 hnumOdd⟩

/-! ### Kernel-certified interval checks -/

private def ivRhoLow : RInt :=
  ⟨627901008918480937291046192611 * 10 ^ 10, 627901008918480937291046192611 * 10 ^ 10⟩
private def ivRhoHigh : RInt :=
  ⟨627901008918480937291046192612 * 10 ^ 10, 627901008918480937291046192612 * 10 ^ 10⟩
private def ivRhoBox : RInt :=
  ⟨627901008918480937291046192611 * 10 ^ 10, 627901008918480937291046192612 * 10 ^ 10⟩
private def ivRhoMinus : RInt :=
  ⟨627901008918480937291046192611 * 10 ^ 10 - 10 ^ 22,
   627901008918480937291046192612 * 10 ^ 10 - 10 ^ 22⟩
private def ivRhoPlus : RInt :=
  ⟨627901008918480937291046192611 * 10 ^ 10 + 10 ^ 22,
   627901008918480937291046192612 * 10 ^ 10 + 10 ^ 22⟩
private def ivPaperRho : RInt :=
  ⟨62790101012637517122 * 10 ^ 20, 62790101012637517122 * 10 ^ 20⟩

private theorem cert_rhoLow :
    let res := evalR1D ivRhoLow
    res.2.2.2.2 = true ∧ 0 < res.1.lo := by decide

private theorem cert_rhoHigh :
    let res := evalR1D ivRhoHigh
    res.2.2.2.2 = true ∧ res.1.hi < 0 := by decide

private theorem cert_rhoBox :
    let res := evalR1D ivRhoBox
    res.2.2.2.2 = true ∧
      2167827007134 * 10 ^ 28 ≤ res.2.1.lo ∧ res.2.1.hi ≤ 2167827007135 * 10 ^ 28 ∧
      2579626521371 * 10 ^ 28 ≤ res.2.2.1.lo ∧ res.2.2.1.hi ≤ 2579626521372 * 10 ^ 28 ∧
      4747453528505 * 10 ^ 28 ≤ res.2.2.2.1.lo ∧ res.2.2.2.1.hi ≤ 4747453528506 * 10 ^ 28 := by
  decide

private theorem cert_rhoMinus :
    let res := evalR1D ivRhoMinus
    res.2.2.2.2 = true ∧
      189314955056 * 10 ^ 12 ≤ res.1.lo ∧ res.1.hi ≤ 189314955059 * 10 ^ 12 := by decide

private theorem cert_rhoPlus :
    let res := evalR1D ivRhoPlus
    res.2.2.2.2 = true ∧
      -189314955059 * 10 ^ 12 ≤ res.1.lo ∧ res.1.hi ≤ -189314955056 * 10 ^ 12 := by decide

private theorem cert_paperRho :
    let res := evalR1D ivPaperRho
    res.2.2.2.2 = true ∧ res.1.hi < 0 ∧ 0 < res.2.1.lo := by decide

private lemma ivRhoLow_mem : ivRhoLow.Mem rhoLow := by
  dsimp only [ivRhoLow, RInt.Mem]; rw [rhoLow_def, scale1DR]; constructor <;> norm_num

private lemma ivRhoHigh_mem : ivRhoHigh.Mem rhoHigh := by
  dsimp only [ivRhoHigh, RInt.Mem]; rw [rhoHigh_def, scale1DR]; constructor <;> norm_num

private lemma ivPaperRho_mem : ivPaperRho.Mem paperRho := by
  dsimp only [ivPaperRho, RInt.Mem]; rw [paperRho_def, scale1DR]; constructor <;> norm_num

private lemma denomR_rhoLow_pos : 0 < denomR rhoLow := by
  have hm := (evalR1D_sound ivRhoLow_mem cert_rhoLow.1).1
  have hlo : (0 : ℝ) < ((evalR1D ivRhoLow).1.lo : ℝ) / scale1DR :=
    div_pos (by exact_mod_cast cert_rhoLow.2) scale1DR_pos
  exact hlo.trans_le hm.1

private lemma denomR_rhoHigh_neg : denomR rhoHigh < 0 := by
  have hm := (evalR1D_sound ivRhoHigh_mem cert_rhoHigh.1).1
  have hhi : ((evalR1D ivRhoHigh).1.hi : ℝ) / scale1DR < 0 :=
    div_neg_of_neg_of_pos (by exact_mod_cast cert_rhoHigh.2) scale1DR_pos
  exact hm.2.trans_lt hhi

/-- At the decimal value `paperRho = 0.62790101012637517122` printed in Section 4 of
`arXiv:2312.05081v1`, `denomR paperRho < 0`. -/
theorem denomR_paperRho_neg : denomR paperRho < 0 := by
  have hm := (evalR1D_sound ivPaperRho_mem cert_paperRho.1).1
  have hhi : ((evalR1D ivPaperRho).1.hi : ℝ) / scale1DR < 0 :=
    div_neg_of_neg_of_pos (by exact_mod_cast cert_paperRho.2.1) scale1DR_pos
  exact hm.2.trans_lt hhi

/-- At `paperRho = 0.62790101012637517122`, the even-part numerator satisfies
`0 < num1R paperRho` (confirming that `ρ` is a zero of the denominator rather than the
numerator of `F(z, 1)`). -/
theorem num1R_paperRho_pos : 0 < num1R paperRho := by
  have hm := (evalR1D_sound ivPaperRho_mem cert_paperRho.1).2.1
  have hlo : (0 : ℝ) < ((evalR1D ivPaperRho).2.1.lo : ℝ) / scale1DR :=
    div_pos (by exact_mod_cast cert_paperRho.2.2) scale1DR_pos
  exact hlo.trans_le hm.1

/-! ### Existence, uniqueness, and simplicity of `ρ` -/

private lemma continuousOn_denomR_Icc {a b : ℝ} (ha : -1 < a) (hb : b < 1) :
    ContinuousOn denomR (Icc a b) := by
  have hsub : (fun x : ℝ => (x : ℂ)) '' Icc a b ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩
  have hc : ContinuousOn (fun x : ℝ => (denomC (x : ℂ)).re) (Icc a b) :=
    Complex.continuous_re.comp_continuousOn
      ((analyticOnNhd_denomC.continuousOn.mono hsub).comp
        Complex.continuous_ofReal.continuousOn (mapsTo_image _ _))
  refine hc.congr fun x _ => ?_
  dsimp only
  rw [denomC_ofReal, Complex.ofReal_re]

/-- Existence of a real root `ρ ∈ (rhoLow, rhoHigh)` of `denomR`. -/
theorem exists_rho_in_Ioo : ∃ r ∈ Ioo rhoLow rhoHigh, denomR r = 0 := by
  have hle : rhoLow ≤ rhoHigh := by rw [rhoLow_def, rhoHigh_def]; norm_num
  have hcont := continuousOn_denomR_Icc (a := rhoLow) (b := rhoHigh)
    (by rw [rhoLow_def]; norm_num) (by rw [rhoHigh_def]; norm_num)
  have h0 : (0 : ℝ) ∈ Icc (denomR rhoHigh) (denomR rhoLow) :=
    ⟨denomR_rhoHigh_neg.le, denomR_rhoLow_pos.le⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hle hcont h0
  refine ⟨r, ⟨lt_of_le_of_ne hr_mem.1 ?_, lt_of_le_of_ne hr_mem.2 ?_⟩, hr_eq⟩
  · rintro rfl; linarith [denomR_rhoLow_pos]
  · rintro rfl; linarith [denomR_rhoHigh_neg]

/-- The unique dominant pole `ρ ∈ (rhoLow, rhoHigh)` of the Arndt-Carlitz
generating functions inside `Metric.ball 0 radiusR`. -/
noncomputable def rho : ℝ := Classical.choose exists_rho_in_Ioo

/-- Definitional unfolding of `rho`. -/
theorem rho_def : rho = Classical.choose exists_rho_in_Ioo := rfl

/-- Certified enclosure `rho ∈ Ioo rhoLow rhoHigh`. -/
theorem rho_mem_Ioo : rho ∈ Ioo rhoLow rhoHigh :=
  (Classical.choose_spec exists_rho_in_Ioo).1

/-- Positivity `0 < rho`. -/
theorem rho_pos : 0 < rho := by
  have := rho_mem_Ioo.1; rw [rhoLow_def] at this; linarith

/-- `rho < radiusR` (`radiusR = 17 / 25 = 0.68`). -/
theorem rho_lt_radiusR : rho < radiusR := by
  have := rho_mem_Ioo.2; rw [rhoHigh_def] at this; rw [radiusR_def]; linarith

/-- `(rho : ℂ) ∈ Metric.ball 0 radiusR`. -/
theorem rho_mem_ball_radiusR : (rho : ℂ) ∈ ball (0 : ℂ) radiusR := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg rho_pos.le]
  exact rho_lt_radiusR

/-- `(rho : ℂ) ∈ Metric.ball 0 1`. -/
theorem rho_mem_ball_one : (rho : ℂ) ∈ ball (0 : ℂ) 1 := by
  have h := rho_mem_ball_radiusR
  rw [mem_ball_zero_iff] at h ⊢
  exact h.trans (by rw [radiusR_def]; norm_num)

/-- Vanishing `denomR rho = 0`. -/
theorem denomR_rho : denomR rho = 0 :=
  (Classical.choose_spec exists_rho_in_Ioo).2

/-- Vanishing `denomC (rho : ℂ) = 0`. -/
theorem denomC_rho : denomC (rho : ℂ) = 0 := by
  rw [denomC_ofReal, denomR_rho, Complex.ofReal_zero]

private lemma denomC_zero_eq_one : denomC 0 = 1 := by
  simp [denomC_def, alpha1C_def, alphaZZC_def, beta1C_def,
    betaZZC_def, beta1Term_def, betaZZTerm_def]

/-- Simplicity of the zero at `(rho : ℂ)`: `analyticOrderNatAt denomC (rho : ℂ) = 1`. -/
theorem analyticOrderNatAt_denomC_rho : analyticOrderNatAt denomC (rho : ℂ) = 1 := by
  have hcb : closedBall (0 : ℂ) radiusR ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball (by rw [radiusR_def]; norm_num)
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) radiusR :=
    mem_closedBall_self (by rw [radiusR_def]; norm_num)
  have h0_ne : denomC 0 ≠ 0 := by rw [denomC_zero_eq_one]; norm_num
  obtain ⟨S, hS_mem, hS_sum⟩ :=
    (analyticOnNhd_denomC.mono hcb).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
      h0_mem h0_ne
  have hS_one : ∑ z ∈ S, analyticOrderNatAt denomC z = 1 := by
    rw [← hS_sum, finsum_analyticOrderNatAt_denomC_eq_one]
  have hrho_S : (rho : ℂ) ∈ S := (hS_mem (rho : ℂ)).mpr ⟨rho_mem_ball_radiusR, denomC_rho⟩
  have hA : AnalyticAt ℂ denomC (rho : ℂ) := analyticOnNhd_denomC (rho : ℂ) rho_mem_ball_one
  have hne_top : analyticOrderAt denomC (rho : ℂ) ≠ ⊤ := by
    refine analyticOnNhd_denomC.analyticOrderAt_ne_top_of_isPreconnected
      (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) rho_mem_ball_one ?_
    rw [analyticOrderAt_eq_zero.mpr (.inr h0_ne)]
    exact WithTop.zero_ne_top
  have hord_ne0 : analyticOrderNatAt denomC (rho : ℂ) ≠ 0 := by
    rw [analyticOrderNatAt]
    cases hord : analyticOrderAt denomC (rho : ℂ) with
    | top => exact absurd hord hne_top
    | coe n =>
      rw [ENat.toNat_natCast]
      rintro rfl
      exact (hA.analyticOrderAt_eq_zero.mp hord) denomC_rho
  have hord_le : analyticOrderNatAt denomC (rho : ℂ) ≤ 1 := by
    rw [← hS_one]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hrho_S
  omega

/-- Nonvanishing of the complex derivative `deriv denomC (rho : ℂ) ≠ 0`. -/
theorem deriv_denomC_rho_ne_zero : deriv denomC (rho : ℂ) ≠ 0 := by
  intro hd0
  have hA : AnalyticAt ℂ denomC (rho : ℂ) := analyticOnNhd_denomC (rho : ℂ) rho_mem_ball_one
  have h1 : analyticOrderAt denomC (rho : ℂ) = 1 := by
    have h := analyticOrderNatAt_denomC_rho
    have hne : analyticOrderAt denomC (rho : ℂ) ≠ ⊤ := by
      refine analyticOnNhd_denomC.analyticOrderAt_ne_top_of_isPreconnected
        (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) rho_mem_ball_one ?_
      rw [analyticOrderAt_eq_zero.mpr (.inr (by rw [denomC_zero_eq_one]; norm_num))]
      exact WithTop.zero_ne_top
    rw [analyticOrderNatAt] at h
    cases hord : analyticOrderAt denomC (rho : ℂ) with
    | top => exact absurd hord hne
    | coe n =>
      rw [hord, ENat.toNat_natCast] at h
      subst h
      rfl
  have hnot1 : analyticOrderAt denomC (rho : ℂ) ≠ 1 := by
    have hslope : dslope denomC (rho : ℂ) (rho : ℂ) = 0 := by simp [dslope_same, hd0]
    have hAd : AnalyticAt ℂ (dslope denomC (rho : ℂ)) (rho : ℂ) := hA.dslope (rho : ℂ)
    have hord_d : 1 ≤ analyticOrderAt (dslope denomC (rho : ℂ)) (rho : ℂ) := by
      cases hord : analyticOrderAt (dslope denomC (rho : ℂ)) (rho : ℂ) with
      | top => exact le_top
      | coe n =>
        rcases eq_or_ne n 0 with rfl | hn0
        · exact False.elim ((hAd.analyticOrderAt_eq_zero.mp hord) hslope)
        · exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
    let lin : ℂ → ℂ := id - fun _ => (rho : ℂ)
    have hAlin : AnalyticAt ℂ lin (rho : ℂ) := analyticAt_id.sub analyticAt_const
    have hmul : denomC = lin * dslope denomC (rho : ℂ) := by
      ext z; dsimp only [Pi.mul_apply, lin, Pi.sub_apply, id_eq]
      by_cases hz : z = (rho : ℂ)
      · subst hz; simp [denomC_rho]
      · simp [dslope_of_ne _ hz, slope_def_field, denomC_rho,
          mul_div_cancel₀ _ (sub_ne_zero.mpr hz)]
    have hlin : analyticOrderAt lin (rho : ℂ) = 1 :=
      hAlin.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
        (by simp [lin]) (by simp [lin])
    rw [hmul, analyticOrderAt_mul hAlin hAd, hlin]
    intro heq
    have h2le1 : (1 : ℕ∞) + 1 ≤ (1 : ℕ∞) := (add_le_add_right hord_d 1).trans_eq heq
    exact absurd h2le1 (by decide)
  exact hnot1 h1

/-- Uniqueness of the zero of `denomC` inside `Metric.ball 0 radiusR`: any zero in
`Metric.ball 0 radiusR` equals `(rho : ℂ)`. -/
theorem rho_unique_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) radiusR) (h0 : denomC z = 0) :
    z = (rho : ℂ) := by
  have hcb : closedBall (0 : ℂ) radiusR ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball (by rw [radiusR_def]; norm_num)
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) radiusR :=
    mem_closedBall_self (by rw [radiusR_def]; norm_num)
  have h0_ne : denomC 0 ≠ 0 := by rw [denomC_zero_eq_one]; norm_num
  obtain ⟨S, hS_mem, hS_sum⟩ :=
    (analyticOnNhd_denomC.mono hcb).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
      h0_mem h0_ne
  have hS_one : ∑ w ∈ S, analyticOrderNatAt denomC w = 1 := by
    rw [← hS_sum, finsum_analyticOrderNatAt_denomC_eq_one]
  have hz_S : z ∈ S := (hS_mem z).mpr ⟨hz, h0⟩
  have hrho_S : (rho : ℂ) ∈ S := (hS_mem (rho : ℂ)).mpr ⟨rho_mem_ball_radiusR, denomC_rho⟩
  by_contra hne
  have hge : analyticOrderNatAt denomC (rho : ℂ) + analyticOrderNatAt denomC z ≤
      ∑ w ∈ S, analyticOrderNatAt denomC w := by
    have hsub : {(rho : ℂ), z} ⊆ S := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hsum2 : ∑ w ∈ {(rho : ℂ), z}, analyticOrderNatAt denomC w =
        analyticOrderNatAt denomC (rho : ℂ) + analyticOrderNatAt denomC z :=
      Finset.sum_pair (Ne.symm hne)
    rw [← hsum2]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have hz_ord : analyticOrderNatAt denomC z ≠ 0 := by
    have hz_ball1 : z ∈ ball (0 : ℂ) 1 := hcb (ball_subset_closedBall hz)
    have hAz : AnalyticAt ℂ denomC z := analyticOnNhd_denomC z hz_ball1
    have hne_top : analyticOrderAt denomC z ≠ ⊤ := by
      refine analyticOnNhd_denomC.analyticOrderAt_ne_top_of_isPreconnected
        (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hz_ball1 ?_
      rw [analyticOrderAt_eq_zero.mpr (.inr (by rw [denomC_zero_eq_one]; norm_num))]
      exact WithTop.zero_ne_top
    rw [analyticOrderNatAt]
    cases hord : analyticOrderAt denomC z with
    | top => exact absurd hord hne_top
    | coe n =>
      rw [ENat.toNat_natCast]
      rintro rfl
      exact (hAz.analyticOrderAt_eq_zero.mp hord) h0
  rw [hS_one, analyticOrderNatAt_denomC_rho] at hge
  omega

/-- Nonvanishing `denomC z ≠ 0` throughout `Metric.ball 0 radiusR \ {(rho : ℂ)}`. -/
theorem denomC_ne_zero_of_mem_ball_sub {z : ℂ} (hz : z ∈ ball (0 : ℂ) radiusR \ {(rho : ℂ)}) :
    denomC z ≠ 0 :=
  fun h0 => hz.2 (mem_singleton_iff.mpr (rho_unique_ball hz.1 h0))

/-! ### Derivative enclosure `deriv denomR rho ∈ [-18.931495507, -18.931495504]` and numerators -/

private lemma norm_denomC_le_on_seven_tenths {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (7 / 10)) :
    ‖denomC w‖ ≤ 106000 := by
  rw [mem_closedBall_zero_iff] at hw
  have h1w : (3 / 10 : ℝ) ≤ ‖1 - w‖ := by
    have h1 : (3 / 10 : ℝ) ≤ ‖(1 : ℂ)‖ - ‖w‖ := by rw [norm_one]; linarith
    exact h1.trans (norm_sub_norm_le 1 w)
  have hw_div : ‖w / (1 - w)‖ ≤ 7 / 3 := by
    rw [norm_div, div_le_iff₀ (by linarith)]; linarith
  have hprod_lb : ∀ (f : ℕ → ℕ) (hf : ∀ l, l + 1 ≤ f l) (s : ℕ),
      (9 / 100 : ℝ) * (13 / 20 : ℝ) ^ s ≤ ‖∏ l ∈ Finset.range s, (1 - w ^ f l)‖ := by
    intro f hf s
    have hfac : ∀ l : ℕ, (3 / 10 : ℝ) ≤ ‖1 - w ^ f l‖ := by
      intro l
      have hfl : 1 ≤ f l := by have := hf l; omega
      have h1 := norm_one_sub_pow_ge hw (m := f l)
      have h2 : (7 / 10 : ℝ) ^ f l ≤ 7 / 10 := by
        simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 7 / 10) (by norm_num) hfl
      linarith
    have hfac_ge2 : ∀ l : ℕ, 2 ≤ l → (13 / 20 : ℝ) ≤ ‖1 - w ^ f l‖ := by
      intro l hl
      have hfl : 3 ≤ f l := by have := hf l; omega
      have h1 := norm_one_sub_pow_ge hw (m := f l)
      have h2 : (7 / 10 : ℝ) ^ f l ≤ (7 / 10 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hfl
      norm_num at h2
      linarith
    have h_ind : ∀ s : ℕ,
        (if s = 0 then (1 : ℝ) else if s = 1 then 3 / 10 else (9 / 100 : ℝ) * (13 / 20 : ℝ) ^ s) ≤
          ‖∏ l ∈ Finset.range s, (1 - w ^ f l)‖ := by
      intro s; induction s with
      | zero => simp
      | succ s ih =>
        rw [Finset.prod_range_succ, norm_mul]
        rcases eq_or_ne s 0 with rfl | hs0
        · simp only [Finset.range_zero, Finset.prod_empty, norm_one, one_mul, zero_add,
            one_ne_zero, ↓reduceIte]
          exact hfac 0
        · rcases eq_or_ne s 1 with rfl | hs1
          · simp only [Finset.range_one, Finset.prod_singleton, Nat.reduceAdd, OfNat.ofNat_ne_zero,
              OfNat.ofNat_ne_one, ↓reduceIte]
            have h0 := hfac 0; have h1 := hfac 1
            have : (9 / 100 : ℝ) * (13 / 20 : ℝ) ^ 2 ≤ (3 / 10 : ℝ) * (3 / 10 : ℝ) := by norm_num
            nlinarith [norm_nonneg (1 - w ^ f 0), norm_nonneg (1 - w ^ f 1)]
          · have hs2 : 2 ≤ s := by omega
            have hne0 : s + 1 ≠ 0 := by omega
            have hne1 : s + 1 ≠ 1 := by omega
            simp only [hs0, hs1, hne0, hne1, ↓reduceIte] at ih ⊢
            have h1 := hfac_ge2 s hs2
            rw [pow_succ, ← mul_assoc]
            exact mul_le_mul ih h1 (by norm_num) (norm_nonneg _)
    refine le_trans ?_ (h_ind s)
    split_ifs with hs0 hs1
    · subst hs0; norm_num
    · subst hs1; norm_num
    · exact le_rfl
  have hgeom : Summable fun k : ℕ => (30 : ℝ) * (4 / 5 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hgeom_sum : (∑' k : ℕ, (30 : ℝ) * (4 / 5 : ℝ) ^ k) = 150 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have ha1 : ‖alpha1C w‖ ≤ 350 := by
    have ht : ∀ k : ℕ, ‖alpha1Term w k‖ ≤ (30 : ℝ) * (4 / 5 : ℝ) ^ k := by
      intro k
      rw [alpha1Term_def, norm_div, norm_mul, norm_pow]
      have h1 : (3 / 10 : ℝ) ≤ ‖1 - w ^ (2 * k + 2)‖ := by
        have := norm_one_sub_pow_ge hw (m := 2 * k + 2)
        have : (7 / 10 : ℝ) ^ (2 * k + 2) ≤ 7 / 10 := by
          simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 7 / 10) (by norm_num)
            (by omega : 1 ≤ 2 * k + 2)
        linarith
      have h2 := hprod_lb (fun l => 2 * l + 1) (fun l => by omega) k
      have hnum : ‖w‖ ^ (2 * k + 2) ≤ (49 / 100 : ℝ) * ((4 / 5 : ℝ) * (13 / 20 : ℝ)) ^ k := by
        calc ‖w‖ ^ (2 * k + 2)
            ≤ (7 / 10 : ℝ) ^ (2 * k + 2) := pow_le_pow_left₀ (norm_nonneg _) hw _
          _ = (49 / 100 : ℝ) * (49 / 100 : ℝ) ^ k := by
              rw [show 2 * k + 2 = 2 + 2 * k by omega, pow_add, pow_mul]; norm_num
          _ ≤ (49 / 100 : ℝ) * ((4 / 5 : ℝ) * (13 / 20 : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by norm_num)
      calc ‖w‖ ^ (2 * k + 2) /
            (‖1 - w ^ (2 * k + 2)‖ * ‖∏ l ∈ Finset.range k, (1 - w ^ (2 * l + 1))‖)
          ≤ ((49 / 100 : ℝ) * ((4 / 5 : ℝ) * (13 / 20 : ℝ)) ^ k) /
              ((3 / 10 : ℝ) * ((9 / 100 : ℝ) * (13 / 20 : ℝ) ^ k)) :=
            div_le_div₀ (by positivity) hnum (by positivity)
              (mul_le_mul h1 h2 (by positivity) (by positivity))
        _ ≤ (30 : ℝ) * (4 / 5 : ℝ) ^ k := by
            rw [mul_pow, div_le_iff₀ (by positivity)]
            nlinarith [show (0 : ℝ) ≤ (4 / 5 : ℝ) ^ k * (13 / 20 : ℝ) ^ k by positivity]
    have hnorm : Summable fun k : ℕ => ‖alpha1Term w k‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ht hgeom
    rw [alpha1C_def, norm_mul]
    have hts : ‖∑' k, alpha1Term w k‖ ≤ 150 :=
      (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum ht hgeom).trans_eq hgeom_sum)
    nlinarith [norm_nonneg (w / (1 - w)), norm_nonneg (∑' k, alpha1Term w k)]
  have hazz : ‖alphaZZC w‖ ≤ 350 := by
    have ht : ∀ k : ℕ, ‖alphaZZTerm w k‖ ≤ (30 : ℝ) * (4 / 5 : ℝ) ^ k := by
      intro k
      rw [alphaZZTerm_def, norm_div, norm_mul, norm_pow]
      have h1 : (3 / 10 : ℝ) ≤ ‖1 - w ^ (2 * k + 3)‖ := by
        have := norm_one_sub_pow_ge hw (m := 2 * k + 3)
        have : (7 / 10 : ℝ) ^ (2 * k + 3) ≤ 7 / 10 := by
          simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 7 / 10) (by norm_num)
            (by omega : 1 ≤ 2 * k + 3)
        linarith
      have h2 := hprod_lb (fun l => 2 * l + 2) (fun l => by omega) k
      have hnum : ‖w‖ ^ (2 * k + 3) ≤ (49 / 100 : ℝ) * ((4 / 5 : ℝ) * (13 / 20 : ℝ)) ^ k := by
        calc ‖w‖ ^ (2 * k + 3)
            ≤ (7 / 10 : ℝ) ^ (2 * k + 3) := pow_le_pow_left₀ (norm_nonneg _) hw _
          _ ≤ (7 / 10 : ℝ) ^ (2 * k + 2) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = (49 / 100 : ℝ) * (49 / 100 : ℝ) ^ k := by
              rw [show 2 * k + 2 = 2 + 2 * k by omega, pow_add, pow_mul]; norm_num
          _ ≤ (49 / 100 : ℝ) * ((4 / 5 : ℝ) * (13 / 20 : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by norm_num)
      calc ‖w‖ ^ (2 * k + 3) /
            (‖1 - w ^ (2 * k + 3)‖ * ‖∏ l ∈ Finset.range k, (1 - w ^ (2 * l + 2))‖)
          ≤ ((49 / 100 : ℝ) * ((4 / 5 : ℝ) * (13 / 20 : ℝ)) ^ k) /
              ((3 / 10 : ℝ) * ((9 / 100 : ℝ) * (13 / 20 : ℝ) ^ k)) :=
            div_le_div₀ (by positivity) hnum (by positivity)
              (mul_le_mul h1 h2 (by positivity) (by positivity))
        _ ≤ (30 : ℝ) * (4 / 5 : ℝ) ^ k := by
            rw [mul_pow, div_le_iff₀ (by positivity)]
            nlinarith [show (0 : ℝ) ≤ (4 / 5 : ℝ) ^ k * (13 / 20 : ℝ) ^ k by positivity]
    have hnorm : Summable fun k : ℕ => ‖alphaZZTerm w k‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ht hgeom
    rw [alphaZZC_def, norm_mul]
    have hts : ‖∑' k, alphaZZTerm w k‖ ≤ 150 :=
      (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum ht hgeom).trans_eq hgeom_sum)
    nlinarith [norm_nonneg (w / (1 - w)), norm_nonneg (∑' k, alphaZZTerm w k)]
  have hb1 : ‖beta1C w‖ ≤ 150 := by
    have ht : ∀ k : ℕ, ‖beta1Term w k‖ ≤ (30 : ℝ) * (4 / 5 : ℝ) ^ k := by
      intro k
      rw [beta1Term_def, norm_neg, norm_div, norm_pow]
      have h2 := hprod_lb (fun l => 2 * l + 1) (fun l => by omega) (k + 1)
      have hnum : ‖w‖ ^ (2 * k + 1) ≤ (7 / 10 : ℝ) * ((4 / 5 : ℝ) * (13 / 20 : ℝ)) ^ k := by
        calc ‖w‖ ^ (2 * k + 1)
            ≤ (7 / 10 : ℝ) ^ (2 * k + 1) := pow_le_pow_left₀ (norm_nonneg _) hw _
          _ = (7 / 10 : ℝ) * (49 / 100 : ℝ) ^ k := by
              rw [show 2 * k + 1 = 1 + 2 * k by omega, pow_add, pow_mul]; norm_num
          _ ≤ (7 / 10 : ℝ) * ((4 / 5 : ℝ) * (13 / 20 : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by norm_num)
      calc ‖w‖ ^ (2 * k + 1) / ‖∏ l ∈ Finset.range (k + 1), (1 - w ^ (2 * l + 1))‖
          ≤ ((7 / 10 : ℝ) * ((4 / 5 : ℝ) * (13 / 20 : ℝ)) ^ k) /
              ((9 / 100 : ℝ) * (13 / 20 : ℝ) ^ (k + 1)) :=
            div_le_div₀ (by positivity) hnum (by positivity) h2
        _ ≤ (30 : ℝ) * (4 / 5 : ℝ) ^ k := by
            rw [mul_pow, pow_succ', div_le_iff₀ (by positivity)]
            nlinarith [show (0 : ℝ) ≤ (4 / 5 : ℝ) ^ k * (13 / 20 : ℝ) ^ k by positivity]
    have hnorm : Summable fun k : ℕ => ‖beta1Term w k‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ht hgeom
    rw [beta1C_def]
    exact (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum ht hgeom).trans_eq hgeom_sum)
  have hbzz : ‖betaZZC w‖ ≤ 150 := by
    have ht : ∀ k : ℕ, ‖betaZZTerm w k‖ ≤ (30 : ℝ) * (4 / 5 : ℝ) ^ k := by
      intro k
      rw [betaZZTerm_def, norm_neg, norm_div, norm_pow]
      have h2 := hprod_lb (fun l => 2 * l + 2) (fun l => by omega) (k + 1)
      have hnum : ‖w‖ ^ (2 * k + 2) ≤ (7 / 10 : ℝ) * ((4 / 5 : ℝ) * (13 / 20 : ℝ)) ^ k := by
        calc ‖w‖ ^ (2 * k + 2)
            ≤ (7 / 10 : ℝ) ^ (2 * k + 2) := pow_le_pow_left₀ (norm_nonneg _) hw _
          _ ≤ (7 / 10 : ℝ) ^ (2 * k + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = (7 / 10 : ℝ) * (49 / 100 : ℝ) ^ k := by
              rw [show 2 * k + 1 = 1 + 2 * k by omega, pow_add, pow_mul]; norm_num
          _ ≤ (7 / 10 : ℝ) * ((4 / 5 : ℝ) * (13 / 20 : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by norm_num)
      calc ‖w‖ ^ (2 * k + 2) / ‖∏ l ∈ Finset.range (k + 1), (1 - w ^ (2 * l + 2))‖
          ≤ ((7 / 10 : ℝ) * ((4 / 5 : ℝ) * (13 / 20 : ℝ)) ^ k) /
              ((9 / 100 : ℝ) * (13 / 20 : ℝ) ^ (k + 1)) :=
            div_le_div₀ (by positivity) hnum (by positivity) h2
        _ ≤ (30 : ℝ) * (4 / 5 : ℝ) ^ k := by
            rw [mul_pow, pow_succ', div_le_iff₀ (by positivity)]
            nlinarith [show (0 : ℝ) ≤ (4 / 5 : ℝ) ^ k * (13 / 20 : ℝ) ^ k by positivity]
    have hnorm : Summable fun k : ℕ => ‖betaZZTerm w k‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ht hgeom
    rw [betaZZC_def]
    exact (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum ht hgeom).trans_eq hgeom_sum)
  rw [denomC_def]
  calc
    ‖1 - alpha1C w - betaZZC w + betaZZC w * alpha1C w - alphaZZC w * beta1C w‖
        ≤ ‖1 - alpha1C w - betaZZC w + betaZZC w * alpha1C w‖ + ‖alphaZZC w * beta1C w‖ :=
          norm_sub_le _ _
    _ ≤ ‖1 - alpha1C w - betaZZC w‖ + ‖betaZZC w * alpha1C w‖ + ‖alphaZZC w * beta1C w‖ := by
          linarith [norm_add_le (1 - alpha1C w - betaZZC w) (betaZZC w * alpha1C w)]
    _ ≤ ‖1 - alpha1C w‖ + ‖betaZZC w‖ + ‖betaZZC w‖ * ‖alpha1C w‖ +
          ‖alphaZZC w‖ * ‖beta1C w‖ := by
          rw [norm_mul, norm_mul]; linarith [norm_sub_le (1 - alpha1C w) (betaZZC w)]
    _ ≤ (‖(1 : ℂ)‖ + ‖alpha1C w‖) + ‖betaZZC w‖ + ‖betaZZC w‖ * ‖alpha1C w‖ +
          ‖alphaZZC w‖ * ‖beta1C w‖ := by
          linarith [norm_sub_le (1 : ℂ) (alpha1C w)]
    _ ≤ 106000 := by
          rw [norm_one]
          nlinarith [norm_nonneg (alpha1C w), norm_nonneg (alphaZZC w),
            norm_nonneg (beta1C w), norm_nonneg (betaZZC w)]

private lemma norm_second_deriv_denomC_le {z : ℂ} (hz : z ∈ closedBall (rho : ℂ) (1 / 50)) :
    ‖deriv (deriv denomC) z‖ ≤ 530000000 := by
  have hdiff1 : DifferentiableOn ℂ denomC (ball (0 : ℂ) 1) :=
    analyticOnNhd_denomC.differentiableOn
  have hdiff2 : DifferentiableOn ℂ (deriv denomC) (ball (0 : ℂ) 1) :=
    hdiff1.deriv isOpen_ball
  have hsub1 : ∀ w ∈ closedBall (0 : ℂ) radiusR,
      closedBall w (1 / 100) ⊆ closedBall (0 : ℂ) (7 / 10) := by
    intro w hw u hu
    rw [mem_closedBall_zero_iff, radiusR_def] at hw
    rw [mem_closedBall, dist_eq_norm] at hu
    rw [mem_closedBall_zero_iff]
    have : ‖u‖ ≤ ‖u - w‖ + ‖w‖ := by simpa using norm_add_le (u - w) w
    linarith
  have hsub1_ball : ∀ w ∈ closedBall (0 : ℂ) radiusR,
      closedBall w (1 / 100) ⊆ ball (0 : ℂ) 1 := by
    intro w hw u hu
    have := hsub1 w hw hu
    rw [mem_closedBall_zero_iff] at this
    rw [mem_ball_zero_iff]; linarith
  have hd1_le : ∀ w ∈ closedBall (0 : ℂ) radiusR, ‖deriv denomC w‖ ≤ 10600000 := by
    intro w hw
    have h := TauCeti.norm_deriv_le_of_forall_mem_closedBall_norm_le hdiff1 (c := w)
      (r := 1 / 100) (M := 106000) (by norm_num) (hsub1_ball w hw)
      (fun u hu => norm_denomC_le_on_seven_tenths (hsub1 w hw hu))
    linarith
  have hsub2 : closedBall z (1 / 50) ⊆ closedBall (0 : ℂ) radiusR := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm] at hz hu
    rw [mem_closedBall_zero_iff, radiusR_def]
    have hrho_norm : ‖(rho : ℂ)‖ ≤ 63 / 100 := by
      rw [Complex.norm_real, Real.norm_of_nonneg rho_pos.le]
      have := rho_mem_Ioo.2; rw [rhoHigh_def] at this; linarith
    have ha : ‖u‖ ≤ ‖u - z‖ + ‖z‖ := by simpa using norm_add_le (u - z) z
    have hb : ‖z‖ ≤ ‖z - (rho : ℂ)‖ + ‖(rho : ℂ)‖ := by
      simpa using norm_add_le (z - (rho : ℂ)) (rho : ℂ)
    linarith
  have hsub2_ball : closedBall z (1 / 50) ⊆ ball (0 : ℂ) 1 :=
    hsub2.trans (closedBall_subset_ball (by rw [radiusR_def]; norm_num))
  have h2 := TauCeti.norm_deriv_le_of_forall_mem_closedBall_norm_le hdiff2 (c := z)
    (r := 1 / 50) (M := 10600000) (by norm_num) hsub2_ball
    (fun u hu => hd1_le u (hsub2 hu))
  linarith

private lemma hasDerivAt_re_of_hasDerivAt {g : ℝ → ℂ} {w : ℂ} {x : ℝ}
    (hg : HasDerivAt g w x) : HasDerivAt (fun y : ℝ => (g y).re) w.re x := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hg ⊢
  have h1 := (Complex.continuous_re.tendsto w).comp hg
  refine h1.congr fun t => ?_
  simp only [Function.comp_apply, Complex.smul_re, Complex.sub_re, smul_eq_mul]

private lemma hasDerivAt_ofReal_one (x : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (tendsto_const_nhds (x := (1 : ℂ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Set.mem_compl_singleton_iff] at ht
  change 1 = t⁻¹ • (((x + t : ℝ) : ℂ) - (x : ℂ))
  rw [Complex.ofReal_add, add_sub_cancel_left, Complex.real_smul, Complex.ofReal_inv,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht)]

private lemma hasDerivAt_denomR_fst {x : ℝ} (hx : (x : ℂ) ∈ ball (0 : ℂ) 1) :
    HasDerivAt denomR (deriv denomC (x : ℂ)).re x := by
  have hd1 : HasDerivAt denomC (deriv denomC (x : ℂ)) (x : ℂ) :=
    (analyticOnNhd_denomC.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
  have hcomp1 : HasDerivAt (fun y : ℝ => (denomR y : ℂ)) (deriv denomC (x : ℂ)) x := by
    have h := hd1.comp x (hasDerivAt_ofReal_one x)
    rw [mul_one] at h
    have hfun : denomC ∘ (fun y : ℝ => (y : ℂ)) = fun y : ℝ => (denomR y : ℂ) :=
      funext denomC_ofReal
    rwa [hfun] at h
  simpa [Complex.ofReal_re] using hasDerivAt_re_of_hasDerivAt hcomp1

private lemma hasDerivAt_denomR {x : ℝ} (hx : (x : ℂ) ∈ ball (0 : ℂ) 1) :
    HasDerivAt denomR (deriv denomC (x : ℂ)).re x ∧
      HasDerivAt (deriv denomR) (deriv (deriv denomC) (x : ℂ)).re x := by
  have hdiff2 : DifferentiableOn ℂ (deriv denomC) (ball (0 : ℂ) 1) :=
    analyticOnNhd_denomC.differentiableOn.deriv isOpen_ball
  have hd2 : HasDerivAt (deriv denomC) (deriv (deriv denomC) (x : ℂ)) (x : ℂ) :=
    (hdiff2.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
  have hcomp2 :
      HasDerivAt (fun y : ℝ => deriv denomC (y : ℂ)) (deriv (deriv denomC) (x : ℂ)) x := by
    have h := hd2.comp x (hasDerivAt_ofReal_one x); rwa [mul_one] at h
  have hre2_aux := hasDerivAt_re_of_hasDerivAt hcomp2
  have hev : deriv denomR =ᶠ[𝓝 x] fun y : ℝ => (deriv denomC (y : ℂ)).re := by
    filter_upwards [Continuous.tendsto Complex.continuous_ofReal x (isOpen_ball.mem_nhds hx)]
      with y hy
    exact (hasDerivAt_denomR_fst hy).deriv
  exact ⟨hasDerivAt_denomR_fst hx, hre2_aux.congr_of_eventuallyEq hev⟩

/-- Certified enclosure `deriv denomR rho ∈ [-18.931495507, -18.931495504]`. -/
theorem deriv_denomR_rho_mem :
    deriv denomR rho ∈ Icc (-18931495507 / 10 ^ 9) (-18931495504 / 10 ^ 9) := by
  let h : ℝ := 1 / (10 : ℝ) ^ 18
  have hh_pos : 0 < h := by dsimp only [h]; norm_num
  have hminus_mem : ivRhoMinus.Mem (rho - h) := by
    dsimp only [ivRhoMinus, RInt.Mem, h]
    have h1 := rho_mem_Ioo.1; have h2 := rho_mem_Ioo.2
    rw [rhoLow_def] at h1; rw [rhoHigh_def] at h2; rw [scale1DR]
    constructor <;> norm_num at * <;> linarith
  have hplus_mem : ivRhoPlus.Mem (rho + h) := by
    dsimp only [ivRhoPlus, RInt.Mem, h]
    have h1 := rho_mem_Ioo.1; have h2 := rho_mem_Ioo.2
    rw [rhoLow_def] at h1; rw [rhoHigh_def] at h2; rw [scale1DR]
    constructor <;> norm_num at * <;> linarith
  have hm_minus := (evalR1D_sound hminus_mem cert_rhoMinus.1).1
  have hm_plus := (evalR1D_sound hplus_mem cert_rhoPlus.1).1
  have hval_minus : (189314955056 * 10 ^ 12 : ℝ) / scale1DR ≤ denomR (rho - h) ∧
      denomR (rho - h) ≤ (189314955059 * 10 ^ 12 : ℝ) / scale1DR :=
    ⟨le_trans (div_le_div_of_nonneg_right (by exact_mod_cast cert_rhoMinus.2.1) scale1DR_pos.le)
      hm_minus.1,
     hm_minus.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast cert_rhoMinus.2.2) scale1DR_pos.le)⟩
  have hval_plus : (-189314955059 * 10 ^ 12 : ℝ) / scale1DR ≤ denomR (rho + h) ∧
      denomR (rho + h) ≤ (-189314955056 * 10 ^ 12 : ℝ) / scale1DR :=
    ⟨le_trans (div_le_div_of_nonneg_right (by exact_mod_cast cert_rhoPlus.2.1) scale1DR_pos.le)
      hm_plus.1,
     hm_plus.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast cert_rhoPlus.2.2) scale1DR_pos.le)⟩
  have hball_seg : ∀ x ∈ Icc (rho - h) (rho + h), (x : ℂ) ∈ closedBall (rho : ℂ) (1 / 50) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    have hh_le : h ≤ 1 / 50 := by dsimp only [h]; norm_num
    exact ⟨(by linarith : -(1 / 50 : ℝ) ≤ -h).trans (by linarith [hx.1]),
      (by linarith [hx.2] : x - rho ≤ h).trans hh_le⟩
  have hball1_seg : ∀ x ∈ Icc (rho - h) (rho + h), (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    intro x hx
    have h1 := hball_seg x hx
    rw [mem_closedBall, dist_eq_norm] at h1
    rw [mem_ball_zero_iff]
    have hrho_n : ‖(rho : ℂ)‖ ≤ 63 / 100 := by
      rw [Complex.norm_real, Real.norm_of_nonneg rho_pos.le]
      have := rho_mem_Ioo.2; rw [rhoHigh_def] at this; linarith
    have : ‖(x : ℂ)‖ ≤ ‖(x : ℂ) - (rho : ℂ)‖ + ‖(rho : ℂ)‖ := by
      simpa using norm_add_le ((x : ℂ) - (rho : ℂ)) (rho : ℂ)
    linarith
  have hcont1 : ContinuousOn denomR (Icc (rho - h) (rho + h)) :=
    fun x hx => (hasDerivAt_denomR_fst (hball1_seg x hx)).continuousAt.continuousWithinAt
  have hdiff1 : DifferentiableOn ℝ denomR (Ioo (rho - h) (rho + h)) := fun x hx =>
    (hasDerivAt_denomR_fst (hball1_seg x (Ioo_subset_Icc_self hx))).differentiableAt
      |>.differentiableWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    exists_deriv_eq_slope denomR (by linarith : rho - h < rho + h) hcont1 hdiff1
  have hslope : deriv denomR c = (denomR (rho + h) - denomR (rho - h)) / (2 * h) := by
    rw [hc_eq]; congr 1; ring
  have h2_le : ∀ x ∈ Icc (rho - h) (rho + h), |deriv (deriv denomR) x| ≤ 530000000 := by
    intro x hx
    rw [(hasDerivAt_denomR (hball1_seg x hx)).2.deriv]
    exact (Complex.abs_re_le_norm _).trans (norm_second_deriv_denomC_le (hball_seg x hx))
  have hdiff_c : |deriv denomR c - deriv denomR rho| ≤ 530000000 * (2 * h) := by
    rcases lt_trichotomy c rho with hlt | rfl | hgt
    · have hsub_seg : Icc c rho ⊆ Icc (rho - h) (rho + h) := fun x hx =>
        ⟨hc_mem.1.le.trans hx.1, hx.2.trans (by linarith)⟩
      have hcont2 : ContinuousOn (deriv denomR) (Icc c rho) := fun x hx =>
        (hasDerivAt_denomR (hball1_seg x (hsub_seg hx))).2.continuousAt.continuousWithinAt
      have hdiff2 : DifferentiableOn ℝ (deriv denomR) (Ioo c rho) := fun x hx =>
        (hasDerivAt_denomR (hball1_seg x (hsub_seg (Ioo_subset_Icc_self hx)))).2.differentiableAt
          |>.differentiableWithinAt
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (deriv denomR) hlt hcont2 hdiff2
      have hξ_bd := h2_le ξ (hsub_seg (Ioo_subset_Icc_self hξ_mem))
      have hcr : deriv denomR c - deriv denomR rho = deriv (deriv denomR) ξ * (c - rho) := by
        rw [hξ_eq]; field_simp [sub_ne_zero.mpr (ne_of_gt hlt)]; ring
      rw [hcr, abs_mul]
      have hdist : |c - rho| ≤ 2 * h := by
        rw [abs_le]; constructor <;> linarith [hc_mem.1, hc_mem.2]
      exact mul_le_mul hξ_bd hdist (abs_nonneg _) (by norm_num)
    · simp only [sub_self, abs_zero]; positivity
    · have hsub_seg : Icc rho c ⊆ Icc (rho - h) (rho + h) := fun x hx =>
        ⟨(by linarith : rho - h ≤ rho).trans hx.1, hx.2.trans hc_mem.2.le⟩
      have hcont2 : ContinuousOn (deriv denomR) (Icc rho c) := fun x hx =>
        (hasDerivAt_denomR (hball1_seg x (hsub_seg hx))).2.continuousAt.continuousWithinAt
      have hdiff2 : DifferentiableOn ℝ (deriv denomR) (Ioo rho c) := fun x hx =>
        (hasDerivAt_denomR (hball1_seg x (hsub_seg (Ioo_subset_Icc_self hx)))).2.differentiableAt
          |>.differentiableWithinAt
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (deriv denomR) hgt hcont2 hdiff2
      have hξ_bd := h2_le ξ (hsub_seg (Ioo_subset_Icc_self hξ_mem))
      have hcr : deriv denomR c - deriv denomR rho = deriv (deriv denomR) ξ * (c - rho) := by
        rw [hξ_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hgt))]
      rw [hcr, abs_mul]
      have hdist : |c - rho| ≤ 2 * h := by
        rw [abs_le]; constructor <;> linarith [hc_mem.1, hc_mem.2]
      exact mul_le_mul hξ_bd hdist (abs_nonneg _) (by norm_num)
  rw [abs_le, hslope] at hdiff_c
  have hquot_lo :
      -189314955059 / (10 : ℝ) ^ 10 ≤ (denomR (rho + h) - denomR (rho - h)) / (2 * h) := by
    rw [scale1DR] at hval_plus hval_minus
    have h2h : 2 * h = 2 / (10 : ℝ) ^ 18 := by dsimp only [h]; norm_num
    rw [h2h, div_div_eq_mul_div]; linarith [hval_plus.1, hval_minus.2]
  have hquot_hi :
      (denomR (rho + h) - denomR (rho - h)) / (2 * h) ≤ -189314955056 / (10 : ℝ) ^ 10 := by
    rw [scale1DR] at hval_plus hval_minus
    have h2h : 2 * h = 2 / (10 : ℝ) ^ 18 := by dsimp only [h]; norm_num
    rw [h2h, div_div_eq_mul_div]; linarith [hval_plus.2, hval_minus.1]
  have herr : 530000000 * (2 * h) ≤ 106 / (10 : ℝ) ^ 11 := by dsimp only [h]; norm_num
  exact ⟨by linarith, by linarith⟩

/-- Strict negativity `deriv denomR rho < 0`. -/
theorem deriv_denomR_rho_neg : deriv denomR rho < 0 := by
  have := deriv_denomR_rho_mem.2; linarith

/-- Nonvanishing `deriv denomR rho ≠ 0`. -/
theorem deriv_denomR_rho_ne_zero : deriv denomR rho ≠ 0 :=
  ne_of_lt deriv_denomR_rho_neg

private lemma ivRhoBox_mem_rho : ivRhoBox.Mem rho := by
  dsimp only [ivRhoBox, RInt.Mem]
  have h1 := rho_mem_Ioo.1; have h2 := rho_mem_Ioo.2
  rw [rhoLow_def] at h1; rw [rhoHigh_def] at h2; rw [scale1DR]
  constructor <;> norm_num at * <;> linarith

/-- Certified enclosure `num1R rho ∈ [2.167827007134, 2.167827007135]`. -/
theorem num1R_rho_mem :
    num1R rho ∈ Icc (2167827007134 / 10 ^ 12) (2167827007135 / 10 ^ 12) := by
  have hm := (evalR1D_sound ivRhoBox_mem_rho cert_rhoBox.1).2.1
  have hlo : (2167827007134 * 10 ^ 28 : ℝ) ≤ ((evalR1D ivRhoBox).2.1.lo : ℝ) := by
    exact_mod_cast cert_rhoBox.2.1
  have hhi : ((evalR1D ivRhoBox).2.1.hi : ℝ) ≤ (2167827007135 * 10 ^ 28 : ℝ) := by
    exact_mod_cast cert_rhoBox.2.2.1
  dsimp only [RInt.Mem] at hm; rw [scale1DR] at hm
  exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

/-- Certified enclosure `numOddR rho ∈ [2.579626521371, 2.579626521372]`. -/
theorem numOddR_rho_mem :
    numOddR rho ∈ Icc (2579626521371 / 10 ^ 12) (2579626521372 / 10 ^ 12) := by
  have hm := (evalR1D_sound ivRhoBox_mem_rho cert_rhoBox.1).2.2.1
  have hlo : (2579626521371 * 10 ^ 28 : ℝ) ≤ ((evalR1D ivRhoBox).2.2.1.lo : ℝ) := by
    exact_mod_cast cert_rhoBox.2.2.2.1
  have hhi : ((evalR1D ivRhoBox).2.2.1.hi : ℝ) ≤ (2579626521372 * 10 ^ 28 : ℝ) := by
    exact_mod_cast cert_rhoBox.2.2.2.2.1
  dsimp only [RInt.Mem] at hm; rw [scale1DR] at hm
  exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

/-- Certified enclosure `numTotalR rho ∈ [4.747453528505, 4.747453528506]`. -/
theorem numTotalR_rho_mem :
    numTotalR rho ∈ Icc (4747453528505 / 10 ^ 12) (4747453528506 / 10 ^ 12) := by
  have hm := (evalR1D_sound ivRhoBox_mem_rho cert_rhoBox.1).2.2.2
  have hlo : (4747453528505 * 10 ^ 28 : ℝ) ≤ ((evalR1D ivRhoBox).2.2.2.1.lo : ℝ) := by
    exact_mod_cast cert_rhoBox.2.2.2.2.2.1
  have hhi : ((evalR1D ivRhoBox).2.2.2.1.hi : ℝ) ≤ (4747453528506 * 10 ^ 28 : ℝ) := by
    exact_mod_cast cert_rhoBox.2.2.2.2.2.2
  dsimp only [RInt.Mem] at hm; rw [scale1DR] at hm
  exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

/-- Strict positivity `0 < num1R rho` (establishing the prose erratum in Section 4 of
`arXiv:2312.05081v1` that `ρ` is a zero of the denominator rather than the numerator). -/
theorem num1R_rho_pos : 0 < num1R rho := by
  have := num1R_rho_mem.1; linarith

/-- Strict positivity `0 < numOddR rho`. -/
theorem numOddR_rho_pos : 0 < numOddR rho := by
  have := numOddR_rho_mem.1; linarith

/-- Strict positivity `0 < numTotalR rho`. -/
theorem numTotalR_rho_pos : 0 < numTotalR rho := by
  have := numTotalR_rho_mem.1; linarith

end Papers.arxiv_2312_05081
