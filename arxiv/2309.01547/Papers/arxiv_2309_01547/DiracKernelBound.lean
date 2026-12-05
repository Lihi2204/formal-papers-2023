module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. M. Skriganov, "Discrepancies and their means", arXiv:2309.01547 (v1),
https://arxiv.org/abs/2309.01547v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2309_01547.BoxDiscrepancy

import Mathlib.Data.Rat.Cast.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Signed $4 \times 4$ Dirac Kernel and $L^1$ Bound for Erratum 3

This module constructs the zero-sum signed $4 \times 4$ Dirac configuration supported on
$\{0, 1/2, 4/5, 9/10\}^2$ used in the counterexample to the literal $(5/2)^d$ constant in
Lev's equivalence (`\label{eq:23}`–`\label{eq:24}` of `arXiv:2309.01547v1`), and proves the
uniform $L^1$-norm bound $\int_{[0, 1]^2} |K(Z, Y)|\, dY \le \frac{541}{100}$ across all shifts
$Z \in \mathbb{R}^2$.

## Main declarations

* `Papers.arxiv_2309_01547.diracPts`, `Papers.arxiv_2309_01547.diracWt`: the coordinates
  $\{0, 1/2, 4/5, 9/10\}$ and integer $4 \times 4$ signed weights.
* `Papers.arxiv_2309_01547.diracWt_natAbs_le`, `Papers.arxiv_2309_01547.diracWt_pos_sum`,
  `Papers.arxiv_2309_01547.diracWt_neg_sum`, `Papers.arxiv_2309_01547.diracWt_abs_sum`,
  `Papers.arxiv_2309_01547.diracWt_upper3_sum`: combinatorial weight identities.
* `Papers.arxiv_2309_01547.diracDisc`,
  `Papers.arxiv_2309_01547.integral_Icc_abs_diracDisc_le`: shifted signed discrepancy kernel
  and its uniform $L^1$ bound $541 / 100$.
* `Papers.arxiv_2309_01547.setIntegral_Icc_finTwo`: Fubini reduction on $[0, 1]^2$.

## Source correspondence

Supports the refutation of the literal constant $C_{d,q} = (5/2)^d$ on lines 470–482
(`\label{eq:23}`–`\label{eq:24}`) of M. M. Skriganov, *Discrepancies and their means*,
`arXiv:2309.01547v1`.

## Formalization Notes

See `Papers/arxiv_2309_01547/README.md` (`## Formalization Notes`) for the third statement
discrepancy.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2309_01547

/-! ### 1. Signed $4 \times 4$ Dirac Configuration and Combinatorial Weight Identities -/

/-- Rational coordinates $\{0, 1/2, 4/5, 9/10\}$ of the $4 \times 4$ Dirac kernel. -/
def diracPtsQ : Fin 4 → ℚ
  | 0 => 0
  | 1 => 1 / 2
  | 2 => 4 / 5
  | 3 => 9 / 10

/-- Definitional values of `diracPtsQ`. -/
theorem diracPtsQ_def (a : Fin 4) :
    diracPtsQ a = match a with | 0 => 0 | 1 => 1 / 2 | 2 => 4 / 5 | 3 => 9 / 10 := by
  fin_cases a <;> rfl

/-- Real coordinates $\{0, 1/2, 4/5, 9/10\}$ of the $4 \times 4$ Dirac kernel. -/
noncomputable def diracPts (a : Fin 4) : ℝ := (diracPtsQ a : ℝ)

/-- Definitional unfolding of `diracPts`. -/
theorem diracPts_def (a : Fin 4) : diracPts a = (diracPtsQ a : ℝ) := rfl

/-- Evaluation of `diracPts` at index `0`. -/
@[simp] theorem diracPts_zero : diracPts 0 = 0 := by simp [diracPts, diracPtsQ]

/-- Evaluation of `diracPts` at index `1`. -/
@[simp] theorem diracPts_one : diracPts 1 = 1 / 2 := by simp [diracPts, diracPtsQ]

/-- Evaluation of `diracPts` at index `2`. -/
@[simp] theorem diracPts_two : diracPts 2 = 4 / 5 := by simp [diracPts, diracPtsQ]

/-- Evaluation of `diracPts` at index `3`. -/
@[simp] theorem diracPts_three : diracPts 3 = 9 / 10 := by simp [diracPts, diracPtsQ]

/-- Integer weights $w_{a,b}$ of the zero-sum $4 \times 4$ signed Dirac kernel. -/
def diracWt : Fin 4 → Fin 4 → ℤ
  | 0 => ![1, 2, 7, -4]
  | 1 => ![2, 0, 2, -4]
  | 2 => ![7, 2, 14, -17]
  | 3 => ![-4, -4, -17, 13]

/-- Every weight `diracWt a b` has absolute value at most $17$. -/
theorem diracWt_natAbs_le (a b : Fin 4) : (diracWt a b).natAbs ≤ 17 := by
  revert a b; decide

/-- The sum of the positive weights of `diracWt` equals $50$. -/
theorem diracWt_pos_sum :
    ∑ p : Fin 4 × Fin 4, (diracWt p.1 p.2).toNat = 50 := by decide

/-- The sum of the negative parts of `diracWt` equals $50$. -/
theorem diracWt_neg_sum :
    ∑ p : Fin 4 × Fin 4, (-diracWt p.1 p.2).toNat = 50 := by decide

/-- The sum of `|diracWt a b|` over all $16$ entries equals $100$. -/
theorem diracWt_abs_sum :
    ∑ p : Fin 4 × Fin 4, (diracWt p.1 p.2).natAbs = 100 := by decide

/-- The sum of `diracWt a b` over the leading $3 \times 3$ submatrix equals $37$. -/
theorem diracWt_upper3_sum :
    ∑ a : Fin 3, ∑ b : Fin 3, diracWt a.castSucc b.castSucc = 37 := by decide

/-- Shifted discrepancy kernel
$\sum_{a,b} w_{a,b}\, \chi(p_a + Z_0, Y_0)\, \chi(p_b + Z_1, Y_1)$ of the signed $4 \times 4$
configuration. -/
noncomputable def diracDisc (Z Y : Fin 2 → ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4,
    (diracWt a b : ℝ) * fractBoxInd (diracPts a + Z 0) (Y 0) * fractBoxInd (diracPts b + Z 1) (Y 1)

/-- Definitional unfolding of `diracDisc`. -/
theorem diracDisc_def (Z Y : Fin 2 → ℝ) :
    diracDisc Z Y = ∑ a : Fin 4, ∑ b : Fin 4,
      (diracWt a b : ℝ) * fractBoxInd (diracPts a + Z 0) (Y 0) *
        fractBoxInd (diracPts b + Z 1) (Y 1) := rfl

/-! ### 2. Piecewise-Constant Cell Decomposition and $L^1$ Bound -/

private def diracPts10Z : Fin 4 → ℤ
  | 0 => 0
  | 1 => 5
  | 2 => 8
  | 3 => 9

private def intL10Z : Fin 4 → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 5

private def intR10Z : Fin 4 → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | 3 => 10

private def intL (k : Fin 4) : ℚ := (intL10Z k : ℚ) / 10

private def intR (k : Fin 4) : ℚ := (intR10Z k : ℚ) / 10

private def cycIdx (k r : Fin 4) : Fin 4 :=
  ⟨(r.val + (4 - k.val)) % 4, Nat.mod_lt _ (by decide)⟩

private def invCycIdx (k a : Fin 4) : Fin 4 :=
  ⟨(a.val + k.val) % 4, Nat.mod_lt _ (by decide)⟩

private lemma cycIdx_invCycIdx (k a : Fin 4) : cycIdx k (invCycIdx k a) = a := by
  revert k a; decide

private lemma invCycIdx_cycIdx (k m : Fin 4) : invCycIdx k (cycIdx k m) = m := by
  revert k m; decide

private lemma sum_cycIdx (k : Fin 4) (f : Fin 4 → ℝ) :
    ∑ a : Fin 4, f a = ∑ m : Fin 4, f (cycIdx k m) := by
  refine Fintype.sum_equiv
    ⟨invCycIdx k, cycIdx k, cycIdx_invCycIdx k, invCycIdx_cycIdx k⟩
    (fun a ↦ f a) (fun m ↦ f (cycIdx k m)) fun a ↦ ?_
  rw [Equiv.coe_fn_mk, cycIdx_invCycIdx]

private def cycFloor (k r : Fin 4) : ℤ :=
  if r.val < k.val then 1 else 0

private def knotQ (k : Fin 4) (z : ℚ) (r : Fin 6) : ℚ :=
  match r with
  | 0 => 0
  | ⟨m + 1, _⟩ =>
      if h : m < 4 then
        let r' : Fin 4 := ⟨m, h⟩
        diracPtsQ (cycIdx k r') + z - (cycFloor k r' : ℚ)
      else 1

private def knot10Z (k : Fin 4) (b : Bool) (r : Fin 6) : ℤ :=
  match r with
  | 0 => 0
  | ⟨m + 1, _⟩ =>
      if h : m < 4 then
        let r' : Fin 4 := ⟨m, h⟩
        diracPts10Z (cycIdx k r') + (if b then intL10Z k else intR10Z k) - 10 * cycFloor k r'
      else 10

private noncomputable def knot (k : Fin 4) (z : ℝ) (r : Fin 6) : ℝ :=
  match r with
  | 0 => 0
  | ⟨m + 1, _⟩ =>
      if h : m < 4 then
        let r' : Fin 4 := ⟨m, h⟩
        diracPts (cycIdx k r') + z - (cycFloor k r' : ℝ)
      else 1

private lemma diracPtsQ_eq_div_ten (a : Fin 4) : diracPtsQ a = (diracPts10Z a : ℚ) / 10 := by
  fin_cases a <;> norm_num [diracPtsQ, diracPts10Z]

private lemma knotQ_eq_div_ten (k : Fin 4) (b : Bool) (r : Fin 6) :
    knotQ k (if b then intL k else intR k) r = (knot10Z k b r : ℚ) / 10 := by
  rcases r with ⟨r, hr⟩
  cases r with
  | zero => simp [knotQ, knot10Z]
  | succ m =>
      by_cases hm : m < 4
      · simp only [knotQ, knot10Z, hm, ↓reduceDIte]
        rw [diracPtsQ_eq_div_ten, intL, intR]
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> push_cast <;> ring
      · simp only [knotQ, knot10Z, hm, ↓reduceDIte]
        norm_num

private lemma knot_eq_cast (k : Fin 4) (q : ℚ) (r : Fin 6) :
    knot k (q : ℝ) r = (knotQ k q r : ℝ) := by
  fin_cases r <;> simp [knot, knotQ, diracPts]

private lemma knot_convex (k : Fin 4) (a b t : ℝ) (r : Fin 6) :
    knot k ((1 - t) * a + t * b) r = (1 - t) * knot k a r + t * knot k b r := by
  fin_cases r <;> simp [knot] <;> ring

private lemma knot_mono {k : Fin 4} {z : ℝ} (hzL : (intL k : ℝ) ≤ z) (hzR : z ≤ (intR k : ℝ))
    (r : Fin 5) : knot k z r.castSucc ≤ knot k z r.succ := by
  fin_cases k <;> fin_cases r <;>
    simp [knot, cycIdx, cycFloor, diracPts, diracPtsQ, intL, intR, intL10Z, intR10Z]
      at hzL hzR ⊢ <;>
    norm_num at hzL hzR ⊢ <;> linarith

private lemma knot_le_of_le {k : Fin 4} {z : ℝ} (hzL : (intL k : ℝ) ≤ z) (hzR : z ≤ (intR k : ℝ))
    {i j : Fin 6} (hij : i ≤ j) : knot k z i ≤ knot k z j := by
  have hdiff : ∀ d : ℕ, ∀ a : ℕ, ∀ ha : a + d < 6,
      knot k z ⟨a, by omega⟩ ≤ knot k z ⟨a + d, ha⟩ := by
    intro d
    induction d with
    | zero => intro a ha; exact le_rfl
    | succ d ih =>
        intro a ha
        have h1 := ih a (by omega)
        have hm : a + d < 5 := by omega
        have h2 := knot_mono hzL hzR ⟨a + d, hm⟩
        exact h1.trans h2
  obtain ⟨d, hd⟩ := Nat.le.dest (Fin.le_def.mp hij)
  have hj' : j = ⟨i.val + d, by omega⟩ := Fin.ext hd.symm
  rw [hj']
  exact hdiff d i.val (by omega)

private lemma fract_of_mem_Ico {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : Int.fract x = x :=
  Int.fract_eq_self.mpr ⟨h0, h1⟩

private lemma fract_of_mem_Ico_one {x : ℝ} (h0 : 1 ≤ x) (h1 : x < 2) : Int.fract x = x - 1 := by
  conv_lhs => rw [show x = (x - 1) + 1 by ring, Int.fract_add_one]
  exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

private lemma fract_diracPts_eq_knot {k a : Fin 4} {z : ℝ}
    (hzL : (intL k : ℝ) ≤ z) (hzR : z < (intR k : ℝ)) :
    Int.fract (diracPts a + z) = knot k z (invCycIdx k a).succ.castSucc := by
  fin_cases k <;> fin_cases a <;>
    dsimp [invCycIdx, knot, cycIdx, cycFloor, diracPts, diracPtsQ, intL, intR, intL10Z, intR10Z]
      at hzL hzR ⊢ <;>
    norm_num at hzL hzR ⊢ <;>
    first
    | exact ⟨by linarith, by linarith⟩
    | rw [fract_of_mem_Ico_one (by linarith) (by linarith)]

private lemma exists_int_mem_of_mem_Ico {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    ∃ k : Fin 4, (intL k : ℝ) ≤ z ∧ z < (intR k : ℝ) := by
  by_cases h1 : z < 1 / 10
  · exact ⟨0, by norm_num [intL, intL10Z]; linarith, by norm_num [intR, intR10Z]; exact h1⟩
  · by_cases h2 : z < 1 / 5
    · exact ⟨1, by norm_num [intL, intL10Z]; linarith, by norm_num [intR, intR10Z]; exact h2⟩
    · by_cases h3 : z < 1 / 2
      · exact ⟨2, by norm_num [intL, intL10Z]; linarith, by norm_num [intR, intR10Z]; exact h3⟩
      · exact ⟨3, by norm_num [intL, intL10Z]; linarith, by norm_num [intR, intR10Z]; exact hz1⟩

private def cellSum (k₀ k₁ : Fin 4) (r s : Fin 5) : ℤ :=
  ∑ m : Fin 4, if m.val < r.val then
    ∑ n : Fin 4, if n.val < s.val then diracWt (cycIdx k₀ m) (cycIdx k₁ n) else 0
  else 0

private def cellPoly100Z (k₀ k₁ : Fin 4) (b₀ b₁ : Bool) : ℤ :=
  ∑ r : Fin 5, ∑ s : Fin 5,
    |cellSum k₀ k₁ r s| *
      (knot10Z k₀ b₀ r.succ - knot10Z k₀ b₀ r.castSucc) *
      (knot10Z k₁ b₁ s.succ - knot10Z k₁ b₁ s.castSucc)

private def cellPolyQ (k₀ k₁ : Fin 4) (z₀ z₁ : ℚ) : ℚ :=
  ∑ r : Fin 5, ∑ s : Fin 5,
    |(cellSum k₀ k₁ r s : ℚ)| *
      (knotQ k₀ z₀ r.succ - knotQ k₀ z₀ r.castSucc) *
      (knotQ k₁ z₁ s.succ - knotQ k₁ z₁ s.castSucc)

private noncomputable def cellPoly (k₀ k₁ : Fin 4) (z₀ z₁ : ℝ) : ℝ :=
  ∑ r : Fin 5, ∑ s : Fin 5,
    |(cellSum k₀ k₁ r s : ℝ)| *
      (knot k₀ z₀ r.succ - knot k₀ z₀ r.castSucc) *
      (knot k₁ z₁ s.succ - knot k₁ z₁ s.castSucc)

private lemma cellPoly_eq_cast (k₀ k₁ : Fin 4) (q₀ q₁ : ℚ) :
    cellPoly k₀ k₁ (q₀ : ℝ) (q₁ : ℝ) = (cellPolyQ k₀ k₁ q₀ q₁ : ℝ) := by
  simp only [cellPoly, cellPolyQ, knot_eq_cast]
  push_cast
  rfl

private lemma cellPoly100Z_le (k₀ k₁ : Fin 4) (b₀ b₁ : Bool) :
    cellPoly100Z k₀ k₁ b₀ b₁ ≤ 541 := by
  revert k₀ k₁ b₀ b₁; decide

private lemma cellPolyQ_eq_div_hundred (k₀ k₁ : Fin 4) (b₀ b₁ : Bool) :
    cellPolyQ k₀ k₁ (if b₀ then intL k₀ else intR k₀) (if b₁ then intL k₁ else intR k₁) =
      (cellPoly100Z k₀ k₁ b₀ b₁ : ℚ) / 100 := by
  simp only [cellPolyQ, cellPoly100Z, knotQ_eq_div_ten, Int.cast_sum, Int.cast_mul,
    Int.cast_abs, Int.cast_sub]
  conv_rhs => rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  conv_rhs => rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

private lemma cellPolyQ_corner_le (k₀ k₁ : Fin 4) (b₀ b₁ : Bool) :
    cellPolyQ k₀ k₁ (if b₀ then intL k₀ else intR k₀) (if b₁ then intL k₁ else intR k₁) ≤
      541 / 100 := by
  rw [cellPolyQ_eq_div_hundred]
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr (cellPoly100Z_le k₀ k₁ b₀ b₁)) (by norm_num)

private lemma cellPoly_le_of_mem {k₀ k₁ : Fin 4} {z₀ z₁ : ℝ}
    (hz₀L : (intL k₀ : ℝ) ≤ z₀) (hz₀R : z₀ ≤ (intR k₀ : ℝ))
    (hz₁L : (intL k₁ : ℝ) ≤ z₁) (hz₁R : z₁ ≤ (intR k₁ : ℝ)) :
    cellPoly k₀ k₁ z₀ z₁ ≤ 541 / 100 := by
  have corner_le (b₀ b₁ : Bool) :
      cellPoly k₀ k₁ (if b₀ then (intL k₀ : ℝ) else (intR k₀ : ℝ))
        (if b₁ then (intL k₁ : ℝ) else (intR k₁ : ℝ)) ≤ 541 / 100 := by
    have hc : cellPoly k₀ k₁ ((if b₀ then intL k₀ else intR k₀ : ℚ) : ℝ)
        ((if b₁ then intL k₁ else intR k₁ : ℚ) : ℝ) ≤ ((541 / 100 : ℚ) : ℝ) := by
      rw [cellPoly_eq_cast]
      exact Rat.cast_le.mpr (cellPolyQ_corner_le k₀ k₁ b₀ b₁)
    cases b₀ <;> cases b₁ <;> simpa using hc
  have hden₀ : (0 : ℝ) < (intR k₀ : ℝ) - (intL k₀ : ℝ) := by
    fin_cases k₀ <;> norm_num [intL, intR, intL10Z, intR10Z]
  have hden₁ : (0 : ℝ) < (intR k₁ : ℝ) - (intL k₁ : ℝ) := by
    fin_cases k₁ <;> norm_num [intL, intR, intL10Z, intR10Z]
  set t₀ : ℝ := (z₀ - (intL k₀ : ℝ)) / ((intR k₀ : ℝ) - (intL k₀ : ℝ))
  set t₁ : ℝ := (z₁ - (intL k₁ : ℝ)) / ((intR k₁ : ℝ) - (intL k₁ : ℝ))
  have ht₀0 : 0 ≤ t₀ := div_nonneg (sub_nonneg.mpr hz₀L) hden₀.le
  have ht₀1 : t₀ ≤ 1 := (div_le_one hden₀).mpr (sub_le_sub_right hz₀R _)
  have ht₁0 : 0 ≤ t₁ := div_nonneg (sub_nonneg.mpr hz₁L) hden₁.le
  have ht₁1 : t₁ ≤ 1 := (div_le_one hden₁).mpr (sub_le_sub_right hz₁R _)
  have hz₀_eq : z₀ = (1 - t₀) * (intL k₀ : ℝ) + t₀ * (intR k₀ : ℝ) := by
    dsimp [t₀]; field_simp [hden₀.ne']; ring
  have hz₁_eq : z₁ = (1 - t₁) * (intL k₁ : ℝ) + t₁ * (intR k₁ : ℝ) := by
    dsimp [t₁]; field_simp [hden₁.ne']; ring
  have hlin₁ (w₀ : ℝ) :
      cellPoly k₀ k₁ w₀ z₁ =
        (1 - t₁) * cellPoly k₀ k₁ w₀ (intL k₁ : ℝ) +
          t₁ * cellPoly k₀ k₁ w₀ (intR k₁ : ℝ) := by
    conv_lhs => rw [hz₁_eq]
    simp only [cellPoly, knot_convex, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_; ring
  have hlin₀ (w₁ : ℝ) :
      cellPoly k₀ k₁ z₀ w₁ =
        (1 - t₀) * cellPoly k₀ k₁ (intL k₀ : ℝ) w₁ +
          t₀ * cellPoly k₀ k₁ (intR k₀ : ℝ) w₁ := by
    conv_lhs => rw [hz₀_eq]
    simp only [cellPoly, knot_convex, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_; ring
  have hconv_le :
      ∀ {t x y M : ℝ}, 0 ≤ t → t ≤ 1 → x ≤ M → y ≤ M → (1 - t) * x + t * y ≤ M := by
    intro t x y M ht0 ht1 hx hy
    calc (1 - t) * x + t * y ≤ (1 - t) * M + t * M :=
          add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht1))
            (mul_le_mul_of_nonneg_left hy ht0)
      _ = M := by ring
  rw [hlin₁ z₀, hlin₀ (intL k₁ : ℝ), hlin₀ (intR k₁ : ℝ)]
  exact hconv_le ht₁0 ht₁1
    (hconv_le ht₀0 ht₀1 (by simpa using corner_le true true) (by simpa using corner_le false true))
    (hconv_le ht₀0 ht₀1
      (by simpa using corner_le true false) (by simpa using corner_le false false))

private lemma setIntegral_Icc_piecewise_fin5 (x : Fin 6 → ℝ) (hx0 : x 0 = 0) (hx5 : x 5 = 1)
    (hmono : ∀ r : Fin 5, x r.castSucc ≤ x r.succ) (c : Fin 5 → ℝ) (g : ℝ → ℝ)
    (hg : ∀ r : Fin 5, ∀ y ∈ Set.Ioo (x r.castSucc) (x r.succ), g y = c r) :
    ∫ y in Set.Icc (0 : ℝ) 1, g y = ∑ r : Fin 5, c r * (x r.succ - x r.castSucc) := by
  have hpiece (r : Fin 5) :
      (∫ y in x r.castSucc..x r.succ, g y) = c r * (x r.succ - x r.castSucc) ∧
        IntervalIntegrable g volume (x r.castSucc) (x r.succ) := by
    have hle := hmono r
    have hfin : volume (Set.Ioo (x r.castSucc) (x r.succ)) < ⊤ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    have hint : IntegrableOn g (Set.Ioc (x r.castSucc) (x r.succ)) volume :=
      ((integrableOn_const (hs := hfin.ne)).congr_fun (fun y hy ↦ (hg r y hy).symm)
        measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm
    have hi : IntervalIntegrable g volume (x r.castSucc) (x r.succ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr hint
    have heq : ∫ y in x r.castSucc..x r.succ, g y = c r * (x r.succ - x r.castSucc) := by
      rw [intervalIntegral.integral_of_le hle, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
        setIntegral_congr_fun measurableSet_Ioo (hg r),
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    exact ⟨heq, hi⟩
  let a : ℕ → ℝ := fun k ↦ x ⟨min k 5, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have ha_cast (r : Fin 5) : a r.val = x r.castSucc := by
    dsimp [a]; congr 1; exact Fin.ext (min_eq_left (by omega))
  have ha_succ (r : Fin 5) : a (r.val + 1) = x r.succ := by
    dsimp [a]; congr 1; exact Fin.ext (min_eq_left (by omega))
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g) (a := a)
    (n := 5) fun k hk ↦ by
      rw [ha_cast ⟨k, hk⟩, ha_succ ⟨k, hk⟩]
      exact (hpiece ⟨k, hk⟩).2
  have ha0 : a 0 = 0 := by dsimp [a]; simpa using hx0
  have ha5 : a 5 = 1 := by dsimp [a]; simpa using hx5
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← ha0, ← ha5, ← hadj, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ha_cast r, ha_succ r]
  exact (hpiece r).1

/-- Fubini reduction of bounded measurable two-variable integrals on $[0, 1]^2$. -/
theorem setIntegral_Icc_finTwo (f : ℝ → ℝ → ℝ) (hm : Measurable fun p : ℝ × ℝ ↦ f p.1 p.2)
    (C : ℝ) (hC : ∀ y₀ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Set.Icc (0 : ℝ) 1, |f y₀ y₁| ≤ C) :
    ∫ Y in Set.Icc (0 : Fin 2 → ℝ) 1, f (Y 0) (Y 1) =
      ∫ y₀ in Set.Icc (0 : ℝ) 1, ∫ y₁ in Set.Icc (0 : ℝ) 1, f y₀ y₁ := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hpi : (volume : Measure (Fin 2 → ℝ)).restrict (Set.Icc (0 : Fin 2 → ℝ) 1) =
      Measure.pi (fun _ : Fin 2 ↦ μ) := by
    rw [show Set.Icc (0 : Fin 2 → ℝ) 1 = Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1 from by
      ext y; simp [Set.mem_Icc, Pi.le_def], volume_pi, Measure.restrict_pi_pi]
  have hmp : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ))
      (Measure.pi fun _ : Fin 2 ↦ μ) (μ.prod μ) :=
    measurePreserving_finTwoArrow μ
  have hint : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2) (μ.prod μ) := by
    refine Integrable.of_bound hm.aestronglyMeasurable C ?_
    have hm1 : MeasurableSet (Set.Icc (0 : ℝ) 1) := measurableSet_Icc
    have hae : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
      have h1 : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem hm1
      exact (Measure.ae_prod_iff_ae_ae (hm1.prod hm1)).mpr
        (h1.mono fun x hx ↦ h1.mono fun y hy ↦ ⟨hx, hy⟩)
    filter_upwards [hae] with p hp
    rw [Real.norm_eq_abs]
    exact hC p.1 hp.1 p.2 hp.2
  rw [hpi]
  calc ∫ Y, f (Y 0) (Y 1) ∂(Measure.pi fun _ : Fin 2 ↦ μ)
      = ∫ Y, f (MeasurableEquiv.finTwoArrow Y).1 (MeasurableEquiv.finTwoArrow Y).2
          ∂(Measure.pi fun _ : Fin 2 ↦ μ) := rfl
    _ = ∫ p : ℝ × ℝ, f p.1 p.2 ∂(μ.prod μ) := hmp.integral_comp' (fun p : ℝ × ℝ ↦ f p.1 p.2)
    _ = ∫ y₀, (∫ y₁, f y₀ y₁ ∂μ) ∂μ := integral_prod _ hint

private lemma knot_lt_and_le_of_mem_Ioo {k a : Fin 4} {z : ℝ}
    (hzL : (intL k : ℝ) ≤ z) (hzR : z < (intR k : ℝ))
    {r : Fin 5} {y : ℝ} (hyL : knot k z r.castSucc < y) (hyR : y < knot k z r.succ) :
    fractBoxInd (diracPts a + z) y = if (invCycIdx k a).val < r.val then 1 else 0 := by
  have hzR' : z ≤ (intR k : ℝ) := hzR.le
  rw [fractBoxInd_def, fract_diracPts_eq_knot hzL hzR]
  by_cases h : (invCycIdx k a).val < r.val
  · have hij : (invCycIdx k a).succ.castSucc ≤ r.castSucc := Fin.mk_le_mk.mpr h
    have hle := knot_le_of_le hzL hzR' hij
    rw [ite_eq_left (hle.trans_lt hyL), ite_eq_left h]
  · have hij : r.succ ≤ (invCycIdx k a).succ.castSucc := by
      refine Fin.mk_le_mk.mpr ?_
      simp only [Fin.val_succ]
      omega
    have hle := knot_le_of_le hzL hzR' hij
    rw [ite_eq_right (not_lt.mpr (hyR.le.trans hle)), ite_eq_right h]

private lemma abs_diracDisc_eq_cellSum {k₀ k₁ : Fin 4} {z₀ z₁ : ℝ}
    (hz₀L : (intL k₀ : ℝ) ≤ z₀) (hz₀R : z₀ < (intR k₀ : ℝ))
    (hz₁L : (intL k₁ : ℝ) ≤ z₁) (hz₁R : z₁ < (intR k₁ : ℝ))
    {r s : Fin 5} {y₀ y₁ : ℝ}
    (hy₀ : y₀ ∈ Set.Ioo (knot k₀ z₀ r.castSucc) (knot k₀ z₀ r.succ))
    (hy₁ : y₁ ∈ Set.Ioo (knot k₁ z₁ s.castSucc) (knot k₁ z₁ s.succ)) :
    |diracDisc ![z₀, z₁] ![y₀, y₁]| = |(cellSum k₀ k₁ r s : ℝ)| := by
  have hsum : diracDisc ![z₀, z₁] ![y₀, y₁] = (cellSum k₀ k₁ r s : ℝ) := by
    simp only [diracDisc, Matrix.cons_val_zero, Matrix.cons_val_one]
    have ha (a : Fin 4) : fractBoxInd (diracPts a + z₀) y₀ =
        if (invCycIdx k₀ a).val < r.val then 1 else 0 :=
      knot_lt_and_le_of_mem_Ioo hz₀L hz₀R hy₀.1 hy₀.2
    have hb (b : Fin 4) : fractBoxInd (diracPts b + z₁) y₁ =
        if (invCycIdx k₁ b).val < s.val then 1 else 0 :=
      knot_lt_and_le_of_mem_Ioo hz₁L hz₁R hy₁.1 hy₁.2
    simp_rw [ha, hb]
    rw [sum_cycIdx k₀]
    have hinner (m : Fin 4) :
        (∑ b : Fin 4, (diracWt (cycIdx k₀ m) b : ℝ) *
          (if (invCycIdx k₀ (cycIdx k₀ m)).val < r.val then 1 else 0) *
          (if (invCycIdx k₁ b).val < s.val then 1 else 0)) =
        ∑ n : Fin 4, (diracWt (cycIdx k₀ m) (cycIdx k₁ n) : ℝ) *
          (if m.val < r.val then 1 else 0) * (if n.val < s.val then 1 else 0) := by
      rw [sum_cycIdx k₁]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [invCycIdx_cycIdx, invCycIdx_cycIdx]
    simp_rw [hinner, cellSum, Int.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : m.val < r.val
    · simp only [hm, ↓reduceIte, mul_one, Int.cast_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hn : n.val < s.val <;> simp [hn]
    · simp [hm]
  rw [hsum]

/-- Uniform $L^1$ bound $\int_{[0, 1]^2} |K(Z, Y)|\, dY \le 541 / 100$ for all
$Z \in \mathbb{R}^2$. -/
theorem integral_Icc_abs_diracDisc_le (Z : Fin 2 → ℝ) :
    ∫ Y in Set.Icc (0 : Fin 2 → ℝ) 1, |diracDisc Z Y| ≤ 541 / 100 := by
  set z₀ : ℝ := Int.fract (Z 0)
  set z₁ : ℝ := Int.fract (Z 1)
  have hz₀_mem : 0 ≤ z₀ ∧ z₀ < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hz₁_mem : 0 ≤ z₁ ∧ z₁ < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  obtain ⟨k₀, hk₀L, hk₀R⟩ := exists_int_mem_of_mem_Ico hz₀_mem.1 hz₀_mem.2
  obtain ⟨k₁, hk₁L, hk₁R⟩ := exists_int_mem_of_mem_Ico hz₁_mem.1 hz₁_mem.2
  have hshift (Y : Fin 2 → ℝ) : diracDisc Z Y = diracDisc ![z₀, z₁] ![Y 0, Y 1] := by
    simp only [diracDisc, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have h0 : fractBoxInd (diracPts a + Z 0) (Y 0) = fractBoxInd (diracPts a + z₀) (Y 0) := by
      rw [show diracPts a + Z 0 = (diracPts a + z₀) + (⌊Z 0⌋ : ℤ) by
        simp only [z₀, Int.fract]; ring, fractBoxInd_add_intCast]
    have h1 : fractBoxInd (diracPts b + Z 1) (Y 1) = fractBoxInd (diracPts b + z₁) (Y 1) := by
      rw [show diracPts b + Z 1 = (diracPts b + z₁) + (⌊Z 1⌋ : ℤ) by
        simp only [z₁, Int.fract]; ring, fractBoxInd_add_intCast]
    rw [h0, h1]
  have hmeas_sum : Measurable (fun p : ℝ × ℝ ↦
      ∑ a : Fin 4, ∑ b : Fin 4, (diracWt a b : ℝ) *
        fractBoxInd (diracPts a + z₀) p.1 * fractBoxInd (diracPts b + z₁) p.2) := by
    refine Finset.measurable_sum (Finset.univ : Finset (Fin 4)) fun a _ ↦
      Finset.measurable_sum (Finset.univ : Finset (Fin 4)) fun b _ ↦ ?_
    exact (measurable_const.mul (measurable_fractBoxInd.comp
      (measurable_const.prodMk measurable_fst))).mul
      (measurable_fractBoxInd.comp (measurable_const.prodMk measurable_snd))
  have hmeas : Measurable fun p : ℝ × ℝ ↦ |diracDisc ![z₀, z₁] ![p.1, p.2]| :=
    hmeas_sum.norm
  have hbd : ∀ y₀ ∈ Set.Icc (0 : ℝ) 1, ∀ y₁ ∈ Set.Icc (0 : ℝ) 1,
      |(|diracDisc ![z₀, z₁] ![y₀, y₁]|)| ≤ 100 := by
    intro y₀ _ y₁ _
    rw [abs_abs]
    calc |diracDisc ![z₀, z₁] ![y₀, y₁]|
        ≤ ∑ a : Fin 4, |∑ b : Fin 4, (diracWt a b : ℝ) *
            fractBoxInd (diracPts a + z₀) y₀ * fractBoxInd (diracPts b + z₁) y₁| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, |(diracWt a b : ℝ) *
            fractBoxInd (diracPts a + z₀) y₀ * fractBoxInd (diracPts b + z₁) y₁| :=
          Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin 4, ∑ b : Fin 4, ((diracWt a b).natAbs : ℝ) := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (fractBoxInd_nonneg _ _),
            abs_of_nonneg (fractBoxInd_nonneg _ _)]
          have hwt : |(diracWt a b : ℝ)| = ((diracWt a b).natAbs : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [hwt]
          calc ((diracWt a b).natAbs : ℝ) * fractBoxInd _ _ * fractBoxInd _ _
              ≤ ((diracWt a b).natAbs : ℝ) * 1 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (fractBoxInd_le_one _ _)
                  (Nat.cast_nonneg _)) (fractBoxInd_le_one _ _) (fractBoxInd_nonneg _ _)
                  (by positivity)
            _ = _ := by ring
      _ = 100 := by
          have := diracWt_abs_sum
          rw [Fintype.sum_prod_type] at this
          exact_mod_cast this
  rw [show (fun Y : Fin 2 → ℝ ↦ |diracDisc Z Y|) =
      fun Y ↦ |diracDisc ![z₀, z₁] ![Y 0, Y 1]| from funext fun Y ↦ congrArg abs (hshift Y),
    setIntegral_Icc_finTwo (fun y₀ y₁ ↦ |diracDisc ![z₀, z₁] ![y₀, y₁]|) hmeas 100 hbd]
  have hinner (r : Fin 5) {y₀ : ℝ}
      (hy₀ : y₀ ∈ Set.Ioo (knot k₀ z₀ r.castSucc) (knot k₀ z₀ r.succ)) :
      (∫ y₁ in Set.Icc (0 : ℝ) 1, |diracDisc ![z₀, z₁] ![y₀, y₁]|) =
        ∑ s : Fin 5, |(cellSum k₀ k₁ r s : ℝ)| * (knot k₁ z₁ s.succ - knot k₁ z₁ s.castSucc) :=
    setIntegral_Icc_piecewise_fin5 (knot k₁ z₁) rfl rfl (knot_mono hk₁L hk₁R.le)
      (fun s ↦ |(cellSum k₀ k₁ r s : ℝ)|) (fun y₁ ↦ |diracDisc ![z₀, z₁] ![y₀, y₁]|)
      fun s y₁ hy₁ ↦ abs_diracDisc_eq_cellSum hk₀L hk₀R hk₁L hk₁R hy₀ hy₁
  have houter : (∫ y₀ in Set.Icc (0 : ℝ) 1,
        ∫ y₁ in Set.Icc (0 : ℝ) 1, |diracDisc ![z₀, z₁] ![y₀, y₁]|) =
      cellPoly k₀ k₁ z₀ z₁ := by
    rw [setIntegral_Icc_piecewise_fin5 (knot k₀ z₀) rfl rfl (knot_mono hk₀L hk₀R.le)
      (fun r ↦ ∑ s : Fin 5, |(cellSum k₀ k₁ r s : ℝ)| * (knot k₁ z₁ s.succ - knot k₁ z₁ s.castSucc))
      (fun y₀ ↦ ∫ y₁ in Set.Icc (0 : ℝ) 1, |diracDisc ![z₀, z₁] ![y₀, y₁]|)
      fun r y₀ hy₀ ↦ hinner r hy₀]
    simp only [cellPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_; ring
  rw [houter]
  exact cellPoly_le_of_mem hk₀L hk₀R.le hk₁L hk₁R.le

end Papers.arxiv_2309_01547
