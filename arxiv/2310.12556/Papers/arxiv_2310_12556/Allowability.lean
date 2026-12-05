module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Gholami, Zahra Gholami, "An
   Efficient Algorithm for Counting Cycles in QC and APM LDPC Codes", arXiv:2310.12556 (v1),
   https://arxiv.org/abs/2310.12556v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_12556/README.md.
-/

public import Papers.arxiv_2310_12556.Defs

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-!
# Cycle Chain Correspondence and Allowability Criteria for QC and APM LDPC Codes

Formalizes the modular row/column offset traces along a base-graph cycle chain, the
correspondence between `2l`-cycles in the Tanner graph of an APM- or QC-LDPC code and valid
`2l`-cycle chains, the explicit closed walks `apmChainWalk` and `qcChainWalk` induced by a valid
initial row offset, and the allowability criteria characterizing when every valid closed walk
induced by a cycle chain is a simple cycle.

## Main declarations

* `Papers.arxiv_2310_12556.apmRowTrace`, `Papers.arxiv_2310_12556.apmColTrace`,
  `Papers.arxiv_2310_12556.qcRowTrace`, and `Papers.arxiv_2310_12556.qcColTrace`: recursive
  check-node and variable-node modular offset sequences along a cycle chain.
* `Papers.arxiv_2310_12556.exists_validInitialRow_iff_isAPMCycleChain`,
  `Papers.arxiv_2310_12556.apmChainWalk`, `Papers.arxiv_2310_12556.qcChainWalk`,
  `Papers.arxiv_2310_12556.exists_apmChainWalk_of_isCycle`,
  `Papers.arxiv_2310_12556.exists_isAPMCycleChain_of_isCycle`,
  `Papers.arxiv_2310_12556.exists_isQCCycleChain_of_isCycle`, and
  `Papers.arxiv_2310_12556.exists_qcChainWalk_of_isCycle`: cycle-chain correspondence theorems
  and induced closed walks of length `2 * l` under standard Lean axioms.
* `Papers.arxiv_2310_12556.IsAllowableAPMChain`,
  `Papers.arxiv_2310_12556.IsAllowableQCChain`,
  `Papers.arxiv_2310_12556.isAllowableAPMChain_iff`,
  `Papers.arxiv_2310_12556.isAllowableQCChain_iff`, and
  `Papers.arxiv_2310_12556.qcChainWalk_isCycle_iff_isAllowableQCChain`: allowability of APM and
  QC cycle chains in terms of distinctness of intermediate check and variable vertices and
  nonvanishing partial slope sums.

## Source correspondence

* `elsarticle-template-num.tex` (`arXiv:2310.12556v1`, Section 3
  `\label{sec2}`):
  * Cycle-chain correspondence for APM- and QC-LDPC codes.
  * Recursive offset sequences `δ^{→,t}` and `δ^{↑,t}` and allowability criteria.

## Formalization Notes

* Lemma (`\label{lem-allow}`, `elsarticle-template-num.tex:375-380`): quantifies over all initial
  row offsets `0 ≤ r ≤ m - 1`, whereas only closing initial row offsets `r` satisfying
  `δ^{→,l} = r` generate closed walks in the Tanner graph (non-closing offsets need not form
  closed walks and can exhibit distinctness or collisions unrelated to allowability). Theorem
  `isAllowableAPMChain_iff` formalizes the corrected equivalence restricted to closing initial row
  offsets `apmRowTrace S A L r l = r`.
* Lemma (`\label{lem-allow-qc}`, `elsarticle-template-num.tex:387-390`): defines the partial
  sums `Δ_{p,q}^{→}` and `Δ_{p,q}^{↑}` over `p ≤ k ≤ q` instead of `p ≤ k ≤ q - 1` (failing to
  match `δ^{→,q} - δ^{→,p}` and `δ^{↑,p} - δ^{↑,q}`), and restricts the final condition to
  `0 ≤ p < q < l - 1` instead of `0 ≤ p < q ≤ l - 1` (omitting collisions at `q = l - 1`).
  Theorem `isAllowableQCChain_iff` formalizes the corrected equivalence over `Finset.Ico p q` and
  `0 ≤ p < q ≤ l - 1`.
-/

public section

namespace Papers.arxiv_2310_12556

open PaperLib.InformationTheory

/-! ### Recursive Row and Column Offset Traces -/

section Traces

private theorem zmod_unit_inv_eq {m : ℕ} (u : (ZMod m)ˣ) :
    ((u : ZMod m)⁻¹) = (u⁻¹ : (ZMod m)ˣ) := by
  have h1 : (u : ZMod m) * ((u : ZMod m)⁻¹) = (u : ZMod m) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m) := by
    rw [ZMod.mul_inv_of_unit _ (Units.isUnit u), Units.mul_inv]
  exact (Units.mul_right_inj u).mp h1

/-- Recursive check-node (row) modular offset sequence `δ^{→,t}` along a cycle chain `L` starting
from initial offset `r : ZMod m`. -/
def apmRowTrace {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) (r : ZMod m) : ℕ → ZMod m
  | 0 => r
  | t + 1 =>
    ((A (L.rowIdx ((t : ZMod l) + 1)) (L.colIdx (t : ZMod l)) *
        (A (L.rowIdx (t : ZMod l)) (L.colIdx (t : ZMod l)))⁻¹ : (ZMod m)ˣ) : ZMod m) *
      (apmRowTrace S A L r t - S (L.rowIdx (t : ZMod l)) (L.colIdx (t : ZMod l))) +
      S (L.rowIdx ((t : ZMod l) + 1)) (L.colIdx (t : ZMod l))

/-- Evaluation of `apmRowTrace` at step `0`. -/
@[simp]
theorem apmRowTrace_zero {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) (r : ZMod m) :
    apmRowTrace S A L r 0 = r := by
  rfl

/-- Step recurrence for `apmRowTrace`. -/
theorem apmRowTrace_succ {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) (r : ZMod m) (t : ℕ) :
    apmRowTrace S A L r (t + 1) =
      ((A (L.rowIdx ((t : ZMod l) + 1)) (L.colIdx (t : ZMod l)) *
          (A (L.rowIdx (t : ZMod l)) (L.colIdx (t : ZMod l)))⁻¹ : (ZMod m)ˣ) : ZMod m) *
        (apmRowTrace S A L r t - S (L.rowIdx (t : ZMod l)) (L.colIdx (t : ZMod l))) +
        S (L.rowIdx ((t : ZMod l) + 1)) (L.colIdx (t : ZMod l)) := by
  rfl

/-- Variable-node (column) modular offset sequence `δ^{↑,t}` along a cycle chain `L` starting
from initial row offset `r : ZMod m`. -/
def apmColTrace {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) (r : ZMod m) (t : ℕ) : ZMod m :=
  ((A (L.rowIdx (t : ZMod l)) (L.colIdx (t : ZMod l)))⁻¹ : ZMod m) *
    (apmRowTrace S A L r t - S (L.rowIdx (t : ZMod l)) (L.colIdx (t : ZMod l)))

/-- Relation expressing `apmColTrace` in terms of `apmRowTrace`. -/
theorem apmColTrace_eq {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) (r : ZMod m) (t : ℕ) :
    apmColTrace S A L r t =
      ((A (L.rowIdx (t : ZMod l)) (L.colIdx (t : ZMod l)))⁻¹ : ZMod m) *
        (apmRowTrace S A L r t - S (L.rowIdx (t : ZMod l)) (L.colIdx (t : ZMod l))) := by
  rfl

/-- Evaluation of `apmColTrace` at step `0`. -/
@[simp]
theorem apmColTrace_zero {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) (r : ZMod m) :
    apmColTrace S A L r 0 =
      ((A (L.rowIdx 0) (L.colIdx 0))⁻¹ : ZMod m) * (r - S (L.rowIdx 0) (L.colIdx 0)) := by
  simp [apmColTrace]

/-- Step recurrence for `apmColTrace`. -/
theorem apmColTrace_succ {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) (r : ZMod m) (t : ℕ) :
    apmColTrace S A L r (t + 1) =
      ((A (L.rowIdx ((t : ZMod l) + 1)) (L.colIdx ((t : ZMod l) + 1)))⁻¹ : ZMod m) *
        ((A (L.rowIdx ((t : ZMod l) + 1)) (L.colIdx (t : ZMod l)) : ZMod m) *
            apmColTrace S A L r t +
          S (L.rowIdx ((t : ZMod l) + 1)) (L.colIdx (t : ZMod l)) -
          S (L.rowIdx ((t : ZMod l) + 1)) (L.colIdx ((t : ZMod l) + 1))) := by
  simp only [apmColTrace, apmRowTrace_succ, Nat.cast_add_one, Units.val_mul, zmod_unit_inv_eq]
  ring

private theorem apmChainProd_mul_rowTrace_sub {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) (r : ZMod m) {t : ℕ} (ht : t < l) :
    (apmChainProd A L t : ZMod m) * apmRowTrace S A L r t -
      (apmChainProd A L (t + 1) : ZMod m) * apmRowTrace S A L r (t + 1) =
    (apmChainProd A L t : ZMod m) * S (L.rowIdx (t : ZMod l)) (L.colIdx (t : ZMod l)) -
      (apmChainProd A L (t + 1) : ZMod m) *
        S (L.rowIdx ((t : ZMod l) + 1)) (L.colIdx (t : ZMod l)) := by
  have hp : (apmChainProd A L t : ZMod m) =
      (apmChainProd A L (t + 1) : ZMod m) *
        ((A (L.rowIdx ((t : ZMod l) + 1)) (L.colIdx (t : ZMod l)) *
          (A (L.rowIdx (t : ZMod l)) (L.colIdx (t : ZMod l)))⁻¹ : (ZMod m)ˣ) : ZMod m) := by
    rw [apmChainProd_eq_mul_succ A L ht, Units.val_mul, mul_comm]
  rw [apmRowTrace_succ, hp]
  ring

/-- Closed-form affine expression for `apmRowTrace` after `l` steps. -/
theorem apmRowTrace_l_eq {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) (r : ZMod m) :
    apmRowTrace S A L r l = (apmChainProd A L 0 : ZMod m) * r - apmChainSum S A L := by
  have htel :
      ∑ t ∈ Finset.range l,
        ((apmChainProd A L t : ZMod m) * apmRowTrace S A L r t -
          (apmChainProd A L (t + 1) : ZMod m) * apmRowTrace S A L r (t + 1)) =
      apmChainSum S A L := by
    rw [apmChainSum_def]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    exact apmChainProd_mul_rowTrace_sub S A L r (Finset.mem_range.mp ht)
  rw [Finset.sum_range_sub'
    (fun t ↦ (apmChainProd A L t : ZMod m) * apmRowTrace S A L r t) l] at htel
  simp only [apmRowTrace_zero, apmChainProd_self, Units.val_one, one_mul] at htel
  rw [← htel]
  ring

/-- Characterization of initial row offsets `r` that close after `l` steps (`δ^{→,l} = r`). -/
theorem apmRowTrace_l_eq_self_iff {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) (r : ZMod m) :
    apmRowTrace S A L r l = r ↔
      ((apmChainProd A L 0 : ZMod m) - 1) * r = apmChainSum S A L := by
  rw [apmRowTrace_l_eq]
  constructor
  · intro h
    calc ((apmChainProd A L 0 : ZMod m) - 1) * r
        = ((apmChainProd A L 0 : ZMod m) * r - apmChainSum S A L) - r + apmChainSum S A L := by
          ring
      _ = r - r + apmChainSum S A L := by rw [h]
      _ = apmChainSum S A L := by ring
  · intro h
    rw [← h]
    ring

/-- Check-node modular offset trace for a QC-LDPC cycle chain (`A = 1`). -/
def qcRowTrace {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r : ZMod m) (t : ℕ) : ZMod m :=
  apmRowTrace S (fun _ _ ↦ 1) L r t

/-- Definitional expansion of `qcRowTrace` as `apmRowTrace` with unit shifts. -/
theorem qcRowTrace_def {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r : ZMod m) (t : ℕ) :
    qcRowTrace S L r t = apmRowTrace S (fun _ _ ↦ 1) L r t := by
  rfl

/-- Evaluation of `qcRowTrace` at step `0`. -/
@[simp]
theorem qcRowTrace_zero {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r : ZMod m) :
    qcRowTrace S L r 0 = r := by
  rfl

/-- Step recurrence for `qcRowTrace`. -/
theorem qcRowTrace_succ {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r : ZMod m) (t : ℕ) :
    qcRowTrace S L r (t + 1) =
      qcRowTrace S L r t +
        (S (L.rowIdx ((t : ZMod l) + 1)) (L.colIdx (t : ZMod l)) -
          S (L.rowIdx (t : ZMod l)) (L.colIdx (t : ZMod l))) := by
  rw [qcRowTrace_def, apmRowTrace_succ, ← qcRowTrace_def]
  simp only [inv_one, mul_one, Units.val_one]
  ring

/-- Variable-node modular offset trace for a QC-LDPC cycle chain (`A = 1`). -/
def qcColTrace {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r : ZMod m) (t : ℕ) : ZMod m :=
  apmColTrace S (fun _ _ ↦ 1) L r t

/-- Definitional expansion of `qcColTrace` as `apmColTrace` with unit shifts. -/
theorem qcColTrace_def {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r : ZMod m) (t : ℕ) :
    qcColTrace S L r t = apmColTrace S (fun _ _ ↦ 1) L r t := by
  rfl

/-- Evaluation of `qcColTrace` at step `0`. -/
@[simp]
theorem qcColTrace_zero {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r : ZMod m) :
    qcColTrace S L r 0 = r - S (L.rowIdx 0) (L.colIdx 0) := by
  simp [qcColTrace_def]

/-- Closed-form partial-sum formula for `qcRowTrace`. -/
theorem qcRowTrace_eq {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r : ZMod m) (t : ℕ) :
    qcRowTrace S L r t =
      r + ∑ u ∈ Finset.range t,
        (S (L.rowIdx ((u : ZMod l) + 1)) (L.colIdx (u : ZMod l)) -
          S (L.rowIdx (u : ZMod l)) (L.colIdx (u : ZMod l))) := by
  induction t with
  | zero => simp
  | succ t ih => rw [qcRowTrace_succ, ih, Finset.sum_range_succ]; ring

/-- Closed-form partial-sum formula for `qcColTrace`. -/
theorem qcColTrace_eq {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r : ZMod m) (t : ℕ) :
    qcColTrace S L r t =
      r - S (L.rowIdx (t : ZMod l)) (L.colIdx (t : ZMod l)) +
        ∑ u ∈ Finset.range t,
          (S (L.rowIdx ((u : ZMod l) + 1)) (L.colIdx (u : ZMod l)) -
            S (L.rowIdx (u : ZMod l)) (L.colIdx (u : ZMod l))) := by
  rw [qcColTrace_def, apmColTrace_eq, ← qcRowTrace_def, qcRowTrace_eq, zmod_unit_inv_eq,
    inv_one, Units.val_one]
  ring

/-- Every initial row offset `r` closes after `l` steps along a QC cycle chain. -/
theorem qcRowTrace_l_eq_self {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (hqc : IsQCCycleChain S L)
    (r : ZMod m) :
    qcRowTrace S L r l = r := by
  rw [qcRowTrace_def, apmRowTrace_l_eq_self_iff, apmChainProd_one, apmChainSum_one,
    (isQCCycleChain_iff S L).mp hqc]
  simp

/-- Translation invariance of `qcRowTrace` in the initial row offset. -/
theorem qcRowTrace_add {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r₁ r₂ : ZMod m) (t : ℕ) :
    qcRowTrace S L (r₁ + r₂) t = r₁ + qcRowTrace S L r₂ t := by
  rw [qcRowTrace_eq, qcRowTrace_eq, add_assoc]

/-- Decomposition of `qcRowTrace` into the initial offset `r` plus the zero-initialized trace. -/
theorem qcRowTrace_eq_add_zero {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r : ZMod m) (t : ℕ) :
    qcRowTrace S L r t = r + qcRowTrace S L 0 t := by
  rw [← qcRowTrace_add, add_zero]

/-- Decomposition of `qcColTrace` into the initial offset `r` plus the zero-initialized trace. -/
theorem qcColTrace_eq_add_zero {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (r : ZMod m) (t : ℕ) :
    qcColTrace S L r t = r + qcColTrace S L 0 t := by
  rw [qcColTrace_eq, qcColTrace_eq]
  ring

end Traces

/-! ### Cycle-Chain Correspondence and Induced Walks -/

section CycleCorrespondence

private theorem exists_mul_eq_iff_gcd_dvd {m : ℕ} [NeZero m] (c d : ZMod m) :
    (∃ r : ZMod m, c * r = d) ↔ Nat.gcd c.val m ∣ d.val := by
  constructor
  · rintro ⟨r, rfl⟩
    have hmod : (c.val * r.val) % m = (c * r).val := (ZMod.val_mul c r).symm
    rw [← hmod, Nat.dvd_mod_iff (Nat.gcd_dvd_right c.val m)]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left c.val m) r.val
  · rintro ⟨q, hq⟩
    refine ⟨(Nat.gcdA c.val m : ZMod m) * (q : ZMod m), ?_⟩
    have hbez : (Nat.gcd c.val m : ℤ) =
        (c.val : ℤ) * Nat.gcdA c.val m + (m : ℤ) * Nat.gcdB c.val m :=
      Nat.gcd_eq_gcd_ab c.val m
    have hbez' : ((Nat.gcd c.val m : ℕ) : ZMod m) = c * (Nat.gcdA c.val m : ZMod m) := by
      have hcast := congrArg (Int.cast : ℤ → ZMod m) hbez
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_self, zero_mul, add_zero] using hcast
    have hd : d = ((Nat.gcd c.val m : ℕ) : ZMod m) * (q : ZMod m) := by
      rw [← ZMod.natCast_zmod_val d, hq, Nat.cast_mul]
    rw [hd, hbez', mul_assoc]

/-- Existence of a closing initial row offset `r` (`δ^{→,l} = r`) is equivalent to the modular
APM cycle-chain closure condition. -/
theorem exists_validInitialRow_iff_isAPMCycleChain {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) :
    (∃ r : ZMod m, apmRowTrace S A L r l = r) ↔ IsAPMCycleChain S A L := by
  simp_rw [apmRowTrace_l_eq_self_iff]
  rw [isAPMCycleChain_iff_gcd_dvd]
  exact exists_mul_eq_iff_gcd_dvd _ _

/-- Adjacency in `tannerGraph (apmParityCheckMatrix m B S A)` from step `t`'s check node to
step `t`'s variable node. -/
theorem adj_row_col_at_step {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) (r : ZMod m) (t : ℕ) :
    (tannerGraph (apmParityCheckMatrix m B S A)).Adj
      (.inr (L.rowIdx (t : ZMod l), apmRowTrace S A L r t))
      (.inl (L.colIdx (t : ZMod l), apmColTrace S A L r t)) := by
  rw [tannerGraph_adj_inr_inl, apmParityCheckMatrix_ne_zero_iff]
  refine ⟨L.row_mem_left (t : ZMod l), ?_⟩
  simp only [apmColTrace_eq, zmod_unit_inv_eq, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, one_mul, sub_add_cancel]

/-- Adjacency in `tannerGraph (apmParityCheckMatrix m B S A)` from step `t`'s variable node to
step `t + 1`'s check node. -/
theorem adj_col_nextRow_at_step {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) (r : ZMod m) (t : ℕ) :
    (tannerGraph (apmParityCheckMatrix m B S A)).Adj
      (.inl (L.colIdx (t : ZMod l), apmColTrace S A L r t))
      (.inr (L.rowIdx ((t + 1 : ℕ) : ZMod l), apmRowTrace S A L r (t + 1))) := by
  rw [tannerGraph_adj_inl_inr, apmParityCheckMatrix_ne_zero_iff]
  refine ⟨by simpa only [Nat.cast_add_one] using L.row_mem_right (t : ZMod l), ?_⟩
  simp only [Nat.cast_add_one, apmRowTrace_succ, apmColTrace_eq, zmod_unit_inv_eq, ← mul_assoc,
    ← Units.val_mul]

/-- Prefix of the closed Tanner-graph walk along the first `n` steps of cycle chain `L`. -/
def apmChainPrefixWalk {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) (r : ZMod m) :
    (n : ℕ) →
      (tannerGraph (apmParityCheckMatrix m B S A)).Walk
        (.inr (L.rowIdx 0, r)) (.inr (L.rowIdx (n : ZMod l), apmRowTrace S A L r n))
  | 0 => SimpleGraph.Walk.nil.copy rfl (by simp)
  | n + 1 =>
    (apmChainPrefixWalk S A L r n).append
      (.cons (adj_row_col_at_step S A L r n) (.cons (adj_col_nextRow_at_step S A L r n) .nil))

private theorem apmChainPrefixWalk_length {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) (r : ZMod m) (n : ℕ) :
    (apmChainPrefixWalk S A L r n).length = 2 * n := by
  induction n with
  | zero =>
    simp only [apmChainPrefixWalk, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil,
      mul_zero]
  | succ n ih =>
    rw [apmChainPrefixWalk, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, ih]
    omega

private theorem walk_append_getVert_left {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) {i : ℕ} (hi : i ≤ p.length) :
    (p.append q).getVert i = p.getVert i := by
  induction p generalizing i with
  | nil =>
    simp only [SimpleGraph.Walk.length_nil, Nat.le_zero] at hi
    subst hi
    simp only [SimpleGraph.Walk.nil_append, SimpleGraph.Walk.getVert_zero]
  | cons h p ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih q (Nat.succ_le_succ_iff.mp hi)

private theorem walk_append_getVert_right {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) (j : ℕ) :
    (p.append q).getVert (p.length + j) = q.getVert j := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.add_right_comm, SimpleGraph.Walk.cons_append,
      SimpleGraph.Walk.getVert_cons_succ, ih]

private theorem apmChainPrefixWalk_getVert_even {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) (r : ZMod m) {n t : ℕ} (ht : t ≤ n) :
    (apmChainPrefixWalk S A L r n).getVert (2 * t) =
      .inr (L.rowIdx (t : ZMod l), apmRowTrace S A L r t) := by
  induction n with
  | zero =>
    simp only [Nat.le_zero] at ht
    subst ht
    simp [apmChainPrefixWalk]
  | succ n ih =>
    rcases Nat.of_le_succ ht with hlt | rfl
    · rw [apmChainPrefixWalk, walk_append_getVert_left]
      · exact ih hlt
      · rw [apmChainPrefixWalk_length]
        omega
    · have hidx : 2 * (n + 1) = (apmChainPrefixWalk S A L r n).length + 2 := by
        rw [apmChainPrefixWalk_length]
        omega
      rw [apmChainPrefixWalk, hidx, walk_append_getVert_right]
      rfl

private theorem apmChainPrefixWalk_getVert_odd {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) (r : ZMod m) {n t : ℕ} (ht : t < n) :
    (apmChainPrefixWalk S A L r n).getVert (2 * t + 1) =
      .inl (L.colIdx (t : ZMod l), apmColTrace S A L r t) := by
  induction n with
  | zero => exact absurd ht (Nat.not_lt_zero t)
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · rw [apmChainPrefixWalk, walk_append_getVert_left]
      · exact ih hlt
      · rw [apmChainPrefixWalk_length]
        omega
    · have hidx : 2 * t + 1 = (apmChainPrefixWalk S A L r t).length + 1 := by
        rw [apmChainPrefixWalk_length]
      rw [apmChainPrefixWalk, hidx, walk_append_getVert_right]
      rfl

/-- The closed walk of length `2 * l` in `tannerGraph (apmParityCheckMatrix m B S A)` induced by a
cycle chain `L` and a valid closing initial row offset `r` (`apmRowTrace S A L r l = r`). -/
def apmChainWalk {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) (r : ZMod m) (hr : apmRowTrace S A L r l = r) :
    (tannerGraph (apmParityCheckMatrix m B S A)).Walk
      (.inr (L.rowIdx 0, r)) (.inr (L.rowIdx 0, r)) :=
  (apmChainPrefixWalk S A L r l).copy rfl (by simp [hr])

/-- The induced walk `apmChainWalk` has length `2 * l`. -/
@[simp]
theorem apmChainWalk_length {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) (r : ZMod m) (hr : apmRowTrace S A L r l = r) :
    (apmChainWalk S A L r hr).length = 2 * l := by
  rw [apmChainWalk, SimpleGraph.Walk.length_copy, apmChainPrefixWalk_length]

/-- Even-indexed vertices of `apmChainWalk` are check nodes determined by `apmRowTrace`. -/
theorem apmChainWalk_getVert_even {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) (r : ZMod m) (hr : apmRowTrace S A L r l = r)
    {t : ℕ} (ht : t < l) :
    (apmChainWalk S A L r hr).getVert (2 * t) =
      .inr (L.rowIdx (t : ZMod l), apmRowTrace S A L r t) := by
  rw [apmChainWalk, SimpleGraph.Walk.getVert_copy, apmChainPrefixWalk_getVert_even _ _ _ _ ht.le]

/-- Odd-indexed vertices of `apmChainWalk` are variable nodes determined by `apmColTrace`. -/
theorem apmChainWalk_getVert_odd {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) (r : ZMod m) (hr : apmRowTrace S A L r l = r)
    {t : ℕ} (ht : t < l) :
    (apmChainWalk S A L r hr).getVert (2 * t + 1) =
      .inl (L.colIdx (t : ZMod l), apmColTrace S A L r t) := by
  rw [apmChainWalk, SimpleGraph.Walk.getVert_copy, apmChainPrefixWalk_getVert_odd _ _ _ _ ht]

private def walkCast {V : Type*} {G₁ G₂ : SimpleGraph V} (hG : G₁ = G₂) {u v : V}
    (w : G₁.Walk u v) : G₂.Walk u v :=
  hG ▸ w

private theorem walkCast_length {V : Type*} {G₁ G₂ : SimpleGraph V} (hG : G₁ = G₂) {u v : V}
    (w : G₁.Walk u v) : (walkCast hG w).length = w.length := by
  cases hG
  rfl

private theorem walkCast_getVert {V : Type*} {G₁ G₂ : SimpleGraph V} (hG : G₁ = G₂) {u v : V}
    (w : G₁.Walk u v) (i : ℕ) : (walkCast hG w).getVert i = w.getVert i := by
  cases hG
  rfl

private theorem walkCast_isCycle {V : Type*} {G₁ G₂ : SimpleGraph V} (hG : G₁ = G₂) {u : V}
    (w : G₁.Walk u u) : (walkCast hG w).IsCycle ↔ w.IsCycle := by
  cases hG
  rfl

/-- Walk extensionality across endpoint rewrites via length and vertex evaluations. -/
theorem walk_eq_copy_of_getVert {V : Type*} {G : SimpleGraph V} {u v u' v' : V}
    {hu : u' = u} {hv : v' = v} {p : G.Walk u v} {q : G.Walk u' v'}
    (hlen : p.length = q.length) (hvert : ∀ i ≤ p.length, p.getVert i = q.getVert i) :
    p = q.copy hu hv := by
  subst hu hv
  exact SimpleGraph.Walk.ext_getVert_le_length hlen hvert

/-- The closed walk of length `2 * l` in `tannerGraph (qcParityCheckMatrix m B S)` induced by a
QC cycle chain `L` and any initial row offset `r : ZMod m`. -/
def qcChainWalk {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (hqc : IsQCCycleChain S L)
    (r : ZMod m) :
    (tannerGraph (qcParityCheckMatrix m B S)).Walk
      (.inr (L.rowIdx 0, r)) (.inr (L.rowIdx 0, r)) :=
  walkCast (congrArg tannerGraph (qcParityCheckMatrix_def m B S).symm)
    (apmChainWalk S (fun _ _ ↦ 1) L r
      ((qcRowTrace_def S L r l).symm.trans (qcRowTrace_l_eq_self S L hqc r)))

/-- The induced walk `qcChainWalk` has length `2 * l`. -/
@[simp]
theorem qcChainWalk_length {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (hqc : IsQCCycleChain S L)
    (r : ZMod m) :
    (qcChainWalk S L hqc r).length = 2 * l := by
  rw [qcChainWalk, walkCast_length, apmChainWalk_length]

/-- Even-indexed vertices of `qcChainWalk` are check nodes determined by `qcRowTrace`. -/
theorem qcChainWalk_getVert_even {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (hqc : IsQCCycleChain S L)
    (r : ZMod m) {t : ℕ} (ht : t < l) :
    (qcChainWalk S L hqc r).getVert (2 * t) =
      .inr (L.rowIdx (t : ZMod l), qcRowTrace S L r t) := by
  rw [qcChainWalk, walkCast_getVert, apmChainWalk_getVert_even _ _ _ _ _ ht, qcRowTrace_def]

/-- Odd-indexed vertices of `qcChainWalk` are variable nodes determined by `qcColTrace`. -/
theorem qcChainWalk_getVert_odd {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (hqc : IsQCCycleChain S L)
    (r : ZMod m) {t : ℕ} (ht : t < l) :
    (qcChainWalk S L hqc r).getVert (2 * t + 1) =
      .inl (L.colIdx (t : ZMod l), qcColTrace S L r t) := by
  rw [qcChainWalk, walkCast_getVert, apmChainWalk_getVert_odd _ _ _ _ _ ht, qcColTrace_def]

private theorem isCycle_concat_of_cons {V : Type*} {G : SimpleGraph V} {u w : V}
    {hadj : G.Adj u w} {q : G.Walk w u} (hp : (SimpleGraph.Walk.cons hadj q).IsCycle) :
    (q.concat hadj).IsCycle := by
  rw [← SimpleGraph.Walk.isCycle_reverse, SimpleGraph.Walk.reverse_concat,
    SimpleGraph.Walk.cons_isCycle_iff]
  rw [SimpleGraph.Walk.cons_isCycle_iff] at hp
  refine ⟨hp.1.reverse, fun hmem ↦ hp.2 ?_⟩
  simpa [Sym2.eq_swap] using hmem

private theorem tannerGraph_getVert_isLeft {ρ ι R : Type*} [Zero R] {H : Matrix ρ ι R}
    {a b : ι ⊕ ρ} (w : (tannerGraph H).Walk a b) {i : ℕ} (hi : i ≤ w.length) :
    (w.getVert i).isLeft = decide (a.isLeft ↔ Even i) := by
  induction w generalizing i with
  | nil =>
    simp only [SimpleGraph.Walk.length_nil, Nat.le_zero] at hi
    subst hi
    cases a <;> simp
  | @cons x y z hadj q ih =>
    cases i with
    | zero => cases x <;> simp
    | succ i =>
      rw [SimpleGraph.Walk.getVert_cons_succ, ih (Nat.succ_le_succ_iff.mp hi)]
      cases x <;> cases y <;> simp at hadj ⊢ <;> grind

private theorem exists_apmChainWalk_of_isCycle_inr {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (hl : 2 ≤ l) {u₀ : Fin v × ZMod m}
    {p : (tannerGraph (apmParityCheckMatrix m B S A)).Walk (.inr u₀) (.inr u₀)}
    (hp : p.IsCycle) (hlen : p.length = 2 * l) :
    ∃ (L : CycleChain B l) (_ : IsAPMCycleChain S A L) (hr : apmRowTrace S A L u₀.2 l = u₀.2)
      (hrow : L.rowIdx 0 = u₀.1),
      p = (apmChainWalk S A L u₀.2 hr).copy
        (congrArg Sum.inr (Prod.ext hrow rfl)) (congrArg Sum.inr (Prod.ext hrow rfl)) := by
  let G := tannerGraph (apmParityCheckMatrix m B S A)
  have h1 : 0 < p.length := by omega
  have hadj0 : G.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ h1
  rw [p.getVert_zero] at hadj0
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin k × ZMod m, p.getVert 1 = .inl c₀ := by
    cases h : p.getVert 1 with
    | inl x => exact ⟨x, rfl⟩
    | inr y => simp [G, h] at hadj0
  let rowNode : ℕ → Fin v × ZMod m := fun n ↦
    match p.getVert (2 * n) with
    | .inr x => x
    | .inl _ => u₀
  let colNode : ℕ → Fin k × ZMod m := fun n ↦
    match p.getVert (2 * n + 1) with
    | .inl y => y
    | .inr _ => c₀
  have hrow_vert : ∀ n ≤ l, p.getVert (2 * n) = .inr (rowNode n) := by
    intro n hn
    have hpar := tannerGraph_getVert_isLeft p (i := 2 * n) (by omega)
    have hev : Even (2 * n) := ⟨n, by omega⟩
    cases h : p.getVert (2 * n) with
    | inl x => simp [h, hev] at hpar
    | inr y => simp [rowNode, h]
  have hcol_vert : ∀ n < l, p.getVert (2 * n + 1) = .inl (colNode n) := by
    intro n hn
    have hadj := p.adj_getVert_succ (i := 2 * n) (by omega)
    rw [hrow_vert n hn.le] at hadj
    cases h : p.getVert (2 * n + 1) with
    | inl x => simp [colNode, h]
    | inr y => simp [h] at hadj
  have hrow_zero : rowNode 0 = u₀ := by
    have h0 := hrow_vert 0 (Nat.zero_le l)
    rw [p.getVert_zero] at h0
    exact Sum.inr.inj h0.symm
  have hrow_l : rowNode l = u₀ := by
    have hl' := hrow_vert l le_rfl
    have hend : p.getVert (2 * l) = .inr u₀ := by
      rw [← hlen]
      exact p.getVert_length
    rw [hend] at hl'
    exact Sum.inr.inj hl'.symm
  have hadj_rc : ∀ n < l, G.Adj (.inr (rowNode n)) (.inl (colNode n)) := by
    intro n hn
    rw [← hrow_vert n hn.le, ← hcol_vert n hn]
    exact p.adj_getVert_succ (by omega)
  have hadj_cr : ∀ n < l, G.Adj (.inl (colNode n)) (.inr (rowNode (n + 1))) := by
    intro n hn
    rw [← hcol_vert n hn, ← hrow_vert (n + 1) hn]
    exact p.adj_getVert_succ (i := 2 * n + 1) (by omega)
  have hrow_ne : ∀ n < l, (rowNode n).1 ≠ (rowNode (n + 1)).1 := by
    intro n hn heq
    have hrc := hadj_rc n hn
    have hcr := hadj_cr n hn
    rw [tannerGraph_adj_inr_inl, apmParityCheckMatrix_ne_zero_iff] at hrc
    rw [tannerGraph_adj_inl_inr, apmParityCheckMatrix_ne_zero_iff] at hcr
    have hsnd : (rowNode n).2 = (rowNode (n + 1)).2 := by
      rw [hrc.2, hcr.2, heq]
    have hnode : rowNode n = rowNode (n + 1) := Prod.ext heq hsnd
    have hvert : p.getVert (2 * n + 1 - 1) = p.getVert (2 * n + 1 + 1) := by
      rw [Nat.add_sub_cancel, show 2 * n + 1 + 1 = 2 * (n + 1) by omega,
        hrow_vert n hn.le, hrow_vert (n + 1) hn, hnode]
    exact hp.getVert_sub_one_ne_getVert_add_one (i := 2 * n + 1) (by omega) hvert
  have hcol_ne : ∀ n < l, (colNode n).1 ≠ (colNode ((n + 1) % l)).1 := by
    intro n hn heq
    let n' := (n + 1) % l
    have hn' : n' < l := Nat.mod_lt _ (by omega)
    have hrow_eq : rowNode (n + 1) = rowNode n' := by
      by_cases hlast : n + 1 = l
      · simp [n', hlast, hrow_l, hrow_zero]
      · have hlt : n + 1 < l := by omega
        simp [n', Nat.mod_eq_of_lt hlt]
    have hcr := hadj_cr n hn
    rw [hrow_eq] at hcr
    have hrc' := hadj_rc n' hn'
    rw [tannerGraph_adj_inl_inr, apmParityCheckMatrix_ne_zero_iff] at hcr
    rw [tannerGraph_adj_inr_inl, apmParityCheckMatrix_ne_zero_iff] at hrc'
    have hmul : (A (rowNode n').1 (colNode n).1 : ZMod m) * (colNode n).2 +
        S (rowNode n').1 (colNode n).1 =
        (A (rowNode n').1 (colNode n').1 : ZMod m) * (colNode n').2 +
        S (rowNode n').1 (colNode n').1 := by
      rw [← hcr.2, ← hrc'.2]
    rw [← heq] at hmul
    have hsnd : (colNode n).2 = (colNode n').2 := by
      have hmul' := add_right_cancel hmul
      exact Units.mul_right_inj _ |>.mp hmul'
    have hnode : colNode n = colNode n' := Prod.ext heq hsnd
    have hvert : p.getVert (2 * n + 1) = p.getVert (2 * n' + 1) := by
      rw [hcol_vert n hn, hcol_vert n' hn', hnode]
    have hinj := hp.getVert_injOn'
      (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) hvert
    dsimp only [n'] at hinj
    by_cases hlast : n + 1 = l
    · simp only [hlast, Nat.mod_self] at hinj
      omega
    · have hlt : n + 1 < l := by omega
      simp only [Nat.mod_eq_of_lt hlt] at hinj
      omega
  have h1val : (1 : ZMod l).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (by omega : 1 < l)
  have hval_succ : ∀ t : ZMod l, rowNode (t + 1).val = rowNode (t.val + 1) := by
    intro t
    have ht : t.val < l := ZMod.val_lt t
    have hcast : ((t + 1 : ZMod l).val) = (t.val + 1) % l := by
      rw [ZMod.val_add, h1val]
    rw [hcast]
    by_cases hlast : t.val + 1 = l
    · simp [hlast, hrow_l, hrow_zero]
    · rw [Nat.mod_eq_of_lt (by omega)]
  let L : CycleChain B l :=
    { rowIdx := fun t ↦ (rowNode t.val).1
      colIdx := fun t ↦ (colNode t.val).1
      row_mem_left := fun t ↦ by
        have hrc := hadj_rc t.val (ZMod.val_lt t)
        rw [tannerGraph_adj_inr_inl, apmParityCheckMatrix_ne_zero_iff] at hrc
        exact hrc.1
      row_mem_right := fun t ↦ by
        have hcr := hadj_cr t.val (ZMod.val_lt t)
        rw [tannerGraph_adj_inl_inr, apmParityCheckMatrix_ne_zero_iff] at hcr
        rw [hval_succ]
        exact hcr.1
      row_ne_next := fun t ↦ by
        rw [hval_succ]
        exact hrow_ne t.val (ZMod.val_lt t)
      col_ne_next := fun t ↦ by
        have ht : t.val < l := ZMod.val_lt t
        have hcast : ((t + 1 : ZMod l).val) = (t.val + 1) % l := by
          rw [ZMod.val_add, h1val]
        rw [hcast]
        exact hcol_ne t.val ht }
  have htrace : ∀ n ≤ l, (rowNode n).2 = apmRowTrace S A L u₀.2 n := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [hrow_zero]
    | succ n ih =>
      intro hn
      have hn' : n < l := Nat.lt_of_succ_le hn
      have hrc := hadj_rc n hn'
      have hcr := hadj_cr n hn'
      rw [tannerGraph_adj_inr_inl, apmParityCheckMatrix_ne_zero_iff] at hrc
      rw [tannerGraph_adj_inl_inr, apmParityCheckMatrix_ne_zero_iff] at hcr
      have hmod_n : ((n : ZMod l)).val = n := ZMod.val_natCast_of_lt hn'
      have hrow_n : L.rowIdx (n : ZMod l) = (rowNode n).1 := by simp [L, hmod_n]
      have hcol_n : L.colIdx (n : ZMod l) = (colNode n).1 := by simp [L, hmod_n]
      have hrow_n1 : L.rowIdx ((n : ZMod l) + 1) = (rowNode (n + 1)).1 := by
        simp only [L, hval_succ, hmod_n]
      rw [apmRowTrace_succ, hrow_n, hcol_n, hrow_n1, ← ih hn'.le, hcr.2, hrc.2,
        Units.val_mul, mul_assoc]
      simp only [add_sub_cancel_right, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_mul]
  have htrace_col : ∀ n < l, (colNode n).2 = apmColTrace S A L u₀.2 n := by
    intro n hn
    have hrc := hadj_rc n hn
    rw [tannerGraph_adj_inr_inl, apmParityCheckMatrix_ne_zero_iff] at hrc
    have hmod_n : ((n : ZMod l)).val = n := ZMod.val_natCast_of_lt hn
    have hrow_n : L.rowIdx (n : ZMod l) = (rowNode n).1 := by simp [L, hmod_n]
    have hcol_n : L.colIdx (n : ZMod l) = (colNode n).1 := by simp [L, hmod_n]
    rw [apmColTrace_eq, hrow_n, hcol_n, ← htrace n hn.le, hrc.2, zmod_unit_inv_eq]
    simp only [add_sub_cancel_right, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul]
  have hr : apmRowTrace S A L u₀.2 l = u₀.2 := by
    rw [← htrace l le_rfl, hrow_l]
  have hL : IsAPMCycleChain S A L :=
    (exists_validInitialRow_iff_isAPMCycleChain S A L).mp ⟨u₀.2, hr⟩
  have hrow : L.rowIdx 0 = u₀.1 := by
    simp [L, hrow_zero]
  refine ⟨L, hL, hr, hrow, walk_eq_copy_of_getVert (by rw [hlen, apmChainWalk_length]) ?_⟩
  intro i hi
  rw [hlen] at hi
  rcases eq_or_lt_of_le hi with rfl | hlt
  · have hp_end : p.getVert (2 * l) = .inr u₀ := by
      rw [← hlen]
      exact p.getVert_length
    have hq_end : (apmChainWalk S A L u₀.2 hr).getVert (2 * l) = .inr (L.rowIdx 0, u₀.2) := by
      rw [← apmChainWalk_length S A L u₀.2 hr]
      exact (apmChainWalk S A L u₀.2 hr).getVert_length
    rw [hp_end, hq_end]
    exact congrArg Sum.inr (Prod.ext hrow.symm rfl)
  · rcases Nat.even_or_odd i with ⟨t, ht⟩ | ⟨t, ht⟩
    · subst ht
      rw [← two_mul]
      have ht_lt : t < l := by omega
      rw [hrow_vert t ht_lt.le, apmChainWalk_getVert_even S A L u₀.2 hr ht_lt]
      have hmod_t : ((t : ZMod l)).val = t := ZMod.val_natCast_of_lt ht_lt
      exact congrArg Sum.inr (Prod.ext (by simp [L, hmod_t]) (htrace t ht_lt.le))
    · subst ht
      have ht_lt : t < l := by omega
      rw [hcol_vert t ht_lt, apmChainWalk_getVert_odd S A L u₀.2 hr ht_lt]
      have hmod_t : ((t : ZMod l)).val = t := ZMod.val_natCast_of_lt ht_lt
      exact congrArg Sum.inl (Prod.ext (by simp [L, hmod_t]) (htrace_col t ht_lt))

/-- Every simple cycle of length `2 * l` in `tannerGraph (apmParityCheckMatrix m B S A)` rotates to
`apmChainWalk S A L r hr` for a valid APM cycle chain `L` and closing row offset `r : ZMod m`. -/
theorem exists_apmChainWalk_of_isCycle {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    {u : (Fin k × ZMod m) ⊕ (Fin v × ZMod m)}
    {p : (tannerGraph (apmParityCheckMatrix m B S A)).Walk u u}
    (hp : p.IsCycle) (hlen : p.length = 2 * l) :
    ∃ (L : CycleChain B l) (_ : IsAPMCycleChain S A L) (r : ZMod m)
      (hr : apmRowTrace S A L r l = r) (hw : .inr (L.rowIdx 0, r) ∈ p.support),
      p.rotate (.inr (L.rowIdx 0, r)) hw = apmChainWalk S A L r hr := by
  have hl : 2 ≤ l := by
    have h4 := (four_le_length_of_isCycle_tannerGraph hp).1
    omega
  cases u with
  | inr u₀ =>
    rcases u₀ with ⟨i₀, r⟩
    obtain ⟨L, hL, hr, hrow, hp_eq⟩ := exists_apmChainWalk_of_isCycle_inr S A hl hp hlen
    dsimp only at hrow hp_eq
    subst hrow
    simp only [SimpleGraph.Walk.copy_rfl_rfl] at hp_eq
    refine ⟨L, hL, r, hr, p.start_mem_support, ?_⟩
    simp [SimpleGraph.Walk.rotate, hp_eq]
  | inl c₀ =>
    have hpos : 0 < p.length := lt_of_lt_of_le (by omega) hp.three_le_length
    have hadj0 :
        (tannerGraph (apmParityCheckMatrix m B S A)).Adj (p.getVert 0) (p.getVert 1) :=
      p.adj_getVert_succ hpos
    rw [p.getVert_zero] at hadj0
    obtain ⟨⟨i₀, r⟩, h1⟩ : ∃ u₀ : Fin v × ZMod m, p.getVert 1 = .inr u₀ := by
      cases h : p.getVert 1 with
      | inl x => simp [h] at hadj0
      | inr y => exact ⟨y, rfl⟩
    have hw₀ : .inr (i₀, r) ∈ p.support := h1 ▸ p.getVert_mem_support 1
    let p' := p.rotate (.inr (i₀, r)) hw₀
    have hp' : p'.IsCycle := hp.rotate hw₀
    have hlen' : p'.length = 2 * l := (p.length_rotate (.inr (i₀, r)) hw₀).trans hlen
    obtain ⟨L, hL, hr, hrow, hp'_eq⟩ := exists_apmChainWalk_of_isCycle_inr S A hl hp' hlen'
    dsimp only at hrow hp'_eq
    subst hrow
    simp only [SimpleGraph.Walk.copy_rfl_rfl] at hp'_eq
    exact ⟨L, hL, r, hr, hw₀, hp'_eq⟩

/-- Every simple cycle of length `2 * l` in the Tanner graph of `apmParityCheckMatrix m B S A`
induces a valid `2l`-cycle chain `L` satisfying `IsAPMCycleChain`. -/
theorem exists_isAPMCycleChain_of_isCycle {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    {u : (Fin k × ZMod m) ⊕ (Fin v × ZMod m)}
    {p : (tannerGraph (apmParityCheckMatrix m B S A)).Walk u u}
    (hp : p.IsCycle) (hlen : p.length = 2 * l) :
    ∃ L : CycleChain B l, IsAPMCycleChain S A L := by
  obtain ⟨L, hL, _, _, _, _⟩ := exists_apmChainWalk_of_isCycle S A hp hlen
  exact ⟨L, hL⟩

/-- Every simple cycle of length `2 * l` in the Tanner graph of `qcParityCheckMatrix m B S`
induces a valid `2l`-cycle chain `L` satisfying `IsQCCycleChain`. -/
theorem exists_isQCCycleChain_of_isCycle {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m)
    {u : (Fin k × ZMod m) ⊕ (Fin v × ZMod m)}
    {p : (tannerGraph (qcParityCheckMatrix m B S)).Walk u u}
    (hp : p.IsCycle) (hlen : p.length = 2 * l) :
    ∃ L : CycleChain B l, IsQCCycleChain S L := by
  let p' := walkCast (congrArg tannerGraph (qcParityCheckMatrix_def m B S)) p
  have hp' : p'.IsCycle := (walkCast_isCycle _ p).mpr hp
  have hlen' : p'.length = 2 * l := (walkCast_length _ p).trans hlen
  obtain ⟨L, hL⟩ := exists_isAPMCycleChain_of_isCycle S (fun _ _ ↦ 1) hp' hlen'
  exact ⟨L, (isAPMCycleChain_one_iff S L).mp hL⟩

end CycleCorrespondence

/-! ### Allowability Criteria for APM and QC Cycle Chains -/

section Allowability

/-- An APM cycle chain `L` is allowable if it satisfies the modular closure condition
`IsAPMCycleChain S A L` and every closing initial row offset `r` induces a simple cycle
`apmChainWalk S A L r hr` of length `2 * l`. -/
def IsAllowableAPMChain {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) : Prop :=
  IsAPMCycleChain S A L ∧
    ∀ (r : ZMod m) (hr : apmRowTrace S A L r l = r), (apmChainWalk S A L r hr).IsCycle

/-- Unfolding equivalence for `IsAllowableAPMChain` in terms of closing `apmChainWalk`s. -/
theorem isAllowableAPMChain_iff_walks {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ)
    (L : CycleChain B l) :
    IsAllowableAPMChain S A L ↔
      IsAPMCycleChain S A L ∧
        ∀ (r : ZMod m) (hr : apmRowTrace S A L r l = r), (apmChainWalk S A L r hr).IsCycle := by
  rfl

/-- A QC cycle chain `L` is allowable if it is allowable as an APM cycle chain with unit
shifts. -/
def IsAllowableQCChain {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) : Prop :=
  IsAllowableAPMChain S (fun _ _ ↦ 1) L

/-- Definitional characterization of `IsAllowableQCChain` via `IsAllowableAPMChain` with unit
shifts. -/
theorem isAllowableQCChain_def {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) :
    IsAllowableQCChain S L ↔ IsAllowableAPMChain S (fun _ _ ↦ 1) L := by
  rfl

private theorem two_le_of_cycleChain {v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (L : CycleChain B l) : 2 ≤ l := by
  have hne0 : l ≠ 0 := NeZero.ne l
  by_contra hlt
  have hl1 : l = 1 := by omega
  subst hl1
  have h0 : (0 : ZMod 1) = 0 + 1 := Subsingleton.elim _ _
  exact L.row_ne_next 0 (congrArg L.rowIdx h0)

private theorem isCycle_iff_injOn_getVert {V : Type*} {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (hlen : 3 ≤ p.length) :
    p.IsCycle ↔ Set.InjOn p.getVert {i | i ≤ p.length - 1} := by
  refine ⟨fun hp ↦ hp.getVert_injOn', fun hinj ↦ ?_⟩
  obtain ⟨v, hadj, q, rfl⟩ := SimpleGraph.Walk.not_nil_iff.mp
    (SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega : 0 < p.length))
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  rw [SimpleGraph.Walk.length_cons] at hlen hinj
  have hpath : q.IsPath := by
    rw [← SimpleGraph.Walk.IsPath.getVert_injOn_iff]
    intro a ha b hb hab
    simp only [Set.mem_ofPred_eq] at ha hb
    rcases Nat.lt_or_eq_of_le ha with ha' | rfl <;>
      rcases Nat.lt_or_eq_of_le hb with hb' | rfl
    · have hab' : (SimpleGraph.Walk.cons hadj q).getVert (a + 1) =
          (SimpleGraph.Walk.cons hadj q).getVert (b + 1) := by
        simpa only [SimpleGraph.Walk.getVert_cons_succ] using hab
      have h := hinj (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) hab'
      omega
    · have hab' : (SimpleGraph.Walk.cons hadj q).getVert (a + 1) =
          (SimpleGraph.Walk.cons hadj q).getVert 0 := by
        rw [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
        exact hab.trans q.getVert_length
      have h := hinj (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) hab'
      omega
    · have hab' : (SimpleGraph.Walk.cons hadj q).getVert 0 =
          (SimpleGraph.Walk.cons hadj q).getVert (b + 1) := by
        rw [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
        exact q.getVert_length.symm.trans hab
      have h := hinj (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) hab'
      omega
    · rfl
  refine ⟨hpath, fun hmem ↦ ?_⟩
  have hpen : q.getVert 0 = q.getVert (q.length - 1) :=
    q.getVert_zero.trans (hpath.eq_penultimate_of_mem_edges hmem)
  have h0 := hpath.getVert_injOn (by simp) (by simp) hpen
  omega

/-- Allowability of an APM cycle chain `L` is equivalent to `IsAPMCycleChain S A L` together with
the distinctness of all intermediate check vertices `(i_p, δ^{→,p})` and variable vertices
`(j_p, δ^{↑,p})` for `0 ≤ p < q ≤ l - 1` under every closing initial row offset `r`. -/
theorem isAllowableAPMChain_iff {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (A : Fin v → Fin k → (ZMod m)ˣ) (L : CycleChain B l) :
    IsAllowableAPMChain S A L ↔
      IsAPMCycleChain S A L ∧
        ∀ (r : ZMod m), apmRowTrace S A L r l = r →
          ∀ {p q : ℕ}, p < q → q ≤ l - 1 →
            (L.rowIdx (p : ZMod l), apmRowTrace S A L r p) ≠
              (L.rowIdx (q : ZMod l), apmRowTrace S A L r q) ∧
            (L.colIdx (p : ZMod l), apmColTrace S A L r p) ≠
              (L.colIdx (q : ZMod l), apmColTrace S A L r q) := by
  have hl : 2 ≤ l := two_le_of_cycleChain L
  rw [isAllowableAPMChain_iff_walks]
  refine and_congr_right fun _ ↦ forall₂_congr fun r hr ↦ ?_
  have hlen : 3 ≤ (apmChainWalk S A L r hr).length := by
    rw [apmChainWalk_length]
    omega
  rw [isCycle_iff_injOn_getVert hlen]
  simp only [apmChainWalk_length, Set.InjOn, Set.mem_ofPred_eq]
  constructor
  · intro hinj p q hpq hql
    refine ⟨fun hrow ↦ ?_, fun hcol ↦ ?_⟩
    · have hget : (apmChainWalk S A L r hr).getVert (2 * p) =
          (apmChainWalk S A L r hr).getVert (2 * q) := by
        rw [apmChainWalk_getVert_even S A L r hr (by omega),
          apmChainWalk_getVert_even S A L r hr (by omega), hrow]
      have h := hinj (by omega) (by omega) hget
      omega
    · have hget : (apmChainWalk S A L r hr).getVert (2 * p + 1) =
          (apmChainWalk S A L r hr).getVert (2 * q + 1) := by
        rw [apmChainWalk_getVert_odd S A L r hr (by omega),
          apmChainWalk_getVert_odd S A L r hr (by omega), hcol]
      have h := hinj (by omega) (by omega) hget
      omega
  · intro hpair a ha b hb hab
    by_cases heq : a = b
    · exact heq
    · exfalso
      rcases Nat.even_or_odd a with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
        rcases Nat.even_or_odd b with ⟨q, hq⟩ | ⟨q, hq⟩
      · subst hp hq
        rw [← two_mul, ← two_mul, apmChainWalk_getVert_even S A L r hr (by omega),
          apmChainWalk_getVert_even S A L r hr (by omega), Sum.inr.injEq] at hab
        rcases Nat.lt_trichotomy p q with hpq | rfl | hqp
        · exact (hpair hpq (by omega)).1 hab
        · exact heq rfl
        · exact (hpair hqp (by omega)).1 hab.symm
      · subst hp hq
        rw [← two_mul, apmChainWalk_getVert_even S A L r hr (by omega),
          apmChainWalk_getVert_odd S A L r hr (by omega)] at hab
        exact Sum.inr_ne_inl hab
      · subst hp hq
        rw [← two_mul, apmChainWalk_getVert_odd S A L r hr (by omega),
          apmChainWalk_getVert_even S A L r hr (by omega)] at hab
        exact Sum.inl_ne_inr hab
      · subst hp hq
        rw [apmChainWalk_getVert_odd S A L r hr (by omega),
          apmChainWalk_getVert_odd S A L r hr (by omega), Sum.inl.injEq] at hab
        rcases Nat.lt_trichotomy p q with hpq | rfl | hqp
        · exact (hpair hpq (by omega)).2 hab
        · exact heq rfl
        · exact (hpair hqp (by omega)).2 hab.symm

/-- Partial row slope difference `∑_{u=p}^{q-1} (s_{i_{u+1}, j_u} - s_{i_u, j_u})` in `ZMod m`
for a QC-LDPC cycle chain. -/
def qcRowDiff {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (p q : ℕ) : ZMod m :=
  ∑ u ∈ Finset.Ico p q,
    (S (L.rowIdx ((u : ZMod l) + 1)) (L.colIdx (u : ZMod l)) -
      S (L.rowIdx (u : ZMod l)) (L.colIdx (u : ZMod l)))

/-- Definitional expansion of `qcRowDiff`. -/
theorem qcRowDiff_def {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (p q : ℕ) :
    qcRowDiff S L p q =
      ∑ u ∈ Finset.Ico p q,
        (S (L.rowIdx ((u : ZMod l) + 1)) (L.colIdx (u : ZMod l)) -
          S (L.rowIdx (u : ZMod l)) (L.colIdx (u : ZMod l))) := by
  rfl

/-- Partial column slope difference `∑_{u=p}^{q-1} (s_{i_{u+1}, j_{u+1}} - s_{i_{u+1}, j_u})` in
`ZMod m` for a QC-LDPC cycle chain. -/
def qcColDiff {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (p q : ℕ) : ZMod m :=
  ∑ u ∈ Finset.Ico p q,
    (S (L.rowIdx ((u : ZMod l) + 1)) (L.colIdx ((u : ZMod l) + 1)) -
      S (L.rowIdx ((u : ZMod l) + 1)) (L.colIdx (u : ZMod l)))

/-- Definitional expansion of `qcColDiff`. -/
theorem qcColDiff_def {m v k l : ℕ} [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) (p q : ℕ) :
    qcColDiff S L p q =
      ∑ u ∈ Finset.Ico p q,
        (S (L.rowIdx ((u : ZMod l) + 1)) (L.colIdx ((u : ZMod l) + 1)) -
          S (L.rowIdx ((u : ZMod l) + 1)) (L.colIdx (u : ZMod l))) := by
  rfl

private theorem qcRowTrace_sub_eq_qcRowDiff {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (r : ZMod m) {p q : ℕ} (hpq : p ≤ q) :
    qcRowTrace S L r q - qcRowTrace S L r p = qcRowDiff S L p q := by
  rw [qcRowTrace_eq, qcRowTrace_eq, add_sub_add_left_eq_sub,
    ← Finset.sum_Ico_eq_sub _ hpq, qcRowDiff_def]

private theorem qcColTrace_sub_eq_neg_qcColDiff {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (r : ZMod m) {p q : ℕ} (hpq : p ≤ q) :
    qcColTrace S L r q - qcColTrace S L r p = -qcColDiff S L p q := by
  induction q, hpq using Nat.le_induction with
  | base => simp [qcColDiff_def]
  | succ q hpq ih =>
    have hstep : qcColTrace S L r (q + 1) - qcColTrace S L r q =
        -(S (L.rowIdx ((q : ZMod l) + 1)) (L.colIdx ((q : ZMod l) + 1)) -
          S (L.rowIdx ((q : ZMod l) + 1)) (L.colIdx (q : ZMod l))) := by
      rw [qcColTrace_eq, qcColTrace_eq, Finset.sum_range_succ, Nat.cast_add_one]
      ring
    rw [qcColDiff_def, Finset.sum_Ico_succ_top hpq, neg_add, ← qcColDiff_def, ← ih, ← hstep]
    ring

/-- Allowability of a QC cycle chain `L` is equivalent to `IsQCCycleChain S L` together with
nonvanishing partial row slope differences whenever `i_p = i_q` and nonvanishing partial column
slope differences whenever `j_p = j_q` for all `0 ≤ p < q ≤ l - 1`. -/
theorem isAllowableQCChain_iff {m v k l : ℕ} [NeZero m] [NeZero l] {B : BlockDesign v k}
    (S : Fin v → Fin k → ZMod m) (L : CycleChain B l) :
    IsAllowableQCChain S L ↔
      IsQCCycleChain S L ∧
        ∀ {p q : ℕ}, p < q → q ≤ l - 1 →
          (L.rowIdx (p : ZMod l) = L.rowIdx (q : ZMod l) → qcRowDiff S L p q ≠ 0) ∧
          (L.colIdx (p : ZMod l) = L.colIdx (q : ZMod l) → qcColDiff S L p q ≠ 0) := by
  rw [isAllowableQCChain_def, isAllowableAPMChain_iff, isAPMCycleChain_one_iff]
  refine and_congr_right fun hqc ↦ ?_
  constructor
  · intro h p q hpq hql
    obtain ⟨hrow, hcol⟩ := h 0 (qcRowTrace_l_eq_self S L hqc 0) hpq hql
    refine ⟨fun hi hdiff ↦ hrow ?_, fun hj hdiff ↦ hcol ?_⟩
    · refine Prod.ext hi ?_
      have hsub : qcRowTrace S L 0 q - qcRowTrace S L 0 p = 0 := by
        rw [qcRowTrace_sub_eq_qcRowDiff S L 0 hpq.le, hdiff]
      exact (sub_eq_zero.mp hsub).symm
    · refine Prod.ext hj ?_
      have hsub : qcColTrace S L 0 q - qcColTrace S L 0 p = 0 := by
        rw [qcColTrace_sub_eq_neg_qcColDiff S L 0 hpq.le, hdiff, neg_zero]
      exact (sub_eq_zero.mp hsub).symm
  · intro h r _ p q hpq hql
    obtain ⟨hrow, hcol⟩ := h hpq hql
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · apply hrow (Prod.mk.inj heq).1
      have h2 : qcRowTrace S L r p = qcRowTrace S L r q := (Prod.mk.inj heq).2
      rw [← qcRowTrace_sub_eq_qcRowDiff S L r hpq.le, h2, sub_self]
    · apply hcol (Prod.mk.inj heq).1
      have h2 : qcColTrace S L r p = qcColTrace S L r q := (Prod.mk.inj heq).2
      have hneg : -qcColDiff S L p q = 0 := by
        rw [← qcColTrace_sub_eq_neg_qcColDiff S L r hpq.le, h2, sub_self]
      exact neg_eq_zero.mp hneg

/-- Every allowable QC cycle chain satisfies the modular QC closure condition `IsQCCycleChain`. -/
theorem IsAllowableQCChain.isQCCycleChain {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} {S : Fin v → Fin k → ZMod m} {L : CycleChain B l}
    (hallow : IsAllowableQCChain S L) :
    IsQCCycleChain S L :=
  ((isAllowableQCChain_iff S L).mp hallow).1

/-- For a QC cycle chain satisfying `IsQCCycleChain`, `qcChainWalk` at any single initial row
offset `r₀` is a simple cycle if and only if `L` is allowable. -/
theorem qcChainWalk_isCycle_iff_isAllowableQCChain {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (hqc : IsQCCycleChain S L) (r₀ : ZMod m) :
    (qcChainWalk S L hqc r₀).IsCycle ↔ IsAllowableQCChain S L := by
  have hl : 2 ≤ l := two_le_of_cycleChain L
  constructor
  · intro hcyc
    rw [isAllowableQCChain_iff]
    refine ⟨hqc, fun {p q} hpq hql ↦ ?_⟩
    have hinj := hcyc.getVert_injOn'
    simp only [qcChainWalk_length, Set.InjOn, Set.mem_ofPred_eq] at hinj
    refine ⟨fun hi hdiff ↦ ?_, fun hj hdiff ↦ ?_⟩
    · have hsub : qcRowTrace S L r₀ q - qcRowTrace S L r₀ p = 0 := by
        rw [qcRowTrace_sub_eq_qcRowDiff S L r₀ hpq.le, hdiff]
      have hget : (qcChainWalk S L hqc r₀).getVert (2 * p) =
          (qcChainWalk S L hqc r₀).getVert (2 * q) := by
        rw [qcChainWalk_getVert_even S L hqc r₀ (by omega),
          qcChainWalk_getVert_even S L hqc r₀ (by omega), hi, sub_eq_zero.mp hsub]
      have h := hinj (by omega) (by omega) hget
      omega
    · have hsub : qcColTrace S L r₀ q - qcColTrace S L r₀ p = 0 := by
        rw [qcColTrace_sub_eq_neg_qcColDiff S L r₀ hpq.le, hdiff, neg_zero]
      have hget : (qcChainWalk S L hqc r₀).getVert (2 * p + 1) =
          (qcChainWalk S L hqc r₀).getVert (2 * q + 1) := by
        rw [qcChainWalk_getVert_odd S L hqc r₀ (by omega),
          qcChainWalk_getVert_odd S L hqc r₀ (by omega), hj, sub_eq_zero.mp hsub]
      have h := hinj (by omega) (by omega) hget
      omega
  · intro hallow
    rw [isAllowableQCChain_def, isAllowableAPMChain_iff_walks] at hallow
    rw [qcChainWalk, walkCast_isCycle]
    exact hallow.2 r₀ (qcRowTrace_l_eq_self S L hqc r₀)

/-- Every allowable QC cycle chain induces a simple cycle `qcChainWalk S L _ r` for each initial
row offset `r : ZMod m`. -/
theorem qcChainWalk_isCycle_of_isAllowableQCChain {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (hallow : IsAllowableQCChain S L) (r : ZMod m) :
    (qcChainWalk S L hallow.isQCCycleChain r).IsCycle :=
  (qcChainWalk_isCycle_iff_isAllowableQCChain S L hallow.isQCCycleChain r).mpr hallow

/-- If `qcChainWalk` is a simple cycle at any single initial row offset `r₀`, then `L` is an
allowable QC cycle chain. -/
theorem isAllowableQCChain_of_qcChainWalk_isCycle {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) (L : CycleChain B l)
    (hqc : IsQCCycleChain S L) (r₀ : ZMod m) (hcyc : (qcChainWalk S L hqc r₀).IsCycle) :
    IsAllowableQCChain S L :=
  (qcChainWalk_isCycle_iff_isAllowableQCChain S L hqc r₀).mp hcyc

/-- Every simple cycle of length `2 * l` in `tannerGraph (qcParityCheckMatrix m B S)` based at a
check node `.inr u₀` equals a copy of `qcChainWalk S L hallow.isQCCycleChain u₀.2` for an
allowable QC cycle chain `L`. -/
theorem exists_qcChainWalk_of_isCycle_inr {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m) {u₀ : Fin v × ZMod m}
    {p : (tannerGraph (qcParityCheckMatrix m B S)).Walk (.inr u₀) (.inr u₀)}
    (hp : p.IsCycle) (hlen : p.length = 2 * l) :
    ∃ (L : CycleChain B l) (hallow : IsAllowableQCChain S L) (hrow : L.rowIdx 0 = u₀.1),
      p = (qcChainWalk S L hallow.isQCCycleChain u₀.2).copy
        (congrArg Sum.inr (Prod.ext hrow rfl)) (congrArg Sum.inr (Prod.ext hrow rfl)) := by
  have hl : 2 ≤ l := by
    have h3 : 3 ≤ p.length := hp.three_le_length
    omega
  let p' := walkCast (congrArg tannerGraph (qcParityCheckMatrix_def m B S)) p
  have hp' : p'.IsCycle := (walkCast_isCycle _ p).mpr hp
  have hlen' : p'.length = 2 * l := (walkCast_length _ p).trans hlen
  obtain ⟨L, hL, _, hrow, hp'_eq⟩ :=
    exists_apmChainWalk_of_isCycle_inr S (fun _ _ ↦ 1) hl hp' hlen'
  have hqc : IsQCCycleChain S L := (isAPMCycleChain_one_iff S L).mp hL
  have hwalk_eq : p = (qcChainWalk S L hqc u₀.2).copy
      (congrArg Sum.inr (Prod.ext hrow rfl)) (congrArg Sum.inr (Prod.ext hrow rfl)) := by
    refine walk_eq_copy_of_getVert (by rw [hlen, qcChainWalk_length]) fun i hi ↦ ?_
    have hget := congrArg (fun w ↦ w.getVert i) hp'_eq
    rw [SimpleGraph.Walk.getVert_copy] at hget
    rw [← walkCast_getVert (congrArg tannerGraph (qcParityCheckMatrix_def m B S)) p i, hget,
      qcChainWalk, walkCast_getVert]
  have hcyc : (qcChainWalk S L hqc u₀.2).IsCycle := by
    have hcopy : ((qcChainWalk S L hqc u₀.2).copy
        (congrArg Sum.inr (Prod.ext hrow rfl))
        (congrArg Sum.inr (Prod.ext hrow rfl))).IsCycle := hwalk_eq ▸ hp
    exact (SimpleGraph.Walk.isCycle_copy _ _).mp hcopy
  have hallow : IsAllowableQCChain S L :=
    (qcChainWalk_isCycle_iff_isAllowableQCChain S L hqc u₀.2).mp hcyc
  exact ⟨L, hallow, hrow, hwalk_eq⟩

/-- Every simple cycle of length `2 * l` in `tannerGraph (qcParityCheckMatrix m B S)` rotates to
`qcChainWalk S L hallow.isQCCycleChain r` for an allowable QC cycle chain `L` and row offset
`r : ZMod m`. -/
theorem exists_qcChainWalk_of_isCycle {m v k l : ℕ} [NeZero m] [NeZero l]
    {B : BlockDesign v k} (S : Fin v → Fin k → ZMod m)
    {u : (Fin k × ZMod m) ⊕ (Fin v × ZMod m)}
    {p : (tannerGraph (qcParityCheckMatrix m B S)).Walk u u}
    (hp : p.IsCycle) (hlen : p.length = 2 * l) :
    ∃ (L : CycleChain B l) (hallow : IsAllowableQCChain S L) (r : ZMod m)
      (hw : .inr (L.rowIdx 0, r) ∈ p.support),
      p.rotate (.inr (L.rowIdx 0, r)) hw = qcChainWalk S L hallow.isQCCycleChain r := by
  cases u with
  | inr u₀ =>
    rcases u₀ with ⟨i₀, r⟩
    obtain ⟨L, hallow, hrow, hp_eq⟩ := exists_qcChainWalk_of_isCycle_inr S hp hlen
    dsimp only at hrow hp_eq
    subst hrow
    simp only [SimpleGraph.Walk.copy_rfl_rfl] at hp_eq
    refine ⟨L, hallow, r, p.start_mem_support, ?_⟩
    simp [SimpleGraph.Walk.rotate, hp_eq]
  | inl c₀ =>
    have hpos : 0 < p.length := lt_of_lt_of_le (by omega) hp.three_le_length
    have hadj0 : (tannerGraph (qcParityCheckMatrix m B S)).Adj (p.getVert 0) (p.getVert 1) :=
      p.adj_getVert_succ hpos
    rw [p.getVert_zero] at hadj0
    obtain ⟨⟨i₀, r⟩, h1⟩ : ∃ u₀ : Fin v × ZMod m, p.getVert 1 = .inr u₀ := by
      cases h : p.getVert 1 with
      | inl x => simp [h] at hadj0
      | inr y => exact ⟨y, rfl⟩
    have hw₀ : .inr (i₀, r) ∈ p.support := h1 ▸ p.getVert_mem_support 1
    let p' := p.rotate (.inr (i₀, r)) hw₀
    have hp' : p'.IsCycle := hp.rotate hw₀
    have hlen' : p'.length = 2 * l := (p.length_rotate (.inr (i₀, r)) hw₀).trans hlen
    obtain ⟨L, hallow, hrow, hp'_eq⟩ := exists_qcChainWalk_of_isCycle_inr S hp' hlen'
    dsimp only at hrow hp'_eq
    subst hrow
    simp only [SimpleGraph.Walk.copy_rfl_rfl] at hp'_eq
    exact ⟨L, hallow, r, hw₀, hp'_eq⟩

end Allowability

end Papers.arxiv_2310_12556
