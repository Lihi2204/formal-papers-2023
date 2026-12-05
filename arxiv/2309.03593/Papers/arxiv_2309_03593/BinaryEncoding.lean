module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastiaan Brand, Tim Coopmans, Alfons
   Laarman, "Quantum Graph-State Synthesis with SAT", arXiv:2309.03593,
   https://arxiv.org/abs/2309.03593. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.FinRange

/-!
# Binary Integer Comparison Encodings in CNF

This module formalizes the binary disequality and upper-bound CNF encodings from Appendix A of
Sebastiaan Brand, Tim Coopmans, and Alfons Laarman, *Quantum Graph-State Synthesis with SAT*
(`arXiv:2309.03593`, Equations (10)–(11), `\label{eq:neq}` and `\label{eq:leq}`,
`main.tex:968-984`), using the upstream `Cslib.Logic.PL.CNF` carrier from `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2309_03593.bitsToNat`: little-endian unsigned value of an `m`-bit vector
  `Fin m → Bool`.
* `Papers.arxiv_2309_03593.natToBits`: `m`-bit binary expansion of a natural number.
* `Papers.arxiv_2309_03593.cnfNeq`: the single-clause CNF encoding `f_≠(y, b)` of `y ≠ b`
  (`\label{eq:neq}`, `main.tex:972`).
* `Papers.arxiv_2309_03593.cnfLeq`: the CNF encoding `f_≤(y, b)` of `y ≤ b`
  (`\label{eq:leq}`, `main.tex:977`).
* `Papers.arxiv_2309_03593.cnfOrClause`: prefixing a disjunctive guard clause to every clause
  of a CNF formula (used to express implications `A → B` as `¬A ∨ B` in CNF).

## Main results

* `Papers.arxiv_2309_03593.bitsToNat_lt`, `bitsToNat_natToBits`, `natToBits_bitsToNat`:
  exact bijection between `Fin m → Bool` and `{b : ℕ // b < 2 ^ m}`.
* `Papers.arxiv_2309_03593.eval_cnfNeq_iff`: exact soundness and completeness of `cnfNeq`
  for `b < 2 ^ m`.
* `Papers.arxiv_2309_03593.eval_cnfLeq_iff`: exact soundness and completeness of `cnfLeq`
  for `b < 2 ^ m`.
* `Papers.arxiv_2309_03593.cnfLeq_length_le`: `(cnfLeq vars b).length ≤ m`.
* `Papers.arxiv_2309_03593.eval_cnfOrClause_iff`: `(cnfOrClause p φ).eval σ = true ↔
  p.eval σ = true ∨ φ.eval σ = true`.
-/

public section

namespace Papers.arxiv_2309_03593

open Cslib.Logic.PL

/-! ### Little-endian binary encoding of natural numbers -/

/-- Little-endian unsigned value `∑ i < m, (if f i then 2 ^ i else 0)` of an `m`-bit vector. -/
def bitsToNat {m : ℕ} (f : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if f i then 2 ^ i.val else 0

/-- Little-endian `m`-bit binary expansion of `b : ℕ` (`i`-th bit is `b.testBit i`). -/
def natToBits (m b : ℕ) : Fin m → Bool :=
  fun i ↦ b.testBit i.val

/-- Evaluation of `natToBits` at index `i`. -/
@[simp]
theorem natToBits_apply (m b : ℕ) (i : Fin m) : natToBits m b i = b.testBit i.val := by
  rfl

/-- `bitsToNat` on `0` bits is `0`. -/
@[simp]
theorem bitsToNat_zero (f : Fin 0 → Bool) : bitsToNat f = 0 := by
  simp [bitsToNat]

/-- Peeling off the least significant bit of `bitsToNat`. -/
theorem bitsToNat_succ {m : ℕ} (f : Fin (m + 1) → Bool) :
    bitsToNat f = (if f 0 then 1 else 0) + 2 * bitsToNat (fun i : Fin m ↦ f i.succ) := by
  simp only [bitsToNat, Fin.sum_univ_succ, Fin.val_zero, pow_zero, Fin.val_succ, pow_succ',
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : f i.succ = true <;> simp [h]

/-- Peeling off the most significant bit of `bitsToNat`. -/
theorem bitsToNat_castSucc {m : ℕ} (f : Fin (m + 1) → Bool) :
    bitsToNat f = bitsToNat (fun i : Fin m ↦ f i.castSucc) +
      if f (Fin.last m) then 2 ^ m else 0 := by
  rw [bitsToNat, Fin.sum_univ_castSucc]
  rfl

/-- Every `m`-bit vector encodes a natural number strictly less than `2 ^ m`. -/
theorem bitsToNat_lt {m : ℕ} (f : Fin m → Bool) : bitsToNat f < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [bitsToNat_succ, pow_succ']
    have hlt := ih (fun i : Fin m ↦ f i.succ)
    cases f 0 <;> simp <;> omega

/-- Extracting the `i`-th bit of `bitsToNat f` recovers `f i`. -/
theorem testBit_bitsToNat {m : ℕ} (f : Fin m → Bool) (i : Fin m) :
    (bitsToNat f).testBit i.val = f i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [bitsToNat_succ]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · cases h0 : f 0
      · simp [Nat.testBit_zero]
      · simp [Nat.testBit_zero, Nat.add_mod]
    · simp only [Fin.val_succ]
      cases h0 : f 0
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [Nat.testBit_succ, Nat.mul_div_right _ (by decide)]
        exact ih (fun k : Fin m ↦ f k.succ) j
      · simp only [↓reduceIte]
        rw [Nat.testBit_succ, add_comm, Nat.mul_add_div (by decide)]
        simp only [Nat.reduceDiv, add_zero]
        exact ih (fun k : Fin m ↦ f k.succ) j

/-- Roundtrip `natToBits m (bitsToNat f) = f`. -/
@[simp]
theorem natToBits_bitsToNat {m : ℕ} (f : Fin m → Bool) :
    natToBits m (bitsToNat f) = f := by
  ext i
  exact testBit_bitsToNat f i

/-- Roundtrip `bitsToNat (natToBits m b) = b` whenever `b < 2 ^ m`. -/
theorem bitsToNat_natToBits {m b : ℕ} (hb : b < 2 ^ m) :
    bitsToNat (natToBits m b) = b := by
  induction m generalizing b with
  | zero =>
    simp only [pow_zero] at hb
    simp [Nat.lt_one_iff.mp hb]
  | succ m ih =>
    rw [bitsToNat_succ]
    have hsub : (fun i : Fin m ↦ natToBits (m + 1) b i.succ) = natToBits m (b / 2) := by
      ext i
      simp [natToBits, Nat.testBit_succ]
    rw [hsub, ih (by rw [pow_succ'] at hb; omega)]
    simp only [natToBits_apply, Fin.val_zero, Nat.testBit_zero]
    have hmod := Nat.div_add_mod b 2
    by_cases h1 : b % 2 = 1 <;> simp [h1] <;> omega

/-- Injectivity of `bitsToNat`. -/
theorem bitsToNat_injective {m : ℕ} : Function.Injective (bitsToNat (m := m)) := by
  intro f g h
  have := congrArg (natToBits m) h
  simpa using this

/-- Bitwise characterization of `bitsToNat f ≤ bitsToNat g` matching Eq. (11) (`\label{eq:leq}`,
`main.tex:977`). -/
theorem bitsToNat_le_iff {m : ℕ} (f g : Fin m → Bool) :
    bitsToNat f ≤ bitsToNat g ↔
      ∀ i : Fin m, g i = false →
        f i = false ∨ ∃ j : Fin m, i < j ∧ g j = true ∧ f j = false := by
  induction m with
  | zero =>
    simp only [bitsToNat_zero, le_refl, true_iff]
    intro i
    exact Fin.elim0 i
  | succ m ih =>
    rw [bitsToNat_castSucc f, bitsToNat_castSucc g]
    have hfLo : bitsToNat (fun i : Fin m ↦ f i.castSucc) < 2 ^ m := bitsToNat_lt _
    have hgLo : bitsToNat (fun i : Fin m ↦ g i.castSucc) < 2 ^ m := bitsToNat_lt _
    cases hfTop : f (Fin.last m) <;> cases hgTop : g (Fin.last m)
    · -- both MSBs are false
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [ih (fun i : Fin m ↦ f i.castSucc) (fun i : Fin m ↦ g i.castSucc)]
      constructor
      · intro h i hgi
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i hgi
        · intro _; exact Or.inl hfTop
        · intro hgi'
          rcases h i' hgi' with hfi' | ⟨j', hj', hgj', hfj'⟩
          · exact Or.inl hfi'
          · exact Or.inr ⟨j'.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj', hgj', hfj'⟩
      · intro h i' hgi'
        rcases h i'.castSucc hgi' with hfi' | ⟨j, hj, hgj, hfj⟩
        · exact Or.inl hfi'
        · refine Fin.lastCases ?_ (fun j' ↦ ?_) j hj hgj hfj
          · intro _ hgj' _; rw [hgTop] at hgj'; cases hgj'
          · intro hj' hgj' hfj'
            exact Or.inr ⟨j', Fin.castSucc_lt_castSucc_iff.mp hj', hgj', hfj'⟩
    · -- f MSB false, g MSB true: always ≤
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      constructor
      · intro _ i hgi
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i hgi
        · intro hgl; rw [hgTop] at hgl; cases hgl
        · intro _
          exact Or.inr ⟨Fin.last m, Fin.castSucc_lt_last i', hgTop, hfTop⟩
      · intro _
        omega
    · -- f MSB true, g MSB false: never ≤
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      constructor
      · intro hle
        omega
      · intro h
        rcases h (Fin.last m) hgTop with hfl | ⟨j, hj, _, _⟩
        · rw [hfTop] at hfl; cases hfl
        · exact absurd hj (not_lt_of_ge (Fin.le_last j))
    · -- both MSBs are true
      simp only [↓reduceIte, Nat.add_le_add_iff_right]
      rw [ih (fun i : Fin m ↦ f i.castSucc) (fun i : Fin m ↦ g i.castSucc)]
      constructor
      · intro h i hgi
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i hgi
        · intro hgl; rw [hgTop] at hgl; cases hgl
        · intro hgi'
          rcases h i' hgi' with hfi' | ⟨j', hj', hgj', hfj'⟩
          · exact Or.inl hfi'
          · exact Or.inr ⟨j'.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj', hgj', hfj'⟩
      · intro h i' hgi'
        rcases h i'.castSucc hgi' with hfi' | ⟨j, hj, hgj, hfj⟩
        · exact Or.inl hfi'
        · refine Fin.lastCases ?_ (fun j' ↦ ?_) j hj hgj hfj
          · intro _ _ hfl; rw [hfTop] at hfl; cases hfl
          · intro hj' hgj' hfj'
            exact Or.inr ⟨j', Fin.castSucc_lt_castSucc_iff.mp hj', hgj', hfj'⟩

/-! ### CNF encodings for `y ≠ b`, `y ≤ b`, and guarded implications -/

section CNFEncodings

variable {V : Type*}

/-- **Equation (10) (`\label{eq:neq}`, `main.tex:972`)**: single-clause CNF encoding
`f_≠(y, b)` of `bitsToNat (σ ∘ vars) ≠ b`, containing `y_i` when bit `i` of `b` is `0` and
`¬y_i` when bit `i` of `b` is `1`. -/
def cnfNeq {m : ℕ} (vars : Fin m → V) (b : ℕ) : Clause V :=
  (List.finRange m).map fun i ↦ (vars i, !(b.testBit i.val))

/-- Exact soundness and completeness of `cnfNeq` for `b < 2 ^ m`. -/
theorem eval_cnfNeq_iff {m : ℕ} (vars : Fin m → V) {b : ℕ} (hb : b < 2 ^ m) (σ : V → Bool) :
    (cnfNeq vars b).eval σ = true ↔ bitsToNat (σ ∘ vars) ≠ b := by
  rw [Clause.eval_eq_true_iff]
  simp only [cnfNeq, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨l, ⟨i, rfl⟩, hσ⟩ heq
    have hbit := congrArg (fun n ↦ n.testBit i.val) heq
    rw [testBit_bitsToNat (σ ∘ vars) i] at hbit
    simp only [Function.comp_apply] at hbit
    cases h : b.testBit i.val <;> rw [h] at hσ hbit <;>
      simp only [Bool.not_false, Bool.not_true] at hσ <;> rw [hσ] at hbit <;> cases hbit
  · intro hne
    have hfne : (σ ∘ vars) ≠ natToBits m b := by
      intro heq
      apply hne
      rw [heq, bitsToNat_natToBits hb]
    have hex : ∃ i : Fin m, σ (vars i) ≠ b.testBit i.val := by
      by_contra hall
      push Not at hall
      exact hfne (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine ⟨(vars i, !(b.testBit i.val)), ⟨i, rfl⟩, ?_⟩
    cases h1 : σ (vars i) <;> cases h2 : b.testBit i.val <;> simp_all

/-- **Equation (11) (`\label{eq:leq}`, `main.tex:977`)**: CNF encoding `f_≤(y, b)` of
`bitsToNat (σ ∘ vars) ≤ b`. For every bit position `i` with `b_i = 0`, adds the clause
`¬y_i ∨ ⋁_{j > i, b_j = 1} ¬y_j`. -/
def cnfLeq {m : ℕ} (vars : Fin m → V) (b : ℕ) : CNF V :=
  ((List.finRange m).filter fun i ↦ !b.testBit i.val).map fun i ↦
    (vars i, false) ::
      (((List.finRange m).filter fun j ↦ decide (i < j) && b.testBit j.val).map fun j ↦
        (vars j, false))

/-- Exact soundness and completeness of `cnfLeq` for `b < 2 ^ m`. -/
theorem eval_cnfLeq_iff {m : ℕ} (vars : Fin m → V) {b : ℕ} (hb : b < 2 ^ m) (σ : V → Bool) :
    (cnfLeq vars b).eval σ = true ↔ bitsToNat (σ ∘ vars) ≤ b := by
  conv_rhs => rw [← bitsToNat_natToBits hb]
  rw [bitsToNat_le_iff]
  simp only [cnfLeq, CNF.eval_map_eq_true_iff, List.mem_filter, List.mem_finRange, true_and,
    Bool.not_eq_true', natToBits_apply, Function.comp_apply]
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  rw [Clause.eval_eq_true_iff]
  simp only [List.mem_cons, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨l, rfl | ⟨j, ⟨hij, hbj⟩, rfl⟩, hσ⟩
    · exact Or.inl hσ
    · exact Or.inr ⟨j, hij, hbj, hσ⟩
  · rintro (hfi | ⟨j, hij, hbj, hfj⟩)
    · exact ⟨(vars i, false), Or.inl rfl, hfi⟩
    · exact ⟨(vars j, false), Or.inr ⟨j, ⟨hij, hbj⟩, rfl⟩, hfj⟩

/-- `cnfLeq` has at most `m` clauses (one per zero bit of `b`). -/
theorem cnfLeq_length_le {m : ℕ} (vars : Fin m → V) (b : ℕ) :
    (cnfLeq vars b).length ≤ m := by
  simp only [cnfLeq, List.length_map]
  calc ((List.finRange m).filter fun i ↦ !b.testBit i.val).length
      ≤ (List.finRange m).length := List.length_filter_le _ _
    _ = m := List.length_finRange

/-- Disjoining a prefix clause onto every clause of a CNF formula (encoding `p ∨ φ` in CNF). -/
def cnfOrClause (prefixClause : Clause V) (φ : CNF V) : CNF V :=
  φ.map (prefixClause ++ ·)

/-- Semantics of `cnfOrClause`: holds iff either `prefixClause` holds or `φ` holds. -/
theorem eval_cnfOrClause_iff (prefixClause : Clause V) (φ : CNF V) (σ : V → Bool) :
    (cnfOrClause prefixClause φ).eval σ = true ↔
      prefixClause.eval σ = true ∨ φ.eval σ = true := by
  rw [cnfOrClause, CNF.eval_map_eq_true_iff, CNF.eval_eq_true_iff]
  have happ : ∀ c : Clause V, (prefixClause ++ c).eval σ = true ↔
      prefixClause.eval σ = true ∨ c.eval σ = true := fun c ↦ by
    simp only [Clause.eval_eq_true_iff, List.mem_append]
    constructor
    · rintro ⟨l, hl | hl, hσ⟩
      · exact Or.inl ⟨l, hl, hσ⟩
      · exact Or.inr ⟨l, hl, hσ⟩
    · rintro (⟨l, hl, hσ⟩ | ⟨l, hl, hσ⟩)
      · exact ⟨l, Or.inl hl, hσ⟩
      · exact ⟨l, Or.inr hl, hσ⟩
  simp_rw [happ]
  by_cases hp : prefixClause.eval σ = true
  · simp [hp]
  · simp [hp]

/-- `cnfOrClause` preserves the number of clauses. -/
@[simp]
theorem cnfOrClause_length (prefixClause : Clause V) (φ : CNF V) :
    (cnfOrClause prefixClause φ).length = φ.length := by
  simp [cnfOrClause]

end CNFEncodings

end Papers.arxiv_2309_03593
