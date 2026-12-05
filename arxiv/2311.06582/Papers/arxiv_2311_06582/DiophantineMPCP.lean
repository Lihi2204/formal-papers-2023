module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Raya, "Combinatory Array Logic with
   Sums", arXiv:2311.06582, https://arxiv.org/abs/2311.06582. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.List
public import CslibFrontier.Computability.PostCorrespondence.Undecidable
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Size
public import Mathlib.NumberTheory.Dioph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elementary Diophantine Systems and Unconditional Undecidability of Hilbert's Tenth Problem

This module proves the undecidability of satisfiability of elementary Diophantine systems over `ℕ`
(`const`, `add`, `mul`) unconditionally under standard Lean axioms, providing the basis for
Corollary (`main.tex:195-204`, Eq. 2) in `Undecidability.lean` without external axioms.

## Main definitions

* `DiophAtom`, `DiophSystem`, `DiophSat`: finite systems of elementary equations `x_i = c`,
  `x_i + x_j = x_k`, and `x_i * x_j = x_k` over `ℕ`.

## Main results

* `submask_dioph`: bitwise submask `∀ k, b.testBit k = true → a.testBit k = true` is Diophantine
  (via Lucas's theorem modulo 2 and Mathlib's `Dioph.pow_dioph`).
* `mpcp_fixed_dominoes_dioph`: for any fixed finite domino list `D : List (Domino Bool)`, the set
  of base-3 encoded start words yielding a solvable MPCP instance is Diophantine.
* `hilbert_tenth_undecidable`: `¬ ComputablePred DiophSat` (by reduction from the halting problem
  through `Cslib.PostCorrespondence.mReduction`).
-/

open Finset

namespace Papers.arxiv_2311_06582

public section

/-! ### 1. Elementary Diophantine systems (`const`, `add`, `mul`) -/

/-- Atomic elementary Diophantine equation over `ℕ`:
* `const v c`: `x_v = c`;
* `add v₁ v₂ v₃`: `x_{v₁} + x_{v₂} = x_{v₃}`;
* `mul v₁ v₂ v₃`: `x_{v₁} * x_{v₂} = x_{v₃}`. -/
inductive DiophAtom : Type
  | const (v c : ℕ)
  | add (v₁ v₂ v₃ : ℕ)
  | mul (v₁ v₂ v₃ : ℕ)
  deriving DecidableEq, Repr

/-- Well-formedness of a `DiophAtom` on `numVars` variables. -/
@[expose] def DiophAtom.WellFormed (numVars : ℕ) : DiophAtom → Prop
  | .const v _ => v < numVars
  | .add v₁ v₂ v₃ => v₁ < numVars ∧ v₂ < numVars ∧ v₃ < numVars
  | .mul v₁ v₂ v₃ => v₁ < numVars ∧ v₂ < numVars ∧ v₃ < numVars

@[simp] theorem DiophAtom.wellFormed_const (numVars v c : ℕ) :
    (DiophAtom.const v c).WellFormed numVars ↔ v < numVars := Iff.rfl

theorem DiophAtom.wellFormed_add (numVars v₁ v₂ v₃ : ℕ) :
    (DiophAtom.add v₁ v₂ v₃).WellFormed numVars ↔
      v₁ < numVars ∧ v₂ < numVars ∧ v₃ < numVars := Iff.rfl

theorem DiophAtom.wellFormed_mul (numVars v₁ v₂ v₃ : ℕ) :
    (DiophAtom.mul v₁ v₂ v₃).WellFormed numVars ↔
      v₁ < numVars ∧ v₂ < numVars ∧ v₃ < numVars := Iff.rfl

/-- Semantics of a `DiophAtom` under a valuation `σ : ℕ → ℕ`. -/
@[expose] def DiophAtom.Holds (σ : ℕ → ℕ) : DiophAtom → Prop
  | .const v c => σ v = c
  | .add v₁ v₂ v₃ => σ v₁ + σ v₂ = σ v₃
  | .mul v₁ v₂ v₃ => σ v₁ * σ v₂ = σ v₃

@[simp] theorem DiophAtom.holds_const (σ : ℕ → ℕ) (v c : ℕ) :
    (DiophAtom.const v c).Holds σ ↔ σ v = c := Iff.rfl

@[simp] theorem DiophAtom.holds_add (σ : ℕ → ℕ) (v₁ v₂ v₃ : ℕ) :
    (DiophAtom.add v₁ v₂ v₃).Holds σ ↔ σ v₁ + σ v₂ = σ v₃ := Iff.rfl

@[simp] theorem DiophAtom.holds_mul (σ : ℕ → ℕ) (v₁ v₂ v₃ : ℕ) :
    (DiophAtom.mul v₁ v₂ v₃).Holds σ ↔ σ v₁ * σ v₂ = σ v₃ := Iff.rfl

/-- Elementary Diophantine system over `ℕ`. -/
@[ext]
structure DiophSystem where
  /-- Number of natural-number variables `x_0, …, x_{numVars - 1}`. -/
  numVars : ℕ
  /-- Conjunction of elementary equations (`const`, `add`, `mul`). -/
  atoms : List DiophAtom
  deriving DecidableEq, Repr

/-- Satisfiability of a `DiophSystem` over `ℕ`. -/
@[expose] def DiophSat (D : DiophSystem) : Prop :=
  (∀ a ∈ D.atoms, a.WellFormed D.numVars) ∧
  ∃ σ : ℕ → ℕ, ∀ a ∈ D.atoms, a.Holds σ

/-- Exact equivalence between `DiophAtom` and `(ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)`. -/
@[expose] def DiophAtom.equivSum : DiophAtom ≃ (ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) where
  toFun
    | .const v c => .inl (v, c)
    | .add v₁ v₂ v₃ => .inr (.inl (v₁, v₂, v₃))
    | .mul v₁ v₂ v₃ => .inr (.inr (v₁, v₂, v₃))
  invFun
    | .inl (v, c) => .const v c
    | .inr (.inl (v₁, v₂, v₃)) => .add v₁ v₂ v₃
    | .inr (.inr (v₁, v₂, v₃)) => .mul v₁ v₂ v₃
  left_inv a := by cases a <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl

/-- Exact equivalence between `DiophSystem` and `ℕ × List DiophAtom`. -/
@[expose] def DiophSystem.equivProd : DiophSystem ≃ ℕ × List DiophAtom where
  toFun D := (D.numVars, D.atoms)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instPrimcodableDiophAtom : Primcodable DiophAtom :=
  Primcodable.ofEquiv _ DiophAtom.equivSum

instance instPrimcodableDiophSystem : Primcodable DiophSystem :=
  Primcodable.ofEquiv _ DiophSystem.equivProd

theorem primrec_diophAtom_const : Primrec₂ DiophAtom.const :=
  (Primrec.of_equiv_symm.comp (Primrec.sumInl.comp (Primrec.pair Primrec.fst Primrec.snd))).of_eq
    fun _ => rfl

theorem primrec_diophSystem_mk : Primrec₂ DiophSystem.mk :=
  (Primrec.of_equiv_symm.comp (Primrec.pair Primrec.fst Primrec.snd)).of_eq fun _ => rfl

/-! ### 2. Bitwise submask via Lucas's theorem and `Dioph` -/

/-- Bitwise submask relation `b ⪯₂ a`: every `1`-bit of `b` is a `1`-bit of `a`. -/
@[expose] def Submask (b a : ℕ) : Prop :=
  ∀ k : ℕ, b.testBit k = true → a.testBit k = true

private lemma choose_mod_two_eq_one_iff (a b : ℕ) :
    a.choose b % 2 = 1 ↔ Submask b a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set N := max a b + 1
  have haN : a < 2 ^ N := (Nat.lt_succ_of_le (le_max_left a b)).trans Nat.lt_two_pow_self
  have hbN : b < 2 ^ N := (Nat.lt_succ_of_le (le_max_right a b)).trans Nat.lt_two_pow_self
  have hluc : a.choose b % 2 =
      (∏ i ∈ Finset.range N, (a / 2 ^ i % 2).choose (b / 2 ^ i % 2)) % 2 :=
    Choose.choose_modEq_prod_range_choose_nat haN hbN
  have hbit : ∀ (x i : ℕ), x / 2 ^ i % 2 = if x.testBit i then 1 else 0 := fun x i => by
    simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    have hlt : x / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by omega)
    split_ifs <;> omega
  have hterm : ∀ i : ℕ, (a / 2 ^ i % 2).choose (b / 2 ^ i % 2) =
      if b.testBit i = true → a.testBit i = true then 1 else 0 := fun i => by
    rw [hbit a i, hbit b i]
    cases a.testBit i <;> cases b.testBit i <;> decide
  have hprod : (∏ i ∈ Finset.range N, (a / 2 ^ i % 2).choose (b / 2 ^ i % 2)) =
      if ∀ i < N, b.testBit i = true → a.testBit i = true then 1 else 0 := by
    by_cases hall : ∀ i < N, b.testBit i = true → a.testBit i = true
    · rw [ite_eq_left_iff.mpr fun h => absurd hall h]
      refine Finset.prod_eq_one fun i hi => ?_
      rw [hterm i, ite_eq_left_iff.mpr fun h => absurd (hall i (Finset.mem_range.mp hi)) h]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hall]
      push Not at hall
      obtain ⟨i, hiN, hb1, ha0⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hiN) ?_
      rw [hterm i]
      have : ¬ (b.testBit i = true → a.testBit i = true) := fun h => ha0 (h hb1)
      simp [this]
  rw [hluc, hprod]
  constructor
  · intro h1 k hbk
    have hall : ∀ i < N, b.testBit i = true → a.testBit i = true := by
      by_contra hnot; simp [hnot] at h1
    by_cases hk : k < N
    · exact hall k hk hbk
    · exfalso
      have hdiv0 : b / 2 ^ k = 0 := Nat.div_eq_of_lt
        (hbN.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      have : b.testBit k = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv0]; simp
      simp [this] at hbk
  · intro hsub
    have hall : ∀ i < N, b.testBit i = true → a.testBit i = true := fun i _ => hsub i
    rw [ite_eq_left_iff.mpr fun h => absurd hall h]

private lemma choose_eq_div_mod_pow (a b : ℕ) :
    ((2 ^ (a + 1) + 1) ^ a / (2 ^ (a + 1)) ^ b) % 2 ^ (a + 1) = a.choose b := by
  set B := 2 ^ (a + 1)
  have hB_pos : 0 < B := Nat.pos_of_ne_zero (by positivity)
  have h2a_lt_B : 2 ^ a < B := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self a)
  by_cases hba : b ≤ a
  · have hbinom : (B + 1) ^ a = ∑ j ∈ Finset.range (a + 1), a.choose j * B ^ j := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_comm]
    let low := ∑ j ∈ Finset.range b, a.choose j * B ^ j
    let high := ∑ j ∈ Finset.Ico (b + 1) (a + 1), a.choose j * B ^ j
    have hsplit : (B + 1) ^ a = low + a.choose b * B ^ b + high := by
      rw [hbinom]
      have h1 : Finset.range (a + 1) = Finset.range (b + 1) ∪ Finset.Ico (b + 1) (a + 1) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (b + 1)) (Finset.Ico (b + 1) (a + 1)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
      rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
    have hlow_lt : low < B ^ b := by
      rcases eq_or_ne b 0 with rfl | hb0
      · simp [low]
      · have hle : low ≤ (∑ j ∈ Finset.range b, a.choose j) * B ^ (b - 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j hj => ?_
          have hjb : j ≤ b - 1 := by have := Finset.mem_range.mp hj; omega
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB_pos hjb)
        have hch : ∑ j ∈ Finset.range b, a.choose j ≤ 2 ^ a := by
          calc ∑ j ∈ Finset.range b, a.choose j
              ≤ ∑ j ∈ Finset.range (a + 1), a.choose j :=
                Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
            _ = 2 ^ a := Nat.sum_range_choose a
        have hpow : B * B ^ (b - 1) = B ^ b := by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hb0)]
        calc low ≤ 2 ^ a * B ^ (b - 1) := hle.trans (Nat.mul_le_mul_right _ hch)
          _ < B * B ^ (b - 1) := Nat.mul_lt_mul_of_pos_right h2a_lt_B (by positivity)
          _ = B ^ b := hpow
    have hhigh_dvd : B ^ (b + 1) ∣ high := by
      refine Finset.dvd_sum fun j hj => ?_
      have hjb : b + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      exact dvd_mul_of_dvd_right (pow_dvd_pow B hjb) _
    obtain ⟨Q, hQ⟩ := hhigh_dvd
    have hfull : (B + 1) ^ a = low + B ^ b * (a.choose b + B * Q) := by
      rw [hsplit, hQ, pow_succ]
      ring
    have hdiv : (B + 1) ^ a / B ^ b = a.choose b + B * Q := by
      rw [hfull, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow_lt, zero_add]
    have hch_lt : a.choose b < B := (Nat.choose_le_two_pow a b).trans_lt h2a_lt_B
    rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hch_lt]
  · push Not at hba
    have hch0 : a.choose b = 0 := Nat.choose_eq_zero_of_lt hba
    have hlt : (B + 1) ^ a < B ^ b := by
      have hB1 : B + 1 ≤ 2 * B := by
        have : 1 ≤ B := hB_pos; omega
      have h2B : (B + 1) ^ a ≤ (2 * B) ^ a := Nat.pow_le_pow_left hB1 a
      calc (B + 1) ^ a ≤ 2 ^ a * B ^ a := by rwa [mul_pow] at h2B
        _ < B * B ^ a := Nat.mul_lt_mul_of_pos_right h2a_lt_B (by positivity)
        _ = B ^ (a + 1) := (pow_succ' B a).symm
        _ ≤ B ^ b := Nat.pow_le_pow_right hB_pos hba
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod, hch0]

/-- Bitwise submask `Submask (f v) (g v)` is Diophantine whenever `f, g` are `DiophFn`. -/
theorem submask_dioph {α : Type} {f g : (α → ℕ) → ℕ}
    (df : Dioph.DiophFn f) (dg : Dioph.DiophFn g) :
    Dioph {v : α → ℕ | Submask (f v) (g v)} := by
  have dB : Dioph.DiophFn fun v => 2 ^ (g v + 1) :=
    Dioph.pow_dioph (Dioph.const_dioph 2) (Dioph.add_dioph dg (Dioph.const_dioph 1))
  have dNum : Dioph.DiophFn fun v => (2 ^ (g v + 1) + 1) ^ g v :=
    Dioph.pow_dioph (Dioph.add_dioph dB (Dioph.const_dioph 1)) dg
  have dDen : Dioph.DiophFn fun v => (2 ^ (g v + 1)) ^ f v :=
    Dioph.pow_dioph dB df
  have dCh : Dioph.DiophFn fun v => ((2 ^ (g v + 1) + 1) ^ g v / (2 ^ (g v + 1)) ^ f v) % 2 ^ (g v +
    1) :=
    Dioph.mod_dioph (Dioph.div_dioph dNum dDen) dB
  have dPar : Dioph {v | (((2 ^ (g v + 1) + 1) ^ g v / (2 ^ (g v + 1)) ^ f v) % 2 ^ (g v + 1)) % 2 =
    1} :=
    Dioph.eq_dioph (Dioph.mod_dioph dCh (Dioph.const_dioph 2)) (Dioph.const_dioph 1)
  refine Dioph.ext dPar fun v => ?_
  simp only [Set.mem_ofPred_eq, choose_eq_div_mod_pow, choose_mod_two_eq_one_iff]

/-! ### 3. Base-3 word encoding and base-`W` bit-packed arithmetic -/

/-- Injective base-3 encoding of binary words (`false ↦ 1`, `true ↦ 2`). -/
@[expose] def base3Enc (w : List Bool) : ℕ :=
  w.foldl (fun acc b => 3 * acc + if b then 2 else 1) 0

private lemma base3Enc_foldl_shift (w : List Bool) (a : ℕ) :
    w.foldl (fun acc b => 3 * acc + if b then 2 else 1) a = 3 ^ w.length * a + base3Enc w := by
  induction w generalizing a with
  | nil => simp [base3Enc]
  | cons b tl ih =>
    simp only [base3Enc, List.foldl_cons, List.length_cons, pow_succ] at ih ⊢
    rw [ih (3 * a + if b then 2 else 1), ih (3 * 0 + if b then 2 else 1)]
    ring

theorem base3Enc_append (u v : List Bool) :
    base3Enc (u ++ v) = 3 ^ v.length * base3Enc u + base3Enc v := by
  simp only [base3Enc, List.foldl_append]
  exact base3Enc_foldl_shift v (base3Enc u)

theorem base3Enc_lt_pow (w : List Bool) : base3Enc w < 3 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [base3Enc]
  | append_singleton u b ih =>
    rw [base3Enc_append, List.length_append, List.length_singleton, pow_add, pow_one]
    have hb : base3Enc [b] ≤ 2 := by cases b <;> decide
    omega

theorem base3Enc_injective : Function.Injective base3Enc := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro v hv
    cases v using List.reverseRecOn with
    | nil => rfl
    | append_singleton v' b =>
      rw [base3Enc_append] at hv
      cases b <;> simp [base3Enc] at hv
  | append_singleton u' b₁ ih =>
    intro v hv
    cases v using List.reverseRecOn with
    | nil =>
      rw [base3Enc_append] at hv
      cases b₁ <;> simp [base3Enc] at hv
    | append_singleton v' b₂ =>
      rw [base3Enc_append, base3Enc_append] at hv
      have hb : b₁ = b₂ := by
        have hmod := congrArg (· % 3) hv
        have hb1 : base3Enc [b₁] = if b₁ then 2 else 1 := by cases b₁ <;> rfl
        have hb2 : base3Enc [b₂] = if b₂ then 2 else 1 := by cases b₂ <;> rfl
        simp only [List.length_singleton, pow_one, hb1, hb2] at hmod
        cases b₁ <;> cases b₂ <;>
          first | rfl | (simp only [↓reduceIte, Bool.false_eq_true] at hmod; omega)
      subst hb
      have hdiv := congrArg (· / 3) hv
      have h1 : (3 ^ [b₁].length * base3Enc u' + base3Enc [b₁]) / 3 = base3Enc u' := by
        have hb1 : base3Enc [b₁] = if b₁ then 2 else 1 := by cases b₁ <;> rfl
        simp only [List.length_singleton, pow_one, hb1]
        split_ifs <;> omega
      have h2 : (3 ^ [b₁].length * base3Enc v' + base3Enc [b₁]) / 3 = base3Enc v' := by
        have hb1 : base3Enc [b₁] = if b₁ then 2 else 1 := by cases b₁ <;> rfl
        simp only [List.length_singleton, pow_one, hb1]
        split_ifs <;> omega
      rw [h1, h2] at hdiv
      rw [ih hdiv]

theorem primrec_base3Enc : Primrec base3Enc := by
  have hstep : Primrec₂ fun (acc : ℕ) (b : Bool) => 3 * acc + if b then 2 else 1 := by
    have hite : Primrec fun b : Bool => if b then (2 : ℕ) else 1 :=
      (Primrec.cond Primrec.id (Primrec.const 2) (Primrec.const 1)).of_eq fun b => by
        cases b <;> rfl
    exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst)
      (hite.comp Primrec.snd)).to₂
  exact (Primrec.list_foldl Primrec.id (Primrec.const 0)
    (hstep.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun _ => rfl

/-- Uniqueness of base-`W` digits (`W ≥ 2`). -/
private lemma baseW_digits_unique {W : ℕ} (hW : 2 ≤ W) :
    ∀ (N : ℕ) (f g : ℕ → ℕ),
      (∀ t < N, f t < W) → (∀ t < N, g t < W) →
      (∑ t ∈ Finset.range N, f t * W ^ t = ∑ t ∈ Finset.range N, g t * W ^ t) →
      ∀ t < N, f t = g t
  | 0, _, _, _, _, _, _, ht => by omega
  | N + 1, f, g, hf, hg, hsum, t, ht => by
    have hsplit : ∀ h : ℕ → ℕ,
        ∑ i ∈ Finset.range (N + 1), h i * W ^ i =
          h 0 + W * ∑ i ∈ Finset.range N, h (i + 1) * W ^ i := fun h => by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']; ring
    rw [hsplit f, hsplit g] at hsum
    have h0 : f 0 = g 0 := by
      have hmod := congrArg (· % W) hsum
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0 (by omega)), Nat.mod_eq_of_lt (hg 0 (by omega))] at hmod
      exact hmod
    have htail : ∑ i ∈ Finset.range N, f (i + 1) * W ^ i =
        ∑ i ∈ Finset.range N, g (i + 1) * W ^ i := by
      rw [h0] at hsum
      have hmul : W * ∑ i ∈ Finset.range N, f (i + 1) * W ^ i =
          W * ∑ i ∈ Finset.range N, g (i + 1) * W ^ i := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    cases t with
    | zero => exact h0
    | succ t' =>
      exact baseW_digits_unique hW N (fun i => f (i + 1)) (fun i => g (i + 1))
        (fun i hi => hf (i + 1) (by omega)) (fun i hi => hg (i + 1) (by omega)) htail t' (by omega)

/-- Test a bit of a base-`2^w` packed sum `∑ t < T, d t * 2^(t * w)` where `∀ t < T, d t < 2^w`. -/
private lemma testBit_base_two_pow_sum {w : ℕ} (hw : 0 < w) :
    ∀ (T : ℕ) (d : ℕ → ℕ), (∀ t < T, d t < 2 ^ w) → ∀ pos : ℕ,
      (∑ t ∈ Finset.range T, d t * (2 ^ w) ^ t).testBit pos =
        if pos / w < T then (d (pos / w)).testBit (pos % w) else false
  | 0, _, _, pos => by simp
  | T + 1, d, hd, pos => by
    have hsplit : ∑ t ∈ Finset.range (T + 1), d t * (2 ^ w) ^ t =
        d 0 + 2 ^ w * ∑ t ∈ Finset.range T, d (t + 1) * (2 ^ w) ^ t := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => by rw [pow_succ']; ring
    rw [hsplit]
    have hdisj_add : ∀ (a b : ℕ), a < 2 ^ w →
        (a + 2 ^ w * b).testBit pos = if pos < w then a.testBit pos else b.testBit (pos - w) := by
      intro a b ha
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases hp : pos < w
      · have h2 : 2 ^ pos ∣ 2 ^ w := pow_dvd_pow 2 hp.le
        have hquot : 2 ^ w / 2 ^ pos = 2 ^ (w - pos) := by
          rw [Nat.pow_div hp.le (by omega)]
        have h2even : 2 ∣ 2 ^ (w - pos) := dvd_pow_self 2 (by omega)
        have heq : (a + 2 ^ w * b) / 2 ^ pos = a / 2 ^ pos + 2 ^ (w - pos) * b := by
          have hmul : 2 ^ w * b = 2 ^ pos * (2 ^ (w - pos) * b) := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hp.le]
          rw [hmul, Nat.add_mul_div_left _ _ (by positivity)]
        obtain ⟨k, hk⟩ := h2even
        rw [heq, hk, mul_assoc, Nat.add_mul_mod_self_left, ← Nat.testBit_eq_decide_div_mod_eq]
        simp only [hp, ↓reduceIte]
      · have hge : w ≤ pos := Nat.not_lt.mp hp
        have heq : (a + 2 ^ w * b) / 2 ^ pos = b / 2 ^ (pos - w) := by
          have hpow : 2 ^ pos = 2 ^ w * 2 ^ (pos - w) := by
            rw [← pow_add, Nat.add_sub_cancel' hge]
          rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
            Nat.div_eq_of_lt ha, zero_add]
        rw [heq, ← Nat.testBit_eq_decide_div_mod_eq]
        simp only [hp, ↓reduceIte]
    rw [hdisj_add _ _ (hd 0 (by omega))]
    by_cases hp : pos < w
    · simp only [hp, ↓reduceIte, Nat.div_eq_of_lt hp, Nat.mod_eq_of_lt hp, Nat.zero_lt_succ]
    · have hge : w ≤ pos := Nat.not_lt.mp hp
      simp only [hp, ↓reduceIte]
      rw [testBit_base_two_pow_sum hw T (fun t => d (t + 1)) (fun t ht => hd (t + 1) (by omega))]
      have hdiv : pos / w = (pos - w) / w + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel hge]
        rw [Nat.add_div_right _ hw]
      have hmod : (pos - w) % w = pos % w := by
        conv_rhs => rw [← Nat.sub_add_cancel hge]
        rw [Nat.add_mod_right]
      rw [hdiv, hmod]
      by_cases hlt : (pos - w) / w < T
      · simp [hlt]
      · have hnot : ¬ ((pos - w) / w + 1 < T + 1) := by omega
        simp [hlt, hnot]

/-- Reconstruct a number `n` from its base-`2^w` digits whenever all bits at positions `≥ T * w`
are zero. -/
private lemma eq_sum_digits_of_bits_lt {w T n : ℕ} (hw : 0 < w)
    (hbits : ∀ pos, T * w ≤ pos → n.testBit pos = false) :
    n = ∑ t ∈ Finset.range T, ((n / (2 ^ w) ^ t) % 2 ^ w) * (2 ^ w) ^ t := by
  apply Nat.eq_of_testBit_eq
  intro pos
  rw [testBit_base_two_pow_sum hw T _ (fun t _ => Nat.mod_lt _ (by positivity))]
  by_cases hlt : pos / w < T
  · simp only [hlt, ↓reduceIte]
    have hmod_lt : pos % w < w := Nat.mod_lt pos hw
    have hpow : 2 ^ pos = (2 ^ w) ^ (pos / w) * 2 ^ (pos % w) := by
      rw [← pow_mul, ← pow_add, Nat.mul_comm w (pos / w), Nat.div_add_mod']
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
      ← Nat.div_div_eq_div_mul]
    set q := n / (2 ^ w) ^ (pos / w)
    have hmod_eq : (q % 2 ^ w) / 2 ^ (pos % w) % 2 = q / 2 ^ (pos % w) % 2 := by
      have hq : q = q % 2 ^ w + 2 ^ w * (q / 2 ^ w) := (Nat.mod_add_div q (2 ^ w)).symm
      have hmul : 2 ^ w * (q / 2 ^ w) = 2 ^ (pos % w) * (2 ^ (w - pos % w) * (q / 2 ^ w)) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hmod_lt.le]
      have h2dvd : 2 ∣ 2 ^ (w - pos % w) := dvd_pow_self 2 (by omega)
      obtain ⟨k, hk⟩ := h2dvd
      conv_rhs => rw [hq, hmul, Nat.add_mul_div_left _ _ (by positivity), hk, mul_assoc,
        Nat.add_mul_mod_self_left]
    rw [hmod_eq]
  · simp only [hlt, ↓reduceIte]
    have hge : T * w ≤ pos := by
      have h1 : T ≤ pos / w := Nat.not_lt.mp hlt
      calc T * w ≤ (pos / w) * w := Nat.mul_le_mul_right w h1
        _ ≤ pos := Nat.div_mul_le_self pos w
    exact hbits pos hge

private lemma geom_series_eq (W T : ℕ) :
    W * (∑ t ∈ Finset.range T, W ^ t) + 1 = (∑ t ∈ Finset.range T, W ^ t) + W ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, pow_succ, mul_add]
    linarith

/-! ### 4. Fixed-dominoes MPCP is Diophantine -/

private lemma diophFn_finset_sum {α ι : Type} (s : Finset ι) (f : ι → (α → ℕ) → ℕ)
    (df : ∀ i ∈ s, Dioph.DiophFn (f i)) :
    Dioph.DiophFn fun v => ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact Dioph.ext (Dioph.const_dioph (α := α) 0) fun _ => by simp
  | insert a t hat ih =>
    have h1 := df a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi => df i (Finset.mem_insert_of_mem hi)
    have hadd := Dioph.add_dioph h1 h2
    refine Dioph.ext hadd fun v => ?_
    simp [Finset.sum_insert hat]

private lemma dioph_finset_forall {α ι : Type} (s : Finset ι) (P : ι → Set (α → ℕ))
    (dP : ∀ i ∈ s, Dioph (P i)) :
    Dioph {v : α → ℕ | ∀ i ∈ s, v ∈ P i} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact Dioph.of_no_dummies _ (Poly.const 0) fun _ => by simp
  | insert a t hat ih =>
    have h1 := dP a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi => dP i (Finset.mem_insert_of_mem hi)
    refine Dioph.ext (Dioph.inter h1 h2) fun v => ?_
    simp [Set.mem_inter_iff]

/-- For any fixed finite list of binary dominoes `D`, the set of base-3 encodings `B₀ = base3Enc w₀`
for which the MPCP instance `⟨⟨[], w₀⟩, D⟩` is solvable (more precisely, those `B₀` matching some
sequence of dominoes from `D` starting from `(0, B₀)`) is Diophantine! -/
theorem mpcp_fixed_dominoes_dioph (D : List (Cslib.PostCorrespondence.Domino Bool)) :
    let K := D.length
    let cTop (j : Fin K) := 3 ^ D[j.1].top.length
    let eTop (j : Fin K) := base3Enc D[j.1].top
    let cBot (j : Fin K) := 3 ^ D[j.1].bottom.length
    let eBot (j : Fin K) := base3Enc D[j.1].bottom
    Dioph {v : Unit → ℕ |
      ∃ (ds : List (Fin K)),
        ds.foldl (fun acc j => cTop j * acc + eTop j) 0 =
        ds.foldl (fun acc j => cBot j * acc + eBot j) (v ())} := by
  intro K cTop eTop cBot eBot
  let Cmax : ℕ := 1 + (D.map fun d => max (3 ^ d.top.length) (3 ^ d.bottom.length)).foldl max 0
  let Kpad : ℕ := (Cmax + K + 4).size + 1
  have hCmax_ge : ∀ j : Fin K, cTop j < Cmax ∧ cBot j < Cmax ∧ eTop j < Cmax ∧ eBot j < Cmax := by
    intro j
    have hfold_ge : ∀ (l : List ℕ) (a : ℕ), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
      intro l
      induction l with
      | nil => intro a; simp
      | cons x rest ih =>
        intro a
        obtain ⟨h1, h2⟩ := ih (max a x)
        refine ⟨(le_max_left a x).trans h1, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact (le_max_right a y).trans h1
        · exact h2 y hy'
    have hmem : max (cTop j) (cBot j) ∈
        D.map fun d => max (3 ^ d.top.length) (3 ^ d.bottom.length) :=
      List.mem_map.mpr ⟨D[j.1], List.getElem_mem j.2, rfl⟩
    have hle := (hfold_ge _ 0).2 _ hmem
    have ht1 : cTop j < Cmax := by have := le_max_left (cTop j) (cBot j); omega
    have hb1 : cBot j < Cmax := by have := le_max_right (cTop j) (cBot j); omega
    have he1 : eTop j < cTop j := base3Enc_lt_pow D[j.1].top
    have he2 : eBot j < cBot j := base3Enc_lt_pow D[j.1].bottom
    exact ⟨ht1, hb1, he1.trans ht1, he2.trans hb1⟩
  have hKpad_gt : Cmax + K + 4 < 2 ^ Kpad :=
    (Nat.lt_size_self _).trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
  -- Witness variables `β := Fin 8 ⊕ (Fin 3 × Fin K)`:
  -- `0:T, 1:r, 2:R, 3:R1, 4:W, 5:P, 6:S_all, 7:E`; `(0,j):M j`, `(1,j):X j`, `(2,j):Y j`.
  let β := Fin 8 ⊕ (Fin 3 × Fin K)
  let B0 : (Unit ⊕ β → ℕ) → ℕ := fun u => u (.inl ())
  let T : (Unit ⊕ β → ℕ) → ℕ := fun u => u (.inr (.inl 0))
  let r : (Unit ⊕ β → ℕ) → ℕ := fun u => u (.inr (.inl 1))
  let R : (Unit ⊕ β → ℕ) → ℕ := fun u => u (.inr (.inl 2))
  let R1 : (Unit ⊕ β → ℕ) → ℕ := fun u => u (.inr (.inl 3))
  let W : (Unit ⊕ β → ℕ) → ℕ := fun u => u (.inr (.inl 4))
  let P : (Unit ⊕ β → ℕ) → ℕ := fun u => u (.inr (.inl 5))
  let Sall : (Unit ⊕ β → ℕ) → ℕ := fun u => u (.inr (.inl 6))
  let E : (Unit ⊕ β → ℕ) → ℕ := fun u => u (.inr (.inl 7))
  let M : Fin K → (Unit ⊕ β → ℕ) → ℕ := fun j u => u (.inr (.inr (0, j)))
  let X : Fin K → (Unit ⊕ β → ℕ) → ℕ := fun j u => u (.inr (.inr (1, j)))
  let Y : Fin K → (Unit ⊕ β → ℕ) → ℕ := fun j u => u (.inr (.inr (2, j)))
  have dB0 : Dioph.DiophFn B0 := Dioph.proj_dioph _
  have dT : Dioph.DiophFn T := Dioph.proj_dioph _
  have dr : Dioph.DiophFn r := Dioph.proj_dioph _
  have dR : Dioph.DiophFn R := Dioph.proj_dioph _
  have dR1 : Dioph.DiophFn R1 := Dioph.proj_dioph _
  have dW : Dioph.DiophFn W := Dioph.proj_dioph _
  have dP : Dioph.DiophFn P := Dioph.proj_dioph _
  have dSall : Dioph.DiophFn Sall := Dioph.proj_dioph _
  have dE : Dioph.DiophFn E := Dioph.proj_dioph _
  have dM : ∀ j, Dioph.DiophFn (M j) := fun j => Dioph.proj_dioph _
  have dX : ∀ j, Dioph.DiophFn (X j) := fun j => Dioph.proj_dioph _
  have dY : ∀ j, Dioph.DiophFn (Y j) := fun j => Dioph.proj_dioph _
  -- Assemble the Diophantine relation `Rel` on `Unit ⊕ β`.
  have d1 : Dioph {u | R u = 2 ^ r u} :=
    Dioph.eq_dioph dR (Dioph.pow_dioph (Dioph.const_dioph 2) dr)
  have d2 : Dioph {u | 1 ≤ r u} := Dioph.le_dioph (Dioph.const_dioph 1) dr
  have d3 : Dioph {u | R1 u + 1 = R u} :=
    Dioph.eq_dioph (Dioph.add_dioph dR1 (Dioph.const_dioph 1)) dR
  have d4 : Dioph {u | W u = 2 ^ Kpad * R u} :=
    Dioph.eq_dioph dW (Dioph.mul_dioph (Dioph.const_dioph (2 ^ Kpad)) dR)
  have d5 : Dioph {u | P u = W u ^ T u} := Dioph.eq_dioph dP (Dioph.pow_dioph dW dT)
  have d6 : Dioph {u | W u * Sall u + 1 = Sall u + P u} :=
    Dioph.eq_dioph (Dioph.add_dioph (Dioph.mul_dioph dW dSall) (Dioph.const_dioph 1))
      (Dioph.add_dioph dSall dP)
  have d7 : Dioph {u | B0 u < R u} := Dioph.lt_dioph dB0 dR
  have d8 : Dioph {u | E u < R u} := Dioph.lt_dioph dE dR
  have d9 : Dioph {u | ∀ j ∈ (Finset.univ : Finset (Fin K)), Submask (M j u) (Sall u)} :=
    dioph_finset_forall Finset.univ _ fun j _ => submask_dioph (dM j) dSall
  have d10 : Dioph {u | ∑ j : Fin K, M j u = Sall u} :=
    Dioph.eq_dioph (diophFn_finset_sum Finset.univ M fun j _ => dM j) dSall
  have d11 : Dioph {u | ∀ j ∈ (Finset.univ : Finset (Fin K)), Submask (X j u) (R1 u * M j u)} :=
    dioph_finset_forall Finset.univ _ fun j _ => submask_dioph (dX j) (Dioph.mul_dioph dR1 (dM j))
  have d12 : Dioph {u | ∀ j ∈ (Finset.univ : Finset (Fin K)), Submask (Y j u) (R1 u * M j u)} :=
    dioph_finset_forall Finset.univ _ fun j _ => submask_dioph (dY j) (Dioph.mul_dioph dR1 (dM j))
  have d13 : Dioph {u | (∑ j : Fin K, X j u) + E u * P u =
      W u * ∑ j : Fin K, (cTop j * X j u + eTop j * M j u)} :=
    Dioph.eq_dioph
      (Dioph.add_dioph (diophFn_finset_sum Finset.univ X fun j _ => dX j) (Dioph.mul_dioph dE dP))
      (Dioph.mul_dioph dW (diophFn_finset_sum Finset.univ _ fun j _ =>
        Dioph.add_dioph (Dioph.mul_dioph (Dioph.const_dioph (cTop j)) (dX j))
          (Dioph.mul_dioph (Dioph.const_dioph (eTop j)) (dM j))))
  have d14 : Dioph {u | (∑ j : Fin K, Y j u) + E u * P u =
      B0 u + W u * ∑ j : Fin K, (cBot j * Y j u + eBot j * M j u)} :=
    Dioph.eq_dioph
      (Dioph.add_dioph (diophFn_finset_sum Finset.univ Y fun j _ => dY j) (Dioph.mul_dioph dE dP))
      (Dioph.add_dioph dB0 (Dioph.mul_dioph dW (diophFn_finset_sum Finset.univ _ fun j _ =>
        Dioph.add_dioph (Dioph.mul_dioph (Dioph.const_dioph (cBot j)) (dY j))
          (Dioph.mul_dioph (Dioph.const_dioph (eBot j)) (dM j)))))
  have dAll : Dioph {u : Unit ⊕ β → ℕ |
      R u = 2 ^ r u ∧ 1 ≤ r u ∧ R1 u + 1 = R u ∧ W u = 2 ^ Kpad * R u ∧ P u = W u ^ T u ∧
      W u * Sall u + 1 = Sall u + P u ∧ B0 u < R u ∧ E u < R u ∧
      (∀ j : Fin K, Submask (M j u) (Sall u)) ∧ ∑ j : Fin K, M j u = Sall u ∧
      (∀ j : Fin K, Submask (X j u) (R1 u * M j u)) ∧
      (∀ j : Fin K, Submask (Y j u) (R1 u * M j u)) ∧
      (∑ j : Fin K, X j u) + E u * P u = W u * ∑ j : Fin K, (cTop j * X j u + eTop j * M j u) ∧
      (∑ j : Fin K, Y j u) + E u * P u =
        B0 u + W u * ∑ j : Fin K, (cBot j * Y j u + eBot j * M j u)} := by
    have h := Dioph.inter d1 (Dioph.inter d2 (Dioph.inter d3 (Dioph.inter d4 (Dioph.inter d5
      (Dioph.inter d6 (Dioph.inter d7 (Dioph.inter d8 (Dioph.inter d9 (Dioph.inter d10
        (Dioph.inter d11 (Dioph.inter d12 (Dioph.inter d13 d14))))))))))))
    refine Dioph.ext h fun u => ?_
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_univ, forall_true_left]
  refine Dioph.ext (Dioph.ex_dioph dAll) fun v => ?_
  simp only [Set.mem_ofPred_eq]
  constructor
  · -- Reverse: Diophantine witness ⇒ MPCP domino sequence `ds`.
    rintro ⟨wit, hR, hr1, hR1, hW, hP, hSall, hB0_lt, hE_lt, hM_sub, hM_sum, hX_sub, hY_sub, hEqX,
      hEqY⟩
    set u := Sum.elim v wit
    set w : ℕ := r u + Kpad
    have hw_pos : 0 < w := by omega
    have hW_pow : W u = 2 ^ w := by rw [hW, hR, ← pow_add, Nat.add_comm]
    have hW_ge2 : 2 ≤ W u := by
      rw [hW_pow]; exact (Nat.le_self_pow hw_pos.ne' 2)
    have hSall_eq : Sall u = ∑ t ∈ Finset.range (T u), (W u) ^ t := by
      have hgeom := geom_series_eq (W u) (T u)
      rw [← hP] at hgeom
      have hdiff : (W u - 1) * Sall u = (W u - 1) * ∑ t ∈ Finset.range (T u), (W u) ^ t := by
        zify [show 1 ≤ W u by omega]
        linarith
      exact Nat.eq_of_mul_eq_mul_left (by omega) hdiff
    have hSall_bit : ∀ pos : ℕ, (Sall u).testBit pos = decide (pos / w < T u ∧ pos % w = 0) := by
      intro pos
      rw [hSall_eq, hW_pow]
      have hsum1 : ∑ t ∈ Finset.range (T u), (2 ^ w) ^ t =
          ∑ t ∈ Finset.range (T u), 1 * (2 ^ w) ^ t := by simp
      rw [hsum1, testBit_base_two_pow_sum hw_pos (T u) (fun _ => 1)
        (fun _ _ => by rw [← hW_pow]; omega)]
      by_cases hlt : pos / w < T u
      · simp only [hlt, ↓reduceIte, true_and]
        cases hmod : pos % w with
        | zero => decide
        | succ m =>
          have : (1 : ℕ).testBit (m + 1) = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by
              have : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega)]
            decide
          simp [this]
      · simp [hlt]
    -- Each `M j` has `{0, 1}` base-`W` digits `mDig j t`.
    let mDig (j : Fin K) (t : ℕ) : ℕ := ((M j u) / (W u) ^ t) % W u
    have hM_bits_out : ∀ j pos, T u * w ≤ pos → (M j u).testBit pos = false := by
      intro j pos hge
      by_contra hne
      have htrue := Bool.eq_true_of_not_eq_false hne
      have hS := hM_sub j pos htrue
      rw [hSall_bit, decide_eq_true_eq] at hS
      have : T u ≤ pos / w := (Nat.le_div_iff_mul_le hw_pos).mpr hge
      omega
    have hM_decomp : ∀ j : Fin K, M j u = ∑ t ∈ Finset.range (T u), mDig j t * (W u) ^ t :=
      fun j => by
      simpa only [mDig, hW_pow] using eq_sum_digits_of_bits_lt hw_pos (hM_bits_out j)
    have hmDig_01 : ∀ j (t : ℕ), t < T u → mDig j t ≤ 1 := by
      intro j t ht
      have hbit0 : ∀ b : ℕ, 1 ≤ b → (mDig j t).testBit b = false := by
        intro b hb
        by_cases hbw : b < w
        · by_contra hne
          have htrue := Bool.eq_true_of_not_eq_false hne
          have hMt : (M j u).testBit (t * w + b) = true := by
            rw [hM_decomp j, hW_pow, testBit_base_two_pow_sum hw_pos (T u) (mDig j)
              (fun i _ => by rw [← hW_pow]; exact Nat.mod_lt _ (by omega))]
            have hdiv : (t * w + b) / w = t := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw_pos, Nat.div_eq_of_lt hbw, zero_add]
            have hmod : (t * w + b) % w = b := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbw]
            simp [hdiv, hmod, ht, htrue]
          have hS := hM_sub j (t * w + b) hMt
          rw [hSall_bit, decide_eq_true_eq] at hS
          have hmod : (t * w + b) % w = b := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbw]
          omega
        · rw [Nat.testBit_eq_decide_div_mod_eq]
          have hlt : mDig j t < 2 ^ b := by
            have h1 : mDig j t < 2 ^ w := by rw [← hW_pow]; exact Nat.mod_lt _ (by omega)
            exact h1.trans_le (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hbw))
          rw [Nat.div_eq_of_lt hlt]; decide
      by_contra hgt
      have hdiv2 : 0 < mDig j t / 2 := by omega
      have hbits_all : ∀ k, (mDig j t / 2).testBit k = false := fun k => by
        have := hbit0 (k + 1) (by omega)
        rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ', ← Nat.div_div_eq_div_mul] at this
        simpa [Nat.testBit_eq_decide_div_mod_eq] using this
      have hz : mDig j t / 2 = 0 := Nat.eq_of_testBit_eq fun k => by simpa using hbits_all k
      omega
    -- Uniqueness of domino index `idx t : Fin K` at every step `t < T u`.
    have hmDig_sum_one : ∀ t < T u, ∑ j : Fin K, mDig j t = 1 := by
      have hsum_eq : ∑ t ∈ Finset.range (T u), (∑ j : Fin K, mDig j t) * (W u) ^ t =
          ∑ t ∈ Finset.range (T u), 1 * (W u) ^ t := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have hL : ∑ j : Fin K, ∑ t ∈ Finset.range (T u), mDig j t * (W u) ^ t =
          ∑ j : Fin K, M j u :=
          Finset.sum_congr rfl fun j _ => (hM_decomp j).symm
        rw [hL, hM_sum, hSall_eq]
        simp
      refine baseW_digits_unique hW_ge2 (T u) (fun t => ∑ j : Fin K, mDig j t) (fun _ => 1) ?_ ?_
        hsum_eq
      · intro t ht
        have hle : ∑ j : Fin K, mDig j t ≤ K :=
          (Finset.sum_le_sum fun j _ => hmDig_01 j t ht).trans (by simp)
        have hKW : K < W u := by
          rw [hW]
          have h1 : 1 ≤ R u := by rw [hR]; exact Nat.one_le_two_pow
          calc K < 2 ^ Kpad := by omega
            _ ≤ 2 ^ Kpad * R u := Nat.le_mul_of_pos_right _ h1
        exact hle.trans_lt hKW
      · intro _ _; omega
    have hex_idx : ∀ t : Fin (T u), ∃ j : Fin K, mDig j t.1 = 1 ∧ ∀ j' : Fin K, j' ≠ j →
      mDig j' t.1 = 0 := by
      intro t
      have h1 := hmDig_sum_one t.1 t.2
      have hne : ∃ j : Fin K, mDig j t.1 ≠ 0 := by
        by_contra hall; push Not at hall
        have : ∑ j : Fin K, mDig j t.1 = 0 := Finset.sum_eq_zero fun j _ => hall j
        omega
      obtain ⟨j, hj⟩ := hne
      have hj1 : mDig j t.1 = 1 := by have := hmDig_01 j t.1 t.2; omega
      refine ⟨j, hj1, fun j' hne' => ?_⟩
      have hsplit := Finset.add_sum_erase Finset.univ (fun k => mDig k t.1) (Finset.mem_univ j)
      rw [hj1, h1] at hsplit
      have hrest0 : ∑ k ∈ Finset.univ.erase j, mDig k t.1 = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp hrest0) j' (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ j'⟩)
    choose idx hidx1 hidx0 using hex_idx
    -- Decode `X j` and `Y j` via `Submask _ (R1 * M j)`.
    have hRM_bit : ∀ (j : Fin K) (pos : ℕ),
        (R1 u * M j u).testBit pos =
          if pos / w < T u then (if mDig j (pos / w) = 1 ∧ pos % w < r u then true else false)
          else false := by
      intro j pos
      have hRM_sum : R1 u * M j u = ∑ t ∈ Finset.range (T u), (R1 u * mDig j t) * (2 ^ w) ^ t := by
        rw [hM_decomp j, hW_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      have hR1_lt : R1 u < 2 ^ r u := by omega
      rw [hRM_sum, testBit_base_two_pow_sum hw_pos (T u) (fun t => R1 u * mDig j t) fun t ht => by
        have hm := hmDig_01 j t ht
        have hlt : R1 u * mDig j t ≤ R1 u := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with h0 | h0 <;> simp [h0]
        exact hlt.trans_lt (hR1_lt.trans (Nat.pow_lt_pow_right (by omega) (by omega)))]
      by_cases hlt : pos / w < T u
      · simp only [hlt, ↓reduceIte]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hmDig_01 j (pos / w) hlt) with h0 | h1
        · simp [h0]
        · simp only [h1, mul_one, true_and]
          have hR1_eq : R1 u = 2 ^ r u - 1 := by omega
          rw [hR1_eq, Nat.testBit_two_pow_sub_one]
          by_cases hrp : pos % w < r u <;> simp [hrp]
      · simp [hlt]
    have hsub_RM_decomp : ∀ (Z : Fin K → ℕ), (∀ j, Submask (Z j) (R1 u * M j u)) →
        let zDig (j : Fin K) (t : ℕ) : ℕ := (Z j / (W u) ^ t) % W u
        (∀ j, Z j = ∑ t ∈ Finset.range (T u), zDig j t * (W u) ^ t) ∧
        (∀ j, ∀ t < T u, zDig j t < R u ∧ (mDig j t = 0 → zDig j t = 0)) := by
      intro Z hZsub zDig
      have hZout : ∀ j pos, T u * w ≤ pos → (Z j).testBit pos = false := by
        intro j pos hge
        by_contra hne
        have h := hZsub j pos (Bool.eq_true_of_not_eq_false hne)
        rw [hRM_bit] at h
        have : T u ≤ pos / w := (Nat.le_div_iff_mul_le hw_pos).mpr hge
        simp [show ¬(pos / w < T u) by omega] at h
      have hZdec : ∀ j, Z j = ∑ t ∈ Finset.range (T u), zDig j t * (W u) ^ t := fun j => by
        simpa only [zDig, hW_pow] using eq_sum_digits_of_bits_lt hw_pos (hZout j)
      refine ⟨hZdec, fun j t ht => ?_⟩
      have hbit_high : ∀ b : ℕ, r u ≤ b → (zDig j t).testBit b = false := by
        intro b hb
        by_cases hbw : b < w
        · by_contra hne
          have htrue := Bool.eq_true_of_not_eq_false hne
          have hZt : (Z j).testBit (t * w + b) = true := by
            rw [hZdec j, hW_pow, testBit_base_two_pow_sum hw_pos (T u) (zDig j)
              (fun i _ => by rw [← hW_pow]; exact Nat.mod_lt _ (by omega))]
            have hdiv : (t * w + b) / w = t := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw_pos, Nat.div_eq_of_lt hbw, zero_add]
            have hmod : (t * w + b) % w = b := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbw]
            simp [hdiv, hmod, ht, htrue]
          have hRM := hZsub j (t * w + b) hZt
          rw [hRM_bit] at hRM
          have hmod : (t * w + b) % w = b := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbw]
          simp [hmod, show ¬(b < r u) by omega] at hRM
        · rw [Nat.testBit_eq_decide_div_mod_eq]
          have hlt : zDig j t < 2 ^ b := by
            have h1 : zDig j t < 2 ^ w := by rw [← hW_pow]; exact Nat.mod_lt _ (by omega)
            exact h1.trans_le (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hbw))
          rw [Nat.div_eq_of_lt hlt]; decide
      have hlt_R : zDig j t < R u := by
        rw [hR]
        have hdiv0 : zDig j t / 2 ^ r u = 0 := Nat.eq_of_testBit_eq fun k => by
          have hb := hbit_high (r u + k) (by omega)
          rw [Nat.testBit_eq_decide_div_mod_eq, pow_add, ← Nat.div_div_eq_div_mul] at hb
          simpa [Nat.testBit_eq_decide_div_mod_eq] using hb
        by_contra hge
        have : 1 ≤ zDig j t / 2 ^ r u := Nat.div_pos (Nat.not_lt.mp hge) (by positivity)
        omega
      refine ⟨hlt_R, fun hm0 => ?_⟩
      apply Nat.eq_of_testBit_eq
      intro b
      simp only [Nat.zero_testBit]
      by_cases hbr : b < r u
      · have hbw : b < w := by omega
        by_contra hne
        have htrue := Bool.eq_true_of_not_eq_false hne
        have hZt : (Z j).testBit (t * w + b) = true := by
          rw [hZdec j, hW_pow, testBit_base_two_pow_sum hw_pos (T u) (zDig j)
            (fun i _ => by rw [← hW_pow]; exact Nat.mod_lt _ (by omega))]
          have hdiv : (t * w + b) / w = t := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw_pos, Nat.div_eq_of_lt hbw, zero_add]
          have hmod : (t * w + b) % w = b := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbw]
          simp [hdiv, hmod, ht, htrue]
        have hRM := hZsub j (t * w + b) hZt
        rw [hRM_bit] at hRM
        have hdiv : (t * w + b) / w = t := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw_pos, Nat.div_eq_of_lt hbw, zero_add]
        simp [hdiv, hm0] at hRM
      · exact hbit_high b (Nat.not_lt.mp hbr)
    obtain ⟨hX_dec, hX_dig⟩ := hsub_RM_decomp (fun j => X j u) hX_sub
    obtain ⟨hY_dec, hY_dig⟩ := hsub_RM_decomp (fun j => Y j u) hY_sub
    let xDig (j : Fin K) (t : ℕ) : ℕ := (X j u / (W u) ^ t) % W u
    let yDig (j : Fin K) (t : ℕ) : ℕ := (Y j u / (W u) ^ t) % W u
    let aSeq (t : ℕ) : ℕ := if ht : t < T u then xDig (idx ⟨t, ht⟩) t else E u
    let bSeq (t : ℕ) : ℕ := if ht : t < T u then yDig (idx ⟨t, ht⟩) t else E u
    have hX_sum_eq : (∑ j : Fin K, X j u) + E u * P u =
        ∑ t ∈ Finset.range (T u + 1), aSeq t * (W u) ^ t := by
      rw [Finset.sum_range_succ, hP]
      congr 1
      · have h1 : ∑ j : Fin K, X j u =
            ∑ t ∈ Finset.range (T u), (∑ j : Fin K, xDig j t) * (W u) ^ t := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => hX_dec j
        rw [h1]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htt : t < T u := Finset.mem_range.mp ht
        congr 1
        simp only [aSeq, htt, ↓reduceDIte]
        rw [Finset.sum_eq_single (idx ⟨t, htt⟩)]
        · intro j _ hne
          exact (hX_dig j t htt).2 (hidx0 ⟨t, htt⟩ j hne)
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [aSeq]
    have hY_sum_eq : (∑ j : Fin K, Y j u) + E u * P u =
        ∑ t ∈ Finset.range (T u + 1), bSeq t * (W u) ^ t := by
      rw [Finset.sum_range_succ, hP]
      congr 1
      · have h1 : ∑ j : Fin K, Y j u =
            ∑ t ∈ Finset.range (T u), (∑ j : Fin K, yDig j t) * (W u) ^ t := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => hY_dec j
        rw [h1]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htt : t < T u := Finset.mem_range.mp ht
        congr 1
        simp only [bSeq, htt, ↓reduceDIte]
        rw [Finset.sum_eq_single (idx ⟨t, htt⟩)]
        · intro j _ hne
          exact (hY_dig j t htt).2 (hidx0 ⟨t, htt⟩ j hne)
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [bSeq]
    let stepTop (t : ℕ) : ℕ :=
      match t with
      | 0 => 0
      | t' + 1 => if ht : t' < T u then cTop (idx ⟨t', ht⟩) * aSeq t' + eTop (idx ⟨t', ht⟩) else 0
    let stepBot (t : ℕ) : ℕ :=
      match t with
      | 0 => B0 u
      | t' + 1 => if ht : t' < T u then cBot (idx ⟨t', ht⟩) * bSeq t' + eBot (idx ⟨t', ht⟩) else 0
    have hRHS_X : W u * ∑ j : Fin K, (cTop j * X j u + eTop j * M j u) =
        ∑ t ∈ Finset.range (T u + 1), stepTop t * (W u) ^ t := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, show stepTop 0 = 0 from rfl, add_zero]
      have hL : ∑ j : Fin K, (cTop j * X j u + eTop j * M j u) =
          ∑ t ∈ Finset.range (T u), (∑ j : Fin K, (cTop j * xDig j t + eTop j * mDig j t)) *
            (W u) ^ t := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hX_dec j, hM_decomp j, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [hL, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htt : t < T u := Finset.mem_range.mp ht
      have hcoeff : ∑ j : Fin K, (cTop j * xDig j t + eTop j * mDig j t) = stepTop (t + 1) := by
        simp only [stepTop, htt, ↓reduceDIte, aSeq]
        rw [Finset.sum_eq_single (idx ⟨t, htt⟩)]
        · rw [hidx1 ⟨t, htt⟩, mul_one]
        · intro j _ hne
          have hxj : xDig j t = 0 := (hX_dig j t htt).2 (hidx0 ⟨t, htt⟩ j hne)
          rw [hxj, hidx0 ⟨t, htt⟩ j hne]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcoeff]; ring
    have hRHS_Y : B0 u + W u * ∑ j : Fin K, (cBot j * Y j u + eBot j * M j u) =
        ∑ t ∈ Finset.range (T u + 1), stepBot t * (W u) ^ t := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, show stepBot 0 = B0 u from rfl, add_comm]
      congr 1
      have hL : ∑ j : Fin K, (cBot j * Y j u + eBot j * M j u) =
          ∑ t ∈ Finset.range (T u), (∑ j : Fin K, (cBot j * yDig j t + eBot j * mDig j t)) *
            (W u) ^ t := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hY_dec j, hM_decomp j, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      rw [hL, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htt : t < T u := Finset.mem_range.mp ht
      have hcoeff : ∑ j : Fin K, (cBot j * yDig j t + eBot j * mDig j t) = stepBot (t + 1) := by
        simp only [stepBot, htt, ↓reduceDIte, bSeq]
        rw [Finset.sum_eq_single (idx ⟨t, htt⟩)]
        · rw [hidx1 ⟨t, htt⟩, mul_one]
        · intro j _ hne
          have hyj : yDig j t = 0 := (hY_dig j t htt).2 (hidx0 ⟨t, htt⟩ j hne)
          rw [hyj, hidx0 ⟨t, htt⟩ j hne]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcoeff]; ring
    have hR_lt_W : R u < W u := by
      rw [hW]
      have hRp : 0 < R u := by rw [hR]; positivity
      have : 1 < 2 ^ Kpad := by omega
      nlinarith only [hRp, this]
    have ha_lt_W : ∀ t < T u + 1, aSeq t < W u := fun t _ => by
      simp only [aSeq]; split_ifs with ht
      · exact (hX_dig _ t ht).1.trans hR_lt_W
      · exact hE_lt.trans hR_lt_W
    have hb_lt_W : ∀ t < T u + 1, bSeq t < W u := fun t _ => by
      simp only [bSeq]; split_ifs with ht
      · exact (hY_dig _ t ht).1.trans hR_lt_W
      · exact hE_lt.trans hR_lt_W
    have hstepTop_lt : ∀ t < T u + 1, stepTop t < W u := fun t _ => by
      cases t with
      | zero => simp [stepTop]; omega
      | succ t' =>
        simp only [stepTop]
        split_ifs with ht
        · obtain ⟨hc, _, he, _⟩ := hCmax_ge (idx ⟨t', ht⟩)
          have ha' : aSeq t' < R u := by simp only [aSeq, ht, ↓reduceDIte]; exact (hX_dig _ t' ht).1
          have hRp : 1 ≤ R u := by rw [hR]; exact Nat.one_le_two_pow
          calc cTop (idx ⟨t', ht⟩) * aSeq t' + eTop (idx ⟨t', ht⟩)
              ≤ Cmax * (R u - 1) + Cmax :=
                Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega)
            _ = Cmax * R u := by
                have hge : Cmax ≤ Cmax * R u := Nat.le_mul_of_pos_right Cmax (by omega)
                have hsub := Nat.mul_sub_left_distrib Cmax (R u) 1
                rw [mul_one] at hsub; omega
            _ < 2 ^ Kpad * R u := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
            _ = W u := hW.symm
        · omega
    have hstepBot_lt : ∀ t < T u + 1, stepBot t < W u := fun t _ => by
      cases t with
      | zero => exact hB0_lt.trans hR_lt_W
      | succ t' =>
        simp only [stepBot]
        split_ifs with ht
        · obtain ⟨_, hc, _, he⟩ := hCmax_ge (idx ⟨t', ht⟩)
          have hb' : bSeq t' < R u := by simp only [bSeq, ht, ↓reduceDIte]; exact (hY_dig _ t' ht).1
          have hRp : 1 ≤ R u := by rw [hR]; exact Nat.one_le_two_pow
          calc cBot (idx ⟨t', ht⟩) * bSeq t' + eBot (idx ⟨t', ht⟩)
              ≤ Cmax * (R u - 1) + Cmax :=
                Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega)
            _ = Cmax * R u := by
                have hge : Cmax ≤ Cmax * R u := Nat.le_mul_of_pos_right Cmax (by omega)
                have hsub := Nat.mul_sub_left_distrib Cmax (R u) 1
                rw [mul_one] at hsub; omega
            _ < 2 ^ Kpad * R u := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
            _ = W u := hW.symm
        · omega
    have ha_eq := baseW_digits_unique hW_ge2 (T u + 1) aSeq stepTop ha_lt_W hstepTop_lt
      (hX_sum_eq.symm.trans (hEqX.trans hRHS_X))
    have hb_eq := baseW_digits_unique hW_ge2 (T u + 1) bSeq stepBot hb_lt_W hstepBot_lt
      (hY_sum_eq.symm.trans (hEqY.trans hRHS_Y))
    let ds : List (Fin K) := (List.finRange (T u)).map idx
    refine ⟨ds, ?_⟩
    have hfold : ∀ t (ht : t ≤ T u),
        (ds.take t).foldl (fun acc j => cTop j * acc + eTop j) 0 = aSeq t ∧
        (ds.take t).foldl (fun acc j => cBot j * acc + eBot j) (v ()) = bSeq t := by
      intro t
      induction t with
      | zero =>
        intro _
        have h0a := ha_eq 0 (by omega)
        have h0b := hb_eq 0 (by omega)
        exact ⟨by simpa [stepTop] using h0a.symm, by simpa [stepBot, B0, u] using h0b.symm⟩
      | succ t' ih =>
        intro ht
        obtain ⟨iha, ihb⟩ := ih (by omega)
        have ht' : t' < T u := by omega
        have htake : ds.take (t' + 1) = ds.take t' ++ [idx ⟨t', ht'⟩] := by
          have hlen : t' < ds.length := by simp [ds, ht']
          rw [List.take_succ_eq_append_getElem hlen]
          simp [ds]
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, iha,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ihb]
        have ha1 := ha_eq (t' + 1) (by omega)
        have hb1 := hb_eq (t' + 1) (by omega)
        simp only [stepTop, stepBot, ht', ↓reduceDIte] at ha1 hb1
        exact ⟨ha1.symm, hb1.symm⟩
    obtain ⟨hTa, hTb⟩ := hfold (T u) le_rfl
    have htake_all : ds.take (T u) = ds := List.take_of_length_le (by simp [ds])
    rw [htake_all] at hTa hTb
    have hEa : aSeq (T u) = E u := by simp [aSeq]
    have hEb : bSeq (T u) = E u := by simp [bSeq]
    rw [hTa, hTb, hEa, hEb]
  · -- Forward: domino sequence `ds` ⇒ Diophantine witness `wit`.
    rintro ⟨ds, hds⟩
    set T0 := ds.length
    let aSeq (t : ℕ) : ℕ := (ds.take t).foldl (fun acc j => cTop j * acc + eTop j) 0
    let bSeq (t : ℕ) : ℕ := (ds.take t).foldl (fun acc j => cBot j * acc + eBot j) (v ())
    let E0 := aSeq T0
    have hE0_b : bSeq T0 = E0 := by
      have htake : ds.take T0 = ds := List.take_of_length_le le_rfl
      simp only [E0, aSeq, bSeq, htake, hds]
    let maxVal := max (v ()) ((Finset.range (T0 + 1)).sup fun t => max (aSeq t) (bSeq t))
    let r0 := (maxVal + 2).size + 1
    let R0 := 2 ^ r0
    let R10 := R0 - 1
    let W0 := 2 ^ Kpad * R0
    let w0 := r0 + Kpad
    have hw0_pos : 0 < w0 := by omega
    have hW0_pow : W0 = 2 ^ w0 := by
      change 2 ^ Kpad * 2 ^ r0 = 2 ^ (r0 + Kpad)
      rw [← pow_add, Nat.add_comm]
    let P0 := W0 ^ T0
    let Sall0 := ∑ t ∈ Finset.range T0, W0 ^ t
    let M0 (j : Fin K) : ℕ := ∑ t : Fin T0, if ds[t.1] = j then W0 ^ t.1 else 0
    let X0 (j : Fin K) : ℕ := ∑ t : Fin T0, if ds[t.1] = j then aSeq t.1 * W0 ^ t.1 else 0
    let Y0 (j : Fin K) : ℕ := ∑ t : Fin T0, if ds[t.1] = j then bSeq t.1 * W0 ^ t.1 else 0
    have hlt_R0 : ∀ x, x ≤ maxVal → x < R0 := fun x hx => by
      have h1 : maxVal + 2 < 2 ^ (maxVal + 2).size := Nat.lt_size_self _
      have h2 : 2 ^ (maxVal + 2).size ≤ 2 ^ r0 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have ha_lt_R0 : ∀ t ≤ T0, aSeq t < R0 := fun t ht => hlt_R0 _ <|
      (le_max_left (aSeq t) (bSeq t)).trans ((Finset.le_sup (f := fun s => max (aSeq s) (bSeq s))
        (Finset.mem_range.mpr (by omega))).trans (le_max_right ..))
    have hb_lt_R0 : ∀ t ≤ T0, bSeq t < R0 := fun t ht => hlt_R0 _ <|
      (le_max_right (aSeq t) (bSeq t)).trans ((Finset.le_sup (f := fun s => max (aSeq s) (bSeq s))
        (Finset.mem_range.mpr (by omega))).trans (le_max_right ..))
    let wit : β → ℕ := fun x =>
      match x with
      | .inl 0 => T0
      | .inl 1 => r0
      | .inl 2 => R0
      | .inl 3 => R10
      | .inl 4 => W0
      | .inl 5 => P0
      | .inl 6 => Sall0
      | .inl 7 => E0
      | .inr (0, j) => M0 j
      | .inr (1, j) => X0 j
      | .inr (2, j) => Y0 j
    refine ⟨wit, rfl, Nat.succ_pos _, ?_, rfl, rfl, geom_series_eq W0 T0,
      hlt_R0 (v ()) (le_max_left ..), ha_lt_R0 T0 le_rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : 1 ≤ R0 := Nat.one_le_pow r0 2 (by omega)
      change R10 + 1 = R0; omega
    · -- `Submask (M0 j) Sall0`
      intro j pos hpos
      have hM_rng : M0 j = ∑ t ∈ Finset.range T0,
          (if ht : t < T0 then (if ds[t] = j then 1 else 0) else 0) * (2 ^ w0) ^ t := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [t.2, ↓reduceDIte, hW0_pow]
        split_ifs <;> simp
      have hS_rng : Sall0 = ∑ t ∈ Finset.range T0, 1 * (2 ^ w0) ^ t := by
        simp [Sall0, hW0_pow]
      change (M0 j).testBit pos = true at hpos
      change Sall0.testBit pos = true
      rw [hM_rng, testBit_base_two_pow_sum hw0_pos T0 _ (fun t ht => by
        simp only [ht, ↓reduceDIte]
        split_ifs <;> [exact Nat.one_lt_pow hw0_pos.ne' (by omega); positivity])] at hpos
      rw [hS_rng, testBit_base_two_pow_sum hw0_pos T0 _ (fun _ _ =>
        Nat.one_lt_pow hw0_pos.ne' (by omega))]
      by_cases hlt : pos / w0 < T0
      · simp only [hlt, ↓reduceIte, ↓reduceDIte] at hpos ⊢
        by_cases hdj : ds[pos / w0]'hlt = j
        · simpa [hdj] using hpos
        · simp [hdj] at hpos
      · simp [hlt] at hpos
    · -- `∑ j, M0 j = Sall0`
      change ∑ j : Fin K, M0 j = Sall0
      simp only [M0]
      rw [Finset.sum_comm]
      have h1 : ∑ t : Fin T0, ∑ j : Fin K, (if ds[t.1] = j then W0 ^ t.1 else 0) =
          ∑ t : Fin T0, W0 ^ t.1 :=
        Finset.sum_congr rfl fun t _ => by simp
      rw [h1, Fin.sum_univ_eq_sum_range]
    · -- `Submask (X0 j) (R10 * M0 j)`
      intro j pos hpos
      have hX_rng : X0 j = ∑ t ∈ Finset.range T0,
          (if ht : t < T0 then (if ds[t] = j then aSeq t else 0) else 0) * (2 ^ w0) ^ t := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [t.2, ↓reduceDIte, hW0_pow]; split_ifs <;> simp
      have hRM_rng : R10 * M0 j = ∑ t ∈ Finset.range T0,
          (if ht : t < T0 then (if ds[t] = j then R10 else 0) else 0) * (2 ^ w0) ^ t := by
        rw [← Fin.sum_univ_eq_sum_range]
        simp only [M0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [t.2, ↓reduceDIte, hW0_pow]; split_ifs <;> simp
      have hR0_lt_2w : R0 < 2 ^ w0 := Nat.pow_lt_pow_right (by omega) (by omega)
      change (X0 j).testBit pos = true at hpos
      change (R10 * M0 j).testBit pos = true
      rw [hX_rng, testBit_base_two_pow_sum hw0_pos T0 _ (fun t ht => by
        simp only [ht, ↓reduceDIte]
        split_ifs
        · exact (ha_lt_R0 t ht.le).trans hR0_lt_2w
        · positivity)] at hpos
      rw [hRM_rng, testBit_base_two_pow_sum hw0_pos T0 _ (fun t ht => by
        simp only [ht, ↓reduceDIte]
        split_ifs
        · exact (Nat.sub_lt (by positivity) Nat.zero_lt_one).trans hR0_lt_2w
        · positivity)]
      by_cases hlt : pos / w0 < T0
      · simp only [hlt, ↓reduceIte, ↓reduceDIte] at hpos ⊢
        by_cases hdj : ds[pos / w0]'hlt = j
        · simp only [hdj, ↓reduceIte] at hpos ⊢
          have hmod_lt : pos % w0 < r0 := by
            by_contra hge
            have hle : r0 ≤ pos % w0 := Nat.not_lt.mp hge
            have hdiv0 : aSeq (pos / w0) / 2 ^ (pos % w0) = 0 :=
              Nat.div_eq_of_lt ((ha_lt_R0 _ hlt.le).trans_le (Nat.pow_le_pow_right (by omega) hle))
            rw [Nat.testBit_eq_decide_div_mod_eq, hdiv0] at hpos
            simp at hpos
          simp [R10, R0, Nat.testBit_two_pow_sub_one, hmod_lt]
        · simp [hdj] at hpos
      · simp [hlt] at hpos
    · -- `Submask (Y0 j) (R10 * M0 j)`
      intro j pos hpos
      have hY_rng : Y0 j = ∑ t ∈ Finset.range T0,
          (if ht : t < T0 then (if ds[t] = j then bSeq t else 0) else 0) * (2 ^ w0) ^ t := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [t.2, ↓reduceDIte, hW0_pow]; split_ifs <;> simp
      have hRM_rng : R10 * M0 j = ∑ t ∈ Finset.range T0,
          (if ht : t < T0 then (if ds[t] = j then R10 else 0) else 0) * (2 ^ w0) ^ t := by
        rw [← Fin.sum_univ_eq_sum_range]
        simp only [M0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [t.2, ↓reduceDIte, hW0_pow]; split_ifs <;> simp
      have hR0_lt_2w : R0 < 2 ^ w0 := Nat.pow_lt_pow_right (by omega) (by omega)
      change (Y0 j).testBit pos = true at hpos
      change (R10 * M0 j).testBit pos = true
      rw [hY_rng, testBit_base_two_pow_sum hw0_pos T0 _ (fun t ht => by
        simp only [ht, ↓reduceDIte]
        split_ifs
        · exact (hb_lt_R0 t ht.le).trans hR0_lt_2w
        · positivity)] at hpos
      rw [hRM_rng, testBit_base_two_pow_sum hw0_pos T0 _ (fun t ht => by
        simp only [ht, ↓reduceDIte]
        split_ifs
        · exact (Nat.sub_lt (by positivity) Nat.zero_lt_one).trans hR0_lt_2w
        · positivity)]
      by_cases hlt : pos / w0 < T0
      · simp only [hlt, ↓reduceIte, ↓reduceDIte] at hpos ⊢
        by_cases hdj : ds[pos / w0]'hlt = j
        · simp only [hdj, ↓reduceIte] at hpos ⊢
          have hmod_lt : pos % w0 < r0 := by
            by_contra hge
            have hle : r0 ≤ pos % w0 := Nat.not_lt.mp hge
            have hdiv0 : bSeq (pos / w0) / 2 ^ (pos % w0) = 0 :=
              Nat.div_eq_of_lt ((hb_lt_R0 _ hlt.le).trans_le (Nat.pow_le_pow_right (by omega) hle))
            rw [Nat.testBit_eq_decide_div_mod_eq, hdiv0] at hpos
            simp at hpos
          simp [R10, R0, Nat.testBit_two_pow_sub_one, hmod_lt]
        · simp [hdj] at hpos
      · simp [hlt] at hpos
    · -- Top transition equation
      change (∑ j : Fin K, X0 j) + E0 * P0 = W0 * ∑ j : Fin K, (cTop j * X0 j + eTop j * M0 j)
      have hLHS : ∑ j : Fin K, X0 j = ∑ t ∈ Finset.range T0, aSeq t * W0 ^ t := by
        simp only [X0]; rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun t _ => by simp
      have hRHS : ∑ j : Fin K, (cTop j * X0 j + eTop j * M0 j) =
          ∑ t ∈ Finset.range T0, aSeq (t + 1) * W0 ^ t := by
        simp only [X0, M0, Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_eq_single ds[t.1]]
        · simp only [↓reduceIte]
          have htake : ds.take (t.1 + 1) = ds.take t.1 ++ [ds[t.1]] :=
            List.take_succ_eq_append_getElem t.2
          have hstep : aSeq (t.1 + 1) = cTop ds[t.1] * aSeq t.1 + eTop ds[t.1] := by
            simp only [aSeq, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hstep]; ring
        · intro j _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hLHS, hRHS, Finset.mul_sum]
      have hshift : ∑ t ∈ Finset.range (T0 + 1), aSeq t * W0 ^ t =
          (∑ t ∈ Finset.range T0, aSeq t * W0 ^ t) + E0 * P0 := by
        rw [Finset.sum_range_succ]
      rw [← hshift, Finset.sum_range_succ', pow_zero, mul_one,
        show aSeq 0 = 0 by simp [aSeq], add_zero]
      refine Finset.sum_congr rfl fun t _ => by rw [pow_succ']; ring
    · -- Bottom transition equation
      change (∑ j : Fin K, Y0 j) + E0 * P0 =
        v () + W0 * ∑ j : Fin K, (cBot j * Y0 j + eBot j * M0 j)
      have hLHS : ∑ j : Fin K, Y0 j = ∑ t ∈ Finset.range T0, bSeq t * W0 ^ t := by
        simp only [Y0]; rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun t _ => by simp
      have hRHS : ∑ j : Fin K, (cBot j * Y0 j + eBot j * M0 j) =
          ∑ t ∈ Finset.range T0, bSeq (t + 1) * W0 ^ t := by
        simp only [Y0, M0, Finset.mul_sum, ← Finset.sum_add_distrib]
        rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_eq_single ds[t.1]]
        · simp only [↓reduceIte]
          have htake : ds.take (t.1 + 1) = ds.take t.1 ++ [ds[t.1]] :=
            List.take_succ_eq_append_getElem t.2
          have hstep : bSeq (t.1 + 1) = cBot ds[t.1] * bSeq t.1 + eBot ds[t.1] := by
            simp only [bSeq, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hstep]; ring
        · intro j _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hLHS, hRHS, Finset.mul_sum]
      have hshift : ∑ t ∈ Finset.range (T0 + 1), bSeq t * W0 ^ t =
          (∑ t ∈ Finset.range T0, bSeq t * W0 ^ t) + E0 * P0 := by
        rw [Finset.sum_range_succ, hE0_b]
      rw [← hshift, Finset.sum_range_succ', pow_zero, mul_one,
        show bSeq 0 = v () by simp [bSeq], add_comm]
      congr 1
      refine Finset.sum_congr rfl fun t _ => by rw [pow_succ']; ring


end

end Papers.arxiv_2311_06582
