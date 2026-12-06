module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Yamakami, "Power of Counting by
   Nonuniform Families of Polynomial-Size Finite Automata", arXiv:2310.18965v1,
   https://arxiv.org/abs/2310.18965, DOI: https://doi.org/10.1016/j.ic.2025.105372. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2310_18965.Defs

import CslibFrontier.Computability.Communication.Forster
import CslibFrontier.Computability.Communication.SignRank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2310_18965.CountingClasses
import Papers.arxiv_2310_18965.CountingFunctions
import Papers.arxiv_2310_18965.GapAndProbabilistic
import Papers.arxiv_2310_18965.UniqueDisjointnessSep

/-!
# Section 4 (Part 2): `1⊕ ⊈ 1P`, `1SP ⊊ 1⊕`, Lemma 4.13, and Proposition 4.15

This module formalizes Sections 4.4–4.5 of `arXiv:2310.18965v1`:

* **Theorem 4.11 (`theorem_4_11_parity_vs_onep`)**: `1⊕ ⊈ 1P`, proved via the inner-product mod 2
  family and Forster's sign-rank bound (`two_pow_card_le_signRank_dotProduct_sq`).
* **Proposition 4.12 (`proposition_4_12_onesp_vs_oneparity`)**: `1SP ⊊ 1⊕`.
* **Lemma 4.13 (`lemma_4_13_property_onep_counterexample`,
  `lemma_4_13_property_onep_repaired`)**: compiling counterexample to the literal unguarded
  statement and sharp promise-guarded repair via Lemma 4.14 and elementary Gaussian elimination.
* **Proposition 4.15 (`proposition_4_15_separation_onef`)**:
  `(1) 1# ≠ 1Gap_{≥ 0}` and `(2) 1F_ℤ ≠ 1Gap`.
-/

public section

open Finset

namespace Papers.arxiv_2310_18965

/-! ### 1. Inner-Product Mod 2 Family and Forster Sign-Rank Separation (`1⊕ ⊈ 1P`) -/

/-- Convert a Boolean bit vector `x : Fin n → Bool` to its support `Finset (Fin n)`. -/
def bitVecToFinset {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i = true

lemma dotProduct_bool_eq_true_iff_odd {n : ℕ} (x y : Fin n → Bool) :
    (x ⬝ᵥ y) = true ↔ Odd (bitVecToFinset x ∩ bitVecToFinset y).card := by
  have hsum : ∀ (S : Finset (Fin n)) (A : Finset (Fin n)),
      (∑ i ∈ S, if i ∈ A then (true : Bool) else false) = decide (Odd (S ∩ A).card) := by
    intro S A
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.empty_inter, Finset.card_empty, Nat.not_odd_zero,
        decide_false]
      rfl
    | @insert i T hi ih =>
      rw [Finset.sum_insert hi, ih]
      by_cases hiA : i ∈ A
      · have hins : insert i T ∩ A = insert i (T ∩ A) := by
          ext j; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hj, hA⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hj, hA⟩
          · rintro (rfl | ⟨hj, hA⟩)
            · exact ⟨Or.inl rfl, hiA⟩
            · exact ⟨Or.inr hj, hA⟩
        have hni : i ∉ T ∩ A := fun h ↦ hi (Finset.mem_inter.mp h).1
        rw [hins, Finset.card_insert_of_notMem hni]
        simp only [hiA, ↓reduceIte, Nat.odd_add_one]
        by_cases ho : Odd (T ∩ A).card <;>
          simp only [ho, decide_true, decide_false, not_true_eq_false, not_false_eq_true] <;> rfl
      · have hins : insert i T ∩ A = T ∩ A := by
          ext j; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hj, hA⟩
            · exact absurd hA hiA
            · exact ⟨hj, hA⟩
          · rintro ⟨hj, hA⟩; exact ⟨Or.inr hj, hA⟩
        rw [hins]
        simp only [hiA, ↓reduceIte]
        cases decide (Odd (T ∩ A).card) <;> rfl
  have hdot : (x ⬝ᵥ y) = ∑ i : Fin n,
      if i ∈ bitVecToFinset x ∩ bitVecToFinset y then (true : Bool) else false := by
    simp only [dotProduct, bitVecToFinset, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases x i <;> cases y i <;> rfl
  rw [hdot, hsum]
  simp

/-- Inner-product mod 2 promise family `L_IP` over `Fin 3`:
yes-instances are `u # v` with `Odd |u ∩ v|`, no-instances have `Even |u ∩ v|`. -/
def ipMod2Family : PromiseFamily (Fin 3) := fun n ↦
  { yes := { w | ∃ a b : Finset (Fin n), w = subsetToBits a ++ [2] ++ subsetToBits b ∧
        Odd (a ∩ b).card }
    no := { w | ∃ a b : Finset (Fin n), w = subsetToBits a ++ [2] ++ subsetToBits b ∧
        Even (a ∩ b).card }
    disjoint := by
      rw [Set.disjoint_left]
      rintro w ⟨a₁, b₁, hw1, hodd⟩ ⟨a₂, b₂, hw2, heven⟩
      have hlen : (subsetToBits a₁).length = (subsetToBits a₂).length := by
        rw [length_subsetToBits, length_subsetToBits]
      have h := hw1.symm.trans hw2
      rw [List.append_assoc, List.append_assoc] at h
      have hp := List.append_inj h hlen
      have ha : a₁ = a₂ := by
        ext i
        have hi := congrArg (fun l : List (Fin 3) ↦ l[i.val]?) hp.1
        have hi1 : i.val < (subsetToBits a₁).length := by rw [length_subsetToBits]; exact i.isLt
        have hi2 : i.val < (subsetToBits a₂).length := by rw [length_subsetToBits]; exact i.isLt
        simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
          getElem_subsetToBits (hi := i.isLt), Option.some.injEq] at hi
        by_cases h1 : i ∈ a₁ <;> by_cases h2 : i ∈ a₂ <;> simp_all
      have hb : b₁ = b₂ := by
        ext i
        have h2eq : subsetToBits b₁ = subsetToBits b₂ := by simpa using (List.cons.inj hp.2).2
        have hi := congrArg (fun l : List (Fin 3) ↦ l[i.val]?) h2eq
        have hi1 : i.val < (subsetToBits b₁).length := by rw [length_subsetToBits]; exact i.isLt
        have hi2 : i.val < (subsetToBits b₂).length := by rw [length_subsetToBits]; exact i.isLt
        simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
          getElem_subsetToBits (hi := i.isLt), Option.some.injEq] at hi
        by_cases h1 : i ∈ b₁ <;> by_cases h2 : i ∈ b₂ <;> simp_all
      subst ha hb
      exact Nat.not_odd_iff_even.mpr heven hodd }

/-- General sign-rank lower bound for `1P` via Forster's theorem: any family `L ∈ 1P` whose
instances encode `x ⬝ᵥ y` via prefix `u x` and suffix `v y` yields a contradiction. -/
theorem not_mem_Class1P_of_dotProduct_encoding {Sym : Type*} (L : PromiseFamily Sym)
    (u v : (n : ℕ) → (Fin n → Bool) → List Sym)
    (hyes : ∀ n (x y : Fin n → Bool), (x ⬝ᵥ y) = true → u n x ++ v n y ∈ (L n).yes)
    (hno : ∀ n (x y : Fin n → Bool), (x ⬝ᵥ y) = false → u n x ++ v n y ∈ (L n).no) :
    L ∉ Class1P Sym := by
  intro hL
  rw [mem_Class1P_iff_oneNFA] at hL
  rcases hL with ⟨p, M, hsc, hM⟩
  have hbound : ∀ n : ℕ, 2 ^ n ≤ (p.eval n + 1) ^ 2 := by
    intro n
    let U : Matrix (Fin n → Bool) (Option (Fin (M n).numStates)) ℝ :=
      Matrix.of fun x i ↦
        match i with
        | none => 1
        | some r => -2 * ((M n).prefixVec (u n x) r : ℝ)
    let V : Matrix (Option (Fin (M n).numStates)) (Fin n → Bool) ℝ :=
      Matrix.of fun i y ↦
        match i with
        | none => 1
        | some r => ((M n).suffixVec r (v n y) : ℝ)
    have hUV : ∀ x y, (U * V) x y = 1 - 2 * ((M n).gap (u n x ++ v n y) : ℝ) := by
      intro x y
      rw [Matrix.mul_apply, Fintype.sum_option, (M n).gap_append_eq_dot]
      simp only [U, V, Matrix.of_apply, mul_one, neg_mul, Int.cast_sum, Int.cast_mul,
        Finset.mul_sum, Finset.sum_neg_distrib, mul_assoc]
      ring
    have hsign : Cslib.Communication.SignRepresents (U * V) (fun x y : Fin n → Bool ↦ x ⬝ᵥ y) := by
      rw [Cslib.Communication.SignRepresents.iff_lt]
      intro x y
      rw [hUV]
      cases hxy : x ⬝ᵥ y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hg : ((M n).gap (u n x ++ v n y) : ℝ) ≤ 0 := by
          exact_mod_cast (hM n).2 _ (hno n x y hxy)
        linarith
      · simp only [↓reduceIte]
        have hg : (1 : ℝ) ≤ ((M n).gap (u n x ++ v n y) : ℝ) := by
          have := (hM n).1 _ (hyes n x y hxy)
          exact_mod_cast (show (1 : ℤ) ≤ (M n).gap (u n x ++ v n y) by omega)
        linarith
    have hsr : Cslib.Communication.signRank (fun x y : Fin n → Bool ↦ x ⬝ᵥ y) ≤
        (M n).numStates + 1 := by
      have := Cslib.Communication.signRank_le_card_of_mul hsign
      simpa [Fintype.card_option, Fintype.card_fin] using this
    have hforster := Cslib.Communication.two_pow_card_le_signRank_dotProduct_sq (ι := Fin n)
    rw [Fintype.card_fin] at hforster
    have hle : (M n).numStates + 1 ≤ p.eval n + 1 :=
      Nat.add_le_add_right (OneNFA.sc_eq_numStates (M n) ▸ hsc n) 1
    exact hforster.trans (Nat.pow_le_pow_left (hsr.trans hle) 2)
  obtain ⟨n, hn⟩ := exists_poly_add_one_lt_two_pow ((p + Polynomial.C 1) * (p + Polynomial.C 1))
  have h1 := hbound n
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, sq] at hn h1
  omega

/-- **Theorem 4.11 (`counting-nfa-2023-web-posting-ver01.tex:1094`)**: `1⊕ ⊈ 1P`. -/
theorem theorem_4_11_parity_vs_onep :
    ∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym), ¬ (Class1Parity Sym ⊆ Class1P Sym) := by
  refine ⟨Fin 3, inferInstance, inferInstance, fun hsub ↦ ?_⟩
  have hpar : ipMod2Family ∈ Class1Parity (Fin 3) := by
    rw [mem_Class1Parity_iff_oneNFA]
    refine ⟨Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 1,
      uiNFA, ?_, fun n ↦ ⟨?_, ?_⟩⟩
    · intro n
      rw [uiNFA_sc]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, le_refl]
    · rintro w ⟨a, b, rfl, hodd⟩
      rw [uiNFA_acceptCount]; exact hodd
    · rintro w ⟨a, b, rfl, heven⟩
      rw [uiNFA_acceptCount]; exact heven
  have hnotP : ipMod2Family ∉ Class1P (Fin 3) :=
    not_mem_Class1P_of_dotProduct_encoding ipMod2Family
      (fun n x ↦ subsetToBits (bitVecToFinset x) ++ [2])
      (fun n y ↦ subsetToBits (bitVecToFinset y))
      (fun n x y hxy ↦ ⟨bitVecToFinset x, bitVecToFinset y, rfl,
        (dotProduct_bool_eq_true_iff_odd x y).mp hxy⟩)
      (fun n x y hxy ↦ ⟨bitVecToFinset x, bitVecToFinset y, rfl,
        Nat.not_odd_iff_even.mp (by rw [← dotProduct_bool_eq_true_iff_odd, hxy]; decide)⟩)
  exact hnotP (hsub hpar)

/-- **Proposition 4.12 (`counting-nfa-2023-web-posting-ver01.tex:1102`)**: `1SP ⊊ 1⊕`. -/
theorem proposition_4_12_onesp_vs_oneparity :
    (∀ (Sym : Type) [Fintype Sym] [Nonempty Sym], Class1SP Sym ⊆ Class1Parity Sym) ∧
    (∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym), Class1SP Sym ≠ Class1Parity Sym) := by
  refine ⟨fun Sym _ _ ↦ Class1SP_subset_Class1Parity, ?_⟩
  rcases theorem_4_11_parity_vs_onep with ⟨Sym, hF, hN, hnot⟩
  refine ⟨Sym, hF, hN, fun heq ↦ hnot ?_⟩
  rw [← heq]
  exact Class1SP_subset_Class1CEqual.trans Class1CEqual_subset_Class1P

/-! ### 2. Lemma 4.13: Counterexample to Literal Statement and Sharp Repair -/

/-- Evaluation of the 11-bit universal truth-table lookup: for `w` of length 11, interprets the
first 3 bits as an index `i ∈ Fin 8` and returns bit `3 + i` of `w`. -/
private def eval11 (w : List Bool) : Bool :=
  let idx := bitsVal (w.take 3)
  w.getD (3 + idx) false

private inductive Eval11State where
  | init
  | readIdx (pos : Fin 3) (idx : Fin 8)
  | readTab (pos : Fin 8) (target : Fin 8) (res : Bool)
  | waitEnd (res : Bool)
  | dead
  | acc
  | rej
  deriving DecidableEq

private def eval11StateEquiv :
    Eval11State ≃ Unit ⊕ (Fin 3 × Fin 8) ⊕ (Fin 8 × Fin 8 × Bool) ⊕ Bool ⊕ Fin 3 where
  toFun := fun
    | .init => Sum.inl ()
    | .readIdx p i => Sum.inr (Sum.inl (p, i))
    | .readTab p t r => Sum.inr (Sum.inr (Sum.inl (p, t, r)))
    | .waitEnd r => Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))
    | .dead => Sum.inr (Sum.inr (Sum.inr (Sum.inr 0)))
    | .acc => Sum.inr (Sum.inr (Sum.inr (Sum.inr 1)))
    | .rej => Sum.inr (Sum.inr (Sum.inr (Sum.inr 2)))
  invFun := fun
    | Sum.inl () => .init
    | Sum.inr (Sum.inl (p, i)) => .readIdx p i
    | Sum.inr (Sum.inr (Sum.inl (p, t, r))) => .readTab p t r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl r))) => .waitEnd r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr 0))) => .dead
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr 1))) => .acc
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr 2))) => .rej
  left_inv := by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl
  right_inv := by
    rintro (_ | ⟨_, _⟩ | ⟨_, _, _⟩ | _ | i)
    · rfl
    · rfl
    · rfl
    · rfl
    · fin_cases i <;> rfl

private instance instFintypeEval11State : Fintype Eval11State :=
  Fintype.ofEquiv _ eval11StateEquiv.symm

private noncomputable def eval11DFA : OneNFA Bool :=
  let deltaS : Eval11State → Endmarked Bool → Finset Eval11State := fun s a ↦
    match s with
    | .acc => ∅
    | .rej => ∅
    | .init =>
      match a with
      | .left => {.readIdx 0 0}
      | _ => {.dead}
    | .dead =>
      match a with
      | .right => {.acc}
      | _ => {.dead}
    | .readIdx pos idx =>
      match a with
      | .sym b =>
        let idx' : Fin 8 := ⟨(2 * idx.val + if b then 1 else 0) % 8, Nat.mod_lt _ (by omega)⟩
        if h : pos.val + 1 < 3 then {.readIdx ⟨pos.val + 1, h⟩ idx'}
        else {.readTab 0 idx' false}
      | .right => {.acc}
      | .left => {.dead}
    | .readTab pos target res =>
      match a with
      | .sym b =>
        let res' := if pos = target then b else res
        if h : pos.val + 1 < 8 then {.readTab ⟨pos.val + 1, h⟩ target res'}
        else {.waitEnd res'}
      | .right => {.acc}
      | .left => {.dead}
    | .waitEnd res =>
      match a with
      | .right => {if res then .acc else .rej}
      | _ => {.dead}
  OneNFA.ofFintype Eval11State.init {Eval11State.acc} {Eval11State.rej} (by simp) deltaS

/-- **Lemma 4.13 (`counting-nfa-2023-web-posting-ver01.tex:1120`) — Counterexample to literal
statement**: for the constant-size 1dfa language `L_eval ∈ 1D ⊆ 1P` over `Bool`, no polynomial `p`
satisfies the literal statement requiring `|S| = p(n)` for all `m, l` with `l ≤ m - 1` and
`|(L_n^(+) ∪ L_n^(-)) ∩ Bool^m| ≥ p(n)`. -/
theorem lemma_4_13_property_onep_counterexample :
    ∃ L : PromiseFamily Bool, L ∈ Class1P Bool ∧
      ∀ p : Polynomial ℕ, ∃ (n m l : ℕ) (_ : l ≤ m - 1),
        (∃ S0 : Finset (Fin m → Bool),
          (∀ f ∈ S0, List.ofFn f ∈ (L n).yes ∪ (L n).no) ∧ p.eval n ≤ S0.card) ∧
        ∀ S : Finset (List Bool),
          (∀ w ∈ S, w.length = m - l) →
          S.card = p.eval n →
          ∃ R : Finset (List Bool),
            (∀ y ∈ R, y.length = l) ∧
            (∀ b : List Bool → Bool, ∃ y ∈ R,
              ∀ w ∈ S, if b w then w ++ y ∈ (L n).yes else w ++ y ∈ (L n).no) ∧
            ∃ x : List Bool, x.length = m - l ∧
              ¬ (∃ y ∈ R, ∃ y' ∈ R, x ++ y ∈ (L n).yes ∧ x ++ y' ∈ (L n).no) := by
  let L : PromiseFamily Bool := fun _ ↦
    { yes := { w | (w.length = 11 ∧ eval11 w = true) ∨ w.length ≠ 11 }
      no := { w | w.length = 11 ∧ eval11 w = false }
      disjoint := by
        rw [Set.disjoint_left]
        rintro w (⟨_, h1⟩ | hne) ⟨hl, h2⟩
        · rw [h1] at h2; cases h2
        · exact hne hl }
  have hall_L : ∀ w : List Bool, w ∈ (L 0).yes ∪ (L 0).no := by
    intro w
    by_cases hl : w.length = 11
    · cases h : eval11 w
      · exact Or.inr ⟨hl, h⟩
      · exact Or.inl (Or.inl ⟨hl, h⟩)
    · exact Or.inl (Or.inr hl)
  have hbits3 : ∀ (w : List Bool), w.length = 3 → bitsVal w < 8 := by
    intro w hw; have h := bitsVal_lt_two_pow w; rw [hw] at h; exact h
  -- Prove L ∈ Class1D Bool ⊆ Class1P Bool via eval11DFA.
  have hL_D : L ∈ Class1D Bool := by
    let deltaS : Eval11State → Endmarked Bool → Finset Eval11State := fun s a ↦
      match s with
      | .acc => ∅
      | .rej => ∅
      | .init => match a with | .left => {.readIdx 0 0} | _ => {.dead}
      | .dead => match a with | .right => {.acc} | _ => {.dead}
      | .readIdx pos idx =>
        match a with
        | .sym b =>
          let idx' : Fin 8 := ⟨(2 * idx.val + if b then 1 else 0) % 8, Nat.mod_lt _ (by omega)⟩
          if h : pos.val + 1 < 3 then {.readIdx ⟨pos.val + 1, h⟩ idx'}
          else {.readTab 0 idx' false}
        | .right => {.acc}
        | .left => {.dead}
      | .readTab pos target res =>
        match a with
        | .sym b =>
          let res' := if pos = target then b else res
          if h : pos.val + 1 < 8 then {.readTab ⟨pos.val + 1, h⟩ target res'}
          else {.waitEnd res'}
        | .right => {.acc}
        | .left => {.dead}
      | .waitEnd res =>
        match a with
        | .right => {if res then .acc else .rej}
        | _ => {.dead}
    have hdet : eval11DFA.IsOneDFA := by
      intro q hqa hqr a
      refine OneNFA.card_delta_ofFintype_eq Eval11State.init
        {Eval11State.acc} {Eval11State.rej} (by simp) deltaS 1 ?_ q hqa hqr a
      intro s hsa hsr a'
      cases s with
      | acc => exact absurd rfl (Finset.mem_singleton.not.mp hsa)
      | rej => exact absurd rfl (Finset.mem_singleton.not.mp hsr)
      | init => cases a' <;> simp [deltaS]
      | dead => cases a' <;> simp [deltaS]
      | readIdx p i =>
        cases a' <;> simp only [deltaS]
        · simp
        · split_ifs <;> simp
        · simp
      | readTab p t r =>
        cases a' <;> simp only [deltaS]
        · simp
        · split_ifs <;> simp
        · simp
      | waitEnd r => cases a' <;> simp [deltaS]
    have hdead : ∀ (u : List Bool) (b : Bool),
        nfaCountFrom {Eval11State.acc} {Eval11State.rej} deltaS
          {if b then Eval11State.acc else Eval11State.rej}
          Eval11State.dead (u.map Endmarked.sym ++ [.right]) = if b then 1 else 0 := by
      intro u b
      induction u with
      | nil =>
        have hnh1 : Eval11State.dead ∉ ({Eval11State.acc} : Finset _) := by simp
        have hnh2 : Eval11State.dead ∉ ({Eval11State.rej} : Finset _) := by simp
        simp only [List.map_nil, List.nil_append]
        rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
        have hds : deltaS .dead .right = {.acc} := rfl
        rw [hds, Finset.sum_singleton, nfaCountFrom_nil_eq]
        cases b <;> simp
      | cons c cs ih =>
        have hnh1 : Eval11State.dead ∉ ({Eval11State.acc} : Finset _) := by simp
        have hnh2 : Eval11State.dead ∉ ({Eval11State.rej} : Finset _) := by simp
        simp only [List.map_cons, List.cons_append]
        rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
        have hds : deltaS .dead (.sym c) = {.dead} := rfl
        rw [hds, Finset.sum_singleton, ih]
    have htab : ∀ (k : ℕ) (hk : k ≤ 8) (u : List Bool) (target : Fin 8) (res b : Bool)
        (hlt : k < 8),
        nfaCountFrom {Eval11State.acc} {Eval11State.rej} deltaS
          {if b then Eval11State.acc else Eval11State.rej}
          (.readTab ⟨k, hlt⟩ target res) (u.map Endmarked.sym ++ [.right]) =
        if (if u.length = 8 - k then
              (if k ≤ target.val then u.getD (target.val - k) false else res)
            else true) = b then 1 else 0 := by
      intro k hk
      obtain ⟨m, hm⟩ : ∃ m, 8 - k = m := ⟨8 - k, rfl⟩
      induction m generalizing k with
      | zero => intro _ _ _ _ hlt; omega
      | succ m ih =>
        intro u target res b hlt
        rw [hm]
        cases u with
        | nil =>
          have hnh1 : (Eval11State.readTab ⟨k, hlt⟩ target res) ∉
              ({Eval11State.acc} : Finset _) := by simp
          have hnh2 : (Eval11State.readTab ⟨k, hlt⟩ target res) ∉
              ({Eval11State.rej} : Finset _) := by simp
          simp only [List.map_nil, List.nil_append, List.length_nil]
          rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
          have hds : deltaS (.readTab ⟨k, hlt⟩ target res) .right = {.acc} := rfl
          rw [hds, Finset.sum_singleton, nfaCountFrom_nil_eq]
          cases b <;> simp
        | cons c cs =>
          have hnh1 : (Eval11State.readTab ⟨k, hlt⟩ target res) ∉
              ({Eval11State.acc} : Finset _) := by simp
          have hnh2 : (Eval11State.readTab ⟨k, hlt⟩ target res) ∉
              ({Eval11State.rej} : Finset _) := by simp
          simp only [List.map_cons, List.cons_append, List.length_cons]
          rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
          by_cases hlt1 : k + 1 < 8
          · have hds : deltaS (.readTab ⟨k, hlt⟩ target res) (.sym c) =
                {.readTab ⟨k + 1, hlt1⟩ target
                  (if (⟨k, hlt⟩ : Fin 8) = target then c else res)} := by
              simp [deltaS, hlt1]
            rw [hds, Finset.sum_singleton, ih (k + 1) (by omega) (by omega) cs target _ b hlt1]
            have h7 : 8 - (k + 1) = m := by omega
            rw [h7]
            by_cases hlen : cs.length = m
            · simp only [hlen, ↓reduceIte]
              by_cases hkt : k = target.val
              · simp [hkt]
              · have hne : (⟨k, hlt⟩ : Fin 8) ≠ target := fun h ↦ hkt (congrArg Fin.val h)
                by_cases hle : k ≤ target.val
                · have hle1 : k + 1 ≤ target.val := by omega
                  have hsub : target.val - k = (target.val - (k + 1)) + 1 := by omega
                  simp [hle, hle1, hsub]
                · have hnotle1 : ¬ (k + 1 ≤ target.val) := by omega
                  simp [hne, hle, hnotle1]
            · simp [hlen]
          · have hds : deltaS (.readTab ⟨k, hlt⟩ target res) (.sym c) =
                {.waitEnd (if (⟨k, hlt⟩ : Fin 8) = target then c else res)} := by
              simp [deltaS, hlt1]
            rw [hds, Finset.sum_singleton]
            have hk7 : k = 7 := by omega
            have hm0 : m = 0 := by omega
            cases cs with
            | nil =>
              have hnhw1 : (Eval11State.waitEnd (if (⟨k, hlt⟩ : Fin 8) = target then c else res)) ∉
                  ({Eval11State.acc} : Finset _) := by simp
              have hnhw2 : (Eval11State.waitEnd (if (⟨k, hlt⟩ : Fin 8) = target then c else res)) ∉
                  ({Eval11State.rej} : Finset _) := by simp
              simp only [List.map_nil, List.nil_append, List.length_nil]
              rw [nfaCountFrom_cons_of_not_halt hnhw1 hnhw2]
              have hdsw : deltaS (.waitEnd (if (⟨k, hlt⟩ : Fin 8) = target then c else res))
                  .right =
                  {if (if (⟨k, hlt⟩ : Fin 8) = target then c else res) then .acc else .rej} := rfl
              rw [hdsw, Finset.sum_singleton, hm0, nfaCountFrom_nil_eq]
              have hle : k ≤ target.val ↔ (⟨k, hlt⟩ : Fin 8) = target := by
                have ht8 := target.isLt
                constructor
                · intro h; exact Fin.ext (by dsimp; omega)
                · intro h; rw [← h]
              by_cases hkt : (⟨k, hlt⟩ : Fin 8) = target
              · have hsub0 : target.val - k = 0 := by rw [← hkt]; simp
                simp only [hkt, ↓reduceIte, hle.mpr hkt, hsub0, List.getD_cons_zero]
                cases c <;> cases b <;> simp
              · simp only [hkt, ↓reduceIte, hle]
                cases res <;> cases b <;> simp
            | cons d ds =>
              have hnhw1 : (Eval11State.waitEnd (if (⟨k, hlt⟩ : Fin 8) = target then c else res)) ∉
                  ({Eval11State.acc} : Finset _) := by simp
              have hnhw2 : (Eval11State.waitEnd (if (⟨k, hlt⟩ : Fin 8) = target then c else res)) ∉
                  ({Eval11State.rej} : Finset _) := by simp
              simp only [List.map_cons, List.cons_append]
              rw [nfaCountFrom_cons_of_not_halt hnhw1 hnhw2]
              have hdsw : deltaS (.waitEnd (if (⟨k, hlt⟩ : Fin 8) = target then c else res))
                  (.sym d) = {.dead} := rfl
              rw [hdsw, Finset.sum_singleton, hdead ds b]
              cases b <;> simp [hm0]
    have hrun : ∀ (w : List Bool) (b : Bool),
        nfaCountFrom {Eval11State.acc} {Eval11State.rej} deltaS
          {if b then Eval11State.acc else Eval11State.rej}
          Eval11State.init (endmarked w) =
        if (if w.length = 11 then eval11 w else true) = b then 1 else 0 := by
      intro w b
      have hnh1 : Eval11State.init ∉ ({Eval11State.acc} : Finset _) := by simp
      have hnh2 : Eval11State.init ∉ ({Eval11State.rej} : Finset _) := by simp
      rw [endmarked_eq_cons, nfaCountFrom_cons_of_not_halt hnh1 hnh2]
      have hds0 : deltaS .init .left = {.readIdx 0 0} := rfl
      rw [hds0, Finset.sum_singleton]
      rcases w with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩
      · have hr1 : (Eval11State.readIdx 0 0) ∉ ({Eval11State.acc} : Finset _) := by simp
        have hr2 : (Eval11State.readIdx 0 0) ∉ ({Eval11State.rej} : Finset _) := by simp
        simp only [List.map_nil, List.nil_append]
        rw [nfaCountFrom_cons_of_not_halt hr1 hr2]
        have hds1 : deltaS (.readIdx 0 0) .right = {.acc} := rfl
        rw [hds1, Finset.sum_singleton, nfaCountFrom_nil_eq]
        cases b <;> simp
      · have hr1 : (Eval11State.readIdx 0 0) ∉ ({Eval11State.acc} : Finset _) := by simp
        have hr2 : (Eval11State.readIdx 0 0) ∉ ({Eval11State.rej} : Finset _) := by simp
        simp only [List.map_cons, List.cons_append, List.map_nil, List.nil_append]
        rw [nfaCountFrom_cons_of_not_halt hr1 hr2]
        let idx1 : Fin 8 := ⟨(2 * (0 : ℕ) + if b0 then 1 else 0) % 8, Nat.mod_lt _ (by omega)⟩
        have hds1 : deltaS (.readIdx 0 0) (.sym b0) = {.readIdx 1 idx1} := rfl
        rw [hds1, Finset.sum_singleton]
        have hr1' : (Eval11State.readIdx 1 idx1) ∉ ({Eval11State.acc} : Finset _) := by simp
        have hr2' : (Eval11State.readIdx 1 idx1) ∉ ({Eval11State.rej} : Finset _) := by simp
        rw [nfaCountFrom_cons_of_not_halt hr1' hr2']
        have hds2 : deltaS (.readIdx 1 idx1) .right = {.acc} := rfl
        rw [hds2, Finset.sum_singleton, nfaCountFrom_nil_eq]
        cases b <;> simp
      · have hr1 : (Eval11State.readIdx 0 0) ∉ ({Eval11State.acc} : Finset _) := by simp
        have hr2 : (Eval11State.readIdx 0 0) ∉ ({Eval11State.rej} : Finset _) := by simp
        simp only [List.map_cons, List.cons_append, List.map_nil, List.nil_append]
        rw [nfaCountFrom_cons_of_not_halt hr1 hr2]
        let idx1 : Fin 8 := ⟨(2 * (0 : ℕ) + if b0 then 1 else 0) % 8, Nat.mod_lt _ (by omega)⟩
        have hds1 : deltaS (.readIdx 0 0) (.sym b0) = {.readIdx 1 idx1} := rfl
        rw [hds1, Finset.sum_singleton]
        have hr1' : (Eval11State.readIdx 1 idx1) ∉ ({Eval11State.acc} : Finset _) := by simp
        have hr2' : (Eval11State.readIdx 1 idx1) ∉ ({Eval11State.rej} : Finset _) := by simp
        rw [nfaCountFrom_cons_of_not_halt hr1' hr2']
        let idx2 : Fin 8 := ⟨(2 * idx1.val + if b1 then 1 else 0) % 8, Nat.mod_lt _ (by omega)⟩
        have hds2 : deltaS (.readIdx 1 idx1) (.sym b1) = {.readIdx 2 idx2} := rfl
        rw [hds2, Finset.sum_singleton]
        have hr1'' : (Eval11State.readIdx 2 idx2) ∉ ({Eval11State.acc} : Finset _) := by simp
        have hr2'' : (Eval11State.readIdx 2 idx2) ∉ ({Eval11State.rej} : Finset _) := by simp
        rw [nfaCountFrom_cons_of_not_halt hr1'' hr2'']
        have hds3 : deltaS (.readIdx 2 idx2) .right = {.acc} := rfl
        rw [hds3, Finset.sum_singleton, nfaCountFrom_nil_eq]
        cases b <;> simp
      · have hr1 : (Eval11State.readIdx 0 0) ∉ ({Eval11State.acc} : Finset _) := by simp
        have hr2 : (Eval11State.readIdx 0 0) ∉ ({Eval11State.rej} : Finset _) := by simp
        simp only [List.map_cons, List.cons_append]
        rw [nfaCountFrom_cons_of_not_halt hr1 hr2]
        let idx1 : Fin 8 := ⟨(2 * (0 : ℕ) + if b0 then 1 else 0) % 8, Nat.mod_lt _ (by omega)⟩
        have hds1 : deltaS (.readIdx 0 0) (.sym b0) = {.readIdx 1 idx1} := rfl
        rw [hds1, Finset.sum_singleton]
        have hr1' : (Eval11State.readIdx 1 idx1) ∉ ({Eval11State.acc} : Finset _) := by simp
        have hr2' : (Eval11State.readIdx 1 idx1) ∉ ({Eval11State.rej} : Finset _) := by simp
        rw [nfaCountFrom_cons_of_not_halt hr1' hr2']
        let idx2 : Fin 8 := ⟨(2 * idx1.val + if b1 then 1 else 0) % 8, Nat.mod_lt _ (by omega)⟩
        have hds2 : deltaS (.readIdx 1 idx1) (.sym b1) = {.readIdx 2 idx2} := rfl
        rw [hds2, Finset.sum_singleton]
        have hr1'' : (Eval11State.readIdx 2 idx2) ∉ ({Eval11State.acc} : Finset _) := by simp
        have hr2'' : (Eval11State.readIdx 2 idx2) ∉ ({Eval11State.rej} : Finset _) := by simp
        rw [nfaCountFrom_cons_of_not_halt hr1'' hr2'']
        let idx3 : Fin 8 := ⟨(2 * idx2.val + if b2 then 1 else 0) % 8, Nat.mod_lt _ (by omega)⟩
        have hds3 : deltaS (.readIdx 2 idx2) (.sym b2) = {.readTab ⟨0, by omega⟩ idx3 false} := rfl
        rw [hds3, Finset.sum_singleton, htab 0 (by omega) rest idx3 false b (by omega)]
        have hlen : (b0 :: b1 :: b2 :: rest).length = 11 ↔ rest.length = 8 := by simp
        have hidx : bitsVal [b0, b1, b2] = idx3.val := by
          cases b0 <;> cases b1 <;> cases b2 <;> simp [idx3, idx2, idx1, bitsVal_cons, bitsVal_nil]
        simp only [hlen, eval11, List.take_succ_cons, List.take_zero, hidx,
          Nat.sub_zero, Nat.zero_le, ↓reduceIte]
        have hget : (b0 :: b1 :: b2 :: rest).getD (3 + idx3.val) false =
            rest.getD idx3.val false := by
          cases b0 <;> cases b1 <;> cases b2 <;> simp [idx3, idx2, idx1]
        rw [hget]
    refine ⟨Polynomial.C eval11DFA.sc, fun _ ↦ eval11DFA, fun _ ↦ by simp,
      fun _ ↦ ⟨hdet, fun w hw ↦ ?_, fun w hw ↦ ?_⟩⟩
    · rw [eval11DFA, OneNFA.acceptCount_ofFintype]
      change nfaCountFrom {Eval11State.acc} {Eval11State.rej} deltaS
        {if true then Eval11State.acc else Eval11State.rej} Eval11State.init (endmarked w) = 1
      rw [hrun w true]
      rcases hw with ⟨hl, he⟩ | hne
      · simp [hl, he]
      · simp [hne]
    · rw [eval11DFA, OneNFA.rejectCount_ofFintype]
      change nfaCountFrom {Eval11State.acc} {Eval11State.rej} deltaS
        {if false then Eval11State.acc else Eval11State.rej} Eval11State.init (endmarked w) = 1
      rw [hrun w false]
      simp [hw.1, hw.2]
  have hL_P : L ∈ Class1P Bool :=
    Class1D_subset_Class1U.trans (Class1U_subset_Class1N.trans Class1N_subset_Class1P) hL_D
  refine ⟨L, hL_P, fun p ↦ ?_⟩
  by_cases hp : p.eval 0 ≤ 7
  · -- Case 1: p(0) ≤ 7; take m = 11, l = 8.
    refine ⟨0, 11, 8, by omega, ⟨Finset.univ, fun f _ ↦ hall_L _, ?_⟩, fun S hS hScard ↦ ?_⟩
    · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have : 2 ^ 11 = 2048 := by norm_num
      omega
    · -- S ⊆ Bool^3 with |S| ≤ 7 < 8 = |Bool^3|, so pick x ∈ Bool^3 \ S.
      let all3 : Finset (List Bool) := (Finset.univ : Finset (Fin 3 → Bool)).image List.ofFn
      have hall3_card : all3.card = 8 := by
        rw [Finset.card_image_of_injective _ (fun f g h ↦ by
          funext i
          have := congrArg (fun w : List Bool ↦ w[i.val]?) h
          simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at this
          exact this),
          Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        norm_num
      have hlt : S.card < all3.card := by omega
      obtain ⟨x, hx_mem, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rcases Finset.mem_image.mp hx_mem with ⟨fx, _, rfl⟩
      -- Let R consist of all 8-bit truth tables y with y[fx] = true!
      let R : Finset (List Bool) :=
        ((Finset.univ : Finset (Fin 8 → Bool)).filter fun g ↦ g ⟨bitsVal (List.ofFn fx),
          hbits3 (List.ofFn fx) (by simp)⟩ = true).image List.ofFn
      refine ⟨R, ?_, ?_, List.ofFn fx, by simp, ?_⟩
      · intro y hy; rcases Finset.mem_image.mp hy with ⟨g, _, rfl⟩; simp
      · intro b
        let g' : Fin 8 → Bool := fun idx ↦
          if idx.val = bitsVal (List.ofFn fx) then true
          else if hex : ∃ w ∈ S, bitsVal w = idx.val then b hex.choose else true
        have hg'_mem : List.ofFn g' ∈ R := by
          refine Finset.mem_image.mpr ⟨g', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          simp [g']
        refine ⟨List.ofFn g', hg'_mem, fun w hw ↦ ?_⟩
        have hw_len : w.length = 3 := hS w hw
        have hw_lt : bitsVal w < 8 := hbits3 w hw_len
        have hw_ne_x : bitsVal w ≠ bitsVal (List.ofFn fx) := by
          intro heq
          have hw_eq : w = List.ofFn fx :=
            bitsVal_injective_of_length_eq (by simp [hw_len]) heq
          exact hx_not (hw_eq ▸ hw)
        have hhex : ∃ u ∈ S, bitsVal u = bitsVal w := ⟨w, hw, rfl⟩
        have hch : hhex.choose = w :=
          bitsVal_injective_of_length_eq (by rw [hS _ hhex.choose_spec.1, hw_len])
            hhex.choose_spec.2
        have heval : eval11 (w ++ List.ofFn g') = b w := by
          simp only [eval11, List.take_append_of_le_length (by omega : 3 ≤ w.length),
            List.take_of_length_le (by omega : w.length ≤ 3)]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
          have hsub : 3 + bitsVal w - w.length = bitsVal w := by omega
          rw [hsub, List.getElem?_ofFn]
          simp only [hw_lt, ↓reduceDIte, Option.getD_some, g', hw_ne_x, ↓reduceIte, hhex, hch]
        have hlen11 : (w ++ List.ofFn g').length = 11 := by simp [hw_len]
        cases hbw : b w
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨hlen11, heval.trans hbw⟩
        · simp only [↓reduceIte]
          exact Or.inl ⟨hlen11, heval.trans hbw⟩
      · rintro ⟨_, _, y', hy', _, hno⟩
        rcases Finset.mem_image.mp hy' with ⟨g, hg, rfl⟩
        have hg_true := (Finset.mem_filter.mp hg).2
        have heval : eval11 (List.ofFn fx ++ List.ofFn g) = true := by
          simp only [eval11]
          rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
            List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
          have hlt3 : bitsVal (List.ofFn fx) < 8 := hbits3 (List.ofFn fx) (by simp)
          have hsub : 3 + bitsVal (List.ofFn fx) - (List.ofFn fx).length =
              bitsVal (List.ofFn fx) := by simp
          rw [hsub, List.getElem?_ofFn]
          simp only [hlt3, ↓reduceDIte, Option.getD_some]
          exact hg_true
        have h2 := hno.2
        rw [heval] at h2
        cases h2
  · -- Case 2: p(0) ≥ 8; take m = p(0) + 1, l = p(0), so |Bool^(m-l)| = 2 < p(0).
    refine ⟨0, p.eval 0 + 1, p.eval 0, by omega, ⟨Finset.univ, fun f _ ↦ hall_L _, ?_⟩,
      fun S hS hScard ↦ ?_⟩
    · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hlt : p.eval 0 + 1 < 2 ^ (p.eval 0 + 1) := Nat.lt_two_pow_self
      omega
    · exfalso
      let all1 : Finset (List Bool) := (Finset.univ : Finset (Fin 1 → Bool)).image List.ofFn
      have hsub : S ⊆ all1 := by
        intro w hw
        have hlen : w.length = 1 := by have := hS w hw; omega
        rcases List.length_eq_one_iff.mp hlen with ⟨b0, rfl⟩
        exact Finset.mem_image.mpr ⟨fun _ ↦ b0, Finset.mem_univ _, rfl⟩
      have hcard_le : S.card ≤ 2 := by
        calc S.card ≤ all1.card := Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (Fin 1 → Bool)).card := Finset.card_image_le
          _ = 2 := by simp
      omega

private lemma OnePFA.distAfter_nonneg {Sym : Type*} (M : OnePFA Sym)
    (w : List (Endmarked Sym)) (q : Fin M.numStates) : 0 ≤ M.distAfter w q := by
  have htrans : ∀ (u : List (Endmarked Sym)) (i j : Fin M.numStates), 0 ≤ M.transWord u i j := by
    intro u
    induction u with
    | nil =>
      intro i j; simp only [OnePFA.transWord_nil, Matrix.one_apply]
      split_ifs <;> norm_num
    | cons a us ih =>
      intro i j
      simp only [OnePFA.transWord_cons, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (M.trans_nonneg a i k) (ih k j)
  simp only [OnePFA.distAfter_eq_vecMul, Matrix.vecMul, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (M.init_nonneg i) (htrans w i q)

private lemma OnePFA.pAcc_add_pRej_le_one {Sym : Type*} (M : OnePFA Sym) (x : List Sym) :
    M.pAcc x + M.pRej x ≤ 1 := by
  rw [OnePFA.pAcc_eq_sum, OnePFA.pRej_eq_sum, ← Finset.sum_union M.disjoint_acc_rej,
    ← M.sum_distAfter (endmarked x)]
  exact Finset.sum_le_univ_sum_of_nonneg (fun q ↦ M.distAfter_nonneg (endmarked x) q)

/-- **Lemma 4.13 (`counting-nfa-2023-web-posting-ver01.tex:1120`) — Sharp repaired statement**:
for every `L ∈ 1P` over `[Finite Σ]`, there is a polynomial `p` such that for all `n, m, l` with
`l ≤ m`, there is a subset `S ⊆ Σ^{m-l}` of size `|S| ≤ p(n)` (with `1 ≤ |S|` whenever `Σ` is
nonempty) such that for any `R : Finset (List Σ)` realizing all `2^{|S|}` sign patterns on `S`,
every `x ∈ Σ^{m-l}` admits `y, y' ∈ R` with `x ++ y ∉ L_n^(-)` and `x ++ y' ∉ L_n^(+)`
(hence `x ++ y ∈ L_n^(+)` and `x ++ y' ∈ L_n^(-)` whenever promised). -/
theorem lemma_4_13_property_onep_repaired {Sym : Type*} [Finite Sym]
    {L : PromiseFamily Sym} (hL : L ∈ Class1P Sym) :
    ∃ p : Polynomial ℕ, ∀ (n m l : ℕ) (_ : l ≤ m),
      ∃ S : Finset (List Sym), (∀ w ∈ S, w.length = m - l) ∧ S.card ≤ p.eval n ∧
        ∀ R : Finset (List Sym),
          (∀ b : List Sym → Bool, ∃ y ∈ R,
            ∀ w ∈ S, if b w then w ++ y ∈ (L n).yes else w ++ y ∈ (L n).no) →
          ∀ x : List Sym, x.length = m - l →
            ∃ y ∈ R, ∃ y' ∈ R,
              x ++ y ∉ (L n).no ∧ x ++ y' ∉ (L n).yes ∧
              ((∀ z ∈ R, x ++ z ∈ (L n).yes ∪ (L n).no) →
                x ++ y ∈ (L n).yes ∧ x ++ y' ∈ (L n).no) := by
  classical
  have : Fintype Sym := (nonempty_fintype Sym).some
  rcases lemma_4_14_error_bound_qpfa hL with ⟨p, M, hsc, hM⟩
  refine ⟨p, fun n m l _ ↦ ?_⟩
  let allML : Finset (List Sym) :=
    (Finset.univ : Finset (Fin (m - l) → Sym)).image List.ofFn
  let v : List Sym → Fin (M n).numStates → ℚ := fun x ↦
    (M n).distAfter (Endmarked.left :: x.map Endmarked.sym)
  rcases exists_span_subset_le_card allML v with ⟨S, hSsub, hScard, hspan⟩
  have hSlen : ∀ w ∈ S, w.length = m - l := fun w hw ↦ by
    rcases Finset.mem_image.mp (hSsub hw) with ⟨f, _, rfl⟩; simp
  refine ⟨S, hSlen, hScard.trans (OnePFA.sc_eq_numStates (M n) ▸ hsc n), fun R hR x hxlen ↦ ?_⟩
  have hx_mem : x ∈ allML := by
    refine Finset.mem_image.mpr ⟨fun i ↦ x[i.val]'(by omega), Finset.mem_univ _, ?_⟩
    apply List.ext_getElem (by simp [hxlen]); intro i hi1 hi2; simp
  rcases hspan x hx_mem with ⟨α, hα⟩
  have hsum_alpha : ∑ w ∈ S, α w = 1 := by
    have h1 : ∑ q : Fin (M n).numStates, v x q = 1 := (M n).sum_distAfter _
    have h2 : ∀ w ∈ S, ∑ q : Fin (M n).numStates, v w q = 1 := fun w _ ↦ (M n).sum_distAfter _
    rw [← h1]
    trans ∑ w ∈ S, α w * ∑ q, v w q
    · exact Finset.sum_congr rfl fun w hw ↦ by rw [h2 w hw, mul_one]
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ ↦ (hα q).symm
  have hpAcc_lin : ∀ y : List Sym, (M n).pAcc (x ++ y) = ∑ w ∈ S, α w * (M n).pAcc (w ++ y) := by
    intro y
    have hend : ∀ u : List Sym, endmarked (u ++ y) =
        (Endmarked.left :: u.map Endmarked.sym) ++ (y.map Endmarked.sym ++ [.right]) :=
      fun u ↦ endmarked_append u y
    have hstep : ∀ (u : List Sym) (q : Fin (M n).numStates),
        (M n).distAfter (endmarked (u ++ y)) q =
        ∑ r : Fin (M n).numStates,
          v u r * (M n).transWord (y.map Endmarked.sym ++ [.right]) r q := by
      intro u q
      rw [hend u, OnePFA.distAfter_append, Matrix.vecMul, dotProduct]
    simp only [OnePFA.pAcc_eq_sum, hstep]
    let Tmat := (M n).transWord (y.map Endmarked.sym ++ [.right])
    have hsub1 : ∑ q ∈ (M n).acc, ∑ r : Fin (M n).numStates, v x r * Tmat r q =
        ∑ q ∈ (M n).acc, ∑ r : Fin (M n).numStates, (∑ w ∈ S, α w * v w r) * Tmat r q :=
      Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by rw [hα r]
    change ∑ q ∈ (M n).acc, ∑ r : Fin (M n).numStates, v x r * Tmat r q =
      ∑ w ∈ S, α w * ∑ q ∈ (M n).acc, ∑ r : Fin (M n).numStates, v w r * Tmat r q
    rw [hsub1]
    have hinner : ∀ q : Fin (M n).numStates,
        (∑ r : Fin (M n).numStates, (∑ w ∈ S, α w * v w r) * Tmat r q) =
        ∑ w ∈ S, α w * ∑ r : Fin (M n).numStates, v w r * Tmat r q := by
      intro q
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ mul_assoc (α w) (v w r) (Tmat r q)
    simp_rw [hinner]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
  have hne_alpha : ∃ w₀ ∈ S, α w₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ w ∈ S, α w = 0 := Finset.sum_eq_zero hall
    linarith
  rcases hne_alpha with ⟨w₀, hw₀, hα0⟩
  obtain ⟨y, hyR, hyS⟩ := hR (fun w ↦ decide (0 ≤ α w))
  obtain ⟨y', hy'R, hy'S⟩ := hR (fun w ↦ decide (α w < 0))
  have hy_gt : (1 : ℚ) / 2 < (M n).pAcc (x ++ y) := by
    rw [hpAcc_lin y]
    have hdiff : ∑ w ∈ S, α w * (M n).pAcc (w ++ y) - (1 : ℚ) / 2 =
        ∑ w ∈ S, α w * ((M n).pAcc (w ++ y) - (1 : ℚ) / 2) := by
      have : (1 : ℚ) / 2 = ∑ w ∈ S, α w * ((1 : ℚ) / 2) := by
        rw [← Finset.sum_mul, hsum_alpha, one_mul]
      conv_lhs => rw [this]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ ↦ by ring
    have hpos : (0 : ℚ) < ∑ w ∈ S, α w * ((M n).pAcc (w ++ y) - (1 : ℚ) / 2) := by
      refine Finset.sum_pos' (fun w hw ↦ ?_) ⟨w₀, hw₀, ?_⟩
      · have hwy := hyS w hw
        by_cases hge : 0 ≤ α w
        · simp only [hge, decide_true, ↓reduceIte] at hwy
          have := (hM n).1 _ hwy
          exact mul_nonneg hge (by linarith)
        · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte] at hwy
          have hrej := (hM n).2 _ hwy
          have hle := (M n).pAcc_add_pRej_le_one (w ++ y)
          have hlt : (M n).pAcc (w ++ y) - 1 / 2 < 0 := by linarith
          exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt (not_le.mp hge)) (le_of_lt hlt)
      · have hwy := hyS w₀ hw₀
        by_cases hge : 0 ≤ α w₀
        · have hgt : 0 < α w₀ := lt_of_le_of_ne hge hα0.symm
          simp only [hge, decide_true, ↓reduceIte] at hwy
          have := (hM n).1 _ hwy
          exact mul_pos hgt (by linarith)
        · have hlt_a : α w₀ < 0 := not_le.mp hge
          simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte] at hwy
          have hrej := (hM n).2 _ hwy
          have hle := (M n).pAcc_add_pRej_le_one (w₀ ++ y)
          exact mul_pos_of_neg_of_neg hlt_a (by linarith)
    linarith
  have hy'_lt : (M n).pAcc (x ++ y') < (1 : ℚ) / 2 := by
    rw [hpAcc_lin y']
    have hdiff : ∑ w ∈ S, α w * (M n).pAcc (w ++ y') - (1 : ℚ) / 2 =
        ∑ w ∈ S, α w * ((M n).pAcc (w ++ y') - (1 : ℚ) / 2) := by
      have : (1 : ℚ) / 2 = ∑ w ∈ S, α w * ((1 : ℚ) / 2) := by
        rw [← Finset.sum_mul, hsum_alpha, one_mul]
      conv_lhs => rw [this]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ ↦ by ring
    have hneg : ∑ w ∈ S, α w * ((M n).pAcc (w ++ y') - (1 : ℚ) / 2) < 0 := by
      have hpos : (0 : ℚ) < ∑ w ∈ S, -(α w * ((M n).pAcc (w ++ y') - (1 : ℚ) / 2)) := by
        refine Finset.sum_pos' (fun w hw ↦ ?_) ⟨w₀, hw₀, ?_⟩
        · have hwy := hy'S w hw
          by_cases hlt_a : α w < 0
          · simp only [hlt_a, decide_true, ↓reduceIte] at hwy
            have := (hM n).1 _ hwy
            have hmul : α w * ((M n).pAcc (w ++ y') - 1 / 2) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (le_of_lt hlt_a) (by linarith)
            linarith
          · simp only [hlt_a, decide_false, Bool.false_eq_true, ↓reduceIte] at hwy
            have hrej := (hM n).2 _ hwy
            have hle := (M n).pAcc_add_pRej_le_one (w ++ y')
            have hmul : α w * ((M n).pAcc (w ++ y') - 1 / 2) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (not_lt.mp hlt_a) (by linarith)
            linarith
        · have hwy := hy'S w₀ hw₀
          by_cases hlt_a : α w₀ < 0
          · simp only [hlt_a, decide_true, ↓reduceIte] at hwy
            have := (hM n).1 _ hwy
            have hmul : α w₀ * ((M n).pAcc (w₀ ++ y') - 1 / 2) < 0 :=
              mul_neg_of_neg_of_pos hlt_a (by linarith)
            linarith
          · have hgt : 0 < α w₀ := lt_of_le_of_ne (not_lt.mp hlt_a) hα0.symm
            simp only [hlt_a, decide_false, Bool.false_eq_true, ↓reduceIte] at hwy
            have hrej := (hM n).2 _ hwy
            have hle := (M n).pAcc_add_pRej_le_one (w₀ ++ y')
            have hmul : α w₀ * ((M n).pAcc (w₀ ++ y') - 1 / 2) < 0 :=
              mul_neg_of_pos_of_neg hgt (by linarith)
            linarith
      rw [Finset.sum_neg_distrib] at hpos
      linarith
    linarith
  have hnotno : x ++ y ∉ (L n).no := fun hno ↦ by
    have hrej := (hM n).2 _ hno
    have hle := (M n).pAcc_add_pRej_le_one (x ++ y)
    linarith
  have hnotyes : x ++ y' ∉ (L n).yes := fun hyes ↦ by
    have hacc := (hM n).1 _ hyes
    linarith
  refine ⟨y, hyR, y', hy'R, hnotno, hnotyes, fun hprom ↦ ⟨?_, ?_⟩⟩
  · rcases hprom y hyR with h | h
    · exact h
    · exact absurd h hnotno
  · rcases hprom y' hy'R with h | h
    · exact absurd h hnotyes
    · exact h

/-! ### 3. Proposition 4.15: Separations `1# ≠ 1Gap_{≥ 0}` and `1F_ℤ ≠ 1Gap` -/

/-- **Proposition 4.15 (`counting-nfa-2023-web-posting-ver01.tex:1192`)**:
`(1) 1# ≠ 1Gap_{≥ 0}` and `(2) 1F_ℤ ≠ 1Gap`. -/
theorem proposition_4_15_separation_onef :
    (∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym), OneSharp Sym ≠ OneGapNonneg Sym) ∧
    (∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym), OneFInt Sym ≠ OneGap Sym) := by
  constructor
  · -- (1) Assuming 1# = 1Gap_{≥0} implies 1C_= ⊆ co-1N, contradicting Theorem 4.6(1).
    rcases theorem_4_6_N_vs_cequal.2.1 with ⟨Sym, hF, hN, _, hne⟩
    refine ⟨Sym, hF, hN, fun heq ↦ hne ?_⟩
    apply Set.Subset.antisymm coClass_Class1N_subset_Class1CEqual
    intro L hL
    rw [mem_Class1CEqual_iff_oneNFA] at hL
    rcases hL with ⟨p, M, hsc, hM⟩
    classical
    let F : PartialIntFamily Sym := fun n x ↦
      if x ∈ (L n).yes ∪ (L n).no then some (((M n).gap x) ^ 2) else none
    have hFnn : F ∈ OneGapNonneg Sym := by
      refine ⟨⟨p * p, fun n ↦ (M n).gapSquare, fun n ↦ ?_, fun n x v hv ↦ ?_⟩, fun n x v hv ↦ ?_⟩
      · rw [OneNFA.sc_gapSquare, Polynomial.eval_mul, sq]
        exact Nat.mul_le_mul (hsc n) (hsc n)
      · simp only [F] at hv
        split_ifs at hv with hx
        · rw [(Option.some.inj hv).symm, OneNFA.gap_gapSquare]
      · simp only [F] at hv
        split_ifs at hv with hx
        · rw [← Option.some.inj hv]; exact sq_nonneg _
    rw [← heq] at hFnn
    -- F ∈ 1#, with F = 0 on L^+ and F > 0 on L^-, so co-L ∈ 1N, i.e., L ∈ co-1N.
    refine ⟨F, hFnn, fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
    · have hx' : x ∈ (L n).no := hx
      refine ⟨((M n).gap x) ^ 2, ?_, sq_pos_of_ne_zero ((hM n).2 x hx')⟩
      simp [F, Set.mem_union, hx']
    · have hx' : x ∈ (L n).yes := hx
      simp [F, Set.mem_union, hx', (hM n).1 x hx']
  · -- (2) Assuming 1F_ℤ = 1Gap implies 1P ⊆ 1D, contradicting 1D ≠ 1N (since 1D ⊆ 1N ⊆ 1P).
    rcases oneD_ne_oneN with ⟨Sym, hF, hN, hne⟩
    refine ⟨Sym, hF, hN, fun heq ↦ hne ?_⟩
    apply Set.Subset.antisymm (Class1D_subset_Class1U.trans Class1U_subset_Class1N)
    have hPsubD : Class1P Sym ⊆ Class1D Sym := by
      intro L hL
      classical
      rw [mem_Class1P_iff_oneNFA] at hL
      rcases hL with ⟨p, M, hsc, hM⟩
      let F : PartialIntFamily Sym := fun n x ↦
        if x ∈ (L n).yes ∪ (L n).no then some ((M n).gap x) else none
      have hFGap : F ∈ OneGap Sym :=
        ⟨p, M, hsc, fun n x v hv ↦ by
          simp only [F] at hv
          split_ifs at hv with hx
          · exact (Option.some.inj hv).symm⟩
      rw [← heq] at hFGap
      rcases hFGap with ⟨q, T, hsz, hT⟩
      -- Build a 1dfa tracking the first emitted bit of (T n): accepts iff first bit = true!
      -- States: (Fin (T n).numStates × Fin 3) ⊕ Bool, where Fin 3 is 0=none, 1=true, 2=false.
      let deltaD (n : ℕ) :
          (Fin (T n).numStates × Fin 3) ⊕ Bool → Endmarked Sym →
            Finset ((Fin (T n).numStates × Fin 3) ⊕ Bool) := fun s a ↦
        match s with
        | Sum.inr _ => ∅
        | Sum.inl (st, fb) =>
          let r := (T n).delta st a
          let fb' : Fin 3 :=
            if fb = 0 then
              match r.2 with
              | [] => 0
              | true :: _ => 1
              | false :: _ => 2
            else fb
          match a with
          | .right => {Sum.inr (decide (fb' = 1))}
          | _ => {Sum.inl (r.1, fb')}
      let makeDFA (n : ℕ) : OneNFA Sym :=
        OneNFA.ofFintype (Sum.inl ((T n).start, 0)) {Sum.inr true} {Sum.inr false} (by simp)
          (deltaD n)
      have hdet : ∀ n, (makeDFA n).IsOneDFA := by
        intro n s hsa hsr a
        refine OneNFA.card_delta_ofFintype_eq (Sum.inl ((T n).start, 0))
          {Sum.inr true} {Sum.inr false} _ (deltaD n) 1 ?_ s hsa hsr a
        intro u hu1 hu2 a'
        rcases u with ⟨st, fb⟩ | b
        · cases a' <;> simp [deltaD]
        · cases b
          · exact absurd rfl (Finset.mem_singleton.not.mp hu2)
          · exact absurd rfl (Finset.mem_singleton.not.mp hu1)
      have heval : ∀ n x b,
          nfaCountFrom {Sum.inr true} {Sum.inr false} (deltaD n)
            {Sum.inr b} (Sum.inl ((T n).start, 0)) (endmarked x) =
          if decide (((T n).output x).head? = some true) = b then 1 else 0 := by
        intro n x b
        let firstBit (w : List Bool) : Fin 3 :=
          match w with | [] => 0 | true :: _ => 1 | false :: _ => 2
        have hstep : ∀ (w : List (Endmarked Sym)) (hw : w ≠ []),
            (hlast : w.getLast hw = Endmarked.right) →
            (∀ a ∈ w.dropLast, a ≠ Endmarked.right) →
            ∀ st (fb : Fin 3),
              nfaCountFrom {Sum.inr true} {Sum.inr false} (deltaD n) {Sum.inr b}
                (Sum.inl (st, fb)) w =
              if decide ((if fb = 0 then firstBit ((T n).runFrom st w).2 else fb) = 1) = b
              then 1 else 0 := by
          intro w
          induction w with
          | nil => intro h; exact absurd rfl h
          | cons a ws ih =>
            intro _ hlast hinit st fb
            have hnh1 : (Sum.inl (st, fb) : (Fin (T n).numStates × Fin 3) ⊕ Bool) ∉
                ({Sum.inr true} : Finset _) := by simp
            have hnh2 : (Sum.inl (st, fb) : (Fin (T n).numStates × Fin 3) ⊕ Bool) ∉
                ({Sum.inr false} : Finset _) := by simp
            rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
            cases ws with
            | nil =>
              have ha : a = Endmarked.right := by simpa using hlast
              subst ha
              have hds : deltaD n (Sum.inl (st, fb)) .right =
                  {Sum.inr (decide ((if fb = 0 then firstBit ((T n).delta st .right).2
                    else fb) = 1))} := rfl
              rw [hds, Finset.sum_singleton, nfaCountFrom_nil_eq]
              simp only [OneDFT.runFrom_cons, OneDFT.runFrom_nil, List.append_nil]
              cases b <;> cases decide ((if fb = 0 then firstBit ((T n).delta st .right).2
                else fb) = 1) <;> simp
            | cons d ds =>
              have ha : a ≠ Endmarked.right := hinit a (by simp)
              have hne' : d :: ds ≠ [] := List.cons_ne_nil _ _
              have hlast' : (d :: ds).getLast hne' = Endmarked.right := by
                simpa [List.getLast_cons hne'] using hlast
              have hinit' : ∀ y ∈ (d :: ds).dropLast, y ≠ Endmarked.right := fun y hy ↦
                hinit y (by simp [hy])
              have hds : deltaD n (Sum.inl (st, fb)) a =
                  {Sum.inl (((T n).delta st a).1,
                    if fb = 0 then firstBit ((T n).delta st a).2 else fb)} := by
                cases a with | left => rfl | sym _ => rfl | right => exact absurd rfl ha
              rw [hds, Finset.sum_singleton, ih hne' hlast' hinit']
              conv_rhs => rw [OneDFT.runFrom_cons]
              have hfb_eq :
                  (if (if fb = 0 then firstBit ((T n).delta st a).2 else fb) = 0 then
                    firstBit ((T n).runFrom ((T n).delta st a).1 (d :: ds)).2
                   else if fb = 0 then firstBit ((T n).delta st a).2 else fb) =
                  (if fb = 0 then
                    firstBit
                      (((T n).delta st a).2 ++ ((T n).runFrom ((T n).delta st a).1 (d :: ds)).2)
                   else fb) := by
                by_cases hfb0 : fb = 0
                · subst hfb0
                  rcases ((T n).delta st a).2 with _ | ⟨c, cs⟩
                  · simp [firstBit]
                  · cases c <;> simp [firstBit]
                · simp [hfb0]
              rw [hfb_eq]
        rw [hstep (endmarked x) (endmarked_ne_nil x) (endmarked_getLast x)
          (fun _ ha ↦ endmarked_dropLast_ne_right x ha) (T n).start 0]
        simp only [↓reduceIte, OneDFT.output_eq_runFrom]
        cases ((T n).runFrom (T n).start (endmarked x)).2 with
        | nil => simp [firstBit]
        | cons c cs => cases c <;> simp [firstBit]
      refine ⟨Polynomial.C 3 * q + Polynomial.C 2, makeDFA, ?_, ?_⟩
      · intro n
        have hq : (T n).numStates ≤ (T n).outputSize := by
          rw [OneDFT.outputSize_eq]
          exact Nat.le_mul_of_pos_right _
            (lt_of_lt_of_le (pow_pos (by norm_num) _) (T n).card_pow_maxOutLen_le)
        have hsc_eq : (makeDFA n).sc = 3 * (T n).numStates + 2 := by
          dsimp only [makeDFA]
          rw [OneNFA.sc_ofFintype, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, Fintype.card_bool]
          ring
        simp only [hsc_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        have := hsz n; omega
      · intro n
        refine ⟨hdet n, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · have hout := hT n x ((M n).gap x) (by simp [F, hx])
          have hpos := (hM n).1 x hx
          dsimp only [makeDFA]
          rw [OneNFA.acceptCount_ofFintype, heval n x true, hout, trans_pos hpos]
          simp
        · have hout := hT n x ((M n).gap x) (by simp [F, hx])
          have hle := (hM n).2 x hx
          dsimp only [makeDFA]
          rw [OneNFA.rejectCount_ofFintype, heval n x false, hout]
          by_cases h0 : (M n).gap x = 0
          · rw [h0, trans_zero]; simp
          · rw [trans_neg (lt_of_le_of_ne hle h0)]; simp
    exact Class1N_subset_Class1P.trans hPsubD

end Papers.arxiv_2310_18965
