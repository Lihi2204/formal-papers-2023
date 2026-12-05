module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Bell, Daniel Smertnig, Hellis Tamm,
   "Duality of Lattices Associated to Left and Right Quotients", arXiv:2306.02491,
   https://arxiv.org/abs/2306.02491, DOI: https://doi.org/10.4204/EPTCS.386.5. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02491.Complexity
public import Papers.arxiv_2306_02491.Semimodules

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Running Example and Concrete Non-Degenerate Witnesses

This module formalizes the paper's running example `L = {ε, a, a², ba} ⊆ {a, b}*` (Sections 1,
3, 4, 5; Figures 1–5 of `arXiv:2306.02491`) and provides concrete non-degenerate intended-domain
witnesses for Proposition 2 (`thm:Brz`), Theorem 1 (`thm:main`), and Corollary 15 (`cor:cor`).

## Main definitions

* `exampleLang`: the regular language `{ε, a, a², ba}` over `{false, true}` (`false` = `a`,
  `true` = `b`).
* `exampleDFA`: the 5-state minimal DFA from Figure 3 accepting `exampleLang`.
* `maxComplexDFA`, `maxComplexLang`: a 3-state minimal DFA over `{false, true}` achieving maximal
  union and intersection lattice complexity `2^3 = 8`.

## Main results

* `exampleDFA_isMinimal`, `exampleDFA_accepts`, `exampleLang_isRegular`: verification of the
  5-state minimal DFA for `{ε, a, a², ba}`.
* `card_leftQuotient_exampleLang`, `card_rightQuotient_exampleLang`: `n = 5 ≠ 4 = m`.
* `card_unionLattices_exampleLang`, `card_interLattices_exampleLang`: exact lattice sizes `5` and
  `6` (matching Figures 1 and 2).
* `exampleAtomaton_brzozowski_witness`: non-degenerate witness for Proposition 2 (`thm:Brz`).
* `maxComplexLang_witness`: non-degenerate `n = 3 > 2` witness realizing Corollary 15 (`cor:cor`)
  with `|Latt(L, ∪, L)| = |Latt(L, ∩, L)| = 8` and `6` distinct extremal left atoms.
-/

public section

namespace Papers.arxiv_2306_02491

/-! ### Running Example: `L = {ε, a, a², ba} ⊆ {a, b}*` (`false` = `a`, `true` = `b`) -/

/-- The running example language `L = {ε, a, a², ba}` over the two-letter alphabet `Bool`
(`false` represents `a`, `true` represents `b`). -/
def exampleLang : Language Bool :=
  { w | w = [] ∨ w = [false] ∨ w = [false, false] ∨ w = [true, false] }

/-- Membership in `exampleLang`. -/
@[simp]
theorem mem_exampleLang {w : List Bool} :
    w ∈ exampleLang ↔ w = [] ∨ w = [false] ∨ w = [false, false] ∨ w = [true, false] := by
  rfl

/-- The 5-state minimal DFA `𝒟` accepting `{ε, a, a², ba}` from Figure 3 (right). -/
def exampleDFA : DFA Bool (Fin 5) where
  step q c :=
    match q.val, c with
    | 0, true => 1
    | 0, false => 2
    | 1, false => 3
    | 1, true => 4
    | 2, false => 3
    | 2, true => 4
    | 3, _ => 4
    | _, _ => 4
  start := 0
  accept := { q | q = 0 ∨ q = 2 ∨ q = 3 }

private theorem exampleDFA_evalFrom_four (w : List Bool) :
    exampleDFA.evalFrom 4 w = 4 := by
  induction w with
  | nil => rfl
  | cons c ws ih =>
    rw [DFA.evalFrom_cons]
    cases c <;> exact ih

private theorem mem_exampleDFA_accept_iff (q : Fin 5) :
    q ∈ exampleDFA.accept ↔ q = 0 ∨ q = 2 ∨ q = 3 :=
  Iff.rfl

private theorem mem_exampleDFA_acceptsFrom_four (w : List Bool) :
    w ∈ exampleDFA.acceptsFrom 4 ↔ False := by
  rw [DFA.mem_acceptsFrom, exampleDFA_evalFrom_four, mem_exampleDFA_accept_iff]
  decide

private theorem mem_exampleDFA_acceptsFrom_three (w : List Bool) :
    w ∈ exampleDFA.acceptsFrom 3 ↔ w = [] := by
  rw [DFA.mem_acceptsFrom, mem_exampleDFA_accept_iff]
  cases w with
  | nil => simp [DFA.evalFrom_nil]
  | cons c ws =>
    rw [DFA.evalFrom_cons]
    have hstep : exampleDFA.step 3 c = 4 := by cases c <;> rfl
    rw [hstep, exampleDFA_evalFrom_four]
    simp

private theorem mem_exampleDFA_acceptsFrom_one (w : List Bool) :
    w ∈ exampleDFA.acceptsFrom 1 ↔ w = [false] := by
  rw [DFA.mem_acceptsFrom, mem_exampleDFA_accept_iff]
  cases w with
  | nil => simp [DFA.evalFrom_nil]
  | cons c ws =>
    rw [DFA.evalFrom_cons]
    cases c with
    | false =>
      have hstep : exampleDFA.step 1 false = 3 := rfl
      rw [hstep]
      have h3 := mem_exampleDFA_acceptsFrom_three ws
      rw [DFA.mem_acceptsFrom, mem_exampleDFA_accept_iff] at h3
      rw [h3]
      simp
    | true =>
      have hstep : exampleDFA.step 1 true = 4 := rfl
      rw [hstep, exampleDFA_evalFrom_four]
      simp

private theorem mem_exampleDFA_acceptsFrom_two (w : List Bool) :
    w ∈ exampleDFA.acceptsFrom 2 ↔ w = [] ∨ w = [false] := by
  rw [DFA.mem_acceptsFrom, mem_exampleDFA_accept_iff]
  cases w with
  | nil => simp [DFA.evalFrom_nil]
  | cons c ws =>
    rw [DFA.evalFrom_cons]
    cases c with
    | false =>
      have hstep : exampleDFA.step 2 false = 3 := rfl
      rw [hstep]
      have h3 := mem_exampleDFA_acceptsFrom_three ws
      rw [DFA.mem_acceptsFrom, mem_exampleDFA_accept_iff] at h3
      rw [h3]
      simp
    | true =>
      have hstep : exampleDFA.step 2 true = 4 := rfl
      rw [hstep, exampleDFA_evalFrom_four]
      simp

/-- The 5-state DFA `exampleDFA` accepts `exampleLang`. -/
theorem exampleDFA_accepts : exampleDFA.accepts = exampleLang := by
  ext w
  rw [DFA.mem_accepts, DFA.eval, mem_exampleLang]
  cases w with
  | nil =>
    rw [DFA.evalFrom_nil, mem_exampleDFA_accept_iff]
    simp [exampleDFA]
  | cons c ws =>
    rw [DFA.evalFrom_cons]
    cases c with
    | false =>
      have hstep : exampleDFA.step exampleDFA.start false = 2 := rfl
      rw [hstep]
      have h2 := mem_exampleDFA_acceptsFrom_two ws
      rw [DFA.mem_acceptsFrom] at h2
      rw [h2]
      simp
    | true =>
      have hstep : exampleDFA.step exampleDFA.start true = 1 := rfl
      rw [hstep]
      have h1 := mem_exampleDFA_acceptsFrom_one ws
      rw [DFA.mem_acceptsFrom] at h1
      rw [h1]
      simp

/-- `exampleLang` is a regular language. -/
theorem exampleLang_isRegular : exampleLang.IsRegular :=
  Language.isRegular_iff.mpr ⟨Fin 5, inferInstance, exampleDFA, exampleDFA_accepts⟩

private theorem exampleDFA_ne_of_witness {q₁ q₂ : Fin 5} (w : List Bool)
    (h : exampleDFA.acceptsFrom q₁ = exampleDFA.acceptsFrom q₂)
    (hne : ¬ ((exampleDFA.evalFrom q₁ w ∈ exampleDFA.accept) ↔
      (exampleDFA.evalFrom q₂ w ∈ exampleDFA.accept))) : False := by
  have hw := congrArg (fun M : Language Bool ↦ w ∈ M) h
  rw [DFA.mem_acceptsFrom, DFA.mem_acceptsFrom] at hw
  exact hne (eq_iff_iff.mp hw)

/-- `exampleDFA` is minimal (`dfaIsMinimal exampleDFA`). -/
theorem exampleDFA_isMinimal : dfaIsMinimal exampleDFA := by
  rw [dfaIsMinimal_iff]
  constructor
  · intro q
    fin_cases q
    · exact ⟨[], rfl⟩
    · exact ⟨[true], rfl⟩
    · exact ⟨[false], rfl⟩
    · exact ⟨[false, false], rfl⟩
    · exact ⟨[true, true], rfl⟩
  · intro q₁ q₂ h
    fin_cases q₁ <;> fin_cases q₂ <;> first | rfl | exfalso
    · exact exampleDFA_ne_of_witness [] h (by simp [mem_exampleDFA_accept_iff])
    · exact exampleDFA_ne_of_witness [false, false] h (by simp [DFA.evalFrom_cons, exampleDFA])
    · exact exampleDFA_ne_of_witness [false] h (by simp [DFA.evalFrom_cons, exampleDFA])
    · exact exampleDFA_ne_of_witness [] h (by simp [mem_exampleDFA_accept_iff])
    · exact exampleDFA_ne_of_witness [] h (by simp [mem_exampleDFA_accept_iff])
    · exact exampleDFA_ne_of_witness [] h (by simp [mem_exampleDFA_accept_iff])
    · exact exampleDFA_ne_of_witness [] h (by simp [mem_exampleDFA_accept_iff])
    · exact exampleDFA_ne_of_witness [false] h (by simp [DFA.evalFrom_cons, exampleDFA])
    · exact exampleDFA_ne_of_witness [false, false] h (by simp [DFA.evalFrom_cons, exampleDFA])
    · exact exampleDFA_ne_of_witness [] h (by simp [mem_exampleDFA_accept_iff])
    · exact exampleDFA_ne_of_witness [false] h (by simp [DFA.evalFrom_cons, exampleDFA])
    · exact exampleDFA_ne_of_witness [] h (by simp [mem_exampleDFA_accept_iff])
    · exact exampleDFA_ne_of_witness [false] h (by simp [DFA.evalFrom_cons, exampleDFA])
    · exact exampleDFA_ne_of_witness [] h (by simp [mem_exampleDFA_accept_iff])
    · exact exampleDFA_ne_of_witness [false] h (by simp [DFA.evalFrom_cons, exampleDFA])
    · exact exampleDFA_ne_of_witness [] h (by simp [mem_exampleDFA_accept_iff])
    · exact exampleDFA_ne_of_witness [] h (by simp [mem_exampleDFA_accept_iff])
    · exact exampleDFA_ne_of_witness [false] h (by simp [DFA.evalFrom_cons, exampleDFA])
    · exact exampleDFA_ne_of_witness [] h (by simp [mem_exampleDFA_accept_iff])
    · exact exampleDFA_ne_of_witness [] h (by simp [mem_exampleDFA_accept_iff])

/-- `exampleLang` has exactly `5` distinct left quotients (`eq:leftquotient`). -/
theorem card_leftQuotient_exampleLang : Nat.card (LeftQuotient exampleLang) = 5 := by
  have h := Nat.card_congr (dfaIsMinimalEquivToDFA exampleDFA_isMinimal exampleDFA_accepts)
  rw [← h, Nat.card_eq_fintype_card, Fintype.card_fin]

private def exR1 : Language Bool := { u | u = [] }
private def exR2 : Language Bool := { u | u = [] ∨ u = [false] ∨ u = [true] }

private theorem mem_exR1 {u : List Bool} : u ∈ exR1 ↔ u = [] := Iff.rfl
private theorem mem_exR2 {u : List Bool} : u ∈ exR2 ↔ u = [] ∨ u = [false] ∨ u = [true] := Iff.rfl

private theorem notMem_exampleLang_of_length_gt_two {w : List Bool} (h : 2 < w.length) :
    w ∉ exampleLang := by
  rw [mem_exampleLang]
  rintro (rfl | rfl | rfl | rfl) <;> simp at h

/-- `exampleLang` has exactly `4` distinct right quotients (`eq:rightquotient`):
`∅`, `{ε}`, `{ε, a, b}`, `{ε, a, a², ba}`. -/
theorem card_rightQuotient_exampleLang : Nat.card (RightQuotient exampleLang) = 4 := by
  have hr_nil : rightQuotient exampleLang [] = exampleLang := rightQuotient_nil _
  have hr_a : rightQuotient exampleLang [false] = exR2 := by
    ext u
    rw [mem_rightQuotient, mem_exampleLang, mem_exR2]
    cases u with
    | nil => simp
    | cons c us =>
      cases us with
      | nil => cases c <;> simp
      | cons d ws => simp
  have hr_aa : rightQuotient exampleLang [false, false] = exR1 := by
    ext u
    rw [mem_rightQuotient, mem_exR1]
    cases u with
    | nil => simp
    | cons c us =>
      have hlen : 2 < (c :: us ++ [false, false]).length := by simp
      exact iff_of_false (notMem_exampleLang_of_length_gt_two hlen) (by simp)
  have hr_ba : rightQuotient exampleLang [true, false] = exR1 := by
    ext u
    rw [mem_rightQuotient, mem_exR1]
    cases u with
    | nil => simp
    | cons c us =>
      have hlen : 2 < (c :: us ++ [true, false]).length := by simp
      exact iff_of_false (notMem_exampleLang_of_length_gt_two hlen) (by simp)
  have hr_b : rightQuotient exampleLang [true] = ⊥ := by
    ext u
    rw [mem_rightQuotient, mem_exampleLang]
    cases u with
    | nil => simp
    | cons c us =>
      cases us with
      | nil => cases c <;> simp
      | cons d ws => simp
  let f : Fin 4 → RightQuotient exampleLang
    | 0 => ⟨⊥, [true], hr_b⟩
    | 1 => ⟨exR1, [false, false], hr_aa⟩
    | 2 => ⟨exR2, [false], hr_a⟩
    | 3 => ⟨exampleLang, [], hr_nil⟩
  have hf_inj : Function.Injective f := by
    intro i j h
    have hv := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso
    · have := congrArg (fun M : Language Bool ↦ [] ∈ M) hv
      change ([] ∈ (⊥ : Language Bool)) = ([] ∈ exR1) at this
      rw [mem_exR1] at this; simp at this
    · have := congrArg (fun M : Language Bool ↦ [] ∈ M) hv
      change ([] ∈ (⊥ : Language Bool)) = ([] ∈ exR2) at this
      rw [mem_exR2] at this; simp at this
    · have := congrArg (fun M : Language Bool ↦ [] ∈ M) hv
      change ([] ∈ (⊥ : Language Bool)) = ([] ∈ exampleLang) at this; simp at this
    · have := congrArg (fun M : Language Bool ↦ [] ∈ M) hv
      change ([] ∈ exR1) = ([] ∈ (⊥ : Language Bool)) at this
      rw [mem_exR1] at this; simp at this
    · have := congrArg (fun M : Language Bool ↦ [false] ∈ M) hv
      change ([false] ∈ exR1) = ([false] ∈ exR2) at this
      rw [mem_exR1, mem_exR2] at this; simp at this
    · have := congrArg (fun M : Language Bool ↦ [false] ∈ M) hv
      change ([false] ∈ exR1) = ([false] ∈ exampleLang) at this
      rw [mem_exR1] at this; simp at this
    · have := congrArg (fun M : Language Bool ↦ [] ∈ M) hv
      change ([] ∈ exR2) = ([] ∈ (⊥ : Language Bool)) at this
      rw [mem_exR2] at this; simp at this
    · have := congrArg (fun M : Language Bool ↦ [false] ∈ M) hv
      change ([false] ∈ exR2) = ([false] ∈ exR1) at this
      rw [mem_exR1, mem_exR2] at this; simp at this
    · have := congrArg (fun M : Language Bool ↦ [true] ∈ M) hv
      change ([true] ∈ exR2) = ([true] ∈ exampleLang) at this
      rw [mem_exR2] at this; simp at this
    · have := congrArg (fun M : Language Bool ↦ [] ∈ M) hv
      change ([] ∈ exampleLang) = ([] ∈ (⊥ : Language Bool)) at this; simp at this
    · have := congrArg (fun M : Language Bool ↦ [false] ∈ M) hv
      change ([false] ∈ exampleLang) = ([false] ∈ exR1) at this
      rw [mem_exR1] at this; simp at this
    · have := congrArg (fun M : Language Bool ↦ [true] ∈ M) hv
      change ([true] ∈ exampleLang) = ([true] ∈ exR2) at this
      rw [mem_exR2] at this; simp at this
  have hf_surj : Function.Surjective f := by
    rintro ⟨R, v, rfl⟩
    cases v with
    | nil => exact ⟨3, Subtype.ext hr_nil.symm⟩
    | cons c vs =>
      cases vs with
      | nil =>
        cases c with
        | false => exact ⟨2, Subtype.ext hr_a.symm⟩
        | true => exact ⟨0, Subtype.ext hr_b.symm⟩
      | cons d ws =>
        cases ws with
        | nil =>
          cases c with
          | false =>
            cases d with
            | false => exact ⟨1, Subtype.ext hr_aa.symm⟩
            | true =>
              refine ⟨0, Subtype.ext ?_⟩
              change (⊥ : Language Bool) = rightQuotient exampleLang [false, true]
              ext u
              rw [mem_rightQuotient]
              cases u with
              | nil => simp
              | cons e xs =>
                have hlen : 2 < (e :: xs ++ [false, true]).length := by simp
                exact iff_of_false (notMem_bot_language _)
                  (notMem_exampleLang_of_length_gt_two hlen)
          | true =>
            cases d with
            | false => exact ⟨1, Subtype.ext hr_ba.symm⟩
            | true =>
              refine ⟨0, Subtype.ext ?_⟩
              change (⊥ : Language Bool) = rightQuotient exampleLang [true, true]
              ext u
              rw [mem_rightQuotient]
              cases u with
              | nil => simp
              | cons e xs =>
                have hlen : 2 < (e :: xs ++ [true, true]).length := by simp
                exact iff_of_false (notMem_bot_language _)
                  (notMem_exampleLang_of_length_gt_two hlen)
        | cons e zs =>
          refine ⟨0, Subtype.ext ?_⟩
          change (⊥ : Language Bool) = rightQuotient exampleLang (c :: d :: e :: zs)
          ext u
          rw [mem_rightQuotient]
          have hlen : 2 < (u ++ c :: d :: e :: zs).length := by simp; omega
          exact iff_of_false (notMem_bot_language _)
            (notMem_exampleLang_of_length_gt_two hlen)
  have heq := Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
  rw [← heq, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For `exampleLang`, the 5 left quotients are already closed under arbitrary unions, so
`|Latt(L, ∪, L)| = |Latt(L, ∪, R)| = 5` (Figure 1, `fig:L2`). -/
theorem card_unionLattices_exampleLang :
    Nat.card (LeftUnionLattice exampleLang) = 5 ∧
    Nat.card (RightUnionLattice exampleLang) = 5 := by
  classical
  let e : Fin 5 ≃ LeftQuotient exampleLang :=
    dfaIsMinimalEquivToDFA exampleDFA_isMinimal exampleDFA_accepts
  have he_val : ∀ q : Fin 5, (e q).val = exampleDFA.acceptsFrom q :=
    dfaIsMinimalEquivToDFA_val exampleDFA_isMinimal exampleDFA_accepts
  have h0_val : (e 0).val = exampleLang := by rw [he_val]; exact exampleDFA_accepts
  have hle0 : ∀ q : Fin 5, (e q).val ≤ (e 0).val := by
    intro q
    rw [language_le_iff]
    intro w hw
    rw [h0_val, mem_exampleLang]
    rw [he_val] at hw
    fin_cases q
    · have hw' : w ∈ exampleDFA.accepts := hw
      rw [exampleDFA_accepts, mem_exampleLang] at hw'
      exact hw'
    · have hw' : w ∈ exampleDFA.acceptsFrom 1 := hw
      rw [mem_exampleDFA_acceptsFrom_one] at hw'; simp [hw']
    · have hw' : w ∈ exampleDFA.acceptsFrom 2 := hw
      rw [mem_exampleDFA_acceptsFrom_two] at hw'; rcases hw' with rfl | rfl <;> simp
    · have hw' : w ∈ exampleDFA.acceptsFrom 3 := hw
      rw [mem_exampleDFA_acceptsFrom_three] at hw'; simp [hw']
    · have hw' : w ∈ exampleDFA.acceptsFrom 4 := hw
      rw [mem_exampleDFA_acceptsFrom_four] at hw'; exact False.elim hw'
  have h1_le_2 : (e 1).val ≤ (e 2).val := by
    rw [language_le_iff]; intro w hw
    rw [he_val, mem_exampleDFA_acceptsFrom_one] at hw
    rw [he_val, mem_exampleDFA_acceptsFrom_two]; exact Or.inr hw
  have h3_le_2 : (e 3).val ≤ (e 2).val := by
    rw [language_le_iff]; intro w hw
    rw [he_val, mem_exampleDFA_acceptsFrom_three] at hw
    rw [he_val, mem_exampleDFA_acceptsFrom_two]; exact Or.inl hw
  have h4_bot : (e 4).val = ⊥ := by
    ext w; rw [he_val, mem_exampleDFA_acceptsFrom_four]; simp
  have h2_eq : (e 2).val = (e 1).val ⊔ (e 3).val := by
    ext w
    rw [mem_sup_language, he_val, he_val, he_val, mem_exampleDFA_acceptsFrom_two,
      mem_exampleDFA_acceptsFrom_one, mem_exampleDFA_acceptsFrom_three, or_comm]
  have hsurj : Function.Surjective (LeftUnionLattice.ofQuotient (L := exampleLang)) := by
    rintro ⟨X, S, rfl⟩
    by_cases h0 : e 0 ∈ S
    · refine ⟨e 0, LeftUnionLattice.ext ?_⟩
      rw [LeftUnionLattice.ofQuotient_carrier]
      apply le_antisymm
      · exact le_iSup₂ (f := fun K (_ : K ∈ S) ↦ K.val) (e 0) h0
      · refine iSup₂_le fun K _ ↦ ?_
        rcases e.surjective K with ⟨q, rfl⟩
        exact hle0 q
    · by_cases h2 : e 2 ∈ S ∨ (e 1 ∈ S ∧ e 3 ∈ S)
      · refine ⟨e 2, LeftUnionLattice.ext ?_⟩
        rw [LeftUnionLattice.ofQuotient_carrier]
        apply le_antisymm
        · rcases h2 with h2S | ⟨h1S, h3S⟩
          · exact le_iSup₂ (f := fun K (_ : K ∈ S) ↦ K.val) (e 2) h2S
          · rw [h2_eq]
            exact sup_le
              (le_iSup₂ (f := fun K (_ : K ∈ S) ↦ K.val) (e 1) h1S)
              (le_iSup₂ (f := fun K (_ : K ∈ S) ↦ K.val) (e 3) h3S)
        · refine iSup₂_le fun K hKS ↦ ?_
          rcases e.surjective K with ⟨q, rfl⟩
          fin_cases q
          · exact absurd hKS h0
          · exact h1_le_2
          · exact le_rfl
          · exact h3_le_2
          · exact (le_of_eq h4_bot).trans bot_le
      · push Not at h2
        by_cases h1 : e 1 ∈ S
        · have h3 : e 3 ∉ S := h2.2 h1
          refine ⟨e 1, LeftUnionLattice.ext ?_⟩
          rw [LeftUnionLattice.ofQuotient_carrier]
          apply le_antisymm
          · exact le_iSup₂ (f := fun K (_ : K ∈ S) ↦ K.val) (e 1) h1
          · refine iSup₂_le fun K hKS ↦ ?_
            rcases e.surjective K with ⟨q, rfl⟩
            fin_cases q
            · exact absurd hKS h0
            · exact le_rfl
            · exact absurd hKS h2.1
            · exact absurd hKS h3
            · exact (le_of_eq h4_bot).trans bot_le
        · by_cases h3 : e 3 ∈ S
          · refine ⟨e 3, LeftUnionLattice.ext ?_⟩
            rw [LeftUnionLattice.ofQuotient_carrier]
            apply le_antisymm
            · exact le_iSup₂ (f := fun K (_ : K ∈ S) ↦ K.val) (e 3) h3
            · refine iSup₂_le fun K hKS ↦ ?_
              rcases e.surjective K with ⟨q, rfl⟩
              fin_cases q
              · exact absurd hKS h0
              · exact absurd hKS h1
              · exact absurd hKS h2.1
              · exact le_rfl
              · exact (le_of_eq h4_bot).trans bot_le
          · refine ⟨e 4, LeftUnionLattice.ext ?_⟩
            rw [LeftUnionLattice.ofQuotient_carrier, h4_bot]
            apply le_antisymm bot_le
            refine iSup₂_le fun K hKS ↦ ?_
            rcases e.surjective K with ⟨q, rfl⟩
            fin_cases q
            · exact absurd hKS h0
            · exact absurd hKS h1
            · exact absurd hKS h2.1
            · exact absurd hKS h3
            · exact le_of_eq h4_bot
  have hinj : Function.Injective (LeftUnionLattice.ofQuotient (L := exampleLang)) := by
    intro K₁ K₂ h
    have hcar := congrArg LeftUnionLattice.carrier h
    rw [LeftUnionLattice.ofQuotient_carrier, LeftUnionLattice.ofQuotient_carrier] at hcar
    exact Subtype.ext hcar
  have hcard : Nat.card (LeftUnionLattice exampleLang) = 5 := by
    rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩), card_leftQuotient_exampleLang]
  exact ⟨hcard, by rw [← card_leftUnionLattice_eq_right, hcard]⟩

/-- For `exampleLang`, the 6 elements of `Latt(L, ∩, L)` are the 5 left quotients together with
`Σ*`, so `|Latt(L, ∩, L)| = |Latt(L, ∩, R)| = 6` (Figure 2, `fig:L1`). -/
theorem card_interLattices_exampleLang :
    Nat.card (LeftInterLattice exampleLang) = 6 ∧
    Nat.card (RightInterLattice exampleLang) = 6 := by
  classical
  let e : Fin 5 ≃ LeftQuotient exampleLang :=
    dfaIsMinimalEquivToDFA exampleDFA_isMinimal exampleDFA_accepts
  have he_val : ∀ q : Fin 5, (e q).val = exampleDFA.acceptsFrom q :=
    dfaIsMinimalEquivToDFA_val exampleDFA_isMinimal exampleDFA_accepts
  have h0_val : (e 0).val = exampleLang := by rw [he_val]; exact exampleDFA_accepts
  have hle0 : ∀ q : Fin 5, (e q).val ≤ (e 0).val := by
    intro q
    rw [language_le_iff]
    intro w hw
    rw [h0_val, mem_exampleLang]
    rw [he_val] at hw
    fin_cases q
    · have hw' : w ∈ exampleDFA.accepts := hw
      rw [exampleDFA_accepts, mem_exampleLang] at hw'
      exact hw'
    · have hw' : w ∈ exampleDFA.acceptsFrom 1 := hw
      rw [mem_exampleDFA_acceptsFrom_one] at hw'; simp [hw']
    · have hw' : w ∈ exampleDFA.acceptsFrom 2 := hw
      rw [mem_exampleDFA_acceptsFrom_two] at hw'; rcases hw' with rfl | rfl <;> simp
    · have hw' : w ∈ exampleDFA.acceptsFrom 3 := hw
      rw [mem_exampleDFA_acceptsFrom_three] at hw'; simp [hw']
    · have hw' : w ∈ exampleDFA.acceptsFrom 4 := hw
      rw [mem_exampleDFA_acceptsFrom_four] at hw'; exact False.elim hw'
  have h1_le_2 : (e 1).val ≤ (e 2).val := by
    rw [language_le_iff]; intro w hw
    rw [he_val, mem_exampleDFA_acceptsFrom_one] at hw
    rw [he_val, mem_exampleDFA_acceptsFrom_two]; exact Or.inr hw
  have h3_le_2 : (e 3).val ≤ (e 2).val := by
    rw [language_le_iff]; intro w hw
    rw [he_val, mem_exampleDFA_acceptsFrom_three] at hw
    rw [he_val, mem_exampleDFA_acceptsFrom_two]; exact Or.inl hw
  have h4_bot : (e 4).val = ⊥ := by
    ext w; rw [he_val, mem_exampleDFA_acceptsFrom_four]; simp
  have h13_bot : (e 1).val ⊓ (e 3).val = ⊥ := by
    ext w
    rw [Language.mem_inf, he_val, he_val, mem_exampleDFA_acceptsFrom_one,
      mem_exampleDFA_acceptsFrom_three]
    constructor
    · rintro ⟨rfl, h⟩
      simp at h
    · intro h
      exact absurd h (notMem_bot_language w)
  have hne_top : ∀ K : LeftQuotient exampleLang, K.val ≠ ⊤ := by
    intro K htop
    rcases e.surjective K with ⟨q, rfl⟩
    have hmem : [true] ∈ (e q).val := htop.symm ▸ mem_top_language [true]
    have hmem0 : [true] ∈ exampleLang := h0_val ▸ language_le_iff.mp (hle0 q) [true] hmem
    simp at hmem0
  let f : Option (LeftQuotient exampleLang) → LeftInterLattice exampleLang
    | none => ⊤
    | some K => LeftInterLattice.ofQuotient K
  have hf_inj : Function.Injective f := by
    intro x y h
    have hcar := congrArg LeftInterLattice.carrier h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some K =>
        dsimp only [f] at hcar
        rw [LeftInterLattice.top_carrier, LeftInterLattice.ofQuotient_carrier] at hcar
        exact absurd hcar.symm (hne_top K)
    | some K₁ =>
      cases y with
      | none =>
        dsimp only [f] at hcar
        rw [LeftInterLattice.top_carrier, LeftInterLattice.ofQuotient_carrier] at hcar
        exact absurd hcar (hne_top K₁)
      | some K₂ =>
        dsimp only [f] at hcar
        rw [LeftInterLattice.ofQuotient_carrier, LeftInterLattice.ofQuotient_carrier] at hcar
        exact congrArg some (Subtype.ext hcar)
  have hf_surj : Function.Surjective f := by
    rintro ⟨X, S, rfl⟩
    by_cases hS : S = ∅
    · refine ⟨none, LeftInterLattice.ext ?_⟩
      simp [f, hS]
    · by_cases h4 : e 4 ∈ S ∨ (e 1 ∈ S ∧ e 3 ∈ S)
      · refine ⟨some (e 4), LeftInterLattice.ext ?_⟩
        dsimp only [f]
        rw [LeftInterLattice.ofQuotient_carrier, h4_bot]
        apply le_antisymm bot_le
        rcases h4 with h4S | ⟨h1S, h3S⟩
        · exact (iInf₂_le (f := fun K (_ : K ∈ S) ↦ K.val) (e 4) h4S).trans (le_of_eq h4_bot)
        · rw [← h13_bot]
          exact le_inf
            (iInf₂_le (f := fun K (_ : K ∈ S) ↦ K.val) (e 1) h1S)
            (iInf₂_le (f := fun K (_ : K ∈ S) ↦ K.val) (e 3) h3S)
      · push Not at h4
        by_cases h1 : e 1 ∈ S
        · have h3 : e 3 ∉ S := h4.2 h1
          refine ⟨some (e 1), LeftInterLattice.ext ?_⟩
          dsimp only [f]
          rw [LeftInterLattice.ofQuotient_carrier]
          apply le_antisymm
          · refine le_iInf₂ fun K hKS ↦ ?_
            rcases e.surjective K with ⟨q, rfl⟩
            fin_cases q
            · exact hle0 1
            · exact le_rfl
            · exact h1_le_2
            · exact absurd hKS h3
            · exact absurd hKS h4.1
          · exact iInf₂_le (f := fun K (_ : K ∈ S) ↦ K.val) (e 1) h1
        · by_cases h3 : e 3 ∈ S
          · refine ⟨some (e 3), LeftInterLattice.ext ?_⟩
            dsimp only [f]
            rw [LeftInterLattice.ofQuotient_carrier]
            apply le_antisymm
            · refine le_iInf₂ fun K hKS ↦ ?_
              rcases e.surjective K with ⟨q, rfl⟩
              fin_cases q
              · exact hle0 3
              · exact absurd hKS h1
              · exact h3_le_2
              · exact le_rfl
              · exact absurd hKS h4.1
            · exact iInf₂_le (f := fun K (_ : K ∈ S) ↦ K.val) (e 3) h3
          · by_cases h2 : e 2 ∈ S
            · refine ⟨some (e 2), LeftInterLattice.ext ?_⟩
              dsimp only [f]
              rw [LeftInterLattice.ofQuotient_carrier]
              apply le_antisymm
              · refine le_iInf₂ fun K hKS ↦ ?_
                rcases e.surjective K with ⟨q, rfl⟩
                fin_cases q
                · exact hle0 2
                · exact absurd hKS h1
                · exact le_rfl
                · exact absurd hKS h3
                · exact absurd hKS h4.1
              · exact iInf₂_le (f := fun K (_ : K ∈ S) ↦ K.val) (e 2) h2
            · have h0 : e 0 ∈ S := by
                rcases Set.nonempty_iff_ne_empty.mpr hS with ⟨K, hKS⟩
                rcases e.surjective K with ⟨q, rfl⟩
                fin_cases q
                · exact hKS
                · exact absurd hKS h1
                · exact absurd hKS h2
                · exact absurd hKS h3
                · exact absurd hKS h4.1
              refine ⟨some (e 0), LeftInterLattice.ext ?_⟩
              dsimp only [f]
              rw [LeftInterLattice.ofQuotient_carrier]
              apply le_antisymm
              · refine le_iInf₂ fun K hKS ↦ ?_
                rcases e.surjective K with ⟨q, rfl⟩
                fin_cases q
                · exact le_rfl
                · exact absurd hKS h1
                · exact absurd hKS h2
                · exact absurd hKS h3
                · exact absurd hKS h4.1
              · exact iInf₂_le (f := fun K (_ : K ∈ S) ↦ K.val) (e 0) h0
  have hfinQ : Finite (LeftQuotient exampleLang) := finite_leftQuotient exampleLang_isRegular
  have hftQ : Fintype (LeftQuotient exampleLang) := Fintype.ofFinite _
  have hcard : Nat.card (LeftInterLattice exampleLang) = 6 := by
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩),
      Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
      card_leftQuotient_exampleLang]
  exact ⟨hcard, by rw [← card_leftInterLattice_eq_right, hcard]⟩

/-- Concrete non-degenerate witness for Proposition 2 (`thm:Brz`): the átomaton of `exampleLang`
has no empty states and deterministic reverse, so `nfaDeterminize (atomaton exampleLang)` is a
minimal DFA accepting `exampleLang`. -/
theorem exampleAtomaton_brzozowski_witness :
    nfaHasNoEmptyStates (atomaton exampleLang) ∧
    nfaIsDeterministic (atomaton exampleLang).reverse ∧
    dfaIsMinimal (nfaDeterminize (atomaton exampleLang)) ∧
    (nfaDeterminize (atomaton exampleLang)).accepts = exampleLang := by
  have hne : nfaHasNoEmptyStates (atomaton exampleLang) := by
    rw [nfaHasNoEmptyStates_iff]
    intro A
    rw [atomaton_rightLanguage]
    rcases mem_leftAtoms_iff.mp A.prop with ⟨_, _, hbot⟩
    exact language_ne_bot_iff.mp hbot
  have hdet : nfaIsDeterministic (atomaton exampleLang).reverse :=
    atomaton_reverse_isDeterministic exampleLang
  exact ⟨hne, hdet, brzozowski_determinize_isMinimal hne hdet,
    by rw [nfaDeterminize_accepts, atomaton_accepts]⟩

/-! ### Concrete Non-Degenerate Witness for Corollary 15 (`n = 3 > 2`, Complexity `2^3 = 8`) -/

/-- A 3-state minimal DFA over `{false, true}` whose language realizes maximal union and
intersection quotient-lattice complexity `2^3 = 8` (witness for Corollary 15, `cor:cor`). -/
def maxComplexDFA : DFA Bool (Fin 3) where
  step q c :=
    match q.val, c with
    | 0, false => 1
    | 1, false => 2
    | _, false => 0
    | 0, true => 0
    | 1, true => 0
    | _, true => 1
  start := 0
  accept := { q | q = 0 }

/-- The regular language accepted by `maxComplexDFA`. -/
def maxComplexLang : Language Bool :=
  maxComplexDFA.accepts

/-- `maxComplexLang` is regular. -/
theorem maxComplexLang_isRegular : maxComplexLang.IsRegular :=
  Language.isRegular_iff.mpr ⟨Fin 3, inferInstance, maxComplexDFA, rfl⟩

private theorem maxComplexDFA_ne_of_witness {q₁ q₂ : Fin 3} (w : List Bool)
    (h : maxComplexDFA.acceptsFrom q₁ = maxComplexDFA.acceptsFrom q₂)
    (hne : ¬ ((maxComplexDFA.evalFrom q₁ w = 0) ↔ (maxComplexDFA.evalFrom q₂ w = 0))) : False := by
  have hw := congrArg (fun M : Language Bool ↦ w ∈ M) h
  rw [DFA.mem_acceptsFrom, DFA.mem_acceptsFrom] at hw
  exact hne (eq_iff_iff.mp hw)

/-- `maxComplexDFA` is minimal (`n = 3` distinct left quotients). -/
theorem maxComplexDFA_isMinimal : dfaIsMinimal maxComplexDFA := by
  rw [dfaIsMinimal_iff]
  constructor
  · intro q
    fin_cases q
    · exact ⟨[], rfl⟩
    · exact ⟨[false], rfl⟩
    · exact ⟨[false, false], rfl⟩
  · intro q₁ q₂ h
    fin_cases q₁ <;> fin_cases q₂ <;> first | rfl | exfalso
    · exact maxComplexDFA_ne_of_witness [] h (by decide)
    · exact maxComplexDFA_ne_of_witness [] h (by decide)
    · exact maxComplexDFA_ne_of_witness [] h (by decide)
    · exact maxComplexDFA_ne_of_witness [false] h (by decide)
    · exact maxComplexDFA_ne_of_witness [] h (by decide)
    · exact maxComplexDFA_ne_of_witness [false] h (by decide)

/-- `maxComplexLang` has `3` distinct left quotients (`n = 3 > 2`). -/
theorem card_leftQuotient_maxComplexLang : Nat.card (LeftQuotient maxComplexLang) = 3 := by
  have h := Nat.card_congr
    (dfaIsMinimalEquivToDFA (L := maxComplexLang) maxComplexDFA_isMinimal rfl)
  rw [← h, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Concrete non-degenerate `n = 3 > 2` witness for Propositions 13, 14 and Corollary 15
(`cor:cor`): `maxComplexLang` has `3` left quotients, all `6 = 2 * 3` extremal left atomic
intersections are distinct left atoms, and `|Latt(L, ∪, L)| = |Latt(L, ∩, L)| = 8`. -/
theorem maxComplexLang_witness :
    2 < Nat.card (LeftQuotient maxComplexLang) ∧
    Nat.card (LeftUnionLattice maxComplexLang) = 8 ∧
    Nat.card (LeftInterLattice maxComplexLang) = 8 ∧
    Nat.card (extremalAtomicInters maxComplexLang) = 6 := by
  let e : Fin 3 ≃ LeftQuotient maxComplexLang :=
    dfaIsMinimalEquivToDFA (L := maxComplexLang) maxComplexDFA_isMinimal rfl
  have he_val : ∀ q : Fin 3, (e q).val = maxComplexDFA.acceptsFrom q :=
    dfaIsMinimalEquivToDFA_val (L := maxComplexLang) maxComplexDFA_isMinimal rfl
  have hnonempty : ∀ K : LeftQuotient maxComplexLang,
      leftAtomicInter maxComplexLang {K} ≠ ⊥ ∧ leftAtomicInter maxComplexLang ({K}ᶜ) ≠ ⊥ := by
    intro K
    rcases e.surjective K with ⟨q, rfl⟩
    have hmem_iff : ∀ (w : List Bool) (p : Fin 3),
        w ∈ (e p).val ↔ maxComplexDFA.evalFrom p w = 0 := by
      intro w p
      rw [he_val, DFA.mem_acceptsFrom]
      rfl
    have hsingle : ∀ (w : List Bool) (q₀ : Fin 3),
        (∀ p : Fin 3, maxComplexDFA.evalFrom p w = 0 ↔ p = q₀) →
        leftAtomicInter maxComplexLang {e q₀} ≠ ⊥ := by
      intro w q₀ hw
      rw [language_ne_bot_iff]
      refine ⟨w, ?_⟩
      rw [mem_leftAtomicInter]
      intro J
      rcases e.surjective J with ⟨p, rfl⟩
      rw [hmem_iff, hw p, Set.mem_singleton_iff, e.injective.eq_iff]
    have hcosingle : ∀ (w : List Bool) (q₀ : Fin 3),
        (∀ p : Fin 3, maxComplexDFA.evalFrom p w = 0 ↔ p ≠ q₀) →
        leftAtomicInter maxComplexLang ({e q₀}ᶜ) ≠ ⊥ := by
      intro w q₀ hw
      rw [language_ne_bot_iff]
      refine ⟨w, ?_⟩
      rw [mem_leftAtomicInter]
      intro J
      rcases e.surjective J with ⟨p, rfl⟩
      rw [hmem_iff, hw p, Set.mem_compl_iff, Set.mem_singleton_iff, e.injective.eq_iff]
    fin_cases q
    · refine ⟨hsingle [] 0 ?_, hcosingle [false, false, true] 0 ?_⟩
      · intro p; fin_cases p <;> decide
      · intro p; fin_cases p <;> decide
    · refine ⟨hsingle [false, false] 1 ?_, hcosingle [false, true] 1 ?_⟩
      · intro p; fin_cases p <;> decide
      · intro p; fin_cases p <;> decide
    · refine ⟨hsingle [false] 2 ?_, hcosingle [true] 2 ?_⟩
      · intro p; fin_cases p <;> decide
      · intro p; fin_cases p <;> decide
  have hn3 : Nat.card (LeftQuotient maxComplexLang) = 3 := card_leftQuotient_maxComplexLang
  have hgt : 2 < Nat.card (LeftQuotient maxComplexLang) := by rw [hn3]; decide
  have hmax := (maximal_complexity_iff_extremal_atoms maxComplexLang_isRegular).mpr hnonempty
  have hext := (card_extremalAtomicInters_eq_two_mul maxComplexLang_isRegular hgt hnonempty).2
  rw [hn3] at hmax hext
  exact ⟨hgt, hmax.1, hmax.2, hext⟩

end Papers.arxiv_2306_02491

end
