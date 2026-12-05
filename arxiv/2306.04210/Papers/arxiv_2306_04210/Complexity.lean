module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Boigelot, Pascal Fontaine, Baptiste
   Vergain, "First-Order Quantification over Automata", arXiv:2306.04210,
   https://arxiv.org/abs/2306.04210. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04210.Automata
public import Papers.arxiv_2306_04210.Logic
import Cslib.Foundations.Semantics.LTS.Execution
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Exponential State-Space Lower Bound (Section 4.7, Theorem 3)

This module formalizes Section 4.7 (`main.tex:1121-1196`) of Boigelot, Fontaine, and Vergain
(`arXiv:2306.04210`), proving Theorem 3 (`main.tex:1130-1135`):

* There exists a family of formulas `shiftFormula n` (`∃ x₂, x₂ = x₁ + n ∧ (X₁(x₁) ↔ X₁(x₂))`) in
  `(ℕ, succ)` and Büchi automata `shiftAutomaton n` (Figure 5, `main.tex:1146-1188`) recognizing
  `L_{φ_n}` with exactly `2 * n + 2` states (`O(n)` size).
* Every finite-state Büchi automaton (even nondeterministic and with `ε`-transitions) recognizing
  `L_{∀ x₁ φ_n}` has at least `2 ^ n` states.
-/

public section

namespace Papers.arxiv_2306_04210

open Cslib Cslib.Automata Cslib.ωSequence Filter Set
open scoped Cslib.LTS

section ShiftFormulas

/-- Renaming first-order free variables of a formula along `g : Fin k → Fin k'`. -/
def Formula.renameFO {ι : Type*} {arity : ι → ℕ} {k k' l : ℕ}
    (g : Fin k → Fin k') : Formula arity k l → Formula arity k' l
  | .top => .top
  | .bot => .bot
  | .eqFO i j => .eqFO (g i) (g j)
  | .eqSO i j => .eqSO i j
  | .memSO i j => .memSO i (g j)
  | .rel r args => .rel r (g ∘ args)
  | .and φ₁ φ₂ => .and (φ₁.renameFO g) (φ₂.renameFO g)
  | .or φ₁ φ₂ => .or (φ₁.renameFO g) (φ₂.renameFO g)
  | .not φ => .not (φ.renameFO g)
  | .existsFO i φ => .existsFO 0 (φ.renameFO (Fin.succAboveCases i 0 (fun j ↦ (g j).succ)))
  | .forallFO i φ => .forallFO 0 (φ.renameFO (Fin.succAboveCases i 0 (fun j ↦ (g j).succ)))

/-- Semantic substitution lemma for `Formula.renameFO`. -/
theorem Formula.satisfies_renameFO {ι : Type*} (S : RelStructure ι) {k k' l : ℕ}
    (g : Fin k → Fin k') (φ : Formula S.arity k l) (I' : Interp k' l) :
    (φ.renameFO g).Satisfies S I' ↔ φ.Satisfies S ⟨fun j ↦ I'.fo (g j), I'.so⟩ := by
  induction φ generalizing k' with
  | top | bot | eqFO _ _ | eqSO _ _ | memSO _ _ | rel _ _ =>
    simp [renameFO]
  | and _ _ ih₁ ih₂ =>
    rw [renameFO, Formula.satisfies_and, Formula.satisfies_and]
    exact and_congr (ih₁ g I') (ih₂ g I')
  | or _ _ ih₁ ih₂ =>
    rw [renameFO, Formula.satisfies_or, Formula.satisfies_or]
    exact or_congr (ih₁ g I') (ih₂ g I')
  | not _ ih =>
    rw [renameFO, Formula.satisfies_not, Formula.satisfies_not]
    exact not_congr (ih g I')
  | existsFO i φ ih =>
    rw [renameFO, Formula.satisfies_existsFO, Formula.satisfies_existsFO]
    refine exists_congr fun n ↦ ?_
    rw [ih _ (I'.insertFO 0 n)]
    have hEq : (⟨fun j ↦ (I'.insertFO 0 n).fo (Fin.succAboveCases i 0 (fun j ↦ (g j).succ) j),
        (I'.insertFO 0 n).so⟩ : Interp _ _) =
        (⟨fun j ↦ I'.fo (g j), I'.so⟩ : Interp _ _).insertFO i n := by
      ext j
      · refine Fin.succAboveCases i ?_ ?_ j
        · simp
        · intro j'
          dsimp only
          have hsc : i.succAboveCases (0 : Fin _) (fun j ↦ (g j).succ) (i.succAbove j') =
              (g j').succ := by simp
          rw [hsc, Interp.insertFO_fo_succAbove, ← Fin.succAbove_zero, Interp.insertFO_fo_succAbove]
      · simp
    rw [hEq]
  | forallFO i φ ih =>
    rw [renameFO, Formula.satisfies_forallFO, Formula.satisfies_forallFO]
    refine forall_congr' fun n ↦ ?_
    rw [ih _ (I'.insertFO 0 n)]
    have hEq : (⟨fun j ↦ (I'.insertFO 0 n).fo (Fin.succAboveCases i 0 (fun j ↦ (g j).succ) j),
        (I'.insertFO 0 n).so⟩ : Interp _ _) =
        (⟨fun j ↦ I'.fo (g j), I'.so⟩ : Interp _ _).insertFO i n := by
      ext j
      · refine Fin.succAboveCases i ?_ ?_ j
        · simp
        · intro j'
          dsimp only
          have hsc : i.succAboveCases (0 : Fin _) (fun j ↦ (g j).succ) (i.succAbove j') =
              (g j').succ := by simp
          rw [hsc, Interp.insertFO_fo_succAbove, ← Fin.succAbove_zero, Interp.insertFO_fo_succAbove]
      · simp
    rw [hEq]

/-- First-order formula in `(ℕ, succ)` expressing `x₁ = x₀ + n` (`main.tex:1141`). -/
def eqAddFormula : (n : ℕ) → Formula succStructure.arity 2 1
  | 0 => .eqFO 1 0
  | n + 1 =>
    .existsFO 2 (.and (.rel () ![0, 2])
      ((eqAddFormula n).renameFO ![2, 1]))

/-- Semantics of `eqAddFormula n`: `I ⊨ eqAddFormula n ↔ I.fo 1 = I.fo 0 + n`. -/
theorem satisfies_eqAddFormula (n : ℕ) (I : Interp 2 1) :
    (eqAddFormula n).Satisfies succStructure I ↔ I.fo 1 = I.fo 0 + n := by
  induction n generalizing I with
  | zero =>
    simp [eqAddFormula]
  | succ n ih =>
    have h20 : ∀ (J : Interp 2 1) (m : ℕ), (J.insertFO 2 m).fo 0 = J.fo 0 := fun J m ↦ by
      have : (0 : Fin 3) = (2 : Fin 3).succAbove 0 := rfl
      rw [this, Interp.insertFO_fo_succAbove]
    have h21 : ∀ (J : Interp 2 1) (m : ℕ), (J.insertFO 2 m).fo 1 = J.fo 1 := fun J m ↦ by
      have : (1 : Fin 3) = (2 : Fin 3).succAbove 1 := rfl
      rw [this, Interp.insertFO_fo_succAbove]
    simp only [eqAddFormula, Formula.satisfies_existsFO, Formula.satisfies_and,
      Formula.satisfies_renameFO]
    constructor
    · rintro ⟨m, hsucc, hrest⟩
      have hm : m = I.fo 0 + 1 := by
        simpa [satisfies_succStructure_rel, h20] using hsucc
      have h1 : I.fo 1 = m + n := by
        have := (ih ⟨fun j ↦ (I.insertFO 2 m).fo (![2, 1] j), (I.insertFO 2 m).so⟩).mp hrest
        simpa [h21] using this
      omega
    · intro h
      refine ⟨I.fo 0 + 1, ?_, ?_⟩
      · simp [satisfies_succStructure_rel, h20]
      · rw [ih]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Interp.insertFO_fo_same, h21]
        omega

/-- Formula `φ_n(x₁, X₁) ≡ ∃ x₂ (x₂ = x₁ + n ∧ (X₁(x₁) ↔ X₁(x₂)))` (`main.tex:1187-1188`). -/
def shiftFormula (n : ℕ) : Formula succStructure.arity 1 1 :=
  .existsFO 1 (.and (eqAddFormula n)
    (.or (.and (.memSO 0 0) (.memSO 0 1))
      (.and (.not (.memSO 0 0)) (.not (.memSO 0 1)))))

/-- Semantics of `shiftFormula n`. -/
theorem satisfies_shiftFormula (n : ℕ) (I : Interp 1 1) :
    (shiftFormula n).Satisfies succStructure I ↔ (I.fo 0 ∈ I.so 0 ↔ I.fo 0 + n ∈ I.so 0) := by
  have h10 : ∀ (J : Interp 1 1) (m : ℕ), (J.insertFO 1 m).fo 0 = J.fo 0 := fun J m ↦ by
    have : (0 : Fin 2) = (1 : Fin 2).succAbove 0 := rfl
    rw [this, Interp.insertFO_fo_succAbove]
  simp only [shiftFormula, Formula.satisfies_existsFO, Formula.satisfies_and, Formula.satisfies_or,
    Formula.satisfies_not, Formula.satisfies_memSO, satisfies_eqAddFormula,
    Interp.insertFO_fo_same, h10, Interp.insertFO_so]
  constructor
  · rintro ⟨m, rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
  · intro hiff
    refine ⟨I.fo 0 + n, rfl, ?_⟩
    by_cases hmem : I.fo 0 ∈ I.so 0
    · exact Or.inl ⟨hmem, hiff.mp hmem⟩
    · exact Or.inr ⟨hmem, fun h ↦ hmem (hiff.mpr h)⟩

/-- Semantics of `∀ x₁ φ_n(x₁, X₁)`: `X₁` is periodic with period `n` (`main.tex:1189-1193`). -/
theorem satisfies_forall_shiftFormula (n : ℕ) (I : Interp 0 1) :
    (Formula.forallFO 0 (shiftFormula n)).Satisfies succStructure I ↔
      ∀ m : ℕ, (m ∈ I.so 0 ↔ m + n ∈ I.so 0) := by
  simp only [Formula.satisfies_forallFO, satisfies_shiftFormula, Interp.insertFO_fo_same,
    Interp.insertFO_so]

/-- Exact characterization of `L_{∀ x₁ φ_n}` as `n`-periodic words over `TapeSymbol 0 1`. -/
theorem mem_modelLang_forall_shiftFormula_iff (n : ℕ) (w : ωSequence (TapeSymbol 0 1)) :
    w ∈ modelLang succStructure (.forallFO 0 (shiftFormula n)) ↔
      ∀ m : ℕ, (w m).2 0 = (w (m + n)).2 0 := by
  rw [mem_modelLang_iff]
  constructor
  · rintro ⟨I, hsat, rfl⟩ m
    have hper := (satisfies_forall_shiftFormula n I).mp hsat m
    have h1 := encodeInterp_so_eq_true_iff I m 0
    have h2 := encodeInterp_so_eq_true_iff I (m + n) 0
    cases hm : (encodeInterp I m).2 0 <;> cases hmn : (encodeInterp I (m + n)).2 0
    · rfl
    · exact absurd (h1.mpr (hper.mpr (h2.mp hmn))) (by simp [hm])
    · exact absurd (h2.mpr (hper.mp (h1.mp hm))) (by simp [hmn])
    · rfl
  · intro hper
    have hvalid : IsValidEncoding w := isValidEncoding_iff.mpr fun i ↦ Fin.elim0 i
    refine ⟨decodeInterp w hvalid, ?_, encodeInterp_decodeInterp hvalid⟩
    rw [satisfies_forall_shiftFormula]
    intro m
    simp only [mem_decodeInterp_so_iff, hper m]

end ShiftFormulas

section ShiftAutomaton

/-- States of the linear-size Büchi automaton `A^{(n)}` from Figure 5 (`main.tex:1146-1188`):
`init` (`q_0`), `mid b j` (`q_{j+1, b}` for `b ∈ {0, 1}` and `0 ≤ j < n`), and `acc` (`q_F`). -/
inductive ShiftState (n : ℕ) : Type where
  /-- Initial waiting state `q_0`. -/
  | init : ShiftState n
  /-- Counting state `q_{j+1, b}` remembering bit `b = X₁(x₁)` after `j + 1` steps. -/
  | mid (b : Bool) (j : Fin n) : ShiftState n
  /-- Accepting sink state `q_F`. -/
  | acc : ShiftState n
deriving DecidableEq

/-- `ShiftState n` has finite cardinality `2 * n + 2`. -/
instance instFintypeShiftState (n : ℕ) : Fintype (ShiftState n) :=
  Fintype.ofEquiv (Unit ⊕ (Bool × Fin n) ⊕ Unit)
    { toFun := fun
        | .inl () => .init
        | .inr (.inl (b, j)) => .mid b j
        | .inr (.inr ()) => .acc
      invFun := fun
        | .init => .inl ()
        | .mid b j => .inr (.inl (b, j))
        | .acc => .inr (.inr ())
      left_inv := fun
        | .inl () => rfl
        | .inr (.inl (_, _)) => rfl
        | .inr (.inr ()) => rfl
      right_inv := fun
        | .init => rfl
        | .mid _ _ => rfl
        | .acc => rfl }

/-- Exact state count of `ShiftState n`: `|Q(A^{(n)})| = 2 * n + 2 = O(n)`
(`main.tex:1133, 1186`). -/
theorem card_shiftState (n : ℕ) : Fintype.card (ShiftState n) = 2 * n + 2 := by
  have h : Fintype.card (ShiftState n) = Fintype.card (Unit ⊕ (Bool × Fin n) ⊕ Unit) :=
    Fintype.card_congr
      { toFun := fun
          | .init => .inl ()
          | .mid b j => .inr (.inl (b, j))
          | .acc => .inr (.inr ())
        invFun := fun
          | .inl () => .init
          | .inr (.inl (b, j)) => .mid b j
          | .inr (.inr ()) => .acc
        left_inv := fun
          | .init => rfl
          | .mid _ _ => rfl
          | .acc => rfl
        right_inv := fun
          | .inl () => rfl
          | .inr (.inl (_, _)) => rfl
          | .inr (.inr ()) => rfl }
  rw [h]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin]
  omega

/-- The linear-size `ε`-free Büchi automaton `A^{(n)}` (`main.tex:1146-1188`) recognizing
`L_{φ_n}` for `φ_n(x₁, X₁) ≡ ∃ x₂ (x₂ = x₁ + n ∧ (X₁(x₁) ↔ X₁(x₂)))`. -/
def shiftAutomaton (n : ℕ) : εBuchi (ShiftState n) (TapeSymbol 1 1) where
  Tr s μ t :=
    match μ with
    | none => False
    | some a =>
      match s, t with
      | .init, .init => a.1 0 = false
      | .init, .acc => n = 0 ∧ a.1 0 = true
      | .init, .mid b j => j.1 = 0 ∧ a.1 0 = true ∧ a.2 0 = b
      | .mid b j, .mid b' j' => b' = b ∧ j'.1 = j.1 + 1 ∧ a.1 0 = false
      | .mid b j, .acc => j.1 + 1 = n ∧ a.1 0 = false ∧ a.2 0 = b
      | .acc, .acc => a.1 0 = false
      | _, _ => False
  start := {.init}
  accept := {.acc}

/-- `shiftAutomaton n` recognizes exactly `modelLang succStructure (shiftFormula n)`
(`main.tex:1185-1188`). -/
theorem shiftAutomaton_language_eq (n : ℕ) :
    (shiftAutomaton n).language = modelLang succStructure (shiftFormula n) := by
  apply ωLanguage.mem_ext
  intro w
  rw [εBuchi.mem_language_iff, mem_modelLang_iff]
  constructor
  · rintro ⟨ss, μs, h0, ⟨_, htrans, hreads⟩, hacc⟩
    have hμs : μs = w.map some := by
      have hall : ∀ m, (μs m).isSome := fun m ↦ by
        have hstep := htrans m
        cases hm : μs m with
        | none => simp [shiftAutomaton, hm] at hstep
        | some _ => simp
      rcases hreads with ⟨idx, hmono, hval, hrange⟩
      have hidx_id : idx = id := by
        apply strictMono_range_eq hmono strictMono_id
        ext m; simp [hrange m (hall m)]
      subst hidx_id
      apply ωSequence.ext
      intro m
      exact hval m
    subst hμs
    have hss0 : ss 0 = .init := h0
    -- Once at `.acc`, `ss` stays at `.acc` and reads `a.1 0 = false`
    have hacc_stays : ∀ m, ss m = .acc → ∀ r ≥ m, ss r = .acc ∧ (w r).1 0 = false := by
      intro m hm r hr
      induction r, hr using Nat.le_induction with
      | base =>
        have hstep := htrans m
        rw [hm] at hstep
        cases hnext : ss (m + 1) with
        | init | mid _ _ => simp [shiftAutomaton, hnext] at hstep
        | acc => rw [hnext] at hstep; exact ⟨hm, hstep⟩
      | succ r hmr ih =>
        have hstep := htrans r
        rw [ih.1] at hstep
        cases hnext : ss (r + 1) with
        | init | mid _ _ => simp [shiftAutomaton, hnext] at hstep
        | acc =>
          have hstep' := htrans (r + 1)
          rw [hnext] at hstep'
          cases hnext2 : ss (r + 2) with
          | init | mid _ _ => simp [shiftAutomaton, hnext2] at hstep'
          | acc => rw [hnext2] at hstep'; exact ⟨rfl, hstep'⟩
    -- Find first step where `ss` leaves `.init`
    obtain ⟨m_acc, hm_acc⟩ := Frequently.exists hacc
    have hex_leave : ∃ m, ss m ≠ .init := ⟨m_acc, by
      rw [hm_acc]
      intro h
      cases h⟩
    classical
    let t := Nat.find hex_leave
    have ht_ne : ss t ≠ .init := Nat.find_spec hex_leave
    have ht_pos : 0 < t := by
      by_contra h
      have ht0 : t = 0 := by omega
      rw [ht0, hss0] at ht_ne
      exact ht_ne rfl
    let x := t - 1
    have hx_init : ∀ m ≤ x, ss m = .init := fun m hm ↦ by
      by_contra hne
      exact Nat.find_min hex_leave (show m < t by omega) hne
    have hbefore_zero : ∀ m < x, (w m).1 0 = false := fun m hm ↦ by
      have hstep := htrans m
      rw [hx_init m (by omega), hx_init (m + 1) (by omega)] at hstep
      exact hstep
    have hstep_x := htrans x
    rw [hx_init x le_rfl, show x + 1 = t by omega] at hstep_x
    cases hst : ss t with
    | init => exact absurd hst ht_ne
    | acc =>
      rw [hst] at hstep_x
      rcases hstep_x with ⟨hn0, hx_bit⟩
      subst hn0
      have hvalid : IsValidEncoding w := by
        rw [isValidEncoding_iff]
        intro i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        refine ⟨x, hx_bit, fun m hm ↦ ?_⟩
        dsimp only at hm
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [hbefore_zero m hlt] at hm; simp at hm
        · have hfl := (hacc_stays t hst m (by omega)).2
          rw [hm] at hfl; simp at hfl
      refine ⟨decodeInterp w hvalid, ?_, encodeInterp_decodeInterp hvalid⟩
      rw [satisfies_shiftFormula]
      simp
    | mid b j₀ =>
      rw [hst] at hstep_x
      rcases hstep_x with ⟨hj0_val, hx_bit, hx_so⟩
      -- Trace `mid b 0 → mid b 1 → ... → mid b (n - 1) → acc`
      have hmid_trace : ∀ d (hd : d < n),
          ss (x + 1 + d) = .mid b ⟨d, hd⟩ ∧
          (∀ r, x < r → r < x + 1 + d → (w r).1 0 = false) := by
        intro d
        induction d with
        | zero =>
          intro hd
          have hj0_eq : j₀ = ⟨0, hd⟩ := Fin.ext hj0_val
          refine ⟨by rw [Nat.add_zero, show x + 1 = t by omega, hst, hj0_eq],
            fun r h1 h2 ↦ by omega⟩
        | succ d ih =>
          intro hd
          obtain ⟨hprev_st, hprev_zero⟩ := ih (by omega)
          have hstep := htrans (x + 1 + d)
          rw [hprev_st] at hstep
          cases hnext : ss (x + 1 + d + 1) with
          | init => rw [hnext] at hstep; exact False.elim hstep
          | acc =>
            rw [hnext] at hstep
            rcases hstep with ⟨heq, _, _⟩
            dsimp only at heq
            omega
          | mid b' j' =>
            rw [hnext] at hstep
            rcases hstep with ⟨rfl, hj'_eq, hbit0⟩
            dsimp only at hj'_eq
            have hj'_fin : j' = ⟨d + 1, hd⟩ := Fin.ext hj'_eq
            refine ⟨by rw [hj'_fin], fun r h1 h2 ↦ ?_⟩
            by_cases hr : r < x + 1 + d
            · exact hprev_zero r h1 hr
            · have hreq : r = x + 1 + d := by omega
              subst hreq
              exact hbit0
      have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le j₀.1) j₀.2
      obtain ⟨hlast_st, hmid_zero⟩ := hmid_trace (n - 1) (by omega)
      have hstep_end := htrans (x + 1 + (n - 1))
      rw [hlast_st] at hstep_end
      have hxn : x + 1 + (n - 1) = x + n := by omega
      rw [hxn] at hstep_end
      cases hnext : ss (x + n + 1) with
      | init => rw [hnext] at hstep_end; exact False.elim hstep_end
      | mid b' j' =>
        rw [hnext] at hstep_end
        rcases hstep_end with ⟨_, hj'_eq, _⟩
        dsimp only at hj'_eq
        have := j'.2
        omega
      | acc =>
        rw [hnext] at hstep_end
        rcases hstep_end with ⟨_, hxn_bit0, hxn_so⟩
        have hvalid : IsValidEncoding w := by
          rw [isValidEncoding_iff]
          intro i
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          refine ⟨x, hx_bit, fun m hm ↦ ?_⟩
          dsimp only at hm
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [hbefore_zero m hlt] at hm; simp at hm
          · by_cases hmid : m < x + n
            · rw [hmid_zero m hgt (by omega)] at hm; simp at hm
            · by_cases hmeq : m = x + n
              · subst hmeq; rw [hxn_bit0] at hm; simp at hm
              · have hfl := (hacc_stays (x + n + 1) hnext m (by omega)).2
                rw [hm] at hfl; simp at hfl
        refine ⟨decodeInterp w hvalid, ?_, encodeInterp_decodeInterp hvalid⟩
        rw [satisfies_shiftFormula]
        have hx_eq : (decodeInterp w hvalid).fo 0 = x :=
          (decodeInterp_fo_eq_iff hvalid 0 x).mpr hx_bit
        simp only [mem_decodeInterp_so_iff, hx_eq, hx_so, hxn_so]
  · rintro ⟨I, hsat, rfl⟩
    have hiff := (satisfies_shiftFormula n I).mp hsat
    let x := I.fo 0
    let b : Bool := (encodeInterp I x).2 0
    have hxn_b : (encodeInterp I (x + n)).2 0 = b := by
      have h1 := encodeInterp_so_eq_true_iff I x 0
      have h2 := encodeInterp_so_eq_true_iff I (x + n) 0
      cases hb : (encodeInterp I x).2 0 <;> cases hbn : (encodeInterp I (x + n)).2 0
      · exact hb.symm
      · exact absurd (h1.mpr (hiff.mpr (h2.mp hbn))) (by simp [hb])
      · exact absurd (h2.mpr (hiff.mp (h1.mp hb))) (by simp [hbn])
      · exact hb.symm
    let ss : ωSequence (ShiftState n) := ωSequence.mk fun m ↦
      if h1 : m ≤ x then .init
      else if h2 : m ≤ x + n then .mid b ⟨m - (x + 1), by omega⟩
      else .acc
    refine ⟨ss, (encodeInterp I).map some, ?_, ⟨rfl, fun m ↦ ?_, readsWord_map_some _⟩, ?_⟩
    · change ss 0 = .init
      simp only [ss, get_fun]
      split_ifs <;> first | rfl | omega
    · change (shiftAutomaton n).Tr (ss m) (some (encodeInterp I m)) (ss (m + 1))
      by_cases h1 : m < x
      · have hs1 : ss m = .init := by simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
        have hs2 : ss (m + 1) = .init := by
          simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
        rw [hs1, hs2]
        simp [shiftAutomaton]; omega
      · by_cases h2 : m = x
        · subst h2
          have hs1 : ss x = .init := by simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
          cases n with
          | zero =>
            have hs2 : ss (x + 1) = .acc := by
              simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
            rw [hs1, hs2]
            simp [shiftAutomaton, x]
          | succ n' =>
            have hs2 : ss (x + 1) = .mid b ⟨0, by omega⟩ := by
              simp only [ss, get_fun]
              split_ifs with ha hb
              · omega
              · congr 1; apply Fin.ext; simp
              · omega
            rw [hs1, hs2]
            simp [shiftAutomaton, x, b]
        · by_cases h3 : m < x + n
          · have hs1 : ss m = .mid b ⟨m - (x + 1), by omega⟩ := by
              simp only [ss, get_fun]
              split_ifs with ha hb
              · omega
              · rfl
              · omega
            have hs2 : ss (m + 1) = .mid b ⟨m + 1 - (x + 1), by omega⟩ := by
              simp only [ss, get_fun]
              split_ifs with ha hb
              · omega
              · rfl
              · omega
            rw [hs1, hs2]
            refine ⟨rfl, by simp; omega, ?_⟩
            simp; omega
          · by_cases h4 : m = x + n
            · subst h4
              have hn_pos : 0 < n := by omega
              have hs1 : ss (x + n) = .mid b ⟨n - 1, by omega⟩ := by
                simp only [ss, get_fun]
                split_ifs with ha hb
                · omega
                · congr 1; apply Fin.ext; simp; omega
                · omega
              have hs2 : ss (x + n + 1) = .acc := by
                simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
              rw [hs1, hs2]
              refine ⟨by simp; omega, ?_, hxn_b⟩
              simp; omega
            · have hs1 : ss m = .acc := by
                simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
              have hs2 : ss (m + 1) = .acc := by
                simp only [ss, get_fun]; split_ifs <;> first | rfl | omega
              rw [hs1, hs2]
              simp [shiftAutomaton]; omega
    · rw [frequently_atTop]
      intro m
      refine ⟨max m (x + n + 1), le_max_left _ _, ?_⟩
      change ss (max m (x + n + 1)) = .acc
      simp only [ss, get_fun]
      split_ifs <;> first | rfl | omega

end ShiftAutomaton

section ExponentialLowerBound

/-- Theorem 3 (`main.tex:1130-1135`): For every `n : ℕ`, any finite-state Büchi `ε`-automaton
recognizing `L_{∀ x₁ φ_n}` has at least `2 ^ n` states. -/
theorem card_states_ge_two_pow_of_shiftFormula {Q : Type*} [Finite Q] (n : ℕ)
    (B : εBuchi Q (TapeSymbol 0 1))
    (hB : B.language = modelLang succStructure (.forallFO 0 (shiftFormula n))) :
    2 ^ n ≤ Nat.card Q := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  cases n with
  | zero =>
    -- The language `L_{∀ x₁ φ_0}` is nonempty (e.g. constant `false`), so `Q` is nonempty
    let w0 : ωSequence (TapeSymbol 0 1) := ωSequence.const (Fin.elim0, fun _ ↦ false)
    have hw0 : w0 ∈ B.language := by
      rw [hB, mem_modelLang_forall_shiftFormula_iff]
      intro m; rfl
    obtain ⟨ss, _, _⟩ := (B.mem_language_iff w0).mp hw0
    have : Nonempty Q := ⟨ss 0⟩
    have hpos : 0 < Nat.card Q := Nat.card_pos
    exact Nat.succ_le_of_lt hpos
  | succ n' =>
    let n := n' + 1
    have hn_pos : 0 < n := Nat.succ_pos n'
    -- For each `u : Fin n → Bool`, form the `n`-periodic word `w_u = (List.ofFn u)^ω`
    let toSym (b : Bool) : TapeSymbol 0 1 := (Fin.elim0, fun _ ↦ b)
    let wordOf (u : Fin n → Bool) : ωSequence (TapeSymbol 0 1) :=
      omegaRepeat (List.ofFn (fun j : Fin n ↦ toSym (u j))) (by
        intro h
        have := congrArg List.length h
        simp at this)
    have hmem_B : ∀ u : Fin n → Bool, wordOf u ∈ B.language := by
      intro u
      rw [hB, mem_modelLang_forall_shiftFormula_iff]
      intro m
      simp [wordOf, toSym, Nat.add_mod_right]
    -- Choose an accepting run `(ss_u, μs_u)` for each `u` and pick the state right after reading
    -- the first `n` non-`ε` symbols (`idx n`)
    have hsplit_u : ∀ u : Fin n → Bool, ∃ q : Q,
        (∃ q₀ ∈ B.start, (List.ofFn fun j : Fin n ↦ toSym (u j)) ∈ B.pairLang q₀ q) ∧
        wordOf u ∈ B.languageFrom q := by
      intro u
      obtain ⟨ss, μs, h0, ⟨_, htrans, ⟨idx, hmono, hval, hrange⟩⟩, hacc⟩ :=
        (B.mem_language_iff (wordOf u)).mp (hmem_B u)
      have hreads : ReadsWord μs (wordOf u) := ⟨idx, hmono, hval, hrange⟩
      -- Look at step `k = idx n`: the prefix `μs.take (idx n)` reduces to `(wordOf u).take n`
      let k := idx n
      have hdrop := hreads.drop_at k
      have htake_len : (μs.take k).reduceOption.length = n := by
        have hcount : ∀ l : List (Option (TapeSymbol 0 1)),
            l.reduceOption.length =
              (Finset.univ.filter fun j : Fin l.length ↦ (l[j]).isSome).card := by
          intro l
          induction l with
          | nil => simp [List.reduceOption]
          | cons μ l ih =>
            cases μ with
            | none =>
              rw [show (none :: l).reduceOption = l.reduceOption from rfl, ih]
              refine Finset.card_bij (fun j _ ↦ ⟨j.1 + 1, by simp⟩) ?_ ?_ ?_
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                simpa using hj
              · intro j₁ _ j₂ _ h
                exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                cases jv : j.1 with
                | zero => simp [jv] at hj
                | succ m =>
                  refine ⟨⟨m, by have := j.2; simp at this; omega⟩, ?_, Fin.ext (by simp [jv])⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  simpa [jv] using hj
            | some a =>
              rw [show (some a :: l).reduceOption = a :: l.reduceOption from rfl,
                List.length_cons, ih]
              have h0mem : (⟨0, by simp⟩ : Fin (some a :: l).length) ∈
                  Finset.univ.filter (fun j : Fin (some a :: l).length ↦
                    ((some a :: l)[j]).isSome) := by simp
              rw [← Finset.card_erase_add_one h0mem]
              congr 1
              refine Finset.card_bij (fun j _ ↦ ⟨j.1 + 1, by simp⟩) ?_ ?_ ?_
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hj ⊢
                refine ⟨by intro h; have := congrArg Fin.val h; simp at this, by simpa using hj⟩
              · intro j₁ _ j₂ _ h
                exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
              · intro j hj
                simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                cases jv : j.1 with
                | zero => exact absurd (Fin.ext jv) hj.1
                | succ m =>
                  refine ⟨⟨m, by have := j.2; simp at this; omega⟩, ?_, Fin.ext (by simp [jv])⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  simpa [jv] using hj.2
        rw [hcount (μs.take k)]
        have hcard_n : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
        rw [← hcard_n]
        symm
        refine Finset.card_bij (fun j _ ↦ ⟨idx j.1, by rw [length_take]; exact hmono j.2⟩) ?_ ?_ ?_
        · intro j _
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hget : (μs.take k)[idx j.1]'(by rw [length_take]; exact hmono j.2) = μs (idx j.1) :=
            take_get _ _ _ _
          rw [Fin.getElem_fin, hget, hval j.1]
          rfl
        · intro j₁ _ j₂ _ h
          exact Fin.ext (hmono.injective (congrArg Fin.val h))
        · intro j hj
          rw [Finset.mem_filter] at hj
          have hlt_k : j.1 < k := Nat.lt_of_lt_of_eq j.2 (length_take k μs)
          have hget : (μs.take k)[j.1]'j.2 = μs j.1 := take_get _ _ _ _
          have hsome : (μs j.1).isSome := by
            have := hj.2
            rwa [Fin.getElem_fin, hget] at this
          obtain ⟨r, hr⟩ := hrange j.1 hsome
          have hr_lt : r < n := hmono.lt_iff_lt.mp (by rw [hr]; exact hlt_k)
          exact ⟨⟨r, hr_lt⟩, Finset.mem_univ _, Fin.ext hr⟩
      have htake_eq : (μs.take k).reduceOption = List.ofFn (fun j : Fin n ↦ toSym (u j)) := by
        rw [hdrop.2, htake_len]
        apply List.ext_getElem (by simp [n])
        intro m hm1 hm2
        simp only [length_take] at hm1
        rw [take_get, List.getElem_ofFn]
        simp only [wordOf, omegaRepeat_get, List.length_ofFn, Nat.mod_eq_of_lt hm1,
          List.getElem_ofFn]
      have hdrop_eq : (wordOf u).drop n = wordOf u := by
        have hlen : (List.ofFn (fun j : Fin n ↦ toSym (u j))).length = n := List.length_ofFn
        simpa [wordOf, hlen] using drop_length_omegaRepeat
          (List.ofFn (fun j : Fin n ↦ toSym (u j)))
          (by intro h; have := congrArg List.length h; simp at this)
      refine ⟨ss k, ?_, ?_⟩
      · refine ⟨ss 0, h0, ?_⟩
        rw [εBuchi.mem_pairLang_iff]
        refine ⟨μs.take k, htake_eq, ?_⟩
        have hmtr := htrans.extract_mTr (Nat.zero_le k)
        rwa [extract_eq_take] at hmtr
      · rw [εBuchi.mem_languageFrom_iff]
        refine ⟨ss.drop k, μs.drop k, ⟨by simp, fun m ↦ ?_, ?_⟩,
          (drop_frequently_iff_frequently k).mpr hacc⟩
        · simpa [Nat.add_assoc] using htrans (k + m)
        · have hd := hdrop.1
          rwa [htake_len, hdrop_eq] at hd
    choose q_of hq_pref hq_suff using hsplit_u
    have hinj : Function.Injective q_of := by
      intro u v heq
      obtain ⟨q₀, hq₀_start, hpref_u⟩ := hq_pref u
      have hsuff_v : wordOf v ∈ B.languageFrom (q_of u) := heq ▸ hq_suff v
      obtain ⟨ss_v, μs_v, hrun_v⟩ := (B.mem_languageFrom_iff _ _).mp hsuff_v
      obtain ⟨ss', μs', hrun'⟩ := εBuchi.AcceptingRunFrom.prepend hpref_u hrun_v
      have hmem_uv : (List.ofFn fun j : Fin n ↦ toSym (u j)) ++ω wordOf v ∈ B.language :=
        (B.mem_language_iff_exists_start _).mpr ⟨q₀, hq₀_start,
          (B.mem_languageFrom_iff _ _).mpr ⟨ss', μs', hrun'⟩⟩
      rw [hB, mem_modelLang_forall_shiftFormula_iff] at hmem_uv
      funext j
      have hper_j := hmem_uv j.1
      have hlen : (List.ofFn fun j : Fin n ↦ toSym (u j)).length = n := List.length_ofFn
      have hleft : (((List.ofFn fun j : Fin n ↦ toSym (u j)) ++ω wordOf v) j.1).2 0 = u j := by
        rw [get_append_left _ _ _ (by rw [hlen]; exact j.2), List.getElem_ofFn]
      have hright :
          (((List.ofFn fun j : Fin n ↦ toSym (u j)) ++ω wordOf v) (j.1 + n)).2 0 = v j := by
        rw [get_append_right' (by omega), hlen, Nat.add_sub_cancel_right]
        simp only [wordOf, omegaRepeat_get, List.length_ofFn, Nat.mod_eq_of_lt j.2,
          List.getElem_ofFn, toSym]
      rw [hleft, hright] at hper_j
      exact hper_j
    have hcard := Nat.card_le_card_of_injective q_of hinj
    simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      using hcard

/-- Theorem 3 packaged statement (`main.tex:1130-1135`): there exist a family of formulas `φ_n`
over `(ℕ, succ)` and automata `A^{(n)}` recognizing `L_{φ_n}` with `2 * n + 2` states (`O(n)`)
such that every finite-state Büchi `ε`-automaton recognizing `L_{∀ x₁ φ_n}` has at least `2 ^ n`
states. -/
theorem theorem_three_complexity_lower_bound :
    ∃ (φ : (n : ℕ) → Formula succStructure.arity 1 1)
      (Q_fam : ℕ → Type) (_ : ∀ n, Fintype (Q_fam n))
      (A_fam : ∀ n, εBuchi (Q_fam n) (TapeSymbol 1 1)),
      (∀ n, (A_fam n).language = modelLang succStructure (φ n)) ∧
      (∀ n, Fintype.card (Q_fam n) = 2 * n + 2) ∧
      (∀ n (State : Type) [Finite State] (B : εBuchi State (TapeSymbol 0 1)),
        B.language = modelLang succStructure (.forallFO 0 (φ n)) →
        2 ^ n ≤ Nat.card State) :=
  ⟨shiftFormula, ShiftState, instFintypeShiftState, shiftAutomaton,
    shiftAutomaton_language_eq, card_shiftState,
    fun n _ _ B hB ↦ card_states_ge_two_pow_of_shiftFormula n B hB⟩

end ExponentialLowerBound

end Papers.arxiv_2306_04210
