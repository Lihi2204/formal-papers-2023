module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Govindankutty, Sudarshan K.
   Srinivasan, Nimish Mathure, "Rotational Abstractions for Verification of Quantum Fourier
   Transform Circuits", arXiv:2301.00737, https://arxiv.org/abs/2301.00737, DOI:
   https://doi.org/10.1049/qtc2.12055. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00737.Netlist
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Error-Class Correctness Lemmas 1–5 and Structural Theorem 1 (`arXiv:2301.00737`, §4)

This module formalizes **Lemmas 1–5**, the structural synthesis of **Theorem 1**, all Figure 2
error scenarios, and the multiset-cancellation sharpness witness from Section 4 of Govindankutty,
Srinivasan, and Mathure, *Rotational Abstractions for Verification of Quantum Fourier Transform
Circuits* (`arXiv:2301.00737`, `main.tex:533-678`).

## Main definitions

* `Papers.arxiv_2301_00737.countH`: count of Hadamard gates acting on qubit `i` in `QFTCircuit m`.
* `Papers.arxiv_2301_00737.NetlistHasDistinctRotOrders`: distinct-rotation-order condition per
  output chain.
* `Papers.arxiv_2301_00737.HasErrorClass1to4`: structural classification of the error classes
  from Lemmas 1–4.

## Main results

* `Papers.arxiv_2301_00737.lemma1_wrong_hadamard_input`: **Lemma 1** (`main.tex:551-564`).
* `Papers.arxiv_2301_00737.lemma2_rot_data_on_ctrl_typeError`,
  `Papers.arxiv_2301_00737.lemma2_rot_ctrl_on_data_typeError`,
  `Papers.arxiv_2301_00737.lemma2_rot_wrong_ctrl_fails_property1`,
  `Papers.arxiv_2301_00737.lemma2_rot_wrong_data_earlier_stage_fails_property1`,
  `Papers.arxiv_2301_00737.lemma2_rot_wrong_data_other_wire_fails_property1`:
  **Lemma 2** (`main.tex:567-589`).
* `Papers.arxiv_2301_00737.lemma3_missing_or_duplicate_hadamard`:
  **Lemma 3** (`main.tex:592-610`).
* `Papers.arxiv_2301_00737.lemma4_incorrect_rot_set`,
  `Papers.arxiv_2301_00737.lemma4_multiset_satisfies_iff`,
  `Papers.arxiv_2301_00737.lemma4_replace_two_succ_preserves_property1`:
  **Lemma 4** (`main.tex:614-641`).
* `Papers.arxiv_2301_00737.lemma5_combination_errors_nodup`,
  `Papers.arxiv_2301_00737.lemma5_combination_functional`,
  `Papers.arxiv_2301_00737.netlist_multiset_cancellation_example`:
  **Lemma 5** (`main.tex:644-658`) and multiset sharpness counterexample.
* `Papers.arxiv_2301_00737.theorem1_structural_correctness`: **Theorem 1** structural
  synthesis (`main.tex:662-677`).
-/

public section

namespace Papers.arxiv_2301_00737

/-! ### Error-Class Lemmas 1–5 and Theorem 1 (`main.tex:550-678`) -/

/-- **Lemma 1 (Type-error subcase, `main.tex:558-559`)**:
if any Hadamard gate in an abstracted QFT netlist receives a bit-vector (`data`) wire input,
verification generates a type error (`¬ NetlistWellTyped N`). -/
theorem lemma1_hadamard_data_input_typeError {m : ℕ} (N : QFTNetlist m)
    (k : Fin N.numGates) (idx : Fin k.val)
    (hgate : N.gates k = .hadamard (.gate idx)) :
    ¬ NetlistWellTyped N := by
  intro hwt
  have hk := hwt.gate_wellTyped k
  rw [hgate] at hk
  exact NetGate.not_wellTyped_hadamard_gate idx hk

private theorem chain_spec_of_satisfiesProperty1 {m : ℕ} (N : QFTNetlist m)
    (hwt : NetlistWellTyped N) (i : Fin m)
    (hnodup : ((extractOutputChain N hwt i).rots.map Prod.fst).Nodup)
    (hsat : SatisfiesProperty1 (evalNetlistWT N hwt)) :
    (extractOutputChain N hwt i).hCtrl = i ∧
      (∀ n : ℕ, (∃ c, (n, c) ∈ (extractOutputChain N hwt i).rots) ↔ 2 ≤ n ∧ n ≤ m - i.val) ∧
      (∀ n c, (n, c) ∈ (extractOutputChain N hwt i).rots → c.val = i.val + n - 1) := by
  have hchain : ∀ b, (extractOutputChain N hwt i).eval b = qftTarget m i b := fun b ↦ by
    rw [← evalNetlistWT_eq_extractOutputChain N hwt i b]
    exact (satisfiesProperty1_iff _).mp hsat b i
  exact (DataChain.satisfies_qftTarget_iff_of_nodup i (extractOutputChain N hwt i)
    (extractOutputChain_bounds N hwt i) hnodup).mp hchain

/-- **Lemma 1 (Wrong Boolean input subcase, `main.tex:560-563`)**:
if a well-typed netlist has distinct `R_n` orders in `{2, …, m}` on qubit `i` and feeds Boolean
input `b_k` (`k ≠ i`) instead of `b_i` to the Hadamard gate of qubit `i`, then Property 1 is not
satisfied. -/
theorem lemma1_hadamard_wrong_ctrl_fails_property1 {m : ℕ} (N : QFTNetlist m)
    (hwt : NetlistWellTyped N) (i : Fin m)
    (hnodup : ((extractOutputChain N hwt i).rots.map Prod.fst).Nodup)
    (hwrong : (extractOutputChain N hwt i).hCtrl ≠ i) :
    ¬ SatisfiesProperty1 (evalNetlistWT N hwt) :=
  fun hsat ↦ hwrong (chain_spec_of_satisfiesProperty1 N hwt i hnodup hsat).1

/-- **Lemma 1 (Combined, `main.tex:551-556`)**:
if an abstracted QFT netlist has an incorrect input fed to an `H` gate (either a bit-vector wire
or a wrong Boolean input `b_k` with `k ≠ i` on a qubit with distinct `R_n` orders), verification
either generates a type error or does not satisfy Property 1. -/
theorem lemma1_wrong_hadamard_input {m : ℕ} (N : QFTNetlist m)
    (herr : (∃ (k : Fin N.numGates) (idx : Fin k.val), N.gates k = .hadamard (.gate idx)) ∨
      ∃ (hwt : NetlistWellTyped N) (i : Fin m),
        ((extractOutputChain N hwt i).rots.map Prod.fst).Nodup ∧
        (extractOutputChain N hwt i).hCtrl ≠ i) :
    ¬ NetlistWellTyped N ∨
      ∃ hwt : NetlistWellTyped N, ¬ SatisfiesProperty1 (evalNetlistWT N hwt) := by
  rcases herr with ⟨k, idx, hg⟩ | ⟨hwt, i, hnodup, hwrong⟩
  · exact Or.inl (lemma1_hadamard_data_input_typeError N k idx hg)
  · exact Or.inr ⟨hwt, lemma1_hadamard_wrong_ctrl_fails_property1 N hwt i hnodup hwrong⟩

/-- **Lemma 2 (Control-wire type-error subcase, `main.tex:575-577`)**:
if a bit-vector (`data`) wire is fed to the control input of an `R_n` gate, verification
generates a type error. -/
theorem lemma2_rot_data_on_ctrl_typeError {m : ℕ} (N : QFTNetlist m)
    (k : Fin N.numGates) (n : ℕ) (idx : Fin k.val) (data : WireRef m k.val)
    (hgate : N.gates k = .rot n (.gate idx) data) :
    ¬ NetlistWellTyped N := by
  intro hwt
  have hk := hwt.gate_wellTyped k
  rw [hgate] at hk
  exact NetGate.not_wellTyped_rot_gate_ctrl n idx data hk

/-- **Lemma 2 (Data-wire type-error subcase, `main.tex:575-577`)**:
if a Boolean (`ctrl`) wire is fed to the data input of an `R_n` gate, verification generates a
type error. -/
theorem lemma2_rot_ctrl_on_data_typeError {m : ℕ} (N : QFTNetlist m)
    (k : Fin N.numGates) (n : ℕ) (ctrl : WireRef m k.val) (j : Fin m)
    (hgate : N.gates k = .rot n ctrl (.input j)) :
    ¬ NetlistWellTyped N := by
  intro hwt
  have hk := hwt.gate_wellTyped k
  rw [hgate] at hk
  exact NetGate.not_wellTyped_rot_input_data n ctrl j hk

/-- **Lemma 2 (Wrong control input subcase, `main.tex:578-582`)**:
if a well-typed netlist has distinct `R_n` orders in `{2, …, m}` on qubit `i` and an `R_n` gate on
qubit `i` receives control `b_c` with `c ≠ i + n - 1`, then Property 1 is not satisfied. -/
theorem lemma2_rot_wrong_ctrl_fails_property1 {m : ℕ} (N : QFTNetlist m)
    (hwt : NetlistWellTyped N) (i : Fin m)
    (hnodup : ((extractOutputChain N hwt i).rots.map Prod.fst).Nodup)
    (n : ℕ) (c : Fin m) (hmem : (n, c) ∈ (extractOutputChain N hwt i).rots)
    (hwrong : c.val ≠ i.val + n - 1) :
    ¬ SatisfiesProperty1 (evalNetlistWT N hwt) :=
  fun hsat ↦ hwrong ((chain_spec_of_satisfiesProperty1 N hwt i hnodup hsat).2.2 n c hmem)

/-- **Lemma 2 (Wrong data wire — earlier stage on same qubit, `main.tex:583-584`)**:
if an `R_n` gate on qubit `i` takes an earlier data stage from qubit `i` so that at least one
required rotation order `r ∈ {2, …, m - i}` is skipped (leaving distinct remaining orders), then
Property 1 is not satisfied. -/
theorem lemma2_rot_wrong_data_earlier_stage_fails_property1 {m : ℕ} (N : QFTNetlist m)
    (hwt : NetlistWellTyped N) (i : Fin m)
    (hnodup : ((extractOutputChain N hwt i).rots.map Prod.fst).Nodup)
    (r : ℕ) (hr2 : 2 ≤ r) (hri : r ≤ m - i.val)
    (hmiss : ∀ c, (r, c) ∉ (extractOutputChain N hwt i).rots) :
    ¬ SatisfiesProperty1 (evalNetlistWT N hwt) := by
  intro hsat
  rcases ((chain_spec_of_satisfiesProperty1 N hwt i hnodup hsat).2.1 r).mpr ⟨hr2, hri⟩ with
    ⟨c, hc⟩
  exact hmiss c hc

/-- **Lemma 2 (Wrong data wire — cross-wire splice from another qubit, `main.tex:583-584`)**:
if an `R_n` gate on qubit `i` takes its data input from a stage on another qubit `i' ≠ i` (so the
traced chain starts at `H(b_{i'})` and every `R_n` gate on the chain has control strictly greater
than `min i i'`), then Property 1 is not satisfied (even if duplicate `R_n` orders arise). -/
theorem lemma2_rot_wrong_data_other_wire_fails_property1 {m : ℕ} (N : QFTNetlist m)
    (hwt : NetlistWellTyped N) (i i' : Fin m) (hne : i' ≠ i)
    (hhCtrl : (extractOutputChain N hwt i).hCtrl = i')
    (hctrls : ∀ p ∈ (extractOutputChain N hwt i).rots, min i.val i'.val < p.2.val) :
    ¬ SatisfiesProperty1 (evalNetlistWT N hwt) := by
  have hm : 0 < m := Fin.pos i
  have hord1 : ∀ p ∈ (extractOutputChain N hwt i).rots, 1 ≤ p.1 ∧ p.1 ≤ m :=
    fun p hp ↦ ⟨by have := (extractOutputChain_bounds N hwt i p hp).1; omega,
      (extractOutputChain_bounds N hwt i p hp).2⟩
  rw [satisfiesProperty1_iff]
  intro hsat
  rcases lt_or_gt_of_ne (show i'.val ≠ i.val from fun h ↦ hne (Fin.ext h)) with hlt | hgt
  · -- `i' < i`: evaluate at `indicatorBits i'`. Actual value is `2^(m-1) ≠ 0`, target is `0`.
    have heq := congrArg BitVec.toNat (hsat (indicatorBits i') i)
    rw [evalNetlistWT_eq_extractOutputChain, DataChain.toNat_eval hm _ hord1, hhCtrl,
      toNat_qftTarget_indicator] at heq
    have hsum0 : ((extractOutputChain N hwt i).rots.map fun p ↦
        if indicatorBits i' p.2 then 2 ^ (m - p.1) else 0).sum = 0 := by
      rw [List.sum_eq_zero_iff]
      intro x hx
      simp only [List.mem_map] at hx
      rcases hx with ⟨p, hp, rfl⟩
      have hgt_p := hctrls p hp
      have hne_p : p.2 ≠ i' := fun h ↦ by subst h; omega
      simp [indicatorBits_apply, hne_p]
    have hnotle : ¬ i.val ≤ i'.val := by omega
    have hltpow : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [hsum0] at heq
    simp only [indicatorBits_apply, decide_true, ↓reduceIte, add_zero,
      Nat.mod_eq_of_lt hltpow, hnotle] at heq
    have hpos : 0 < 2 ^ (m - 1) := Nat.pow_pos (by norm_num)
    omega
  · -- `i < i'`: evaluate at `indicatorBits i`. Actual value is `0`, target is `2^(m-1) ≠ 0`.
    have heq := congrArg BitVec.toNat (hsat (indicatorBits i) i)
    rw [evalNetlistWT_eq_extractOutputChain, DataChain.toNat_eval hm _ hord1, hhCtrl,
      toNat_qftTarget_indicator] at heq
    have hsum0 : ((extractOutputChain N hwt i).rots.map fun p ↦
        if indicatorBits i p.2 then 2 ^ (m - p.1) else 0).sum = 0 := by
      rw [List.sum_eq_zero_iff]
      intro x hx
      simp only [List.mem_map] at hx
      rcases hx with ⟨p, hp, rfl⟩
      have hgt_p := hctrls p hp
      have hne_p : p.2 ≠ i := fun h ↦ by subst h; omega
      simp [indicatorBits_apply, hne_p]
    have hne_h : i' ≠ i := hne
    rw [hsum0] at heq
    simp only [indicatorBits_apply, hne_h, decide_false, Bool.false_eq_true, ↓reduceIte,
      add_zero, Nat.zero_mod, le_refl, Nat.sub_self, Nat.sub_zero] at heq
    have hpos : 0 < 2 ^ (m - 1) := Nat.pow_pos (by norm_num)
    omega

/-- Count of Hadamard gates acting on qubit `i : Fin m` in a `QFTCircuit m`. -/
def countH {m : ℕ} (C : QFTCircuit m) (i : Fin m) : ℕ :=
  C.countP fun g ↦
    match g with
    | .hadamard t => decide (t = i)
    | .controlledR _ _ _ _ => false

/-- The empty circuit contains zero Hadamard gates on any qubit. -/
@[simp]
theorem countH_nil {m : ℕ} (i : Fin m) : countH ([] : QFTCircuit m) i = 0 := by rfl

/-- Prepending a Hadamard gate increments `countH` on its target qubit. -/
@[simp]
theorem countH_cons_hadamard {m : ℕ} (t i : Fin m) (gs : QFTCircuit m) :
    countH (.hadamard t :: gs) i = (if t = i then 1 else 0) + countH gs i := by
  by_cases h : t = i <;> simp [countH, h, Nat.add_comm]

/-- Prepending a controlled rotation gate does not change `countH`. -/
@[simp]
theorem countH_cons_controlledR {m : ℕ} (n : ℕ) (c t : Fin m) (hct : c ≠ t)
    (i : Fin m) (gs : QFTCircuit m) :
    countH (.controlledR n c t hct :: gs) i = countH gs i := by
  simp [countH]

private theorem typeCheckGates_preserves_ctrl_of_countH_zero {m : ℕ} (C : QFTCircuit m)
    (i : Fin m) (ty ty' : Fin m → WireType) (hcnt : countH C i = 0)
    (htyi : ty i = .ctrl) (hchk : typeCheckGates ty C = some ty') :
    ty' i = .ctrl := by
  induction C generalizing ty with
  | nil =>
    simp only [typeCheckGates_nil, Option.some.injEq] at hchk
    rw [← hchk, htyi]
  | cons g gs ih =>
    rw [typeCheckGates_cons] at hchk
    cases hstep : typeCheckGate ty g with
    | none => simp [hstep] at hchk
    | some ty₁ =>
      rw [hstep, Option.bind_some] at hchk
      cases g with
      | hadamard t =>
        simp only [countH, List.countP_cons] at hcnt
        have hti : t ≠ i := by
          intro h
          subst h
          simp at hcnt
        have hcnt' : countH gs i = 0 := by
          simpa [countH, hti] using hcnt
        rcases (typeCheckGate_hadamard_eq_some_iff ty ty₁ t).mp hstep with ⟨_, rfl⟩
        exact ih _ hcnt' (by rw [Function.update_of_ne hti.symm, htyi]) hchk
      | controlledR n c t hne =>
        have hcnt' : countH gs i = 0 := by
          simpa [countH] using hcnt
        rcases (typeCheckGate_controlledR_eq_some_iff ty ty₁ n c t hne).mp hstep with
          ⟨_, _, _, htyeq⟩
        rw [htyeq] at hchk
        exact ih ty hcnt' htyi hchk

private theorem typeCheckGates_none_of_data_and_countH_pos {m : ℕ} (C : QFTCircuit m)
    (i : Fin m) (ty : Fin m → WireType) (htyi : ty i = .data) (hcnt : 1 ≤ countH C i) :
    typeCheckGates ty C = none := by
  induction C generalizing ty with
  | nil => simp [countH] at hcnt
  | cons g gs ih =>
    rw [typeCheckGates_cons]
    cases hstep : typeCheckGate ty g with
    | none => rfl
    | some ty₁ =>
      rw [Option.bind_some]
      cases g with
      | hadamard t =>
        by_cases hti : t = i
        · subst hti
          rw [typeCheckGate_hadamard_data ty t htyi] at hstep
          cases hstep
        · have hcnt' : 1 ≤ countH gs i := by
            simpa [countH, hti] using hcnt
          rcases (typeCheckGate_hadamard_eq_some_iff ty ty₁ t).mp hstep with ⟨_, rfl⟩
          exact ih _ (by rw [Function.update_of_ne (Ne.symm hti), htyi]) hcnt'
      | controlledR n c t hne =>
        have hcnt' : 1 ≤ countH gs i := by
          simpa [countH] using hcnt
        rcases (typeCheckGate_controlledR_eq_some_iff ty ty₁ n c t hne).mp hstep with
          ⟨_, _, _, htyeq⟩
        rw [htyeq]
        exact ih ty htyi hcnt'

private theorem typeCheckGates_none_of_two_H {m : ℕ} (C : QFTCircuit m)
    (i : Fin m) (ty : Fin m → WireType) (hcnt : 2 ≤ countH C i) :
    typeCheckGates ty C = none := by
  induction C generalizing ty with
  | nil => simp [countH] at hcnt
  | cons g gs ih =>
    rw [typeCheckGates_cons]
    cases hstep : typeCheckGate ty g with
    | none => rfl
    | some ty₁ =>
      rw [Option.bind_some]
      cases g with
      | hadamard t =>
        by_cases hti : t = i
        · subst hti
          have hcnt' : 1 ≤ countH gs t := by
            simp only [countH, List.countP_cons, decide_true, ↓reduceIte] at hcnt
            exact Nat.le_of_succ_le_succ hcnt
          rcases (typeCheckGate_hadamard_eq_some_iff ty ty₁ t).mp hstep with ⟨_, rfl⟩
          exact typeCheckGates_none_of_data_and_countH_pos gs t _ (by simp) hcnt'
        · have hcnt' : 2 ≤ countH gs i := by
            simpa [countH, hti] using hcnt
          exact ih ty₁ hcnt'
      | controlledR _ _ _ _ =>
        have hcnt' : 2 ≤ countH gs i := by
          simpa [countH] using hcnt
        exact ih ty₁ hcnt'

/-- **Lemma 3 (Missing Hadamard subcase, `main.tex:592-607`)**:
if no Hadamard gate acts on qubit `i : Fin m` (including the final qubit `i = m - 1`), verification
generates a type error (`¬ WellTypedCircuit C`). -/
theorem lemma3_missing_hadamard_typeError {m : ℕ} (C : QFTCircuit m) (i : Fin m)
    (hmiss : countH C i = 0) :
    ¬ WellTypedCircuit C := by
  intro hwt
  have hctrl := typeCheckGates_preserves_ctrl_of_countH_zero C i (fun _ ↦ .ctrl) (fun _ ↦ .data)
    hmiss rfl ((wellTypedCircuit_iff C).mp hwt)
  cases hctrl

/-- **Lemma 3 (Duplicate Hadamard subcase, `main.tex:592-604`)**:
if two or more Hadamard gates act on qubit `i : Fin m`, verification generates a type error
(`¬ WellTypedCircuit C`). -/
theorem lemma3_duplicate_hadamard_typeError {m : ℕ} (C : QFTCircuit m) (i : Fin m)
    (hdup : 2 ≤ countH C i) :
    ¬ WellTypedCircuit C := by
  intro hwt
  have hnone := typeCheckGates_none_of_two_H C i (fun _ ↦ .ctrl) hdup
  rw [wellTypedCircuit_iff, hnone] at hwt
  cases hwt

/-- **Lemma 3 (Combined, `main.tex:592-598`)**:
if an `H` gate is missing on a qubit (`countH C i = 0`) or more than one `H` gate acts on a qubit
(`2 ≤ countH C i`), verification of the abstracted QFT circuit generates a type error. -/
theorem lemma3_missing_or_duplicate_hadamard {m : ℕ} (C : QFTCircuit m) (i : Fin m)
    (herr : countH C i ≠ 1) :
    ¬ WellTypedCircuit C := by
  rcases Nat.lt_or_gt_of_ne herr with hlt | hgt
  · exact lemma3_missing_hadamard_typeError C i (by omega)
  · exact lemma3_duplicate_hadamard_typeError C i (by omega)

/-- **Lemma 3 (Netlist missing-Hadamard form, `main.tex:605-607`)**:
if output qubit `i` in a `QFTNetlist m` has no Hadamard gate (remains a primary `input` wire),
verification generates a type error. -/
theorem lemma3_netlist_missing_hadamard_typeError {m : ℕ} (N : QFTNetlist m) (i : Fin m)
    (j : Fin m) (hout : N.outputs i = .input j) :
    ¬ NetlistWellTyped N := by
  intro hwt
  have hi := hwt.output_data i
  rw [hout, WireRef.wireType_input] at hi
  cases hi

/-- **Lemma 4 (Distinct rotation-set form, `main.tex:614-631`)**:
if a well-typed abstracted QFT netlist has a set of distinct `R_n` gates (`2 ≤ n ≤ m`) acting on
qubit `i` that differs from `{2, …, m - i}` (missing required `R_n` gates, additional `R_n` gates,
or both), then Property 1 is not satisfied. -/
theorem lemma4_incorrect_rot_set {m : ℕ} (N : QFTNetlist m) (hwt : NetlistWellTyped N)
    (i : Fin m)
    (hnodup : ((extractOutputChain N hwt i).rots.map Prod.fst).Nodup)
    (hwrongSet : ∃ n : ℕ,
      ¬ ((∃ c, (n, c) ∈ (extractOutputChain N hwt i).rots) ↔ 2 ≤ n ∧ n ≤ m - i.val)) :
    ¬ SatisfiesProperty1 (evalNetlistWT N hwt) := by
  intro hsat
  rcases hwrongSet with ⟨n, hn⟩
  exact hn ((chain_spec_of_satisfiesProperty1 N hwt i hnodup hsat).2.1 n)

/-- **Lemma 4 (Multiset / net-rotation characterization, `main.tex:632-637`)**:
for an arbitrary multiset of `R_n` gates (`2 ≤ n ≤ m`) on qubit `i` of a well-typed netlist,
qubit `i` satisfies Property 1 iff for every input `j : Fin m`, the net fractional rotation induced
by `b_j` modulo `2^m` equals `qftTarget m i (indicatorBits j)`. -/
theorem lemma4_multiset_satisfies_iff {m : ℕ} (N : QFTNetlist m) (hwt : NetlistWellTyped N)
    (i : Fin m) :
    (∀ b : Fin m → Bool, evalNetlistWT N hwt i b = qftTarget m i b) ↔
      ∀ j : Fin m, evalNetlistWT N hwt i (indicatorBits j) = qftTarget m i (indicatorBits j) := by
  have hord1 : ∀ p ∈ (extractOutputChain N hwt i).rots, 1 ≤ p.1 ∧ p.1 ≤ m :=
    fun p hp ↦ ⟨by have := (extractOutputChain_bounds N hwt i p hp).1; omega,
      (extractOutputChain_bounds N hwt i p hp).2⟩
  simpa only [evalNetlistWT_eq_extractOutputChain] using
    DataChain.satisfies_qftTarget_iff_indicator i (extractOutputChain N hwt i) hord1

/-- **Lemma 4 (Equivalent rotation substitution, `main.tex:632-637`)**:
replacing an `R_n` gate (`1 ≤ n < m`) in a data chain by two `R_{n+1}` gates with the same control
produces identical fractional bit-vector outputs on every Boolean input (preserving Property 1). -/
theorem lemma4_replace_two_succ_preserves_property1 {m n : ℕ} (hn1 : 1 ≤ n) (hnm : n < m)
    (hCtrl c : Fin m) (pre post : List (ℕ × Fin m)) (b : Fin m → Bool) :
    (DataChain.mk hCtrl (pre ++ (n + 1, c) :: (n + 1, c) :: post)).eval b =
      (DataChain.mk hCtrl (pre ++ (n, c) :: post)).eval b :=
  DataChain.eval_replace_two_succ hn1 hnm hCtrl c pre post b

/-- Predicate expressing that every output data chain of a well-typed netlist has pairwise
distinct `R_n` rotation orders (i.e., a set of `R_n` gates per qubit). -/
def NetlistHasDistinctRotOrders {m : ℕ} (N : QFTNetlist m) : Prop :=
  ∀ (hwt : NetlistWellTyped N) (i : Fin m),
    ((extractOutputChain N hwt i).rots.map Prod.fst).Nodup

/-- Structural error classification covering Lemmas 1–4 on an `m`-qubit abstracted QFT netlist:
either a type error (`¬ NetlistWellTyped N`, covering Lemma 3 and type-mismatch cases of
Lemmas 1–2), or on some output qubit `i` a wrong `H` control (Lemma 1), an incorrect set of `R_n`
orders (Lemma 4), or a wrong `R_n` control (Lemma 2). -/
def HasErrorClass1to4 {m : ℕ} (N : QFTNetlist m) : Prop :=
  ¬ NetlistWellTyped N ∨
    ∃ (hwt : NetlistWellTyped N) (i : Fin m),
      (extractOutputChain N hwt i).hCtrl ≠ i ∨
      (∃ n : ℕ,
        ¬ ((∃ c, (n, c) ∈ (extractOutputChain N hwt i).rots) ↔ 2 ≤ n ∧ n ≤ m - i.val)) ∨
      (∃ n c, (n, c) ∈ (extractOutputChain N hwt i).rots ∧ c.val ≠ i.val + n - 1)

/-- **Lemma 5 (Distinct-order netlist combination of errors, `main.tex:644-658`)**:
in any abstracted QFT netlist whose output chains use distinct `R_n` orders in `{2, …, m}`, any
combination of errors from Lemmas 1–4 (`HasErrorClass1to4 N`) either generates a type error or
violates Property 1 (because distinct rotation orders occupy disjoint bit positions). -/
theorem lemma5_combination_errors_nodup {m : ℕ} (N : QFTNetlist m)
    (hnodup : NetlistHasDistinctRotOrders N) (herr : HasErrorClass1to4 N) :
    ¬ NetlistWellTyped N ∨
      ∃ hwt : NetlistWellTyped N, ¬ SatisfiesProperty1 (evalNetlistWT N hwt) := by
  rcases herr with hnotwt | ⟨hwt, i, h1 | h4 | h2⟩
  · exact Or.inl hnotwt
  · exact Or.inr ⟨hwt, lemma1_hadamard_wrong_ctrl_fails_property1 N hwt i (hnodup hwt i) h1⟩
  · exact Or.inr ⟨hwt, lemma4_incorrect_rot_set N hwt i (hnodup hwt i) h4⟩
  · rcases h2 with ⟨n, c, hmem, hwrong⟩
    exact Or.inr ⟨hwt, lemma2_rot_wrong_ctrl_fails_property1 N hwt i (hnodup hwt i) n c hmem hwrong⟩

/-- **Lemma 5 (Functional combination of errors on physical quantum circuits, `main.tex:644-658`)**:
for any `QFTCircuit m` (allowing arbitrary multisets of `R_n` gates), any combination of errors
causing a functional error (`C.toCircuit.eval ≠ qftUnitaryRev m`) either generates a type error or
violates Property 1. -/
theorem lemma5_combination_functional {m : ℕ} (C : QFTCircuit m)
    (herr : C.toCircuit.eval ≠ qftUnitaryRev m) :
    ¬ WellTypedCircuit C ∨
      ∃ out : Fin m → (Fin m → Bool) → BitVec m,
        (∀ b, execAbstractCircuit C b = some fun i ↦ out i b) ∧ ¬ SatisfiesProperty1 out :=
  theorem1_functional_error_detected herr

/-- **Theorem 1 (Structural QFT-Rotational Abstraction Correctness, `main.tex:662-677`)**:
for any abstracted QFT netlist with distinct `R_n` orders per output qubit, verification succeeds
(well-typed and satisfies Property 1) if and only if the netlist has none of the error classes
from Lemmas 1–4. -/
theorem theorem1_structural_correctness {m : ℕ} (N : QFTNetlist m)
    (hnodup : NetlistHasDistinctRotOrders N) :
    (∃ hwt : NetlistWellTyped N, SatisfiesProperty1 (evalNetlistWT N hwt)) ↔
      ¬ HasErrorClass1to4 N := by
  constructor
  · rintro ⟨hwt, hsat⟩ herr
    rcases lemma5_combination_errors_nodup N hnodup herr with hnotwt | ⟨_, hnotSat⟩
    · exact hnotwt hwt
    · exact hnotSat hsat
  · intro hnoErr
    by_cases hwt : NetlistWellTyped N
    · refine ⟨hwt, (satisfiesProperty1_iff _).mpr fun b i ↦ ?_⟩
      rw [evalNetlistWT_eq_extractOutputChain]
      have h1 : (extractOutputChain N hwt i).hCtrl = i := by
        by_contra hne
        exact hnoErr (Or.inr ⟨hwt, i, Or.inl hne⟩)
      have h4 : ∀ n : ℕ,
          (∃ c, (n, c) ∈ (extractOutputChain N hwt i).rots) ↔ 2 ≤ n ∧ n ≤ m - i.val := by
        intro n
        by_contra hne
        exact hnoErr (Or.inr ⟨hwt, i, Or.inr (Or.inl ⟨n, hne⟩)⟩)
      have h2 : ∀ n c, (n, c) ∈ (extractOutputChain N hwt i).rots → c.val = i.val + n - 1 := by
        intro n c hmem
        by_contra hne
        exact hnoErr (Or.inr ⟨hwt, i, Or.inr (Or.inr ⟨n, c, hmem, hne⟩)⟩)
      exact (DataChain.satisfies_qftTarget_iff_of_nodup i (extractOutputChain N hwt i)
        (extractOutputChain_bounds N hwt i) (hnodup hwt i)).mpr ⟨h1, h4, h2⟩ b
    · exact absurd (Or.inl hwt) hnoErr

/-! ### Sharpness Counterexample (Lemma 5 Multiset Cancellation) and Figure 2 Examples -/

/-- Counterexample demonstrating sharpness of the distinct-`R_n`-order hypothesis in
`lemma5_combination_errors_nodup` (`main.tex:644-658`):
an unconstrained 2-qubit well-typed netlist whose qubit-0 chain combines a Lemma 1 error
(`H(b_1)` instead of `H(b_0)`), a Lemma 2 error (`R_2` controlled by `b_0`), and duplicate `R_2`
gates (`2 × R_2(b_0) + 3 × R_2(b_1)`), yet satisfies Property 1 modulo `2^2`
(`2 b_1 + 2 b_0 + 3 b_1 ≡ 2 b_0 + b_1 (mod 4)`). -/
theorem netlist_multiset_cancellation_example :
    ∃ (N : QFTNetlist 2) (hwt : NetlistWellTyped N),
      HasErrorClass1to4 N ∧ SatisfiesProperty1 (evalNetlistWT N hwt) := by
  let chains : Fin 2 → DataChain 2
    | ⟨0, _⟩ => ⟨⟨1, by omega⟩,
        [(2, ⟨0, by omega⟩), (2, ⟨0, by omega⟩),
         (2, ⟨1, by omega⟩), (2, ⟨1, by omega⟩), (2, ⟨1, by omega⟩)]⟩
    | ⟨1, _⟩ => ⟨⟨1, by omega⟩, []⟩
  have hbounds : ∀ i p, p ∈ (chains i).rots → 2 ≤ p.1 ∧ p.1 ≤ 2 := by
    intro i p hp
    fin_cases i
    · simp only [chains, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega
    · simp [chains] at hp
  let N := QFTNetlist.ofChains chains
  have hwt : NetlistWellTyped N := QFTNetlist.ofChains_wellTyped chains hbounds
  refine ⟨N, hwt, ?_, ?_⟩
  · refine Or.inr ⟨hwt, ⟨0, by omega⟩, Or.inl ?_⟩
    rw [extractOutputChain_ofChains chains hbounds ⟨0, by omega⟩]
    decide
  · rw [satisfiesProperty1_iff]
    intro b i
    rw [evalNetlistWT_eq_extractOutputChain, extractOutputChain_ofChains chains hbounds i]
    have hord1 : ∀ p ∈ (chains i).rots, 1 ≤ p.1 ∧ p.1 ≤ 2 :=
      fun p hp ↦ ⟨by have := (hbounds i p hp).1; omega, (hbounds i p hp).2⟩
    apply BitVec.eq_of_toNat_eq
    rw [DataChain.toNat_eval (by omega) (chains i) hord1 b, toNat_qftTarget]
    fin_cases i
    · cases h0 : b 0 <;> cases h1 : b 1 <;>
        simp [chains, Fin.sum_univ_two, h0, h1]
    · cases h1 : b 1 <;>
        simp [chains, Fin.sum_univ_two, h1]

/-- Figure 2 wrong-control example (`main.tex:587-588`): in the 3-qubit QFT netlist, feeding `b_2`
instead of `b_3` to the `R_3` gate on qubit 1 violates Property 1. -/
theorem fig2_wrong_ctrl_example :
    ∃ (N : QFTNetlist 3) (hwt : NetlistWellTyped N),
      ¬ SatisfiesProperty1 (evalNetlistWT N hwt) := by
  let chains : Fin 3 → DataChain 3
    | ⟨0, _⟩ => ⟨⟨0, by omega⟩, [(2, ⟨1, by omega⟩), (3, ⟨1, by omega⟩)]⟩
    | ⟨1, _⟩ => ⟨⟨1, by omega⟩, [(2, ⟨2, by omega⟩)]⟩
    | ⟨2, _⟩ => ⟨⟨2, by omega⟩, []⟩
  have hbounds : ∀ i p, p ∈ (chains i).rots → 2 ≤ p.1 ∧ p.1 ≤ 3 := by
    intro i p hp
    fin_cases i
    · simp only [chains, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> omega
    · simp only [chains, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; omega
    · simp only [chains, List.not_mem_nil] at hp
  let N := QFTNetlist.ofChains chains
  have hwt : NetlistWellTyped N := QFTNetlist.ofChains_wellTyped chains hbounds
  refine ⟨N, hwt, ?_⟩
  refine lemma2_rot_wrong_ctrl_fails_property1 N hwt ⟨0, by omega⟩ ?_ 3 ⟨1, by omega⟩ ?_
    (by decide)
  · rw [extractOutputChain_ofChains chains hbounds ⟨0, by omega⟩]
    decide
  · rw [extractOutputChain_ofChains chains hbounds ⟨0, by omega⟩]
    simp [chains]

/-- Figure 2 missing-Hadamard example (`main.tex:609-610`): removing the `H` gate on qubit 2 of
the 3-qubit QFT circuit generates a type error. -/
theorem fig2_missing_hadamard_example :
    ∃ C : QFTCircuit 3, ¬ WellTypedCircuit C := by
  let C : QFTCircuit 3 := (qftCircuit 3).filter fun g ↦
    match g with
    | .hadamard t => decide (t ≠ ⟨1, by omega⟩)
    | .controlledR _ _ _ _ => true
  refine ⟨C, lemma3_missing_hadamard_typeError C ⟨1, by omega⟩ ?_⟩
  rw [countH, List.countP_eq_zero]
  intro g hg
  simp only [C, List.mem_filter] at hg
  cases g with
  | hadamard t =>
    simp only [decide_eq_true_eq] at hg ⊢
    exact hg.2
  | controlledR _ _ _ _ => simp

/-- Figure 2 incorrect-`R_n`-gate example (`main.tex:640-641`): replacing `R_2` by `R_3` on qubit 1
of the 3-qubit QFT netlist violates Property 1. -/
theorem fig2_wrong_rot_gate_example :
    ∃ (N : QFTNetlist 3) (hwt : NetlistWellTyped N),
      ¬ SatisfiesProperty1 (evalNetlistWT N hwt) := by
  let chains : Fin 3 → DataChain 3
    | ⟨0, _⟩ => ⟨⟨0, by omega⟩, [(3, ⟨1, by omega⟩)]⟩
    | ⟨1, _⟩ => ⟨⟨1, by omega⟩, [(2, ⟨2, by omega⟩)]⟩
    | ⟨2, _⟩ => ⟨⟨2, by omega⟩, []⟩
  have hbounds : ∀ i p, p ∈ (chains i).rots → 2 ≤ p.1 ∧ p.1 ≤ 3 := by
    intro i p hp
    fin_cases i
    · simp only [chains, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; omega
    · simp only [chains, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; omega
    · simp only [chains, List.not_mem_nil] at hp
  let N := QFTNetlist.ofChains chains
  have hwt : NetlistWellTyped N := QFTNetlist.ofChains_wellTyped chains hbounds
  refine ⟨N, hwt, ?_⟩
  refine lemma4_incorrect_rot_set N hwt ⟨0, by omega⟩ ?_ ⟨2, ?_⟩
  · rw [extractOutputChain_ofChains chains hbounds ⟨0, by omega⟩]
    decide
  · rw [extractOutputChain_ofChains chains hbounds ⟨0, by omega⟩]
    simp [chains]

/-- Joint non-vacuity witness for `theorem1_structural_correctness` on the 3-qubit QFT netlist
(`main.tex:389-424`): `qftNetlist 3` is well-typed, has distinct `R_n` orders, satisfies
Property 1, and has no error from Lemmas 1–4. -/
theorem qftNetlist_three_witness :
    NetlistHasDistinctRotOrders (qftNetlist 3) ∧
    (∃ hwt : NetlistWellTyped (qftNetlist 3),
      SatisfiesProperty1 (evalNetlistWT (qftNetlist 3) hwt)) ∧
    ¬ HasErrorClass1to4 (qftNetlist 3) := by
  have hnodup : NetlistHasDistinctRotOrders (qftNetlist 3) := by
    intro hwt i
    rw [extractOutputChain_qftNetlist]
    exact canonicalQFTChain_nodup 3 i
  have hsat : ∃ hwt : NetlistWellTyped (qftNetlist 3),
      SatisfiesProperty1 (evalNetlistWT (qftNetlist 3) hwt) :=
    ⟨qftNetlist_wellTyped 3, qftNetlist_satisfiesProperty1 3⟩
  exact ⟨hnodup, hsat, (theorem1_structural_correctness (qftNetlist 3) hnodup).mp hsat⟩

end Papers.arxiv_2301_00737
