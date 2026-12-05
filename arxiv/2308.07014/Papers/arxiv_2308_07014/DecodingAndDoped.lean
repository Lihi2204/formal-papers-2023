module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nai-Hui Chia, Ching-Yi Lai, Han-Hsuan Lin,
   "Efficient learning of $t$-doped stabilizer states with single-copy measurements",
   arXiv:2308.07014, https://arxiv.org/abs/2308.07014, DOI:
   https://doi.org/10.22331/q-2024-02-12-1250. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07014.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stabilizer Decoding Circuits and $t$-Doped Stabilizer Dimension (`arXiv:2308.07014` §2)

This module proves the structural stabilizer lemmas of Section 2 of `arXiv:2308.07014`:

* **Lemma 1 (`\label{cor:decoding}`, `main.tex:313-320`)**: Every $n$-qubit state
  $|\psi\rangle \in C(\mathcal{S})$ with $|\mathcal{S}| = 2^r$ satisfies
  $|\psi\rangle = V(|0\rangle^{\otimes r} \otimes |\phi\rangle)$ for an $(n-r)$-qubit state
  $|\phi\rangle$ and a Clifford circuit $V$ constructible in $O(r n^2)$ elementary operations
  (with $O(rn)$ gates) from any $r$ independent generators of $\mathcal{S}$.
* **Lemma 3 (`\label{lem:doped}`, `main.tex:334-336`)**: Every $n$-qubit $t$-doped stabilizer
  state has stabilizer dimension at least $n - 2t$.

## Main definitions

* `Papers.arxiv_2308_07014.singleZPauli`: the single-qubit Pauli operator $+Z_q$.
* `Papers.arxiv_2308_07014.decodingCircuitOfGenerators`: constructive $O(rn^2)$-time
  symplectic Clifford decoding circuit mapping $r$ independent stabilizer generators to
  $Z_0, \dots, Z_{r-1}$.
* `Papers.arxiv_2308_07014.encodingCircuitOfGenerators`: inverse encoding Clifford circuit $V$.

## Main results

* `Papers.arxiv_2308_07014.lemma_decoding`: Lemma 1.
* `Papers.arxiv_2308_07014.lemma_doped`: Lemma 3.
-/

public section

namespace Papers.arxiv_2308_07014

open InformationTheory.Coding Cslib.Quantum Matrix Finset Submodule
open scoped BigOperators

noncomputable section

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma zmod4_cases (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide

/-! ### 1. Single-qubit $Z$ Paulis and Clifford gate support invariance -/

/-- The single-qubit Pauli operator $+Z_q$ on qubit `q : Fin n`. -/
def singleZPauli {n : ℕ} (q : Fin n) : PauliOp (Fin n) :=
  PauliOp.pauliZ (Pi.single q 1)

@[simp] theorem singleZPauli_phase {n : ℕ} (q : Fin n) : (singleZPauli q).phase = 0 := by
  simp [singleZPauli]
@[simp] theorem singleZPauli_xVec {n : ℕ} (q : Fin n) : (singleZPauli q).xVec = 0 := by
  simp [singleZPauli]
@[simp] theorem singleZPauli_zVec {n : ℕ} (q : Fin n) :
    (singleZPauli q).zVec = Pi.single q 1 := by
  simp [singleZPauli]

theorem singleZPauli_mul_self {n : ℕ} (q : Fin n) :
    singleZPauli q * singleZPauli q = 1 := by
  ext j
  · simp [singleZPauli]
  · simp [singleZPauli]
  · simp [singleZPauli, zmod2_add_self]

/-- Predicate asserting that a Clifford gate only acts on qubits with index `≥ k`. -/
def CliffordGate.OnSuffix {n : ℕ} (k : ℕ) : CliffordGate n → Prop
  | .hadamard q => k ≤ q.1
  | .phase q => k ≤ q.1
  | .cnot c t _ => k ≤ c.1 ∧ k ≤ t.1

/-- Predicate asserting that every gate in a Clifford circuit only acts on qubits `≥ k`. -/
def CliffordCircuit.OnSuffix {n : ℕ} (k : ℕ) (C : CliffordCircuit n) : Prop :=
  ∀ g ∈ C, g.OnSuffix k

theorem CliffordCircuit.onSuffix_nil {n : ℕ} (k : ℕ) :
    CliffordCircuit.OnSuffix (n := n) k [] := fun _ h ↦ by simp at h

theorem CliffordCircuit.onSuffix_append {n k : ℕ} {C₁ C₂ : CliffordCircuit n}
    (h₁ : CliffordCircuit.OnSuffix k C₁) (h₂ : CliffordCircuit.OnSuffix k C₂) :
    CliffordCircuit.OnSuffix k (C₁ ++ C₂) := fun g hg ↦
  (List.mem_append.mp hg).elim (h₁ g) (h₂ g)

theorem CliffordCircuit.onSuffix_mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {C : CliffordCircuit n}
    (hC : CliffordCircuit.OnSuffix k₂ C) : CliffordCircuit.OnSuffix k₁ C := fun g hg ↦ by
  cases g with
  | hadamard q => exact le_trans hk (hC _ hg)
  | phase q => exact le_trans hk (hC _ hg)
  | cnot c t _ => exact ⟨le_trans hk (hC _ hg).1, le_trans hk (hC _ hg).2⟩

theorem CliffordCircuit.conjPauli_prefix_eq {n k : ℕ} {C : CliffordCircuit n}
    (hC : CliffordCircuit.OnSuffix k C) (P : PauliOp (Fin n)) {j : Fin n} (hj : j.1 < k) :
    (CliffordCircuit.conjPauli C P).xVec j = P.xVec j ∧
      (CliffordCircuit.conjPauli C P).zVec j = P.zVec j := by
  induction C generalizing P with
  | nil => simp
  | cons g C ih =>
      have h1 := ih (fun x hx ↦ hC x (List.mem_cons_of_mem g hx)) (g.conjPauli P)
      have hg := hC g List.mem_cons_self
      rw [CliffordCircuit.conjPauli_cons, h1.1, h1.2]
      cases g with
      | hadamard q =>
          have hne : j ≠ q := fun h ↦ by subst h; exact absurd hg (not_le.mpr hj)
          simp [Function.update_of_ne hne]
      | phase q =>
          have hne : j ≠ q := fun h ↦ by subst h; exact absurd hg (not_le.mpr hj)
          simp [Function.update_of_ne hne]
      | cnot c t _ =>
          have hjt : j ≠ t := fun h ↦ by subst h; exact absurd hg.2 (not_le.mpr hj)
          have hjc : j ≠ c := fun h ↦ by subst h; exact absurd hg.1 (not_le.mpr hj)
          simp [Function.update_of_ne hjt, Function.update_of_ne hjc]

theorem CliffordCircuit.conjPauli_inv_prefix_zero {n k : ℕ} {C : CliffordCircuit n}
    (hC : CliffordCircuit.OnSuffix k C) {P : PauliOp (Fin n)}
    (hP : ∀ j : Fin n, j.1 < k → P.xVec j = 0 ∧ P.zVec j = 0) :
    ∀ j : Fin n, j.1 < k →
      (CliffordCircuit.conjPauli C.inv P).xVec j = 0 ∧
      (CliffordCircuit.conjPauli C.inv P).zVec j = 0 := by
  intro j hj
  have h := CliffordCircuit.conjPauli_prefix_eq hC (CliffordCircuit.conjPauli C.inv P) hj
  rw [CliffordCircuit.conjPauli_conjPauli_inv] at h
  exact ⟨h.1.symm.trans (hP j hj).1, h.2.symm.trans (hP j hj).2⟩

theorem CliffordGate.conjPauli_singleZ_of_lt {n : ℕ} {k : ℕ} {g : CliffordGate n}
    (hg : g.OnSuffix k) {j : Fin n} (hj : j.1 < k) :
    g.conjPauli (singleZPauli j) = singleZPauli j := by
  cases g with
  | hadamard q =>
      have hne : q ≠ j := fun h ↦ by subst h; exact absurd hg (not_le.mpr hj)
      ext i
      · simp [Pi.single_eq_of_ne hne]
      · simp only [conjPauli_hadamard_xVec, singleZPauli_xVec, singleZPauli_zVec, Pi.zero_apply]
        by_cases hi : i = q
        · subst hi; simp [Pi.single_eq_of_ne hne]
        · simp [Function.update_of_ne hi]
      · simp only [conjPauli_hadamard_zVec, singleZPauli_xVec, singleZPauli_zVec, Pi.zero_apply]
        by_cases hi : i = q
        · subst hi; simp [Pi.single_eq_of_ne hne]
        · simp [Function.update_of_ne hi]
  | phase q =>
      ext i
      · simp
      · simp
      · simp only [conjPauli_phase_zVec, singleZPauli_xVec, singleZPauli_zVec, Pi.zero_apply,
          zero_add]
        by_cases hi : i = q <;> simp [hi]
  | cnot c t hct =>
      have htj : t ≠ j := fun h ↦ by subst h; exact absurd hg.2 (not_le.mpr hj)
      ext i
      · simp
      · simp only [conjPauli_cnot_xVec, singleZPauli_xVec, Pi.zero_apply, add_zero]
        by_cases hi : i = t <;> simp [hi]
      · simp only [conjPauli_cnot_zVec, singleZPauli_zVec]
        by_cases hi : i = c
        · subst hi; simp [Pi.single_eq_of_ne htj]
        · simp [Function.update_of_ne hi]

theorem CliffordCircuit.conjPauli_singleZ_of_lt {n : ℕ} {k : ℕ} {C : CliffordCircuit n}
    (hC : CliffordCircuit.OnSuffix k C) {j : Fin n} (hj : j.1 < k) :
    CliffordCircuit.conjPauli C (singleZPauli j) = singleZPauli j := by
  induction C with
  | nil => simp
  | cons g C ih =>
      rw [CliffordCircuit.conjPauli_cons,
        g.conjPauli_singleZ_of_lt (hC g List.mem_cons_self) hj]
      exact ih fun g' hg' ↦ hC g' (List.mem_cons_of_mem g hg')

theorem CliffordCircuit.conjPauli_prefix_zero {n : ℕ} {k : ℕ} {C : CliffordCircuit n}
    (hC : CliffordCircuit.OnSuffix k C) {P : PauliOp (Fin n)}
    (hP : ∀ j : Fin n, j.1 < k → P.xVec j = 0 ∧ P.zVec j = 0) :
    ∀ j : Fin n, j.1 < k →
      (CliffordCircuit.conjPauli C P).xVec j = 0 ∧ (CliffordCircuit.conjPauli C P).zVec j = 0 :=
  fun j hj ↦ let h := conjPauli_prefix_eq hC P hj; ⟨h.1.trans (hP j hj).1, h.2.trans (hP j hj).2⟩

/-! ### 2. Constructive single-Pauli standardization circuit (3n + 9 gates) -/

/-- Swap circuit on qubits `a ≠ b` built from 3 CNOT gates. -/
def swapCircuit {n : ℕ} (a b : Fin n) (hab : a ≠ b) : CliffordCircuit n :=
  [.cnot a b hab, .cnot b a hab.symm, .cnot a b hab]

private lemma swapCircuit_conjPauli_xVec {n : ℕ} (a b : Fin n) (hab : a ≠ b) (P : PauliOp (Fin n)) :
    (CliffordCircuit.conjPauli (swapCircuit a b hab) P).xVec =
      P.xVec ∘ Equiv.swap a b := by
  ext j
  simp only [swapCircuit, CliffordCircuit.conjPauli_cons, CliffordCircuit.conjPauli_nil,
    CliffordGate.conjPauli_cnot_xVec, Function.comp_apply]
  by_cases hja : j = a
  · rw [hja]
    simp only [Function.update_of_ne hab, Function.update_self, Equiv.swap_apply_left]
    rw [add_comm (P.xVec a), add_assoc, zmod2_add_self, add_zero]
  · by_cases hjb : j = b
    · rw [hjb]
      simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm,
        Equiv.swap_apply_right]
      have h1 : P.xVec b + P.xVec b = 0 := zmod2_add_self _
      have h2 : P.xVec a + P.xVec a = 0 := zmod2_add_self _
      calc P.xVec b + P.xVec a + (P.xVec a + (P.xVec b + P.xVec a))
          = (P.xVec b + P.xVec b) + (P.xVec a + P.xVec a) + P.xVec a := by ring
        _ = P.xVec a := by rw [h1, h2]; ring
    · simp [Function.update_of_ne hja, Function.update_of_ne hjb,
        Equiv.swap_apply_of_ne_of_ne hja hjb]

private lemma swapCircuit_conjPauli_zVec {n : ℕ} (a b : Fin n) (hab : a ≠ b) (P : PauliOp (Fin n)) :
    (CliffordCircuit.conjPauli (swapCircuit a b hab) P).zVec =
      P.zVec ∘ Equiv.swap a b := by
  ext j
  simp only [swapCircuit, CliffordCircuit.conjPauli_cons, CliffordCircuit.conjPauli_nil,
    CliffordGate.conjPauli_cnot_zVec, Function.comp_apply]
  by_cases hja : j = a
  · rw [hja]
    simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm,
      Equiv.swap_apply_left]
    have h1 : P.zVec a + P.zVec a = 0 := zmod2_add_self _
    have h2 : P.zVec b + P.zVec b = 0 := zmod2_add_self _
    calc P.zVec a + P.zVec b + (P.zVec b + (P.zVec a + P.zVec b))
        = (P.zVec a + P.zVec a) + (P.zVec b + P.zVec b) + P.zVec b := by ring
      _ = P.zVec b := by rw [h1, h2]; ring
  · by_cases hjb : j = b
    · rw [hjb]
      simp only [Function.update_of_ne hab.symm, Function.update_self, Equiv.swap_apply_right]
      rw [add_comm (P.zVec b), add_assoc, zmod2_add_self, add_zero]
    · simp [Function.update_of_ne hja, Function.update_of_ne hjb,
        Equiv.swap_apply_of_ne_of_ne hja hjb]

/-- Local gate(s) on qubit `q` turning `I, X, Y, Z` into `I` or `Z` (at most 2 gates). -/
def toZGate {n : ℕ} (q : Fin n) (x z : ZMod 2) : CliffordCircuit n :=
  if x = 0 then []
  else if z = 0 then [.hadamard q]
  else [.phase q, .hadamard q]

private lemma toZGate_length {n : ℕ} (q : Fin n) (x z : ZMod 2) :
    (toZGate q x z).length ≤ 2 := by
  unfold toZGate; split_ifs <;> simp

private lemma toZGate_onSuffix {n : ℕ} {k : ℕ} {q : Fin n} (hq : k ≤ q.1) (x z : ZMod 2) :
    CliffordCircuit.OnSuffix k (toZGate q x z) := by
  unfold toZGate
  split_ifs <;> intro g hg <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  · rcases hg with rfl; exact hq
  · rcases hg with rfl | rfl <;> exact hq

private lemma toZGate_conjPauli_self {n : ℕ} (q : Fin n) (P : PauliOp (Fin n)) :
    (CliffordCircuit.conjPauli (toZGate q (P.xVec q) (P.zVec q)) P).xVec q = 0 ∧
    (CliffordCircuit.conjPauli (toZGate q (P.xVec q) (P.zVec q)) P).zVec q =
      if P.xVec q = 0 ∧ P.zVec q = 0 then 0 else 1 := by
  rcases zmod2_cases (P.xVec q) with hx | hx <;> rcases zmod2_cases (P.zVec q) with hz | hz <;>
    simp [toZGate, hx, hz, zmod2_add_self]

private lemma toZGate_conjPauli_other {n : ℕ} (q : Fin n) (P : PauliOp (Fin n))
    {j : Fin n} (hj : j ≠ q) :
    (CliffordCircuit.conjPauli (toZGate q (P.xVec q) (P.zVec q)) P).xVec j = P.xVec j ∧
    (CliffordCircuit.conjPauli (toZGate q (P.xVec q) (P.zVec q)) P).zVec j = P.zVec j := by
  unfold toZGate
  split_ifs <;> simp [Function.update_of_ne hj]

/-- Turn all qubits `q` in list `qs` from `X`/`Y` into `Z` (leaving `I`/`Z` untouched). -/
def allToZCircuit {n : ℕ} (P : PauliOp (Fin n)) : List (Fin n) → CliffordCircuit n
  | [] => []
  | q :: qs => toZGate q (P.xVec q) (P.zVec q) ++ allToZCircuit P qs

private lemma allToZCircuit_length {n : ℕ} (P : PauliOp (Fin n)) (qs : List (Fin n)) :
    (allToZCircuit P qs).length ≤ 2 * qs.length := by
  induction qs with
  | nil => simp [allToZCircuit]
  | cons q qs ih =>
      simp only [allToZCircuit, List.length_append, List.length_cons]
      have hq := toZGate_length q (P.xVec q) (P.zVec q)
      omega

private lemma allToZCircuit_onSuffix {n : ℕ} {k : ℕ} (P : PauliOp (Fin n)) {qs : List (Fin n)}
    (hqs : ∀ q ∈ qs, k ≤ q.1) :
    CliffordCircuit.OnSuffix k (allToZCircuit P qs) := by
  induction qs with
  | nil => intro g hg; simp [allToZCircuit] at hg
  | cons q qs ih =>
      intro g hg
      simp only [allToZCircuit, List.mem_append] at hg
      rcases hg with hg | hg
      · exact toZGate_onSuffix (hqs q List.mem_cons_self) _ _ g hg
      · exact ih (fun q' hq' ↦ hqs q' (List.mem_cons_of_mem q hq')) g hg

private lemma allToZCircuit_conjPauli {n : ℕ} (P : PauliOp (Fin n)) {qs : List (Fin n)}
    (hnd : qs.Nodup) :
    ∀ j : Fin n,
      (j ∈ qs →
        (CliffordCircuit.conjPauli (allToZCircuit P qs) P).xVec j = 0 ∧
        (CliffordCircuit.conjPauli (allToZCircuit P qs) P).zVec j =
          if P.xVec j = 0 ∧ P.zVec j = 0 then 0 else 1) ∧
      (j ∉ qs →
        (CliffordCircuit.conjPauli (allToZCircuit P qs) P).xVec j = P.xVec j ∧
        (CliffordCircuit.conjPauli (allToZCircuit P qs) P).zVec j = P.zVec j) := by
  induction qs generalizing P with
  | nil =>
      intro j
      exact ⟨fun h ↦ (List.not_mem_nil h).elim, fun _ ↦ by simp [allToZCircuit]⟩
  | cons q qs ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hqnot, hnd'⟩
      let Cq := toZGate q (P.xVec q) (P.zVec q)
      let P' := CliffordCircuit.conjPauli Cq P
      have hP'_eq : ∀ j ∈ qs, P'.xVec j = P.xVec j ∧ P'.zVec j = P.zVec j := by
        intro j hj
        have hne : j ≠ q := fun h ↦ hqnot (h ▸ hj)
        exact toZGate_conjPauli_other q P hne
      have hcirc_eq : allToZCircuit P qs = allToZCircuit P' qs := by
        have haux : ∀ (l : List (Fin n)), (∀ j ∈ l, P'.xVec j = P.xVec j ∧ P'.zVec j = P.zVec j) →
            allToZCircuit P l = allToZCircuit P' l := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons r rs ihr =>
              intro hl
              have hr := hl r List.mem_cons_self
              simp only [allToZCircuit, hr.1, hr.2]
              congr 1
              exact ihr fun j hj ↦ hl j (List.mem_cons_of_mem r hj)
        exact haux qs hP'_eq
      intro j
      have hstep : CliffordCircuit.conjPauli (allToZCircuit P (q :: qs)) P =
          CliffordCircuit.conjPauli (allToZCircuit P' qs) P' := by
        simp only [allToZCircuit, CliffordCircuit.conjPauli_append, hcirc_eq, Cq, P']
      rw [hstep]
      have ihj := ih P' hnd' j
      constructor
      · intro hj
        simp only [List.mem_cons] at hj
        rcases hj with hjq | hj'
        · rw [hjq]
          have h1 := (ih P' hnd' q).2 hqnot
          rw [h1.1, h1.2]
          exact toZGate_conjPauli_self q P
        · have h1 := ihj.1 hj'
          have h2 := hP'_eq j hj'
          rw [h1.1, h1.2, h2.1, h2.2]
          exact ⟨rfl, rfl⟩
      · intro hj
        simp only [List.mem_cons, not_or] at hj
        have h1 := ihj.2 hj.2
        have h2 := toZGate_conjPauli_other q P hj.1
        rw [h1.1, h1.2, h2.1, h2.2]
        exact ⟨rfl, rfl⟩

/-- Clear `zVec q` for all `q ∈ qs` (assuming `q₀ ∉ qs`) using `CNOT q q₀` gates. -/
def clearZCircuit {n : ℕ} (q₀ : Fin n) (z : Fin n → ZMod 2) : List (Fin n) → CliffordCircuit n
  | [] => []
  | q :: qs =>
      if h : q ≠ q₀ ∧ z q = 1 then
        .cnot q q₀ h.1 :: clearZCircuit q₀ z qs
      else clearZCircuit q₀ z qs

private lemma clearZCircuit_length {n : ℕ} (q₀ : Fin n) (z : Fin n → ZMod 2) (qs : List (Fin n)) :
    (clearZCircuit q₀ z qs).length ≤ qs.length := by
  induction qs with
  | nil => simp [clearZCircuit]
  | cons q qs ih =>
      unfold clearZCircuit
      split_ifs <;> simp only [List.length_cons] <;> omega

private lemma clearZCircuit_onSuffix {n : ℕ} {k : ℕ} {q₀ : Fin n} (hq₀ : k ≤ q₀.1)
    (z : Fin n → ZMod 2) {qs : List (Fin n)} (hqs : ∀ q ∈ qs, k ≤ q.1) :
    CliffordCircuit.OnSuffix k (clearZCircuit q₀ z qs) := by
  induction qs with
  | nil => intro g hg; simp [clearZCircuit] at hg
  | cons q qs ih =>
      intro g hg
      unfold clearZCircuit at hg
      split_ifs at hg with h
      · simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact ⟨hqs q List.mem_cons_self, hq₀⟩
        · exact ih (fun q' hq' ↦ hqs q' (List.mem_cons_of_mem q hq')) g hg
      · exact ih (fun q' hq' ↦ hqs q' (List.mem_cons_of_mem q hq')) g hg

private lemma clearZCircuit_conjPauli {n : ℕ} (q₀ : Fin n) (P : PauliOp (Fin n))
    (hPx : P.xVec = 0) (hPz₀ : P.zVec q₀ = 1) {qs : List (Fin n)} (hnd : qs.Nodup)
    (hq₀not : q₀ ∉ qs) :
    (CliffordCircuit.conjPauli (clearZCircuit q₀ P.zVec qs) P).xVec = 0 ∧
    ∀ j : Fin n,
      (CliffordCircuit.conjPauli (clearZCircuit q₀ P.zVec qs) P).zVec j =
        if j ∈ qs then 0 else P.zVec j := by
  induction qs generalizing P with
  | nil =>
      exact ⟨by simpa [clearZCircuit] using hPx, fun j ↦ by simp [clearZCircuit]⟩
  | cons q qs ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hqnot, hnd'⟩
      have hne : q ≠ q₀ := fun h ↦ hq₀not (h ▸ List.mem_cons_self)
      have hq₀not' : q₀ ∉ qs := fun h ↦ hq₀not (List.mem_cons_of_mem q h)
      by_cases hzq : P.zVec q = 1
      · let P' := (CliffordGate.cnot q q₀ hne).conjPauli P
        have hP'x : P'.xVec = 0 := by
          ext j; simp only [P', CliffordGate.conjPauli_cnot_xVec, hPx, Pi.zero_apply, add_zero]
          by_cases hj : j = q₀ <;> simp [hj]
        have hP'z₀ : P'.zVec q₀ = 1 := by
          simp [P', Function.update_of_ne hne.symm, hPz₀]
        have hP'z_rest : ∀ r ∈ qs, P'.zVec r = P.zVec r := by
          intro r hr
          have hrq : r ≠ q := fun h ↦ hqnot (h ▸ hr)
          simp [P', Function.update_of_ne hrq]
        have hcirc : clearZCircuit q₀ P.zVec qs = clearZCircuit q₀ P'.zVec qs := by
          have haux : ∀ (l : List (Fin n)), (∀ r ∈ l, P'.zVec r = P.zVec r) →
              clearZCircuit q₀ P.zVec l = clearZCircuit q₀ P'.zVec l := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons r rs ihr =>
                intro hl
                have hr := hl r List.mem_cons_self
                unfold clearZCircuit
                simp only [hr]
                split_ifs <;> simp [ihr fun r' hr' ↦ hl r' (List.mem_cons_of_mem r hr')]
          exact haux qs hP'z_rest
        have hstep : CliffordCircuit.conjPauli (clearZCircuit q₀ P.zVec (q :: qs)) P =
            CliffordCircuit.conjPauli (clearZCircuit q₀ P'.zVec qs) P' := by
          rw [clearZCircuit, dite_eq_left ⟨hne, hzq⟩, CliffordCircuit.conjPauli_cons, hcirc]
        rw [hstep]
        obtain ⟨hx_res, hz_res⟩ := ih P' hP'x hP'z₀ hnd' hq₀not'
        refine ⟨hx_res, fun j ↦ ?_⟩
        rw [hz_res j]
        by_cases hjq : j = q
        · subst hjq
          simp only [List.mem_cons, true_or, ↓reduceIte, hqnot, P',
            CliffordGate.conjPauli_cnot_zVec, Function.update_self, hzq, hPz₀, zmod2_add_self]
        · simp only [List.mem_cons, hjq, false_or]
          split_ifs with hjqs
          · rfl
          · simp [P', Function.update_of_ne hjq]
      · have hzq0 : P.zVec q = 0 := (zmod2_cases (P.zVec q)).resolve_right hzq
        have hstep : clearZCircuit q₀ P.zVec (q :: qs) = clearZCircuit q₀ P.zVec qs := by
          rw [clearZCircuit, dite_eq_right (fun h ↦ hzq h.2)]
        rw [hstep]
        obtain ⟨hx_res, hz_res⟩ := ih P hPx hPz₀ hnd' hq₀not'
        refine ⟨hx_res, fun j ↦ ?_⟩
        rw [hz_res j]
        by_cases hjq : j = q
        · subst hjq; simp [hqnot, hzq0]
        · simp [hjq]

/-- Circuit `[H q, S q, S q, H q]` implementing Pauli `X_q` (flips `-Z_q` to `+Z_q`). -/
def pauliXCircuit {n : ℕ} (q : Fin n) : CliffordCircuit n :=
  [.hadamard q, .phase q, .phase q, .hadamard q]

private lemma pauliXCircuit_conjPauli_negSingleZ {n : ℕ} (q : Fin n) :
    CliffordCircuit.conjPauli (pauliXCircuit q) (PauliOp.negOne * singleZPauli q) =
      singleZPauli q := by
  ext j
  · simp only [pauliXCircuit, CliffordCircuit.conjPauli_cons, CliffordCircuit.conjPauli_nil,
      CliffordGate.conjPauli_hadamard_phase, CliffordGate.conjPauli_phase_phase,
      CliffordGate.conjPauli_hadamard_xVec, CliffordGate.conjPauli_hadamard_zVec,
      CliffordGate.conjPauli_phase_xVec, CliffordGate.conjPauli_phase_zVec,
      PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.xVec_mul, PauliOp.xVec_negOne,
      PauliOp.zVec_mul, PauliOp.zVec_negOne, singleZPauli_phase, singleZPauli_xVec,
      singleZPauli_zVec, Pi.zero_apply, zero_add, add_zero, Function.update_self,
      Pi.single_eq_same, zmod2_add_self, Finset.sum_const_zero, zero_mul, ZMod.val_zero,
      Nat.cast_zero, mul_zero]
    decide
  · simp only [pauliXCircuit, CliffordCircuit.conjPauli_cons, CliffordCircuit.conjPauli_nil,
      CliffordGate.conjPauli_hadamard_xVec, CliffordGate.conjPauli_phase_xVec,
      CliffordGate.conjPauli_hadamard_zVec, CliffordGate.conjPauli_phase_zVec,
      PauliOp.xVec_mul, PauliOp.xVec_negOne, singleZPauli_xVec,
      PauliOp.zVec_mul, PauliOp.zVec_negOne, singleZPauli_zVec, zero_add]
    by_cases hj : j = q <;> simp [hj, zmod2_add_self]
  · simp only [pauliXCircuit, CliffordCircuit.conjPauli_cons, CliffordCircuit.conjPauli_nil,
      CliffordGate.conjPauli_hadamard_xVec, CliffordGate.conjPauli_phase_xVec,
      CliffordGate.conjPauli_hadamard_zVec, CliffordGate.conjPauli_phase_zVec,
      PauliOp.xVec_mul, PauliOp.xVec_negOne, singleZPauli_xVec,
      PauliOp.zVec_mul, PauliOp.zVec_negOne, singleZPauli_zVec, zero_add]
    by_cases hj : j = q <;> simp [hj, zmod2_add_self]

/-- Explicit Clifford circuit on qubits `≥ k` mapping a single Hermitian Pauli `P`
(supported on qubits `≥ k` with nontrivial symplectic vector) to `+Z_k`, using `≤ 3n + 9` gates. -/
def standardizeOnePauli {n : ℕ} (k : ℕ) (hk : k < n) (P : PauliOp (Fin n)) :
    CliffordCircuit n :=
  let q₀ : Fin n := ⟨k, hk⟩
  let suffix : List (Fin n) := (List.finRange n).filter fun q ↦ k ≤ q.1
  let cSwap : CliffordCircuit n :=
    match suffix.find? fun q ↦ P.xVec q ≠ 0 ∨ P.zVec q ≠ 0 with
    | none => []
    | some p => if h : p = q₀ then [] else swapCircuit q₀ p (Ne.symm h)
  let P₁ := CliffordCircuit.conjPauli cSwap P
  let cToZ : CliffordCircuit n := allToZCircuit P₁ suffix
  let P₂ := CliffordCircuit.conjPauli cToZ P₁
  let gtSuffix : List (Fin n) := (List.finRange n).filter fun q ↦ k < q.1
  let cClear : CliffordCircuit n := clearZCircuit q₀ P₂.zVec gtSuffix
  let P₃ := CliffordCircuit.conjPauli cClear P₂
  let cSign : CliffordCircuit n := if P₃.phase = 2 then pauliXCircuit q₀ else []
  cSwap ++ cToZ ++ cClear ++ cSign

theorem length_standardizeOnePauli_le {n : ℕ} (k : ℕ) (hk : k < n) (P : PauliOp (Fin n)) :
    (standardizeOnePauli k hk P).length ≤ 3 * n + 9 := by
  let q₀ : Fin n := ⟨k, hk⟩
  let suffix : List (Fin n) := (List.finRange n).filter fun q ↦ k ≤ q.1
  let gtSuffix : List (Fin n) := (List.finRange n).filter fun q ↦ k < q.1
  let cSwap : CliffordCircuit n :=
    match suffix.find? fun q ↦ P.xVec q ≠ 0 ∨ P.zVec q ≠ 0 with
    | none => []
    | some p => if h : p = q₀ then [] else swapCircuit q₀ p (Ne.symm h)
  let P₁ := CliffordCircuit.conjPauli cSwap P
  let cToZ := allToZCircuit P₁ suffix
  let P₂ := CliffordCircuit.conjPauli cToZ P₁
  let cClear := clearZCircuit q₀ P₂.zVec gtSuffix
  let P₃ := CliffordCircuit.conjPauli cClear P₂
  let cSign : CliffordCircuit n := if P₃.phase = 2 then pauliXCircuit q₀ else []
  have hdef : standardizeOnePauli k hk P = cSwap ++ cToZ ++ cClear ++ cSign := rfl
  rw [hdef]
  simp only [List.length_append]
  have h1 : cSwap.length ≤ 3 := by
    dsimp only [cSwap]
    split
    · simp
    · split_ifs <;> simp [swapCircuit]
  have hlen_suf : suffix.length ≤ n := (List.length_filter_le _ _).trans (by simp)
  have hlen_gt : gtSuffix.length ≤ n := (List.length_filter_le _ _).trans (by simp)
  have h2 : cToZ.length ≤ 2 * n :=
    (allToZCircuit_length P₁ suffix).trans (Nat.mul_le_mul_left 2 hlen_suf)
  have h3 : cClear.length ≤ n := (clearZCircuit_length q₀ P₂.zVec gtSuffix).trans hlen_gt
  have h4 : cSign.length ≤ 4 := by
    dsimp only [cSign]; split_ifs <;> simp [pauliXCircuit]
  omega

theorem onSuffix_standardizeOnePauli {n : ℕ} (k : ℕ) (hk : k < n) (P : PauliOp (Fin n)) :
    CliffordCircuit.OnSuffix k (standardizeOnePauli k hk P) := by
  unfold standardizeOnePauli
  dsimp only
  intro g hg
  simp only [List.mem_append] at hg
  have hq₀ : k ≤ (⟨k, hk⟩ : Fin n).1 := le_rfl
  rcases hg with ((hg | hg) | hg) | hg
  · split at hg
    · simp at hg
    · rename_i p hp
      have hp_mem : p ∈ (List.finRange n).filter fun q ↦ k ≤ q.1 := List.mem_of_find?_eq_some hp
      have hp_ge : k ≤ p.1 := by simpa using (List.mem_filter.mp hp_mem).2
      split_ifs at hg with h
      · simp at hg
      · simp only [swapCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact ⟨hq₀, hp_ge⟩
        · exact ⟨hp_ge, hq₀⟩
        · exact ⟨hq₀, hp_ge⟩
  · exact allToZCircuit_onSuffix _ (fun q hq ↦ by simpa using (List.mem_filter.mp hq).2) g hg
  · exact clearZCircuit_onSuffix hq₀ _
      (fun q hq ↦ Nat.le_of_lt (by simpa using (List.mem_filter.mp hq).2)) g hg
  · split_ifs at hg
    · simp only [pauliXCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> exact hq₀
    · simp at hg

theorem conjPauli_standardizeOnePauli {n : ℕ} (k : ℕ) (hk : k < n) {P : PauliOp (Fin n)}
    (hsq : P * P = 1) (hpre : ∀ j : Fin n, j.1 < k → P.xVec j = 0 ∧ P.zVec j = 0)
    (hne : P.symplecticVec ≠ 0) :
    CliffordCircuit.conjPauli (standardizeOnePauli k hk P) P = singleZPauli ⟨k, hk⟩ := by
  let q₀ : Fin n := ⟨k, hk⟩
  let suffix : List (Fin n) := (List.finRange n).filter fun q ↦ k ≤ q.1
  let gtSuffix : List (Fin n) := (List.finRange n).filter fun q ↦ k < q.1
  have hsuf_nd : suffix.Nodup := (List.nodup_finRange n).filter _
  have hgt_nd : gtSuffix.Nodup := (List.nodup_finRange n).filter _
  have hmem_suf : ∀ j : Fin n, j ∈ suffix ↔ k ≤ j.1 := fun j ↦ by
    simp [suffix]
  have hmem_gt : ∀ j : Fin n, j ∈ gtSuffix ↔ k < j.1 := fun j ↦ by
    simp [gtSuffix]
  have hex_supp : ∃ q ∈ suffix, P.xVec q ≠ 0 ∨ P.zVec q ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext j
    · by_cases hj : j.1 < k
      · simp [PauliOp.symplecticVec_apply, (hpre j hj).1]
      · simp [PauliOp.symplecticVec_apply, (hall j ((hmem_suf j).mpr (Nat.le_of_not_lt hj))).1]
    · by_cases hj : j.1 < k
      · simp [PauliOp.symplecticVec_apply, (hpre j hj).2]
      · simp [PauliOp.symplecticVec_apply, (hall j ((hmem_suf j).mpr (Nat.le_of_not_lt hj))).2]
  have hfind_ne : (suffix.find? fun q ↦ P.xVec q ≠ 0 ∨ P.zVec q ≠ 0) ≠ none := by
    rw [ne_eq, List.find?_eq_none]
    push Not
    rcases hex_supp with ⟨q, hq, hqne⟩
    exact ⟨q, hq, by simpa using hqne⟩
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hfind_ne
  have hp_mem : p ∈ suffix := List.mem_of_find?_eq_some hp
  have hp_pred : P.xVec p ≠ 0 ∨ P.zVec p ≠ 0 := by
    have := List.find?_some hp
    simpa using this
  let cSwap : CliffordCircuit n :=
    match suffix.find? fun q ↦ P.xVec q ≠ 0 ∨ P.zVec q ≠ 0 with
    | none => []
    | some p => if h : p = q₀ then [] else swapCircuit q₀ p (Ne.symm h)
  let P₁ := CliffordCircuit.conjPauli cSwap P
  have hP₁_pre : ∀ j : Fin n, j.1 < k → P₁.xVec j = 0 ∧ P₁.zVec j = 0 := by
    refine CliffordCircuit.conjPauli_prefix_zero ?_ hpre
    intro g hg
    dsimp only [cSwap] at hg
    rw [hp] at hg
    dsimp only at hg
    split_ifs at hg with h
    · simp at hg
    · have hp_ge : k ≤ p.1 := (hmem_suf p).mp hp_mem
      simp only [swapCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨le_rfl, hp_ge⟩
      · exact ⟨hp_ge, le_rfl⟩
      · exact ⟨le_rfl, hp_ge⟩
  have hP₁_q₀ : P₁.xVec q₀ ≠ 0 ∨ P₁.zVec q₀ ≠ 0 := by
    dsimp only [P₁, cSwap]
    rw [hp]
    dsimp only
    split_ifs with h
    · subst h; simpa using hp_pred
    · rw [swapCircuit_conjPauli_xVec, swapCircuit_conjPauli_zVec]
      simpa using hp_pred
  let cToZ := allToZCircuit P₁ suffix
  let P₂ := CliffordCircuit.conjPauli cToZ P₁
  have hP₂_all := allToZCircuit_conjPauli P₁ hsuf_nd
  have hP₂_x : P₂.xVec = 0 := by
    ext j
    by_cases hj : j.1 < k
    · have hnot : j ∉ suffix := fun h ↦ absurd ((hmem_suf j).mp h) (not_le.mpr hj)
      rw [(hP₂_all j).2 hnot |>.1, (hP₁_pre j hj).1]
      rfl
    · exact (hP₂_all j).1 ((hmem_suf j).mpr (Nat.le_of_not_lt hj)) |>.1
  have hP₂_z_pre : ∀ j : Fin n, j.1 < k → P₂.zVec j = 0 := by
    intro j hj
    have hnot : j ∉ suffix := fun h ↦ absurd ((hmem_suf j).mp h) (not_le.mpr hj)
    rw [(hP₂_all j).2 hnot |>.2, (hP₁_pre j hj).2]
  have hP₂_z₀ : P₂.zVec q₀ = 1 := by
    have h1 := (hP₂_all q₀).1 ((hmem_suf q₀).mpr le_rfl) |>.2
    rw [h1]
    have hnot : ¬ (P₁.xVec q₀ = 0 ∧ P₁.zVec q₀ = 0) := fun h ↦ hP₁_q₀.elim (· h.1) (· h.2)
    rw [ite_eq_right hnot]
  let cClear := clearZCircuit q₀ P₂.zVec gtSuffix
  let P₃ := CliffordCircuit.conjPauli cClear P₂
  have hq₀_not_gt : q₀ ∉ gtSuffix := by simp [gtSuffix, q₀]
  obtain ⟨hP₃_x, hP₃_z⟩ := clearZCircuit_conjPauli q₀ P₂ hP₂_x hP₂_z₀ hgt_nd hq₀_not_gt
  change P₃.xVec = 0 at hP₃_x
  have hP₃_zVec : P₃.zVec = Pi.single q₀ 1 := by
    ext j
    rw [hP₃_z j]
    by_cases hjq : j = q₀
    · subst hjq; simp [hq₀_not_gt, hP₂_z₀]
    · rw [Pi.single_eq_of_ne hjq]
      by_cases hgt : k < j.1
      · simp [(hmem_gt j).mpr hgt]
      · have hlt : j.1 < k := by
          have hne_val : j.1 ≠ k := fun h ↦ hjq (Fin.ext h)
          omega
        have hnot : j ∉ gtSuffix := fun h ↦ hgt ((hmem_gt j).mp h)
        simp [hnot, hP₂_z_pre j hlt]
  have hP₃_sq : P₃ * P₃ = 1 := by
    have h1 : P₃ = CliffordCircuit.conjPauli (cSwap ++ cToZ ++ cClear) P := by
      simp [P₃, P₂, P₁]
    rw [h1, ← CliffordCircuit.conjPauli_mul, hsq, CliffordCircuit.conjPauli_one]
  have hP₃_ph : P₃.phase = 0 ∨ P₃.phase = 2 := by
    have hsq_ph := congrArg PauliOp.phase hP₃_sq
    simp only [PauliOp.phase_mul, hP₃_x, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      ZMod.val_zero, Nat.cast_zero, add_zero, PauliOp.phase_one] at hsq_ph
    have hdec : ∀ α : ZMod 4, α + α = 0 → α = 0 ∨ α = 2 := by decide
    exact hdec P₃.phase hsq_ph
  have hfull : CliffordCircuit.conjPauli (standardizeOnePauli k hk P) P =
      CliffordCircuit.conjPauli (if P₃.phase = 2 then pauliXCircuit q₀ else []) P₃ := by
    unfold standardizeOnePauli
    simp only [CliffordCircuit.conjPauli_append, q₀, suffix, cSwap, P₁, cToZ, P₂, gtSuffix,
      cClear, P₃]
  rw [hfull]
  rcases hP₃_ph with hph0 | hph2
  · have hne2 : P₃.phase ≠ 2 := by rw [hph0]; decide
    rw [ite_eq_right hne2, CliffordCircuit.conjPauli_nil]
    ext j
    · simp [hph0]
    · simp [congrFun hP₃_x j]
    · simp [congrFun hP₃_zVec j, q₀]
  · rw [ite_eq_left hph2]
    have hP₃_eq : P₃ = PauliOp.negOne * singleZPauli q₀ := by
      ext j
      · simp [hph2]
      · simp [hP₃_x]
      · simp [hP₃_zVec]
    rw [hP₃_eq]
    exact pauliXCircuit_conjPauli_negSingleZ q₀

/-! ### 3. Full recursive decoding circuit (`Lemma 1`) -/

/-- Recursive construction of the decoding Clifford circuit `W` (with explicit operation counter)
mapping `m` independent commuting Hermitian Pauli generators supported on qubits `≥ k` onto
`Z_k, ..., Z_{k + m - 1}` (`main.tex:313-320`). -/
def decodingCircuitAux {n : ℕ} :
    (k m : ℕ) → (hkm : k + m ≤ n) → (Fin m → PauliOp (Fin n)) → Costed (CliffordCircuit n)
  | _, 0, _, _ => ⟨[], 0⟩
  | k, m + 1, hkm, g =>
      let hk : k < n := by omega
      let q₀ : Fin n := ⟨k, hk⟩
      let C₁ := standardizeOnePauli k hk (g 0)
      let g' : Fin m → PauliOp (Fin n) := fun i ↦
        let h := CliffordCircuit.conjPauli C₁ (g i.succ)
        if h.zVec q₀ = 0 then h else singleZPauli q₀ * h
      let rest := decodingCircuitAux (k + 1) m (by omega) g'
      -- Step operations: finding support O(n), building C₁ (≤ 3n+9 gates), conjugating m rows
      -- across C₁ (O(1) per gate per row) and clearing zVec q₀ on m rows (O(m)):
      let stepOps := n + C₁.length * (m + 1) + m
      ⟨C₁ ++ rest.val, stepOps + rest.ops⟩

/-- Constructive decoding Clifford circuit `W` mapping `r` independent generators `g` of a rank-`r`
stabilizer group `𝒮` onto `Z_0, ..., Z_{r-1}`, paired with its explicit elementary-operation
count (`main.tex:313-320`). -/
def decodingCircuitOfGenerators {n r : ℕ} (hr : r ≤ n) (g : Fin r → PauliOp (Fin n)) :
    Costed (CliffordCircuit n) :=
  decodingCircuitAux 0 r (by omega) g

/-- Constructive encoding Clifford circuit `V = W†` for `Lemma 1`. -/
def encodingCircuitOfGenerators {n r : ℕ} (hr : r ≤ n) (g : Fin r → PauliOp (Fin n)) :
    Costed (CliffordCircuit n) :=
  let res := decodingCircuitOfGenerators hr g
  ⟨CliffordCircuit.inv res.val, res.ops + 3 * res.val.length⟩

private lemma decodingCircuitAux_length_le {n : ℕ} (k m : ℕ) (hkm : k + m ≤ n)
    (g : Fin m → PauliOp (Fin n)) :
    (decodingCircuitAux k m hkm g).val.length ≤ m * (3 * n + 9) := by
  induction m generalizing k with
  | zero => simp [decodingCircuitAux]
  | succ m ih =>
      simp only [decodingCircuitAux, List.length_append]
      have h1 := length_standardizeOnePauli_le k (by omega) (g 0)
      have h2 := ih (k + 1) (by omega) (fun i ↦
        let h := CliffordCircuit.conjPauli (standardizeOnePauli k (by omega) (g 0)) (g i.succ)
        if h.zVec ⟨k, by omega⟩ = 0 then h else singleZPauli ⟨k, by omega⟩ * h)
      nlinarith

private lemma decodingCircuitAux_ops_le {n : ℕ} (k m : ℕ) (hkm : k + m ≤ n)
    (g : Fin m → PauliOp (Fin n)) :
    (decodingCircuitAux k m hkm g).ops ≤ m * (14 * n ^ 2) := by
  induction m generalizing k with
  | zero => simp [decodingCircuitAux]
  | succ m ih =>
      simp only [decodingCircuitAux]
      have hn : 1 ≤ n := by omega
      have hmn : m + 1 ≤ n := by omega
      have h1 := length_standardizeOnePauli_le k (by omega) (g 0)
      have h2 := ih (k + 1) (by omega) (fun i ↦
        let h := CliffordCircuit.conjPauli (standardizeOnePauli k (by omega) (g 0)) (g i.succ)
        if h.zVec ⟨k, by omega⟩ = 0 then h else singleZPauli ⟨k, by omega⟩ * h)
      have hstep : n + (standardizeOnePauli k (by omega) (g 0)).length * (m + 1) + m ≤
          14 * n ^ 2 := by
        have hlen_le : (standardizeOnePauli k (by omega) (g 0)).length ≤ 12 * n := by omega
        have hprod : (standardizeOnePauli k (by omega) (g 0)).length * (m + 1) ≤ 12 * n * n :=
          Nat.mul_le_mul hlen_le hmn
        nlinarith
      nlinarith

private lemma decodingCircuitAux_onSuffix {n : ℕ} (k m : ℕ) (hkm : k + m ≤ n)
    (g : Fin m → PauliOp (Fin n)) :
    CliffordCircuit.OnSuffix k (decodingCircuitAux k m hkm g).val := by
  induction m generalizing k with
  | zero => intro _ hg; simp [decodingCircuitAux] at hg
  | succ m ih =>
      intro gate hg
      simp only [decodingCircuitAux, List.mem_append] at hg
      rcases hg with hg | hg
      · exact onSuffix_standardizeOnePauli k (by omega) (g 0) gate hg
      · have hsuf := ih (k + 1) (by omega) _ gate hg
        cases gate with
        | hadamard q => exact Nat.le_of_succ_le hsuf
        | phase q => exact Nat.le_of_succ_le hsuf
        | cnot c t _ => exact ⟨Nat.le_of_succ_le hsuf.1, Nat.le_of_succ_le hsuf.2⟩

theorem decodingCircuitOfGenerators_length_le {n r : ℕ} (hr : r ≤ n)
    (g : Fin r → PauliOp (Fin n)) :
    (decodingCircuitOfGenerators hr g).val.length ≤ r * (3 * n + 9) :=
  decodingCircuitAux_length_le 0 r (by omega) g

theorem decodingCircuitOfGenerators_ops_le {n r : ℕ} (hr : r ≤ n)
    (g : Fin r → PauliOp (Fin n)) :
    (decodingCircuitOfGenerators hr g).ops ≤ r * (14 * n ^ 2) :=
  decodingCircuitAux_ops_le 0 r (by omega) g

theorem encodingCircuitOfGenerators_length_le {n r : ℕ} (hr : r ≤ n)
    (g : Fin r → PauliOp (Fin n)) :
    (encodingCircuitOfGenerators hr g).val.length ≤ 3 * r * (3 * n + 9) := by
  simp only [encodingCircuitOfGenerators]
  refine (CliffordCircuit.length_inv_le _).trans ?_
  have h := decodingCircuitOfGenerators_length_le hr g
  nlinarith

theorem encodingCircuitOfGenerators_ops_le {n r : ℕ} (hr : r ≤ n)
    (g : Fin r → PauliOp (Fin n)) :
    (encodingCircuitOfGenerators hr g).ops ≤ 50 * r * n ^ 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp [encodingCircuitOfGenerators, decodingCircuitOfGenerators, decodingCircuitAux]
  · have hn : 1 ≤ n := by omega
    simp only [encodingCircuitOfGenerators]
    have h1 : (decodingCircuitOfGenerators hr g).ops ≤ r * (14 * n ^ 2) :=
      decodingCircuitAux_ops_le 0 r (by omega) g
    have h2 := decodingCircuitOfGenerators_length_le hr g
    nlinarith

private lemma decodingCircuitAux_maps_span {n : ℕ} (k m : ℕ) (hkm : k + m ≤ n)
    (g : Fin m → PauliOp (Fin n))
    (hsq : ∀ i, g i * g i = 1)
    (hcomm : ∀ i j, Commute (g i) (g j))
    (hind : LinearIndependent (ZMod 2) (fun i ↦ (g i).symplecticVec))
    (hpre : ∀ i, ∀ j : Fin n, j.1 < k → (g i).xVec j = 0 ∧ (g i).zVec j = 0) :
    let W := (decodingCircuitAux k m hkm g).val
    ∀ t : Fin m,
      singleZPauli ⟨k + t.1, by omega⟩ ∈
        Subgroup.closure (Set.range fun i ↦ CliffordCircuit.conjPauli W (g i)) := by
  induction m generalizing k with
  | zero => intro W t; exact Fin.elim0 t
  | succ m ih =>
      intro W
      have hk : k < n := by omega
      let q₀ : Fin n := ⟨k, hk⟩
      let C₁ := standardizeOnePauli k hk (g 0)
      let g' : Fin m → PauliOp (Fin n) := fun i ↦
        let h := CliffordCircuit.conjPauli C₁ (g i.succ)
        if h.zVec q₀ = 0 then h else singleZPauli q₀ * h
      let C₂ := (decodingCircuitAux (k + 1) m (by omega) g').val
      have hW : W = C₁ ++ C₂ := rfl
      have hC₁_suf : CliffordCircuit.OnSuffix k C₁ := onSuffix_standardizeOnePauli k hk (g 0)
      have hC₂_suf : CliffordCircuit.OnSuffix (k + 1) C₂ :=
        decodingCircuitAux_onSuffix (k + 1) m (by omega) g'
      have hg0_ne : (g 0).symplecticVec ≠ 0 := hind.ne_zero 0
      have hC₁_g0 : CliffordCircuit.conjPauli C₁ (g 0) = singleZPauli q₀ :=
        conjPauli_standardizeOnePauli k hk (hsq 0) (hpre 0) hg0_ne
      have hh_comm : ∀ i : Fin m,
          Commute (singleZPauli q₀) (CliffordCircuit.conjPauli C₁ (g i.succ)) := by
        intro i
        rw [← hC₁_g0, commute_iff_eq, ← CliffordCircuit.conjPauli_mul,
          ← CliffordCircuit.conjPauli_mul, (hcomm 0 i.succ).eq]
      have hh_x0 : ∀ i : Fin m, (CliffordCircuit.conjPauli C₁ (g i.succ)).xVec q₀ = 0 := by
        intro i
        have hc := (PauliOp.commute_iff_symplecticInner_eq_zero _ _).mp (hh_comm i)
        rw [PauliOp.symplecticInner_def] at hc
        have hsingle :
            (∑ j : Fin n, (((singleZPauli q₀).symplecticVec j).1 *
                ((CliffordCircuit.conjPauli C₁ (g i.succ)).symplecticVec j).2 +
              ((singleZPauli q₀).symplecticVec j).2 *
                ((CliffordCircuit.conjPauli C₁ (g i.succ)).symplecticVec j).1)) =
              (CliffordCircuit.conjPauli C₁ (g i.succ)).xVec q₀ := by
          rw [Finset.sum_eq_single q₀]
          · simp [PauliOp.symplecticVec_apply]
          · intro j _ hne
            simp [PauliOp.symplecticVec_apply, Pi.single_eq_of_ne hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsingle] at hc
        exact hc
      have hg'_sq : ∀ i : Fin m, g' i * g' i = 1 := by
        intro i
        dsimp only [g']
        have hhi : CliffordCircuit.conjPauli C₁ (g i.succ) *
            CliffordCircuit.conjPauli C₁ (g i.succ) = 1 := by
          rw [← CliffordCircuit.conjPauli_mul, hsq i.succ, CliffordCircuit.conjPauli_one]
        split_ifs
        · exact hhi
        · calc singleZPauli q₀ * CliffordCircuit.conjPauli C₁ (g i.succ) *
                (singleZPauli q₀ * CliffordCircuit.conjPauli C₁ (g i.succ))
              = (singleZPauli q₀ * singleZPauli q₀) *
                  (CliffordCircuit.conjPauli C₁ (g i.succ) *
                    CliffordCircuit.conjPauli C₁ (g i.succ)) := by
                  rw [mul_assoc, ← mul_assoc (CliffordCircuit.conjPauli C₁ (g i.succ)),
                    (hh_comm i).symm.eq]; simp only [mul_assoc]
            _ = 1 := by rw [singleZPauli_mul_self, hhi, mul_one]
      have hg'_comm : ∀ i j : Fin m, Commute (g' i) (g' j) := by
        intro i j
        have hij : Commute (CliffordCircuit.conjPauli C₁ (g i.succ))
            (CliffordCircuit.conjPauli C₁ (g j.succ)) := by
          rw [commute_iff_eq, ← CliffordCircuit.conjPauli_mul, ← CliffordCircuit.conjPauli_mul,
            (hcomm i.succ j.succ).eq]
        dsimp only [g']
        split_ifs
        · exact hij
        · exact Commute.mul_right (hh_comm i).symm hij
        · exact Commute.mul_left (hh_comm j) hij
        · exact Commute.mul_left (Commute.mul_right (Commute.refl _) (hh_comm j))
            (Commute.mul_right (hh_comm i).symm hij)
      have hg'_pre : ∀ i : Fin m, ∀ j : Fin n, j.1 < k + 1 →
          (g' i).xVec j = 0 ∧ (g' i).zVec j = 0 := by
        intro i j hj
        have hhi_pre := CliffordCircuit.conjPauli_prefix_zero hC₁_suf (hpre i.succ)
        by_cases hlt : j.1 < k
        · have hne : j ≠ q₀ := fun h ↦ by subst h; exact Nat.lt_irrefl k hlt
          dsimp only [g']
          split_ifs
          · exact hhi_pre j hlt
          · simp [singleZPauli, Pi.single_eq_of_ne hne, (hhi_pre j hlt).1, (hhi_pre j hlt).2]
        · have hjq : j = q₀ := Fin.ext (by dsimp [q₀]; omega)
          subst hjq
          dsimp only [g']
          split_ifs with hz
          · exact ⟨hh_x0 i, hz⟩
          · have hz1 : (CliffordCircuit.conjPauli C₁ (g i.succ)).zVec q₀ = 1 :=
              (zmod2_cases _).resolve_left hz
            simp [hh_x0 i, hz1, zmod2_add_self]
      have hg'_ind : LinearIndependent (ZMod 2) (fun i : Fin m ↦ (g' i).symplecticVec) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        let c0 : ZMod 2 := ∑ i : Fin m,
          if (CliffordCircuit.conjPauli C₁ (g i.succ)).zVec q₀ = 0 then 0 else c i
        let cfull : Fin (m + 1) → ZMod 2 := Fin.cons c0 c
        have hsymp_g' : ∀ i : Fin m, (g' i).symplecticVec =
            (CliffordCircuit.conjPauli C₁ (g i.succ)).symplecticVec +
              (if (CliffordCircuit.conjPauli C₁ (g i.succ)).zVec q₀ = 0 then (0 : ZMod 2) else 1) •
                (singleZPauli q₀).symplecticVec := by
          intro i
          dsimp only [g']
          split_ifs with hz
          · simp
          · simp [add_comm]
        have hsum_C1 :
            c0 • (CliffordCircuit.conjPauli C₁ (g 0)).symplecticVec +
              ∑ i : Fin m, c i • (CliffordCircuit.conjPauli C₁ (g i.succ)).symplecticVec = 0 := by
          rw [hC₁_g0]
          have hhc : (∑ i : Fin m, c i • (g' i).symplecticVec) = 0 := hc
          have hhc' :
              (∑ i : Fin m, c i • (CliffordCircuit.conjPauli C₁ (g i.succ)).symplecticVec) +
                (∑ i : Fin m,
                  c i • ((if (CliffordCircuit.conjPauli C₁ (g i.succ)).zVec q₀ = 0
                    then (0 : ZMod 2) else 1) • (singleZPauli q₀).symplecticVec)) = 0 := by
            simpa only [hsymp_g', smul_add, Finset.sum_add_distrib] using hhc
          have hcoeff :
              (∑ i : Fin m,
                  c i • ((if (CliffordCircuit.conjPauli C₁ (g i.succ)).zVec q₀ = 0
                    then (0 : ZMod 2) else 1) • (singleZPauli q₀).symplecticVec)) =
                c0 • (singleZPauli q₀).symplecticVec := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> simp
          rw [hcoeff, add_comm] at hhc'
          exact hhc'
        have hzero_pres : ∀ (C : CliffordCircuit n) (Q : PauliOp (Fin n)),
            Q.symplecticVec = 0 → (CliffordCircuit.conjPauli C Q).symplecticVec = 0 := by
          have h1 : ∀ (Q : PauliOp (Fin n)), Q.symplecticVec = 0 →
              ∀ g : CliffordGate n, (g.conjPauli Q).symplecticVec = 0 := by
            intro Q hQ gate
            have hx : Q.xVec = 0 := funext fun j ↦ by
              have := congrArg Prod.fst (congrFun hQ j)
              simpa [PauliOp.symplecticVec_apply] using this
            have hz : Q.zVec = 0 := funext fun j ↦ by
              have := congrArg Prod.snd (congrFun hQ j)
              simpa [PauliOp.symplecticVec_apply] using this
            cases gate <;> ext j <;> simp [hx, hz]
          intro C
          induction C with
          | nil => intro Q hQ; simpa using hQ
          | cons gate C ihC => intro Q hQ; simpa using ihC _ (h1 Q hQ gate)
        let prodG : PauliOp (Fin n) :=
          (List.ofFn fun j : Fin (m + 1) ↦ if cfull j = 0 then 1 else g j).prod
        have hsymp_list : ∀ {r : ℕ} (f : Fin r → PauliOp (Fin n)) (a : Fin r → ZMod 2),
            (List.ofFn fun j ↦ if a j = 0 then 1 else f j).prod.symplecticVec =
              ∑ j : Fin r, a j • (f j).symplecticVec := by
          intro r
          induction r with
          | zero => intro _ _; simp
          | succ r ihr =>
              intro f a
              rw [List.ofFn_succ, List.prod_cons, PauliOp.symplecticVec_mul,
                ihr (fun j ↦ f j.succ) (fun j ↦ a j.succ), Fin.sum_univ_succ]
              rcases zmod2_cases (a 0) with h | h <;> simp [h]
        have hconj_list : ∀ {r : ℕ} (C : CliffordCircuit n) (f : Fin r → PauliOp (Fin n))
            (a : Fin r → ZMod 2),
            CliffordCircuit.conjPauli C (List.ofFn fun j ↦ if a j = 0 then 1 else f j).prod =
              (List.ofFn fun j ↦
                if a j = 0 then 1 else CliffordCircuit.conjPauli C (f j)).prod := by
          intro r
          induction r with
          | zero => intro C _ _; simp
          | succ r ihr =>
              intro C f a
              rw [List.ofFn_succ, List.prod_cons, CliffordCircuit.conjPauli_mul,
                ihr C (fun j ↦ f j.succ) (fun j ↦ a j.succ), List.ofFn_succ, List.prod_cons]
              by_cases h0 : a 0 = 0 <;> simp [h0]
        have hprodC1_zero : (CliffordCircuit.conjPauli C₁ prodG).symplecticVec = 0 := by
          dsimp only [prodG]
          rw [hconj_list C₁ g cfull, hsymp_list (fun j ↦ CliffordCircuit.conjPauli C₁ (g j)) cfull,
            Fin.sum_univ_succ]
          exact hsum_C1
        have hprodG_zero : prodG.symplecticVec = 0 := by
          have := hzero_pres (CliffordCircuit.inv C₁) (CliffordCircuit.conjPauli C₁ prodG)
            hprodC1_zero
          simpa using this
        rw [hsymp_list g cfull] at hprodG_zero
        have hcfull0 := Fintype.linearIndependent_iff.mp hind cfull hprodG_zero
        intro i
        exact hcfull0 i.succ
      have hih := ih (k + 1) (by omega) g' hg'_sq hg'_comm hg'_ind hg'_pre
      have hq₀_lt : q₀.1 < k + 1 := by simp [q₀]
      have hsub : Subgroup.closure (Set.range fun i : Fin m ↦ CliffordCircuit.conjPauli C₂ (g' i)) ≤
          Subgroup.closure (Set.range fun i : Fin (m + 1) ↦ CliffordCircuit.conjPauli W (g i)) := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        have h0mem : singleZPauli q₀ ∈
            Subgroup.closure
              (Set.range fun j : Fin (m + 1) ↦ CliffordCircuit.conjPauli W (g j)) := by
          have heq : CliffordCircuit.conjPauli W (g 0) = singleZPauli q₀ := by
            rw [hW, CliffordCircuit.conjPauli_append, hC₁_g0]
            exact CliffordCircuit.conjPauli_singleZ_of_lt hC₂_suf hq₀_lt
          exact Subgroup.subset_closure ⟨0, heq⟩
        have himem : CliffordCircuit.conjPauli W (g i.succ) ∈
            Subgroup.closure (Set.range fun j : Fin (m + 1) ↦ CliffordCircuit.conjPauli W (g j)) :=
          Subgroup.subset_closure ⟨i.succ, rfl⟩
        dsimp only [g']
        split_ifs
        · simpa [hW] using himem
        · rw [CliffordCircuit.conjPauli_mul,
            CliffordCircuit.conjPauli_singleZ_of_lt hC₂_suf hq₀_lt]
          exact Subgroup.mul_mem _ h0mem (by simpa [hW] using himem)
      intro t
      refine Fin.cases ?_ ?_ t
      · have heq : CliffordCircuit.conjPauli W (g 0) = singleZPauli q₀ := by
          rw [hW, CliffordCircuit.conjPauli_append, hC₁_g0]
          exact CliffordCircuit.conjPauli_singleZ_of_lt hC₂_suf hq₀_lt
        have hidx : (⟨k + (0 : Fin (m + 1)).1, by omega⟩ : Fin n) = q₀ := by ext; simp [q₀]
        rw [hidx]
        exact Subgroup.subset_closure ⟨0, heq⟩
      · intro t'
        have hidx : (⟨k + t'.succ.1, by omega⟩ : Fin n) = ⟨(k + 1) + t'.1, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx]
        exact hsub (hih t')

/-- A state stabilized by `Z_0, ..., Z_{r-1}` has the exact form `|0⟩^{⊗ r} ⊗ |φ⟩`. -/
theorem eq_padZeroKet_of_stabilized_by_singleZ {n r : ℕ} (hr : r ≤ n)
    {χ : QubitHilbert (Fin n)}
    (hstab : ∀ i : Fin r, (singleZPauli (Fin.castLE hr i)).toLin χ = χ) :
    ∃ φ : QubitHilbert (Fin (n - r)), ‖φ‖ = ‖χ‖ ∧ χ = padZeroKet r hr φ := by
  let φ : QubitHilbert (Fin (n - r)) :=
    WithLp.toLp 2 fun y : Fin (n - r) → ZMod 2 ↦
      χ.ofLp fun k : Fin n ↦ if hk : k.1 < r then 0 else y ⟨k.1 - r, by omega⟩
  have heq : χ = padZeroKet r hr φ := by
    ext x
    rw [padZeroKet_apply]
    by_cases hzero : ∀ i : Fin r, x (Fin.castLE hr i) = 0
    · rw [ite_eq_left hzero]
      dsimp only [φ]
      rw [WithLp.ofLp_toLp]
      refine congrArg χ.ofLp (funext fun k ↦ ?_)
      by_cases hk : k.1 < r
      · simp only [hk, ↓reduceDIte]
        exact hzero ⟨k.1, hk⟩
      · simp only [hk, ↓reduceDIte]
        congr 1; ext; dsimp; omega
    · rw [ite_eq_right hzero]
      push Not at hzero
      rcases hzero with ⟨i, hi⟩
      have hi1 : x (Fin.castLE hr i) = 1 := (zmod2_cases _).resolve_left hi
      have hact := congrFun (congrArg WithLp.ofLp (hstab i)) x
      have hmul : ((singleZPauli (Fin.castLE hr i)).toLin χ).ofLp x = -χ.ofLp x := by
        rw [PauliOp.toLin_def]
        change ((singleZPauli (Fin.castLE hr i)).toMatrix *ᵥ χ.ofLp) x = -χ.ofLp x
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
        · simp only [PauliOp.toMatrix_apply, singleZPauli_xVec, add_zero, ↓reduceIte,
            singleZPauli_phase, ZMod.val_zero, pow_zero, one_mul, singleZPauli_zVec]
          rw [Finset.prod_eq_single (Fin.castLE hr i)]
          · have hv1 : (1 : ZMod 2).val = 1 := rfl
            simp [hi1, hv1]
          · intro q _ hq; simp [Pi.single_eq_of_ne hq]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro v _ hv
          simp [PauliOp.toMatrix_apply, singleZPauli_xVec, Ne.symm hv]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hmul] at hact
      have h2 : (2 : ℂ) * χ.ofLp x = 0 := by linear_combination -hact
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  refine ⟨φ, ?_, heq⟩
  rw [heq, norm_padZeroKet]

/-- `decodingCircuitOfGenerators` maps the subgroup generated by `r` independent commuting
Hermitian Paulis `g` onto a subgroup containing `Z_0, ..., Z_{r-1}`. -/
theorem decodingCircuitOfGenerators_maps_span {n r : ℕ} (hr : r ≤ n)
    (g : Fin r → PauliOp (Fin n)) (hsq : ∀ i, g i * g i = 1)
    (hcomm : ∀ i j, Commute (g i) (g j))
    (hind : LinearIndependent (ZMod 2) (fun i ↦ (g i).symplecticVec)) :
    let W := (decodingCircuitOfGenerators hr g).val
    ∀ t : Fin r,
      singleZPauli (Fin.castLE hr t) ∈
        Subgroup.closure (Set.range fun i ↦ CliffordCircuit.conjPauli W (g i)) := by
  intro W t
  have hmaps := decodingCircuitAux_maps_span 0 r (by omega) g hsq hcomm hind
    (fun _ j hj ↦ (Nat.not_lt_zero j.1 hj).elim) t
  have hidx : (⟨0 + t.1, by omega⟩ : Fin n) = Fin.castLE hr t := by ext; simp
  rwa [hidx] at hmaps

/-- **Lemma 1** (`\label{cor:decoding}`, `main.tex:313-320`):
For any stabilizer group `S` of rank `r` (`|S| = 2^r`) with `r` independent generators
`g : Fin r → PauliOp (Fin n)`, the constructive encoding Clifford circuit
`V = (encodingCircuitOfGenerators hr g).val` (built in `≤ 50 * r * n ^ 2 = O(r n^2)` elementary
operations with `≤ 3 * r * (3 * n + 9) = O(r n)` gates) satisfies: for every `n`-qubit state
`ψ ∈ C(S)` (`‖ψ‖ = 1`), there exists an `(n - r)`-qubit unit state `φ` such that
`ψ = V (|0⟩^{⊗ r} ⊗ |φ⟩)`. -/
theorem lemma_decoding {n r : ℕ} (S : StabilizerCode (Fin n))
    (hr : stabilizerRank S = r) (g : Fin r → PauliOp (Fin n))
    (hg_mem : ∀ i, g i ∈ S.stabilizer)
    (hg_ind : LinearIndependent (ZMod 2) (fun i ↦ (g i).symplecticVec)) :
    let res := encodingCircuitOfGenerators (hr ▸ stabilizerRank_le S) g
    let V := res.val
    res.ops ≤ 50 * r * n ^ 2 ∧
    V.length ≤ 3 * r * (3 * n + 9) ∧
    (∀ ψ : QubitHilbert (Fin n), ‖ψ‖ = 1 → ψ ∈ S.codeSubspace →
      ∃ φ : QubitHilbert (Fin (n - r)), ‖φ‖ = 1 ∧
        ψ = CliffordCircuit.eval V (padZeroKet r (hr ▸ stabilizerRank_le S) φ)) := by
  have hr_le : r ≤ n := hr ▸ stabilizerRank_le S
  refine ⟨encodingCircuitOfGenerators_ops_le hr_le g,
    encodingCircuitOfGenerators_length_le hr_le g, ?_⟩
  intro ψ hψ hψS
  let W := (decodingCircuitOfGenerators hr_le g).val
  let V := CliffordCircuit.inv W
  have hsq : ∀ i, g i * g i = 1 := fun i ↦ S.mul_self_eq_one (hg_mem i)
  have hcomm : ∀ i j, Commute (g i) (g j) := fun i j ↦ S.comm_stabilizer (hg_mem i) (hg_mem j)
  have hmaps := decodingCircuitAux_maps_span 0 r (by omega) g hsq hcomm hg_ind
    (fun _ j hj ↦ (Nat.not_lt_zero j.1 hj).elim)
  let χ := CliffordCircuit.eval W ψ
  have hχ_norm : ‖χ‖ = 1 := by simp [χ, hψ]
  have hχ_stab : ∀ i : Fin r, (singleZPauli (Fin.castLE hr_le i)).toLin χ = χ := by
    intro i
    have hidx : (⟨0 + i.1, by omega⟩ : Fin n) = Fin.castLE hr_le i := by ext; simp
    have hmem : singleZPauli (Fin.castLE hr_le i) ∈
        Subgroup.closure (Set.range fun j ↦ CliffordCircuit.conjPauli W (g j)) := by
      rw [← hidx]; exact hmaps i
    have hclosure_stab : ∀ P ∈ Subgroup.closure
        (Set.range fun j ↦ CliffordCircuit.conjPauli W (g j)), P.toLin χ = χ := by
      intro P hP
      refine Subgroup.closure_induction (p := fun P _ ↦ P.toLin χ = χ) ?_ ?_ ?_ ?_ hP
      · rintro _ ⟨j, rfl⟩
        have hgj : (g j).toLin ψ = ψ := StabilizerCode.mem_codeSubspace_iff.mp hψS (g j) (hg_mem j)
        ext x
        rw [PauliOp.toLin_def]
        change ((CliffordCircuit.conjPauli W (g j)).toMatrix *ᵥ χ.ofLp) x = χ.ofLp x
        rw [← CliffordCircuit.toMatrix_mul_pauli_mul_conjTranspose,
          CliffordCircuit.eval_apply]
        have hunit : (CliffordCircuit.toMatrix W)ᴴ * CliffordCircuit.toMatrix W = 1 := by
          simpa only [Matrix.star_eq_conjTranspose] using
            (Matrix.mem_unitaryGroup_iff').mp (CliffordCircuit.toMatrix_mem_unitaryGroup W)
        have hmul : (CliffordCircuit.toMatrix W * (g j).toMatrix * (CliffordCircuit.toMatrix W)ᴴ) *ᵥ
            (CliffordCircuit.toMatrix W *ᵥ ψ.ofLp) =
            CliffordCircuit.toMatrix W *ᵥ ((g j).toMatrix *ᵥ ψ.ofLp) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hunit, Matrix.mul_one,
            ← Matrix.mulVec_mulVec]
        rw [hmul]
        have hgj_vec : (g j).toMatrix *ᵥ ψ.ofLp = ψ.ofLp := by
          have := congrArg WithLp.ofLp hgj
          simpa [PauliOp.toLin_def] using this
        rw [hgj_vec]
      · simp
      · intro A B _ _ hA hB; simp [PauliOp.toLin_mul, hB, hA]
      · intro A _ hA
        have h1 : (A⁻¹ * A).toLin χ = χ := by simp
        rw [PauliOp.toLin_mul, LinearMap.comp_apply, hA] at h1
        exact h1
    exact hclosure_stab _ hmem
  obtain ⟨φ, hφ_norm, hχ_eq⟩ := eq_padZeroKet_of_stabilized_by_singleZ hr_le hχ_stab
  refine ⟨φ, hφ_norm.trans hχ_norm, ?_⟩
  calc ψ = CliffordCircuit.eval V (CliffordCircuit.eval W ψ) :=
          (CliffordCircuit.eval_inv_eval W ψ).symm
    _ = CliffordCircuit.eval V (padZeroKet r hr_le φ) := by rw [← hχ_eq]

/-- Existence of an independent generating set of size `stabilizerRank S` for any stabilizer
group `S`. -/
theorem exists_independent_generators {n : ℕ} (S : StabilizerCode (Fin n)) :
    ∃ g : Fin (stabilizerRank S) → PauliOp (Fin n),
      (∀ i, g i ∈ S.stabilizer) ∧
      LinearIndependent (ZMod 2) (fun i ↦ (g i).symplecticVec) ∧
      Subgroup.closure (Set.range g) = S.stabilizer := by
  let b := Module.finBasis (ZMod 2) S.symplecticSubspace
  let g : Fin (stabilizerRank S) → PauliOp (Fin n) := fun i ↦
    Classical.choose (S.mem_symplecticSubspace_iff.mp (b i).2)
  have hg_spec : ∀ i, g i ∈ S.stabilizer ∧ (g i).symplecticVec = (b i : Fin n → ZMod 2 × ZMod 2) :=
    fun i ↦ Classical.choose_spec (S.mem_symplecticSubspace_iff.mp (b i).2)
  have hg_mem : ∀ i, g i ∈ S.stabilizer := fun i ↦ (hg_spec i).1
  have hg_symp : ∀ i, (g i).symplecticVec = (b i : Fin n → ZMod 2 × ZMod 2) := fun i ↦
    (hg_spec i).2
  have hg_ind : LinearIndependent (ZMod 2) (fun i ↦ (g i).symplecticVec) := by
    have hfn : (fun i ↦ (g i).symplecticVec) = fun i ↦ (b i : Fin n → ZMod 2 × ZMod 2) :=
      funext hg_symp
    rw [hfn]
    exact b.linearIndependent.map' S.symplecticSubspace.subtype (Submodule.ker_subtype _)
  have hcl_le : Subgroup.closure (Set.range g) ≤ S.stabilizer := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hg_mem i
  refine ⟨g, hg_mem, hg_ind, le_antisymm hcl_le ?_⟩
  · intro P hP
    let v : S.symplecticSubspace := ⟨P.symplecticVec, S.mem_symplecticSubspace_iff.mpr ⟨P, hP, rfl⟩⟩
    let c : Fin (stabilizerRank S) → ZMod 2 := fun i ↦ b.repr v i
    let Q : PauliOp (Fin n) := (List.ofFn fun i ↦ if c i = 0 then 1 else g i).prod
    have hQ_mem_cl : Q ∈ Subgroup.closure (Set.range g) := by
      have hlist : ∀ {m : ℕ} (f : Fin m → PauliOp (Fin n)) (a : Fin m → ZMod 2),
          (∀ i, f i ∈ Subgroup.closure (Set.range g)) →
          (List.ofFn fun i ↦ if a i = 0 then 1 else f i).prod ∈
            Subgroup.closure (Set.range g) := by
        intro m
        induction m with
        | zero => intro _ _ _; exact Subgroup.one_mem _
        | succ m ihm =>
            intro f a hf
            rw [List.ofFn_succ, List.prod_cons]
            refine Subgroup.mul_mem _ ?_ (ihm (fun i ↦ f i.succ) (fun i ↦ a i.succ)
              (fun i ↦ hf i.succ))
            by_cases h0 : a 0 = 0
            · rw [ite_eq_left h0]; exact Subgroup.one_mem _
            · rw [ite_eq_right h0]; exact hf 0
      exact hlist g c fun i ↦ Subgroup.subset_closure ⟨i, rfl⟩
    have hQ_mem_S : Q ∈ S.stabilizer := hcl_le hQ_mem_cl
    have hQ_symp : Q.symplecticVec = P.symplecticVec := by
      have hsymp_list : ∀ {m : ℕ} (f : Fin m → PauliOp (Fin n)) (a : Fin m → ZMod 2),
          (List.ofFn fun i ↦ if a i = 0 then 1 else f i).prod.symplecticVec =
            ∑ i : Fin m, a i • (f i).symplecticVec := by
        intro m
        induction m with
        | zero => intro _ _; simp
        | succ m ihm =>
            intro f a
            rw [List.ofFn_succ, List.prod_cons, PauliOp.symplecticVec_mul,
              ihm (fun i ↦ f i.succ) (fun i ↦ a i.succ), Fin.sum_univ_succ]
            rcases zmod2_cases (a 0) with h | h <;> simp [h]
      rw [hsymp_list g c]
      simp_rw [hg_symp]
      simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val (b.sum_repr v)
    have hPQ : Q = P := S.injOn_symplecticVec_stabilizer hQ_mem_S hP hQ_symp
    exact hPQ ▸ hQ_mem_cl

/-! ### 4. Stabilizer dimension of $t$-doped stabilizer states (`Lemma 3`) -/

private lemma cliffordGate_preserves_stabilizerDim {n : ℕ} (g : CliffordGate n)
    {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1) :
    stabilizerDim (g.eval ψ) = stabilizerDim ψ := by
  have hge : ∀ (C : CliffordCircuit n) (φ : QubitHilbert (Fin n)), ‖φ‖ = 1 →
      stabilizerDim φ ≤ stabilizerDim (CliffordCircuit.eval C φ) := by
    intro C φ hφ
    rw [stabilizerDim_eq_rank_stateStabilizer φ hφ,
      stabilizerDim_eq_rank_stateStabilizer (CliffordCircuit.eval C φ) (by simp [hφ])]
    let S := stateStabilizer φ hφ
    let S' := CliffordCircuit.conjStabilizer C S
    have hsub : S'.stabilizer ≤
        (stateStabilizer (CliffordCircuit.eval C φ) (by simp [hφ])).stabilizer := by
      intro Q hQ
      have hP : CliffordCircuit.conjPauli (CliffordCircuit.inv C) Q ∈ S.stabilizer :=
        (CliffordCircuit.mem_conjStabilizer_iff C S Q).mp hQ
      set P := CliffordCircuit.conjPauli (CliffordCircuit.inv C) Q
      have hQeq : Q = CliffordCircuit.conjPauli C P :=
        (CliffordCircuit.conjPauli_conjPauli_inv C Q).symm
      rw [hQeq, mem_stateStabilizer_iff]
      have hPφ : P.toLin φ = φ := (mem_stateStabilizer_iff hφ).mp hP
      ext x
      rw [PauliOp.toLin_def]
      change ((CliffordCircuit.conjPauli C P).toMatrix *ᵥ (CliffordCircuit.eval C φ).ofLp) x =
        (CliffordCircuit.eval C φ).ofLp x
      rw [← CliffordCircuit.toMatrix_mul_pauli_mul_conjTranspose, CliffordCircuit.eval_apply]
      have hunit : (CliffordCircuit.toMatrix C)ᴴ * CliffordCircuit.toMatrix C = 1 := by
        simpa only [Matrix.star_eq_conjTranspose] using
          (Matrix.mem_unitaryGroup_iff').mp (CliffordCircuit.toMatrix_mem_unitaryGroup C)
      have hmul : (CliffordCircuit.toMatrix C * P.toMatrix * (CliffordCircuit.toMatrix C)ᴴ) *ᵥ
          (CliffordCircuit.toMatrix C *ᵥ φ.ofLp) =
          CliffordCircuit.toMatrix C *ᵥ (P.toMatrix *ᵥ φ.ofLp) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hunit, Matrix.mul_one,
          ← Matrix.mulVec_mulVec]
      rw [hmul]
      have hPvec : P.toMatrix *ᵥ φ.ofLp = φ.ofLp := by
        simpa [PauliOp.toLin_def] using congrArg WithLp.ofLp hPφ
      rw [hPvec]
    have hcard_eq : Nat.card S'.stabilizer = Nat.card S.stabilizer := by
      refine Nat.card_congr
        { toFun := fun Q ↦ ⟨CliffordCircuit.conjPauli (CliffordCircuit.inv C) Q.1,
              (CliffordCircuit.mem_conjStabilizer_iff C S Q.1).mp Q.2⟩
          invFun := fun P ↦ ⟨CliffordCircuit.conjPauli C P.1,
              (CliffordCircuit.mem_conjStabilizer_iff C S _).mpr (by simp [P.2])⟩
          left_inv := fun Q ↦ Subtype.ext (CliffordCircuit.conjPauli_conjPauli_inv C Q.1)
          right_inv := fun P ↦ Subtype.ext (CliffordCircuit.conjPauli_inv_conjPauli C P.1) }
    have hrk_eq : stabilizerRank S' = stabilizerRank S := by
      have hpow : (2 : ℕ) ^ stabilizerRank S' = 2 ^ stabilizerRank S := by
        rw [← natCard_stabilizer_eq_two_pow_rank, ← natCard_stabilizer_eq_two_pow_rank, hcard_eq]
      exact Nat.pow_right_injective (by norm_num) hpow
    rw [← hrk_eq]
    refine Submodule.finrank_mono fun v hv ↦ ?_
    rcases S'.mem_symplecticSubspace_iff.mp hv with ⟨Q, hQ, rfl⟩
    exact (stateStabilizer _ _).mem_symplecticSubspace_iff.mpr ⟨Q, hsub hQ, rfl⟩
  have h1 := hge [g] ψ hψ
  have h2 := hge (CliffordCircuit.inv [g]) (CliffordCircuit.eval [g] ψ) (by simp [hψ])
  simp only [CliffordCircuit.eval_cons, CliffordCircuit.eval_nil] at h1
  have h3 : CliffordCircuit.eval (CliffordCircuit.inv [g]) (CliffordCircuit.eval [g] ψ) = ψ :=
    CliffordCircuit.eval_inv_eval [g] ψ
  rw [h3] at h2
  simp only [CliffordCircuit.eval_cons, CliffordCircuit.eval_nil] at h2
  exact le_antisymm h2 h1

private lemma placeSingleQubit_commute_pauli {n : ℕ} (q : Fin n)
    (U : Matrix (ZMod 2) (ZMod 2) ℂ) {P : PauliOp (Fin n)}
    (hx : P.xVec q = 0) (hz : P.zVec q = 0) :
    P.toMatrix * DopedGate.placeSingleQubit q U = DopedGate.placeSingleQubit q U * P.toMatrix := by
  ext u w
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hlhs :
      (∑ y : Fin n → ZMod 2, P.toMatrix u y * DopedGate.placeSingleQubit q U y w) =
        P.toMatrix u (u + P.xVec) * DopedGate.placeSingleQubit q U (u + P.xVec) w := by
    refine Finset.sum_eq_single (u + P.xVec) (fun y _ hy ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)
    have hne : u ≠ y + P.xVec := fun heq ↦ hy (by
      ext j
      have hj := congrFun heq j
      simp only [Pi.add_apply] at hj ⊢
      rw [hj, add_assoc, zmod2_add_self, add_zero])
    simp [PauliOp.toMatrix_apply, hne]
  have hrhs :
      (∑ y : Fin n → ZMod 2, DopedGate.placeSingleQubit q U u y * P.toMatrix y w) =
        DopedGate.placeSingleQubit q U u (w + P.xVec) * P.toMatrix (w + P.xVec) w :=
    Finset.sum_eq_single (w + P.xVec) (fun y _ hy ↦ by simp [PauliOp.toMatrix_apply, hy])
      (fun h ↦ (h (Finset.mem_univ _)).elim)
  rw [hlhs, hrhs]
  have huq : (u + P.xVec) q = u q := by simp [hx]
  have hwq : (w + P.xVec) q = w q := by simp [hx]
  have hu_inv : u = u + P.xVec + P.xVec := by
    ext j; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
  have hcond : (∀ j, j ≠ q → (u + P.xVec) j = w j) ↔ (∀ j, j ≠ q → u j = (w + P.xVec) j) := by
    constructor <;> intro h j hj
    · have h1 := h j hj
      simp only [Pi.add_apply] at h1 ⊢
      rw [← h1, add_assoc, zmod2_add_self, add_zero]
    · have h1 := h j hj
      simp only [Pi.add_apply] at h1 ⊢
      rw [h1, add_assoc, zmod2_add_self, add_zero]
  by_cases hc : ∀ j, j ≠ q → (u + P.xVec) j = w j
  · have hc' : ∀ j, j ≠ q → u j = (w + P.xVec) j := hcond.mp hc
    simp only [PauliOp.toMatrix_apply, DopedGate.placeSingleQubit_apply, ↓reduceIte]
    rw [ite_eq_left hu_inv, ite_eq_left hc, ite_eq_left hc', huq, hwq]
    have hprod_eq : (∏ j : Fin n, (-1 : ℂ) ^ (P.zVec j * (u + P.xVec) j).val) =
        ∏ j : Fin n, (-1 : ℂ) ^ (P.zVec j * w j).val := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hj : j = q
      · subst hj; simp [hz]
      · rw [hc j hj]
    rw [hprod_eq, mul_comm]
  · have hc' : ¬ ∀ j, j ≠ q → u j = (w + P.xVec) j := fun h ↦ hc (hcond.mpr h)
    simp only [DopedGate.placeSingleQubit_apply]
    rw [ite_eq_right hc, ite_eq_right hc', mul_zero, zero_mul]

private lemma singleQubit_stabilizerDim_sub_two {n : ℕ} (q : Fin n)
    (U : Matrix.unitaryGroup (ZMod 2) ℂ) {ψ : QubitHilbert (Fin n)} (hψ : ‖ψ‖ = 1) :
    stabilizerDim ψ - 2 ≤ stabilizerDim ((DopedGate.singleQubit q U).eval ψ) := by
  let S := stateStabilizer ψ hψ
  let φ := (DopedGate.singleQubit q U).eval ψ
  have hφ : ‖φ‖ = 1 := by
    simpa [φ] using ((DopedGate.singleQubit q U).eval.norm_map ψ).trans hψ
  rw [stabilizerDim_eq_rank_stateStabilizer ψ hψ, stabilizerDim_eq_rank_stateStabilizer φ hφ]
  -- Projection `v ↦ v q` from `S.symplecticSubspace` to `ZMod 2 × ZMod 2` (dim 2).
  let π : S.symplecticSubspace →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    { toFun := fun v ↦ v.1 q
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_le : (LinearMap.ker π).map S.symplecticSubspace.subtype ≤
      (stateStabilizer φ hφ).symplecticSubspace := by
    rintro v ⟨⟨w, hwS⟩, hwker, rfl⟩
    rcases S.mem_symplecticSubspace_iff.mp hwS with ⟨P, hP, rfl⟩
    have hPq : P.symplecticVec q = 0 := hwker
    have hx : P.xVec q = 0 := by
      have := congrArg Prod.fst hPq; simpa [PauliOp.symplecticVec_apply] using this
    have hz : P.zVec q = 0 := by
      have := congrArg Prod.snd hPq; simpa [PauliOp.symplecticVec_apply] using this
    refine (stateStabilizer φ hφ).mem_symplecticSubspace_iff.mpr ⟨P, ?_, rfl⟩
    rw [mem_stateStabilizer_iff]
    ext x
    rw [PauliOp.toLin_def]
    change (P.toMatrix *ᵥ φ.ofLp) x = φ.ofLp x
    have hφ_ofLp : φ.ofLp =
        DopedGate.placeSingleQubit q (U : Matrix (ZMod 2) (ZMod 2) ℂ) *ᵥ ψ.ofLp :=
      DopedGate.eval_singleQubit_ofLp q U ψ
    rw [hφ_ofLp, Matrix.mulVec_mulVec, placeSingleQubit_commute_pauli q U hx hz,
      ← Matrix.mulVec_mulVec]
    have hPψ : P.toLin ψ = ψ := (mem_stateStabilizer_iff hψ).mp hP
    have hPvec : P.toMatrix *ᵥ ψ.ofLp = ψ.ofLp := by
      simpa [PauliOp.toLin_def] using congrArg WithLp.ofLp hPψ
    rw [hPvec]
  have hdim_cod : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have hrk_null := LinearMap.finrank_range_add_finrank_ker π
  have hrange_le : Module.finrank (ZMod 2) (LinearMap.range π) ≤ 2 :=
    (Submodule.finrank_le (LinearMap.range π)).trans_eq hdim_cod
  have hker_eq : Module.finrank (ZMod 2) ((LinearMap.ker π).map S.symplecticSubspace.subtype) =
      Module.finrank (ZMod 2) (LinearMap.ker π) :=
    LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).symm
  have hmono : Module.finrank (ZMod 2) ((LinearMap.ker π).map S.symplecticSubspace.subtype) ≤
      stabilizerRank (stateStabilizer φ hφ) := Submodule.finrank_mono hker_le
  rw [hker_eq] at hmono
  change Module.finrank (ZMod 2) S.symplecticSubspace - 2 ≤ stabilizerRank (stateStabilizer φ hφ)
  omega

private lemma stabilizerDim_ket {n : ℕ} (x : Fin n → ZMod 2) :
    stabilizerDim (Cslib.Quantum.ket x) = n := by
  have hnorm : ‖Cslib.Quantum.ket x‖ = 1 := Cslib.Quantum.norm_ket x
  rw [stabilizerDim_eq_rank_stateStabilizer _ hnorm]
  refine le_antisymm (stabilizerRank_le _) ?_
  -- `(-1)^(x q) Z_q` stabilizes `|x⟩` for every `q : Fin n`.
  let W : Submodule (ZMod 2) (Fin n → ZMod 2 × ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range fun q : Fin n ↦ Pi.single q ((0 : ZMod 2), (1 : ZMod 2)))
  have hW_le : W ≤ (stateStabilizer (Cslib.Quantum.ket x) hnorm).symplecticSubspace := by
    rw [Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    let P : PauliOp (Fin n) :=
      if x q = 0 then singleZPauli q else PauliOp.negOne * singleZPauli q
    have hP_symp : P.symplecticVec = Pi.single q ((0 : ZMod 2), (1 : ZMod 2)) := by
      ext j
      · dsimp only [P]; split_ifs <;>
        · by_cases hj : j = q <;> simp [PauliOp.symplecticVec_apply, hj]
      · dsimp only [P]; split_ifs <;>
        · by_cases hj : j = q <;> simp [PauliOp.symplecticVec_apply, hj]
    refine (stateStabilizer (Cslib.Quantum.ket x) hnorm).mem_symplecticSubspace_iff.mpr
      ⟨P, ?_, hP_symp⟩
    rw [mem_stateStabilizer_iff]
    ext y
    rw [PauliOp.toLin_def]
    change (P.toMatrix *ᵥ (Cslib.Quantum.ket x).ofLp) y = (Cslib.Quantum.ket x).ofLp y
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
    · simp only [Cslib.Quantum.ket_apply, ↓reduceIte, mul_one]
      have hPx : P.xVec = 0 := by dsimp only [P]; split_ifs <;> simp
      have hPz : P.zVec = Pi.single q 1 := by dsimp only [P]; split_ifs <;> simp
      simp only [PauliOp.toMatrix_apply, hPx, add_zero, hPz]
      by_cases hyx : y = x
      · subst y
        simp only [↓reduceIte]
        rw [Finset.prod_eq_single q (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp only [Pi.single_eq_same, one_mul]
        rcases zmod2_cases (x q) with h0 | h1
        · have hph : P.phase = 0 := by simp [P, h0]
          simp [hph, h0]
        · have hph : P.phase = 2 := by simp [P, h1]
          have hv2 : (2 : ZMod 4).val = 2 := by decide
          have hv1 : (1 : ZMod 2).val = 1 := rfl
          simp [hph, h1, hv2, hv1, Complex.I_sq]
      · simp [hyx]
    · intro v _ hv; simp [Cslib.Quantum.ket_apply, hv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hind : LinearIndependent (ZMod 2)
      (fun q : Fin n ↦ (Pi.single q ((0 : ZMod 2), (1 : ZMod 2)) : Fin n → ZMod 2 × ZMod 2)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    have hq := congrArg Prod.snd (congrFun hc q)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Prod.snd_zero] at hq
    rw [Finset.sum_eq_single q] at hq
    · simpa using hq
    · intro j _ hj; simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdimW : Module.finrank (ZMod 2) W = n := by
    rw [finrank_span_eq_card hind, Fintype.card_fin]
  calc n = Module.finrank (ZMod 2) W := hdimW.symm
    _ ≤ stabilizerRank (stateStabilizer (Cslib.Quantum.ket x) hnorm) := Submodule.finrank_mono hW_le

/-- **Lemma 3** (`\label{lem:doped}`, `main.tex:334-336`, citing Grewal et al. Lemma 4.2):
Every $n$-qubit $t$-doped stabilizer state has stabilizer dimension at least $n - 2t$. -/
theorem lemma_doped {n t : ℕ} {ψ : QubitHilbert (Fin n)}
    (hψ : IsTDopedStabilizerState n t ψ) :
    n - 2 * t ≤ stabilizerDim ψ := by
  rcases isTDopedStabilizerState_iff.mp hψ with ⟨C, x, hcnt, rfl⟩
  suffices h : ∀ (D : DopedCircuit n) (φ : QubitHilbert (Fin n)), ‖φ‖ = 1 →
      stabilizerDim φ - 2 * DopedCircuit.nonCliffordCount D ≤
        stabilizerDim (DopedCircuit.eval D φ) by
    have h0 := h C (Cslib.Quantum.ket x) (Cslib.Quantum.norm_ket x)
    rw [stabilizerDim_ket] at h0
    omega
  intro D
  induction D with
  | nil => intro φ _; simp
  | cons g D ih =>
      intro φ hφ
      rw [DopedCircuit.eval_cons]
      have hgφ : ‖g.eval φ‖ = 1 := (g.eval.norm_map φ).trans hφ
      have htail := ih (g.eval φ) hgφ
      cases g with
      | clifford cg =>
          simp only [DopedCircuit.nonCliffordCount_cons_clifford,
            DopedGate.eval_clifford] at htail ⊢
          rw [cliffordGate_preserves_stabilizerDim cg hφ] at htail
          exact htail
      | singleQubit q U =>
          simp only [DopedCircuit.nonCliffordCount_cons_singleQubit]
          have h1 := singleQubit_stabilizerDim_sub_two q U hφ
          omega

end

end Papers.arxiv_2308_07014
