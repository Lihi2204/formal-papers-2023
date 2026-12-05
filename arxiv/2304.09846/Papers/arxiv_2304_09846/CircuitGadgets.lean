module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Dakshita Khurana, Giulio
   Malavolta, Alexander Poremba, Michael Walter, "Weakening Assumptions for Publicly-Verifiable
   Deletion", arXiv:2304.09846, https://arxiv.org/abs/2304.09846. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09846.CircuitDecoh
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cryptographic Quantum Circuit Gadgets

This module builds the concrete polynomial-size quantum circuit gadgets needed by the main
reductions of Bartusek–Khurana–Malavolta–Poremba–Walter (`arXiv:2304.09846`):

1. `QCircuit.prepDeletionState`: prepares the deletion state
   `(|x₀⟩ + (-1)^b |x₁⟩) / √2` for any distinct `x₀ ≠ x₁ : Fin n → Bool` in `≤ 2n + 2` gates.
2. `QCircuit.eqConst` and `QCircuit.constFalse`: equality test against a hardcoded classical
   bitstring `y : Fin m → Bool` in `≤ 2m + 1` gates.

## Main definitions

* `Papers.arxiv_2304_09846.QCircuit.prepDeletionState`: deletion-state preparation circuit.
* `Papers.arxiv_2304_09846.QCircuit.eqConst`: classical constant equality-check circuit.
* `Papers.arxiv_2304_09846.QCircuit.constFalse`: zero-gate always-reject circuit.

## Main results

* `Papers.arxiv_2304_09846.QCircuit.evalChannel_prepDeletionState`: exact preparation of
  `pureState (deletionState x₀ x₁ b)`.
* `Papers.arxiv_2304_09846.QCircuit.acceptProb_eqConst`: exact acceptance indicator for `x = y`.
* `Papers.arxiv_2304_09846.QCircuit.acceptProb_constFalse`: always-zero acceptance probability.
-/

public section

namespace Papers.arxiv_2304_09846

open Cslib Cslib.Quantum Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

namespace QCircuit

/-! ### Single Hadamard and Toffoli gate matrices -/

/-- Exact unitary matrix of a single Hadamard gate `(true, t, [])` on `N` qubits. -/
theorem matrix_single_hadamard {N : ℕ} (t : Fin N) (y u : Fin N → Bool) :
    (Circuit.matrix (Circuit.ofCodes N [(true, t.val, [])])).1 y u =
      if ∀ j : Fin N, j ≠ t → y j = u j then
        ((Real.sqrt 2)⁻¹ : ℝ) * phaseSign (y t && u t)
      else 0 := by
  have hplaced : GateCode.toPlacedGate? N (true, t.val, []) =
      some ⟨1, Gate.hadamard, ⟨![t], fun i j _ ↦ Subsingleton.elim i j⟩⟩ := by
    simp only [GateCode.toPlacedGate?, t.isLt, ↓reduceDIte]
  simp only [Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, hplaced,
    Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply, Gate.hadamard_apply]
  have hiff : (∀ j : Fin N, (¬∃ i : Fin 1, ![t] i = j) → y j = u j) ↔
      (∀ j : Fin N, j ≠ t → y j = u j) := by
    constructor
    · intro h j hj
      apply h j
      rintro ⟨i, hi⟩
      fin_cases i
      exact hj hi.symm
    · intro h j hj
      exact h j fun hjt ↦ hj ⟨0, hjt.symm⟩
  by_cases h : ∀ j : Fin N, j ≠ t → y j = u j
  · have h' : ∀ j : Fin N, (¬∃ i : Fin 1, ![t] i = j) → y j = u j := hiff.mpr h
    rw [ite_eq_left h, ite_eq_left (show ∀ j : Fin N,
      (¬∃ i : Fin 1, ({ toFun := ![t], inj' := fun i j _ ↦ Subsingleton.elim i j } :
        Fin 1 ↪ Fin N) i = j) → y j = u j from h')]
    change (if (y t && u t) = true then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ) = _
    cases hy : y t <;> cases hu : u t <;> simp [mul_comm]
  · have h' : ¬∀ j : Fin N, (¬∃ i : Fin 1, ![t] i = j) → y j = u j := mt hiff.mp h
    rw [ite_eq_right h, ite_eq_right (show ¬∀ j : Fin N,
      (¬∃ i : Fin 1, ({ toFun := ![t], inj' := fun i j _ ↦ Subsingleton.elim i j } :
        Fin 1 ↪ Fin N) i = j) → y j = u j from h')]

/-- Exact unitary matrix of a single Toffoli gate `(false, t, [c₁, c₂])` on `N` qubits. -/
theorem matrix_single_toffoli {N : ℕ} (c₁ c₂ t : Fin N)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (y u : Fin N → Bool) :
    (Circuit.matrix (Circuit.ofCodes N [(false, t.val, [c₁.val, c₂.val])])).1 y u =
      if u = (fun w ↦ if w = t then xor (y t) (y c₁ && y c₂) else y w) then 1 else 0 := by
  have hcond : c₁.val < N ∧ c₂.val < N ∧ t.val < N ∧
      c₁.val ≠ c₂.val ∧ c₁.val ≠ t.val ∧ c₂.val ≠ t.val :=
    ⟨c₁.isLt, c₂.isLt, t.isLt,
      fun h ↦ h12 (Fin.ext h), fun h ↦ h1t (Fin.ext h), fun h ↦ h2t (Fin.ext h)⟩
  set flipY : Fin N → Bool := fun w ↦ if w = t then xor (y t) (y c₁ && y c₂) else y w
  have hinj : Function.Injective ![c₁, c₂, t] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij
    all_goals first
      | rfl
      | exact (h12 hij).elim
      | exact (h12 hij.symm).elim
      | exact (h1t hij).elim
      | exact (h1t hij.symm).elim
      | exact (h2t hij).elim
      | exact (h2t hij.symm).elim
  have hplaced : GateCode.toPlacedGate? N (false, t.val, [c₁.val, c₂.val]) =
      some ⟨3, Gate.toffoli, ⟨![c₁, c₂, t], hinj⟩⟩ := by
    simp only [GateCode.toPlacedGate?]
    rw [dite_eq_left hcond]
  simp only [Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, hplaced,
    Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply, Gate.toffoli,
    Gate.ofInvolutive, Gate.ofPerm_apply]
  have hiff : ((∀ j : Fin N, (∀ i : Fin 3, ¬![c₁, c₂, t] i = j) → y j = u j) ∧
      (y ∘ ![c₁, c₂, t] = Function.update (u ∘ ![c₁, c₂, t]) 2
        ((u ∘ ![c₁, c₂, t]) 2 ^^ ((u ∘ ![c₁, c₂, t]) 0 && (u ∘ ![c₁, c₂, t]) 1)))) ↔
      u = flipY := by
    constructor
    · rintro ⟨hoff, hon⟩
      funext j
      have h0 := congrFun hon 0
      have h1 := congrFun hon 1
      have h2 := congrFun hon 2
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)] at h0 h1 h2
      by_cases hjt : j = t
      · subst hjt
        simp only [flipY, ↓reduceIte]
        rw [h2, ← h0, ← h1, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · by_cases hj1 : j = c₁
        · subst hj1; simp [flipY, h1t, h0]
        · by_cases hj2 : j = c₂
          · subst hj2; simp [flipY, h2t, h1]
          · simp only [flipY, hjt, ↓reduceIte]
            symm
            apply hoff j
            intro i
            fin_cases i
            · exact Ne.symm hj1
            · exact Ne.symm hj2
            · exact Ne.symm hjt
    · rintro rfl
      refine ⟨fun j hj ↦ ?_, funext fun i ↦ ?_⟩
      · have hjt : j ≠ t := fun h ↦ hj 2 h.symm
        simp [flipY, hjt]
      · fin_cases i
        · simp [flipY, h1t]
        · simp [flipY, h2t]
        · simp [flipY, h1t, h2t]
  by_cases hu : u = flipY
  · have hpair := hiff.mpr hu
    rw [ite_eq_left hu]
    split_ifs with h_all h_on
    · rfl
    · exact (h_on hpair.2).elim
    · exact (h_all fun j hj ↦ hpair.1 j fun i hi ↦ hj ⟨i, hi⟩).elim
  · rw [ite_eq_right hu]
    split_ifs with h_all h_on
    · exact (hu (hiff.mp ⟨fun j hj ↦ h_all j fun ⟨i, hi⟩ ↦ hj i hi, h_on⟩)).elim
    · rfl
    · rfl

/-! ### Deletion-state preparation circuit `prepDeletionState` -/

/-- Witness coordinate `i* : Fin n` where `x₀ i* ≠ x₁ i*`. -/
private noncomputable def diffCoord {n : ℕ} {x₀ x₁ : Fin n → Bool} (h : x₀ ≠ x₁) : Fin n :=
  Classical.choose (show ∃ i : Fin n, x₀ i ≠ x₁ i by
    by_contra hall
    push Not at hall
    exact h (funext hall))

private theorem diffCoord_spec {n : ℕ} {x₀ x₁ : Fin n → Bool} (h : x₀ ≠ x₁) :
    x₀ (diffCoord h) ≠ x₁ (diffCoord h) :=
  Classical.choose_spec (show ∃ i : Fin n, x₀ i ≠ x₁ i by
    by_contra hall
    push Not at hall
    exact h (funext hall))

/-- Fan-out CNOT layer copying bit `i*` to every coordinate `j ≠ i*` where `d j = true`. -/
private def cnotFanoutLayer {n : ℕ} (iStar : Fin n) (d : Fin n → Bool) : List GateCode :=
  (List.finRange n).filterMap fun j ↦
    if j ≠ iStar ∧ d j = true then some (false, j.val, [iStar.val]) else none

private theorem cnotFanoutLayer_length_le {n : ℕ} (iStar : Fin n) (d : Fin n → Bool) :
    (cnotFanoutLayer iStar d).length ≤ n := by
  calc
    (cnotFanoutLayer iStar d).length ≤ (List.finRange n).length := List.length_filterMap_le ..
    _ = n := List.length_finRange

private theorem wellFormed_cnotFanoutLayer {n : ℕ} (iStar : Fin n) (d : Fin n → Bool) :
    ∀ g ∈ cnotFanoutLayer iStar d, g.WellFormed n := by
  intro g hg
  rcases List.mem_filterMap.mp hg with ⟨j, _, hj⟩
  by_cases hcond : j ≠ iStar ∧ d j = true
  · rw [ite_eq_left hcond] at hj
    cases hj
    refine ⟨by simp, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true]
      exact ⟨fun heq ↦ hcond.1 (Fin.ext heq), by simp⟩
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact j.isLt
      · exact iStar.isLt
  · rw [ite_eq_right hcond] at hj
    cases hj

private theorem matrix_cnotFanoutLayer_prefix {n : ℕ} (iStar : Fin n) (d : Fin n → Bool) (r : ℕ)
    (hr : r ≤ n) (y z : Fin n → Bool) :
    (Circuit.matrix (Circuit.ofCodes n
      (((List.finRange n).take r).filterMap
        fun j ↦ if j ≠ iStar ∧ d j = true then some ((false, j.val, [iStar.val]) : GateCode)
                else none))).1 y z =
      if ∀ j : Fin n, y j =
          if j.val < r ∧ j ≠ iStar ∧ d j = true then xor (z j) (z iStar) else z j then
        1
      else 0 := by
  induction r generalizing y with
  | zero =>
    simp only [List.take_zero, List.filterMap_nil, Circuit.ofCodes, Circuit.matrix_nil,
      OneMemClass.coe_one, Matrix.one_apply, Nat.not_lt_zero, false_and, ↓reduceIte]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (congrFun h1)).elim
    · exact (h1 (funext h2)).elim
    · rfl
  | succ r ih =>
    have hlt : r < n := by omega
    have hlen : r < (List.finRange n).length := by simp [hlt]
    have htake : (List.finRange n).take (r + 1) = (List.finRange n).take r ++ [⟨r, hlt⟩] := by
      rw [List.take_succ_eq_append_getElem hlen]
      simp
    rw [htake, List.filterMap_append]
    let rIdx : Fin n := ⟨r, hlt⟩
    by_cases hcond : rIdx ≠ iStar ∧ d rIdx = true
    · have htail :
          List.filterMap
            (fun j : Fin n ↦
              if j ≠ iStar ∧ d j = true then some ((false, j.val, [iStar.val]) : GateCode)
              else none) [rIdx] = [(false, rIdx.val, [iStar.val])] := by simp [hcond]
      rw [htail, Circuit.ofCodes_append, Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
      set flipY : Fin n → Bool := fun w ↦ if w = rIdx then xor (y rIdx) (y iStar) else y w
      have hgate (u : Fin n → Bool) :
          (Circuit.matrix (Circuit.ofCodes n [(false, rIdx.val, [iStar.val])])).1 y u =
            if u = flipY then 1 else 0 :=
        matrix_single_cnot iStar rIdx hcond.1.symm y u
      simp_rw [hgate]
      rw [Fintype.sum_eq_single flipY (fun u hu ↦ by simp [hu])]
      simp only [↓reduceIte, one_mul, ih (by omega)]
      have hiff :
          (∀ j : Fin n, flipY j =
            if j.val < r ∧ j ≠ iStar ∧ d j = true then xor (z j) (z iStar) else z j) ↔
          (∀ j : Fin n, y j =
            if j.val < r + 1 ∧ j ≠ iStar ∧ d j = true then xor (z j) (z iStar) else z j) := by
        constructor <;> intro h
        · have hiStar : y iStar = z iStar := by
            have := h iStar
            simpa [flipY, hcond.1.symm] using this
          intro j
          by_cases hjr : j = rIdx
          · subst hjr
            have h0 := h rIdx
            have hnot : ¬(rIdx.val < r) := by dsimp [rIdx]; omega
            have hlt' : rIdx.val < r + 1 := by dsimp [rIdx]; omega
            simp only [flipY, ↓reduceIte, hnot, false_and] at h0
            rw [ite_eq_left ⟨hlt', hcond.1, hcond.2⟩]
            rw [← h0, hiStar, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          · have h0 := h j
            have hne : j.val ≠ r := fun heq ↦ hjr (Fin.ext heq)
            have hlt_iff : j.val < r + 1 ↔ j.val < r := by omega
            simp only [flipY, hjr, ↓reduceIte, hlt_iff] at h0 ⊢
            exact h0
        · have hiStar : y iStar = z iStar := by
            have := h iStar
            simpa using this
          intro j
          by_cases hjr : j = rIdx
          · subst hjr
            have h0 := h rIdx
            have hnot : ¬(rIdx.val < r) := by dsimp [rIdx]; omega
            have hlt' : rIdx.val < r + 1 := by dsimp [rIdx]; omega
            rw [ite_eq_left ⟨hlt', hcond.1, hcond.2⟩] at h0
            simp only [flipY, ↓reduceIte, hnot, false_and]
            rw [h0, hiStar, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          · have h0 := h j
            have hne : j.val ≠ r := fun heq ↦ hjr (Fin.ext heq)
            have hlt_iff : j.val < r + 1 ↔ j.val < r := by omega
            simp only [flipY, hjr, ↓reduceIte, hlt_iff] at h0 ⊢
            exact h0
      split_ifs with ha hb hb
      · rfl
      · exact (hb (hiff.mp ha)).elim
      · exact (ha (hiff.mpr hb)).elim
      · rfl
    · have htail :
          List.filterMap
            (fun j : Fin n ↦
              if j ≠ iStar ∧ d j = true then some ((false, j.val, [iStar.val]) : GateCode)
              else none) [rIdx] = [] := by simp [hcond]
      rw [htail, List.append_nil, ih (by omega)]
      have hiff :
          (∀ j : Fin n, y j =
            if j.val < r ∧ j ≠ iStar ∧ d j = true then xor (z j) (z iStar) else z j) ↔
          (∀ j : Fin n, y j =
            if j.val < r + 1 ∧ j ≠ iStar ∧ d j = true then xor (z j) (z iStar) else z j) := by
        constructor <;> intro h j
        · by_cases hjr : j = rIdx
          · subst hjr
            have h0 := h rIdx
            have hnot : ¬(rIdx.val < r) := by dsimp [rIdx]; omega
            rw [ite_eq_right (fun hc ↦ hnot hc.1)] at h0
            rw [ite_eq_right (fun hc ↦ hcond hc.2)]
            exact h0
          · have hne : j.val ≠ r := fun heq ↦ hjr (Fin.ext heq)
            have hlt_iff : j.val < r + 1 ↔ j.val < r := by omega
            simpa [hlt_iff] using h j
        · by_cases hjr : j = rIdx
          · subst hjr
            have h0 := h rIdx
            have hnot : ¬(rIdx.val < r) := by dsimp [rIdx]; omega
            rw [ite_eq_right (fun hc ↦ hcond hc.2)] at h0
            rw [ite_eq_right (fun hc ↦ hnot hc.1)]
            exact h0
          · have hne : j.val ≠ r := fun heq ↦ hjr (Fin.ext heq)
            have hlt_iff : j.val < r + 1 ↔ j.val < r := by omega
            simpa [hlt_iff] using h j
      split_ifs with ha hb hb
      · rfl
      · exact (hb (hiff.mp ha)).elim
      · exact (ha (hiff.mpr hb)).elim
      · rfl

/-- Concrete `≤ 2n + 2`-gate circuit preparing the deletion state
`|ψ_{x₀, x₁, b}⟩ = (|x₀⟩ + (-1)^b |x₁⟩) / √2` from `0` input qubits for any distinct `x₀ ≠ x₁`. -/
noncomputable def prepDeletionState {n : ℕ} (x₀ x₁ : Fin n → Bool) (h : x₀ ≠ x₁)
    (b : Bool) : QCircuit 0 0 n where
  width := n
  gates :=
    (if b then [(false, (diffCoord h).val, [])] else []) ++
    [(true, (diffCoord h).val, [])] ++
    cnotFanoutLayer (diffCoord h) (bitXor x₀ x₁) ++
    notLayer x₀
  inWires := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  outCWires := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  outQWires := Function.Embedding.refl _
  out_disjoint i _ := Fin.elim0 i
  wellFormed g hg := by
    simp only [List.mem_append] at hg
    rcases hg with ((hg1 | hg2) | hg3) | hg4
    · by_cases hb : b
      · simp only [hb, ↓reduceIte, List.mem_singleton] at hg1
        subst hg1
        refine ⟨by simp, by simp, ?_⟩
        intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact (diffCoord h).isLt
      · simp [hb] at hg1
    · simp only [List.mem_singleton] at hg2
      subst hg2
      exact ⟨(diffCoord h).isLt, rfl⟩
    · exact wellFormed_cnotFanoutLayer (diffCoord h) (bitXor x₀ x₁) g hg3
    · exact wellFormed_notLayer x₀ g hg4

/-- Width of `prepDeletionState x₀ x₁ h b` is `n`. -/
theorem prepDeletionState_width {n : ℕ} (x₀ x₁ : Fin n → Bool) (h : x₀ ≠ x₁) (b : Bool) :
    (prepDeletionState x₀ x₁ h b).width = n := by rfl

/-- Gate count of `prepDeletionState x₀ x₁ h b` is at most `2 * n + 2`. -/
theorem prepDeletionState_gates_length_le {n : ℕ} (x₀ x₁ : Fin n → Bool) (h : x₀ ≠ x₁)
    (b : Bool) : (prepDeletionState x₀ x₁ h b).gates.length ≤ 2 * n + 2 := by
  have h1 : (if b then [(false, (diffCoord h).val, [])] else ([] : List GateCode)).length ≤ 1 := by
    cases b <;> simp
  have h2 := cnotFanoutLayer_length_le (diffCoord h) (bitXor x₀ x₁)
  have h3 := notLayer_length_le x₀
  simp only [prepDeletionState, List.length_append, List.length_cons, List.length_nil]
  omega

/-- Exact channel output of `prepDeletionState x₀ x₁ h b`: `pureState (deletionState x₀ x₁ b)`. -/
theorem evalChannel_prepDeletionState {n : ℕ} (x₀ x₁ : Fin n → Bool) (h : x₀ ≠ x₁) (b : Bool) :
    (prepDeletionState x₀ x₁ h b).evalChannel
      (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ) =
        pureState (deletionState x₀ x₁ b) := by
  classical
  set iStar := diffCoord h
  set d := bitXor x₀ x₁
  have hd_star : d iStar = true := by
    have hne := diffCoord_spec h
    simp only [d, bitXor_apply, iStar]
    cases hx0 : x₀ (diffCoord h) <;> cases hx1 : x₁ (diffCoord h) <;> simp_all
  have hG : IsEmpty (prepDeletionState x₀ x₁ h b).Garbage := ⟨fun ⟨j, hj⟩ ↦ hj ⟨Sum.inr j, rfl⟩⟩
  have huniq : ∀ g : (prepDeletionState x₀ x₁ h b).Garbage → Bool, g = isEmptyElim := fun g ↦
    funext fun j ↦ isEmptyElim j
  have hK (q : Fin n → Bool) (x : Fin 0 → Bool) :
      (prepDeletionState x₀ x₁ h b).krausOp Fin.elim0 isEmptyElim q x =
        (deletionState x₀ x₁ b).ofLp q := by
    rw [krausOp_apply, isometry_apply, unitary_eq_matrix]
    have hq : (prepDeletionState x₀ x₁ h b).outSplitEquiv.symm ((Fin.elim0, q), isEmptyElim) = q :=
      funext fun i ↦ (prepDeletionState x₀ x₁ h b).outSplitEquiv_symm_outQ Fin.elim0 q isEmptyElim i
    have hx : glue (prepDeletionState x₀ x₁ h b).inWires x (bitZero n) = bitZero n :=
      funext fun i ↦ glue_of_not _ _ _ fun j ↦ Fin.elim0 j
    dsimp only [prepDeletionState] at hq hx ⊢
    rw [hq, hx]
    let g1 : List GateCode := if b then [(false, iStar.val, [])] else []
    let g2 : List GateCode := [(true, iStar.val, [])]
    let g3 : List GateCode := cnotFanoutLayer iStar d
    let g4 : List GateCode := notLayer x₀
    change (Circuit.matrix (Circuit.ofCodes n (g1 ++ g2 ++ g3 ++ g4))).1 q (bitZero n) = _
    rw [Circuit.ofCodes_append, Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
    set q₁ : Fin n → Bool := bitXor q x₀
    have hstep4 (u : Fin n → Bool) :
        (Circuit.matrix (Circuit.ofCodes n g4)).1 q u = if u = q₁ then 1 else 0 := by
      refine (matrix_notLayer x₀ q u).trans ?_
      have hiff : (∀ i : Fin n, q i = xor (u i) (x₀ i)) ↔ u = q₁ := by
        constructor
        · intro hall
          funext i
          have hi := hall i
          simp only [q₁, bitXor_apply, hi, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        · rintro rfl i
          simp only [q₁, bitXor_apply, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      split_ifs with ha hb hb
      · rfl
      · exact (hb (hiff.mp ha)).elim
      · exact (ha (hiff.mpr hb)).elim
      · rfl
    simp_rw [hstep4]
    rw [Fintype.sum_eq_single q₁ (fun u hu ↦ by simp [hu])]
    simp only [↓reduceIte, one_mul, Circuit.ofCodes_append, Circuit.matrix_append,
      Submonoid.coe_mul, Matrix.mul_apply]
    set q₂ : Fin n → Bool := fun j ↦ if j ≠ iStar ∧ d j = true then xor (q₁ j) (q₁ iStar) else q₁ j
    have hstep3 (u : Fin n → Bool) :
        (Circuit.matrix (Circuit.ofCodes n g3)).1 q₁ u = if u = q₂ then 1 else 0 := by
      have htake : (List.finRange n).take n = List.finRange n := by
        rw [List.take_of_length_le]; simp
      have hmat := matrix_cnotFanoutLayer_prefix iStar d n le_rfl q₁ u
      rw [htake] at hmat
      refine hmat.trans ?_
      have hiff :
          (∀ j : Fin n, q₁ j =
            if j.val < n ∧ j ≠ iStar ∧ d j = true then xor (u j) (u iStar) else u j) ↔
          u = q₂ := by
        constructor
        · intro hall
          have hiS : q₁ iStar = u iStar := by simpa using hall iStar
          funext j
          have hj := hall j
          simp only [j.isLt, true_and, ← hiS] at hj
          by_cases hc : j ≠ iStar ∧ d j = true
          · rw [ite_eq_left hc] at hj
            dsimp only [q₂]
            rw [ite_eq_left hc, hj, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          · rw [ite_eq_right hc] at hj
            dsimp only [q₂]
            rw [ite_eq_right hc]
            exact hj.symm
        · rintro rfl j
          have hiS : q₂ iStar = q₁ iStar := by simp [q₂]
          simp only [j.isLt, true_and, hiS]
          by_cases hc : j ≠ iStar ∧ d j = true
          · dsimp only [q₂]
            rw [ite_eq_left hc, ite_eq_left hc, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          · dsimp only [q₂]
            rw [ite_eq_right hc, ite_eq_right hc]
      split_ifs with ha hb hb
      · rfl
      · exact (hb (hiff.mp ha)).elim
      · exact (ha (hiff.mpr hb)).elim
      · rfl
    simp_rw [hstep3]
    rw [Fintype.sum_eq_single q₂ (fun u hu ↦ by simp [hu])]
    simp only [↓reduceIte, one_mul]
    set z_b : Fin n → Bool := fun j ↦ if j = iStar then b else false
    have hstep1 (u : Fin n → Bool) :
        (Circuit.matrix (Circuit.ofCodes n g1)).1 u (bitZero n) = if u = z_b then 1 else 0 := by
      cases b with
      | false =>
        simp only [g1, Bool.false_eq_true, ↓reduceIte, Circuit.ofCodes, List.filterMap_nil,
          Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply]
        have hzb : z_b = bitZero n := funext fun j ↦ by simp [z_b]
        rw [hzb]
      | true =>
        simp only [g1, ↓reduceIte]
        rw [matrix_single_not iStar u (bitZero n)]
        have hiff : (bitZero n = fun w ↦ if w = iStar then !(u iStar) else u w) ↔ u = z_b := by
          constructor
          · intro heq
            funext j
            have hj := congrFun heq j
            by_cases hji : j = iStar
            · subst hji
              simp only [bitZero_apply, ↓reduceIte, z_b] at hj ⊢
              cases hu : u iStar <;> simp [hu] at hj ⊢
            · simp only [bitZero_apply, hji, ↓reduceIte, z_b] at hj ⊢
              exact hj.symm
          · rintro rfl
            funext j
            by_cases hji : j = iStar <;> simp [z_b, hji]
        split_ifs with ha hb hb
        · rfl
        · exact (hb (hiff.mp ha)).elim
        · exact (ha (hiff.mpr hb)).elim
        · rfl
    simp_rw [hstep1]
    rw [Fintype.sum_eq_single z_b (fun u hu ↦ by simp [hu])]
    simp only [↓reduceIte, mul_one]
    rw [matrix_single_hadamard iStar q₂ z_b]
    have hq2_star : q₂ iStar = q₁ iStar := by simp [q₂]
    have hcond_iff : (∀ j : Fin n, j ≠ iStar → q₂ j = z_b j) ↔ (q = x₀ ∨ q = x₁) := by
      constructor
      · intro hall
        by_cases hq1s : q₁ iStar = false
        · left
          funext j
          by_cases hji : j = iStar
          · subst hji
            simp only [q₁, bitXor_apply] at hq1s
            cases hq : q iStar <;> cases hx0 : x₀ iStar <;> simp_all
          · have hj := hall j hji
            simp only [q₂, z_b, hji, ↓reduceIte, hq1s, Bool.xor_false, ite_self] at hj
            simp only [q₁, bitXor_apply] at hj
            cases hq : q j <;> cases hx0 : x₀ j <;> simp_all
        · right
          have hq1t : q₁ iStar = true := by cases h' : q₁ iStar <;> simp_all
          funext j
          by_cases hji : j = iStar
          · subst hji
            simp only [q₁, bitXor_apply] at hq1t
            have hne := diffCoord_spec h
            cases hq : q iStar <;> cases hx0 : x₀ iStar <;>
              cases hx1 : x₁ iStar <;> simp_all [iStar]
          · have hj := hall j hji
            simp only [q₂, z_b, hji, ↓reduceIte, hq1t, Bool.xor_true, ne_eq, not_false_eq_true,
              true_and] at hj
            simp only [q₁, bitXor_apply, d] at hj
            cases hq : q j <;> cases hx0 : x₀ j <;> cases hx1 : x₁ j <;> simp_all
      · rintro (rfl | rfl) j hji
        · have hq1 : ∀ u, q₁ u = false := fun u ↦ by simp [q₁]
          simp [q₂, z_b, hji, hq1]
        · have hq1 : ∀ u, q₁ u = d u := fun u ↦ by simp [q₁, d, Bool.xor_comm]
          simp only [q₂, z_b, hji, ↓reduceIte, hq1, hd_star, Bool.xor_true, ne_eq,
            not_false_eq_true, true_and]
          cases hd : d j <;> simp
    rw [deletionState_apply]
    by_cases hcond : ∀ j : Fin n, j ≠ iStar → q₂ j = z_b j
    · rw [ite_eq_left hcond]
      rcases hcond_iff.mp hcond with hq | hq
      · subst hq
        have hq1s : q₁ iStar = false := by simp [q₁]
        simp [hq2_star, hq1s, h]
      · subst hq
        have hq1s : q₁ iStar = true := by simpa [q₁, d, Bool.xor_comm] using hd_star
        simp [hq2_star, hq1s, h.symm, z_b]
    · rw [ite_eq_right hcond]
      have hnot0 : q ≠ x₀ := fun heq ↦ hcond (hcond_iff.mpr (Or.inl heq))
      have hnot1 : q ≠ x₁ := fun heq ↦ hcond (hcond_iff.mpr (Or.inr heq))
      simp [hnot0, hnot1]
  ext q₁ q₂
  rw [evalChannel_eq_evalBranch, evalBranch_eq_sum,
    Fintype.sum_eq_single isEmptyElim (fun g hg ↦ (hg (huniq g)).elim)]
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, pureState_apply]
  have h0 : ∀ x : Fin 0 → Bool, x = Fin.elim0 := fun x ↦ funext fun i ↦ Fin.elim0 i
  rw [Fintype.sum_eq_single Fin.elim0 (fun x hx ↦ (hx (h0 x)).elim),
    Fintype.sum_eq_single Fin.elim0 (fun x hx ↦ (hx (h0 x)).elim)]
  simp [hK]

/-! ### Classical constant equality check `eqConst` and always-reject `constFalse` -/

/-- Zero-gate always-reject circuit on `m` input qubits (measures a fresh `|0⟩` wire). -/
abbrev constFalse (m : ℕ) : QCircuit m 1 0 where
  width := m + 1
  gates := []
  inWires := Fin.castAddEmb 1
  outCWires := ⟨fun _ ↦ Fin.last m, fun i j _ ↦ Subsingleton.elim i j⟩
  outQWires := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  out_disjoint _ j := Fin.elim0 j
  wellFormed _ hg := nomatch hg

theorem acceptProb_constFalse (m : ℕ)
    (ρ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    (constFalse m).acceptProb ρ = 0 := by
  rw [acceptProb_eq_outcomeProb, outcomeProb_eq_re_trace, evalBranch_eq_sum]
  have hK (g : (constFalse m).Garbage → Bool) :
      (constFalse m).krausOp (fun _ ↦ true) g = 0 := by
    ext q x
    rw [krausOp_apply, isometry_apply, unitary_eq_matrix]
    simp only [Circuit.ofCodes, List.filterMap_nil, Circuit.matrix_nil, OneMemClass.coe_one,
      Matrix.one_apply, Matrix.zero_apply]
    have hne : (constFalse m).outSplitEquiv.symm (((fun _ ↦ true), q), g) ≠
        glue (constFalse m).inWires x (bitZero (m + 1)) := by
      intro heq
      have hlast := congrFun heq (Fin.last m)
      have hL : (constFalse m).outSplitEquiv.symm (((fun _ ↦ true), q), g) (Fin.last m) = true :=
        (constFalse m).outSplitEquiv_symm_outC (fun _ ↦ true) q g 0
      have hR : glue (constFalse m).inWires x (bitZero (m + 1)) (Fin.last m) = false := by
        apply glue_of_not
        intro i hi
        have hval := congrArg Fin.val hi
        simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_last] at hval
        exact absurd hval (ne_of_lt i.isLt)
      rw [hL, hR] at hlast
      exact Bool.noConfusion hlast
    simp [hne]
  simp [hK]

/-- Toffoli AND-chain on `2m + 1` qubits: sets wire `m + i + 1` to `wire (m + i) ∧ wire i`
for `i = 0, …, m - 1` (assuming ancillas `m + 1, …, 2m` start at `|0⟩`). -/
private def andChainLayer (m : ℕ) : List GateCode :=
  (List.finRange m).map fun i ↦ (false, m + i.val + 1, [i.val, m + i.val])

private theorem wellFormed_andChainLayer (m : ℕ) :
    ∀ g ∈ andChainLayer m, g.WellFormed (2 * m + 1) := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
  have hi := i.isLt
  refine ⟨by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true, not_or]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> omega

private theorem matrix_andChainLayer_prefix (m r : ℕ) (hr : r ≤ m)
    (y z : Fin (2 * m + 1) → Bool)
    (hz_anc : ∀ j : Fin m, z ⟨m + j.val + 1, by omega⟩ = false) :
    (Circuit.matrix (Circuit.ofCodes (2 * m + 1) ((andChainLayer m).take r))).1 y z =
      if (∀ u : Fin (2 * m + 1), ¬(m + 1 ≤ u.val ∧ u.val < m + 1 + r) → y u = z u) ∧
          (∀ j : Fin m, j.val < r →
            y ⟨m + j.val + 1, by omega⟩ =
              (z ⟨m, by omega⟩ && decide (∀ l : Fin m, l.val ≤ j.val → z ⟨l.val, by omega⟩ = true)))
        then 1 else 0 := by
  induction r generalizing y with
  | zero =>
    simp only [List.take_zero, Circuit.ofCodes, List.filterMap_nil, Circuit.matrix_nil,
      OneMemClass.coe_one, Matrix.one_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 ⟨fun u _ ↦ congrFun h1 u, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩).elim
    · exact (h1 (funext fun u ↦ h2.1 u (by omega))).elim
    · rfl
  | succ r ih =>
    have hlt : r < m := by omega
    have hlen : r < (andChainLayer m).length := by simp [andChainLayer, hlt]
    have htake : (andChainLayer m).take (r + 1) =
        (andChainLayer m).take r ++ [(false, m + r + 1, [r, m + r])] := by
      rw [List.take_succ_eq_append_getElem hlen]
      simp [andChainLayer]
    rw [htake, Circuit.ofCodes_append, Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
    let c₁ : Fin (2 * m + 1) := ⟨r, by omega⟩
    let c₂ : Fin (2 * m + 1) := ⟨m + r, by omega⟩
    let t : Fin (2 * m + 1) := ⟨m + r + 1, by omega⟩
    have h12 : c₁ ≠ c₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [c₁, c₂] at this; omega
    have h1t : c₁ ≠ t := fun h ↦ by have := congrArg Fin.val h; dsimp [c₁, t] at this; omega
    have h2t : c₂ ≠ t := fun h ↦ by have := congrArg Fin.val h; dsimp [c₂, t] at this; omega
    set flipY : Fin (2 * m + 1) → Bool := fun w ↦ if w = t then xor (y t) (y c₁ && y c₂) else y w
    have hgate (u : Fin (2 * m + 1) → Bool) :
        (Circuit.matrix (Circuit.ofCodes (2 * m + 1) [(false, m + r + 1, [r, m + r])])).1 y u =
          if u = flipY then 1 else 0 :=
      matrix_single_toffoli c₁ c₂ t h12 h1t h2t y u
    simp_rw [hgate]
    rw [Fintype.sum_eq_single flipY (fun u hu ↦ by simp [hu])]
    simp only [↓reduceIte, one_mul]
    rw [ih (by omega) flipY hz_anc]
    have hz_t : z t = false := hz_anc ⟨r, hlt⟩
    have hiff :
        ((∀ u : Fin (2 * m + 1), ¬(m + 1 ≤ u.val ∧ u.val < m + 1 + r) → flipY u = z u) ∧
          (∀ j : Fin m, j.val < r →
            flipY ⟨m + j.val + 1, by omega⟩ =
              (z ⟨m, by omega⟩ &&
                decide (∀ l : Fin m, l.val ≤ j.val → z ⟨l.val, by omega⟩ = true)))) ↔
        ((∀ u : Fin (2 * m + 1), ¬(m + 1 ≤ u.val ∧ u.val < m + 1 + (r + 1)) → y u = z u) ∧
          (∀ j : Fin m, j.val < r + 1 →
            y ⟨m + j.val + 1, by omega⟩ =
              (z ⟨m, by omega⟩ &&
                decide (∀ l : Fin m, l.val ≤ j.val → z ⟨l.val, by omega⟩ = true)))) := by
      have h_prev_eq :
          ∀ (h1 : ∀ u : Fin (2 * m + 1), ¬(m + 1 ≤ u.val ∧ u.val < m + 1 + r) → u ≠ t → y u = z u)
            (h2 : ∀ j : Fin m, j.val < r →
              y ⟨m + j.val + 1, by omega⟩ =
                (z ⟨m, by omega⟩ &&
                  decide (∀ l : Fin m, l.val ≤ j.val → z ⟨l.val, by omega⟩ = true))),
          (y c₁ && y c₂) =
            (z ⟨m, by omega⟩ &&
              decide (∀ l : Fin m, l.val ≤ r → z ⟨l.val, by omega⟩ = true)) := by
        intro h1 h2
        have hc1 : y c₁ = z ⟨r, by omega⟩ := h1 c₁ (by dsimp [c₁]; omega) h1t
        have hc2 : y c₂ =
            (z ⟨m, by omega⟩ &&
              decide (∀ l : Fin m, l.val < r → z ⟨l.val, by omega⟩ = true)) := by
          cases r with
          | zero =>
            have h0 := h1 c₂ (by dsimp [c₂]; omega) h2t
            have heq : c₂ = ⟨m, by omega⟩ := Fin.ext (by dsimp [c₂])
            rw [heq] at h0 ⊢
            rw [h0]
            simp
          | succ r' =>
            have hstep := h2 ⟨r', by omega⟩ (by dsimp; omega)
            have heq : (⟨m + r' + 1, by omega⟩ : Fin (2 * m + 1)) = c₂ :=
              Fin.ext (by dsimp [c₂]; omega)
            rw [heq] at hstep
            rw [hstep]
            congr 1
            exact decide_eq_decide.mpr (forall_congr' fun l ↦
              imp_congr_left (by omega : l.val ≤ r' ↔ l.val < r' + 1))
        rw [hc1, hc2, Bool.and_left_comm]
        congr 1
        by_cases hzr : z ⟨r, by omega⟩ = true
        · rw [hzr, Bool.true_and]
          refine decide_eq_decide.mpr ⟨fun hall l hl ↦ ?_, fun hall l hl ↦ hall l (by omega)⟩
          by_cases hlt' : l.val < r
          · exact hall l hlt'
          · have : (⟨l.val, by omega⟩ : Fin (2 * m + 1)) = ⟨r, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [this]; exact hzr
        · have hzrf : z ⟨r, by omega⟩ = false := Bool.eq_false_iff.mpr hzr
          rw [hzrf, Bool.false_and]
          symm
          rw [decide_eq_false_iff_not]
          intro hall
          exact hzr (hall ⟨r, hlt⟩ le_rfl)
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : ∀ u : Fin (2 * m + 1), ¬(m + 1 ≤ u.val ∧ u.val < m + 1 + (r + 1)) →
            y u = z u := by
          intro u hu
          have hut : u ≠ t := fun h ↦ hu (by rw [h]; dsimp [t]; omega)
          have := h1 u (by omega)
          simpa [flipY, hut] using this
        have h2' : ∀ j : Fin m, j.val < r →
            y ⟨m + j.val + 1, by omega⟩ =
              (z ⟨m, by omega⟩ &&
                decide (∀ l : Fin m, l.val ≤ j.val → z ⟨l.val, by omega⟩ = true)) := by
          intro j hj
          have hjt : (⟨m + j.val + 1, by omega⟩ : Fin (2 * m + 1)) ≠ t := by
            intro h; have := congrArg Fin.val h; change m + j.val + 1 = m + r + 1 at this; omega
          have := h2 j hj
          simpa [flipY, hjt] using this
        have hprod : (y c₁ && y c₂) =
            (z ⟨m, by omega⟩ &&
              decide (∀ l : Fin m, l.val ≤ r → z ⟨l.val, by omega⟩ = true)) :=
          h_prev_eq (fun u hu hut ↦ by
            have := h1 u hu; simpa [flipY, hut] using this) h2'
        refine ⟨h1', fun j hj ↦ ?_⟩
        by_cases hjr : j.val < r
        · exact h2' j hjr
        · have hjeq : j = ⟨r, hlt⟩ := Fin.ext (by dsimp; omega)
          subst hjeq
          have ht_eq := h1 t (by dsimp [t]; omega)
          simp only [flipY, ↓reduceIte, hz_t] at ht_eq
          have hyt : y t = (y c₁ && y c₂) := by
            cases ha : y t <;> cases hb : (y c₁ && y c₂) <;> simp [ha, hb] at ht_eq ⊢
          exact hyt.trans hprod
      · rintro ⟨h1, h2⟩
        have h1_not_t : ∀ u : Fin (2 * m + 1), ¬(m + 1 ≤ u.val ∧ u.val < m + 1 + r) →
            u ≠ t → y u = z u := fun u hu hut ↦ h1 u (by
          intro hlt'
          apply hut
          exact Fin.ext (by dsimp [t]; omega))
        have hprod : (y c₁ && y c₂) =
            (z ⟨m, by omega⟩ &&
              decide (∀ l : Fin m, l.val ≤ r → z ⟨l.val, by omega⟩ = true)) :=
          h_prev_eq h1_not_t fun j hj ↦ h2 j (by omega)
        refine ⟨fun u hu ↦ ?_, fun j hj ↦ ?_⟩
        · by_cases hut : u = t
          · subst hut
            have hyt : y t = (z ⟨m, by omega⟩ &&
                decide (∀ l : Fin m, l.val ≤ r → z ⟨l.val, by omega⟩ = true)) :=
              h2 ⟨r, hlt⟩ (by dsimp; omega)
            simp only [flipY, ↓reduceIte, hz_t]
            rw [hyt, hprod, Bool.xor_self]
          · simp only [flipY, hut, ↓reduceIte]
            exact h1_not_t u hu hut
        · have hjt : (⟨m + j.val + 1, by omega⟩ : Fin (2 * m + 1)) ≠ t := by
            intro h; have := congrArg Fin.val h; change m + j.val + 1 = m + r + 1 at this; omega
          simp only [flipY, hjt, ↓reduceIte]
          exact h2 j (by omega)
    by_cases ha :
        (∀ u : Fin (2 * m + 1), ¬(m + 1 ≤ u.val ∧ u.val < m + 1 + r) → flipY u = z u) ∧
          (∀ j : Fin m, j.val < r →
            flipY ⟨m + j.val + 1, by omega⟩ =
              (z ⟨m, by omega⟩ &&
                decide (∀ l : Fin m, l.val ≤ j.val → z ⟨l.val, by omega⟩ = true)))
    · rw [ite_eq_left ha, ite_eq_left (hiff.mp ha)]
    · rw [ite_eq_right ha, ite_eq_right (mt hiff.mpr ha)]

/-- Constant-equality check circuit `eqConst y : QCircuit m 1 0` accepting computational basis
state `|x⟩` with probability `1` if `x = y` and `0` otherwise (`≤ 2m + 1` gates). -/
def eqConst {m : ℕ} (y : Fin m → Bool) : QCircuit m 1 0 where
  width := 2 * m + 1
  gates :=
    (notLayer (fun i ↦ !y i)).map
      (mapGateCode ((Fin.castAddEmb (m + 1)).trans
        (finCongr (show m + (m + 1) = 2 * m + 1 by omega)).toEmbedding)) ++
    [(false, m, [])] ++
    andChainLayer m
  inWires := (Fin.castAddEmb (m + 1)).trans
    (finCongr (show m + (m + 1) = 2 * m + 1 by omega)).toEmbedding
  outCWires := ⟨fun _ ↦ Fin.last (2 * m), fun i j _ ↦ Subsingleton.elim i j⟩
  outQWires := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  out_disjoint _ j := Fin.elim0 j
  wellFormed g hg := by
    simp only [List.mem_append] at hg
    rcases hg with (hg1 | hg2) | hg3
    · rcases List.mem_map.mp hg1 with ⟨g₀, hg₀, rfl⟩
      exact wellFormed_mapGateCode _ (wellFormed_notLayer (fun i ↦ !y i) g₀ hg₀)
    · simp only [List.mem_singleton] at hg2
      subst hg2
      refine ⟨by simp, by simp, ?_⟩
      intro u hu; simp only [List.mem_singleton] at hu; subst hu; omega
    · exact wellFormed_andChainLayer m g hg3

/-- Width of `eqConst y` is `2 * m + 1`. -/
theorem eqConst_width {m : ℕ} (y : Fin m → Bool) : (eqConst y).width = 2 * m + 1 := by rfl

/-- Gate count of `eqConst y` is at most `2 * m + 1`. -/
theorem eqConst_gates_length_le {m : ℕ} (y : Fin m → Bool) :
    (eqConst y).gates.length ≤ 2 * m + 1 := by
  have h1 := notLayer_length_le (fun i ↦ !y i)
  have h2 : (andChainLayer m).length = m := by simp [andChainLayer]
  simp only [eqConst, List.length_append, List.length_map, List.length_cons, List.length_nil, h2]
  omega

/-- Exact acceptance probability of `eqConst y` on basis state `|x⟩`: `1` iff `x = y`, else `0`. -/
theorem acceptProb_eqConst {m : ℕ} (y x : Fin m → Bool) :
    (eqConst y).acceptProb (pureState (ket x)) = if x = y then 1 else 0 := by
  classical
  -- Compute the unique deterministic output string `outStr` produced by `eqConst y` on `|x⟩`.
  let z₁ : Fin (2 * m + 1) → Bool := fun u ↦
    if h : u.val < m then xor (x ⟨u.val, h⟩) (!y ⟨u.val, h⟩)
    else if u.val = m then true
    else false
  let outStr : Fin (2 * m + 1) → Bool := fun u ↦
    if h : u.val < m then xor (x ⟨u.val, h⟩) (!y ⟨u.val, h⟩)
    else if u.val = m then true
    else decide (∀ l : Fin m, l.val ≤ u.val - (m + 1) → x l = y l)
  have hout_last : outStr (Fin.last (2 * m)) = decide (x = y) := by
    cases m with
    | zero =>
      have hxy : x = y := funext fun i ↦ Fin.elim0 i
      simp [outStr, hxy]
    | succ m' =>
      have hnotlt : ¬(2 * (m' + 1) < m' + 1) := by omega
      have hne : 2 * (m' + 1) ≠ m' + 1 := by omega
      simp only [outStr, Fin.val_last, hnotlt, hne, ↓reduceDIte, ↓reduceIte]
      have hiff :
          (∀ l : Fin (m' + 1), l.val ≤ 2 * (m' + 1) - (m' + 1 + 1) → x l = y l) ↔ x = y := by
        constructor
        · intro h; funext l; exact h l (by omega)
        · rintro rfl _ _; rfl
      by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy, mt hiff.mp hxy]
  have hiso (u : Fin (2 * m + 1) → Bool) :
      (eqConst y).isometry u x = if u = outStr then 1 else 0 := by
    rw [(eqConst y).isometry_apply u x, unitary_eq_matrix]
    let emb : Fin m ↪ Fin (2 * m + 1) :=
      (Fin.castAddEmb (m + 1)).trans (finCongr (show m + (m + 1) = 2 * m + 1 by omega)).toEmbedding
    dsimp only [eqConst]
    change (Circuit.matrix (Circuit.ofCodes (2 * m + 1)
      ((notLayer (fun i ↦ !y i)).map (mapGateCode emb) ++
        [(false, m, [])] ++ andChainLayer m))).1 u
      (glue (eqConst y).inWires x (bitZero (2 * m + 1))) = _
    rw [Circuit.ofCodes_append, Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
    set w₀ : Fin (2 * m + 1) → Bool := glue (eqConst y).inWires x (bitZero (2 * m + 1))
    have hmid (v : Fin (2 * m + 1) → Bool) :
        (Circuit.matrix (Circuit.ofCodes (2 * m + 1)
          ((notLayer (fun i ↦ !y i)).map (mapGateCode emb) ++ [(false, m, [])]))).1 v w₀ =
          if v = z₁ then 1 else 0 := by
      rw [Circuit.ofCodes_append, Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
      let mIdx : Fin (2 * m + 1) := ⟨m, by omega⟩
      set flipV : Fin (2 * m + 1) → Bool := fun w ↦ if w = mIdx then !(v mIdx) else v w
      have hgate (a : Fin (2 * m + 1) → Bool) :
          (Circuit.matrix (Circuit.ofCodes (2 * m + 1) [(false, m, [])])).1 v a =
            if a = flipV then 1 else 0 :=
        matrix_single_not mIdx v a
      simp_rw [hgate]
      rw [Fintype.sum_eq_single flipV (fun a ha ↦ by simp [ha])]
      simp only [↓reduceIte, one_mul,
        ofCodes_map_mapGateCode emb (wellFormed_notLayer (fun i ↦ !y i)),
        Circuit.matrix_mapWires]
      change (if AgreeOff emb flipV w₀ then
          (Circuit.matrix (Circuit.ofCodes m (notLayer (fun i ↦ !y i)))).1 (flipV ∘ emb) (w₀ ∘ emb)
        else 0) = _
      rw [matrix_notLayer (fun i ↦ !y i) (flipV ∘ emb) (w₀ ∘ emb)]
      have hw0_on (i : Fin m) : w₀ (emb i) = x i := by
        have heq : emb i = (eqConst y).inWires i := Fin.ext rfl
        rw [heq]
        exact glue_apply_emb (eqConst y).inWires x (bitZero (2 * m + 1)) i
      have hw0_off (w : Fin (2 * m + 1)) (hw : ¬(w.val < m)) : w₀ w = false := by
        apply glue_of_not
        intro i hi
        have hval := congrArg Fin.val hi
        dsimp [eqConst] at hval
        exact hw (hval ▸ i.isLt)
      have hiff :
          (AgreeOff emb flipV w₀ ∧
            ∀ i : Fin m, (flipV ∘ emb) i = xor ((w₀ ∘ emb) i) (!y i)) ↔
          v = z₁ := by
        constructor
        · rintro ⟨hoff, hon⟩
          funext w
          by_cases hlt : w.val < m
          · have hwm : w ≠ mIdx := fun h ↦ by
              have := congrArg Fin.val h; dsimp [mIdx] at this; omega
            have hi := hon ⟨w.val, hlt⟩
            have hemb : emb ⟨w.val, hlt⟩ = w := Fin.ext rfl
            rw [Function.comp_apply, Function.comp_apply, hw0_on ⟨w.val, hlt⟩, hemb] at hi
            simp only [flipV, hwm, ↓reduceIte] at hi
            simpa [z₁, hlt] using hi
          · have hnot : ∀ i : Fin m, emb i ≠ w := fun i hi ↦ by
              have hval := congrArg Fin.val hi; dsimp [emb] at hval; omega
            have hfw := hoff w hnot
            rw [hw0_off w hlt] at hfw
            by_cases hwm : w.val = m
            · have hweq : w = mIdx := Fin.ext hwm
              subst hweq
              simp only [flipV, ↓reduceIte, z₁, hlt] at hfw ⊢
              cases hv : v mIdx <;> simp_all
            · have hwne : w ≠ mIdx := fun h ↦ hwm (congrArg Fin.val h)
              simp only [flipV, hwne, ↓reduceIte] at hfw
              simp [z₁, hlt, hwm, hfw]
        · rintro rfl
          refine ⟨fun w hw ↦ ?_, fun i ↦ ?_⟩
          · have hlt : ¬(w.val < m) := fun h ↦ hw ⟨w.val, h⟩ (Fin.ext rfl)
            rw [hw0_off w hlt]
            by_cases hwm : w.val = m
            · have hweq : w = mIdx := Fin.ext hwm
              subst hweq
              simp [flipV, z₁, mIdx]
            · have hwne : w ≠ mIdx := fun h ↦ hwm (congrArg Fin.val h)
              simp [flipV, hwne, z₁, hlt, hwm]
          · have hne : emb i ≠ mIdx := fun h ↦ by
              have := congrArg Fin.val h; dsimp [emb, mIdx] at this; omega
            rw [Function.comp_apply, Function.comp_apply, hw0_on i]
            simp only [flipV, hne, ↓reduceIte]
            simp [z₁, emb, i.isLt]
      by_cases h1 : AgreeOff emb flipV w₀
      · by_cases h2 : ∀ i : Fin m, (flipV ∘ emb) i = xor ((w₀ ∘ emb) i) (!y i)
        · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
        · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun hv ↦ h2 (hiff.mpr hv).2)]
      · rw [ite_eq_right h1, ite_eq_right (fun hv ↦ h1 (hiff.mpr hv).1)]
    simp_rw [hmid]
    rw [Fintype.sum_eq_single z₁ (fun v hv ↦ by simp [hv])]
    simp only [↓reduceIte, mul_one]
    have htake : (andChainLayer m).take m = andChainLayer m := by
      rw [List.take_of_length_le]; simp [andChainLayer]
    have hz1_anc (j : Fin m) : z₁ ⟨m + j.val + 1, by omega⟩ = false := by
      have h1 : ¬(m + j.val + 1 < m) := by omega
      have h2 : m + j.val + 1 ≠ m := by omega
      simp [z₁, h1, h2]
    rw [← htake, matrix_andChainLayer_prefix m m le_rfl u z₁ hz1_anc]
    have hz1_m : z₁ ⟨m, by omega⟩ = true := by simp [z₁]
    have hz1_lt (l : Fin m) : z₁ ⟨l.val, by omega⟩ = true ↔ x l = y l := by
      simp only [z₁, l.isLt, ↓reduceDIte]
      cases hx : x l <;> cases hy : y l <;> simp
    have hiff :
        ((∀ w : Fin (2 * m + 1), ¬(m + 1 ≤ w.val ∧ w.val < m + 1 + m) → u w = z₁ w) ∧
          (∀ j : Fin m, j.val < m →
            u ⟨m + j.val + 1, by omega⟩ =
              (z₁ ⟨m, by omega⟩ &&
                decide (∀ l : Fin m, l.val ≤ j.val → z₁ ⟨l.val, by omega⟩ = true)))) ↔
        u = outStr := by
      constructor
      · rintro ⟨h1, h2⟩
        funext w
        by_cases hlt : w.val < m
        · have := h1 w (by omega)
          simpa [z₁, outStr, hlt] using this
        · by_cases hwm : w.val = m
          · have := h1 w (by omega)
            simpa [z₁, outStr, hlt, hwm] using this
          · have hge : m + 1 ≤ w.val := by omega
            have hjlt : w.val - (m + 1) < m := by omega
            have hj := h2 ⟨w.val - (m + 1), hjlt⟩ hjlt
            have hw_eq : (⟨m + (w.val - (m + 1)) + 1, by omega⟩ : Fin (2 * m + 1)) = w :=
              Fin.ext (by dsimp; omega)
            rw [hw_eq, hz1_m, Bool.true_and] at hj
            simp only [outStr, hlt, hwm, ↓reduceDIte, ↓reduceIte]
            rw [hj]
            exact decide_eq_decide.mpr (forall_congr' fun l ↦ imp_congr_right fun _ ↦ hz1_lt l)
      · rintro rfl
        refine ⟨fun w hw ↦ ?_, fun j _ ↦ ?_⟩
        · by_cases hlt : w.val < m
          · simp [outStr, z₁, hlt]
          · have hwm : w.val = m := by omega
            simp [outStr, z₁, hwm]
        · have hnotlt : ¬(m + j.val + 1 < m) := by omega
          have hne : m + j.val + 1 ≠ m := by omega
          simp only [outStr, hnotlt, hne, ↓reduceDIte, ↓reduceIte, hz1_m, Bool.true_and]
          have hsub : m + j.val + 1 - (m + 1) = j.val := by omega
          rw [hsub]
          exact decide_eq_decide.mpr (forall_congr' fun l ↦ imp_congr_right fun _ ↦ (hz1_lt l).symm)
    split_ifs with ha hb hb
    · rfl
    · exact (hb (hiff.mp ha)).elim
    · exact (ha (hiff.mpr hb)).elim
    · rfl
  -- Now evaluate `acceptProb` by collapsing the garbage sum to the single state `outStr`.
  rw [acceptProb_eq_outcomeProb, outcomeProb_eq_re_trace, evalBranch_eq_sum, Matrix.trace_sum]
  let outStr' : Fin (eqConst y).width → Bool := outStr
  have hiso' (u : Fin (eqConst y).width → Bool) :
      (eqConst y).isometry u x = if u = outStr' then 1 else 0 := by
    have h := hiso u
    split_ifs at h ⊢ with h1 h2 h2
    · exact h
    · exact (h2 h1).elim
    · exact (h1 h2).elim
    · exact h
  have hterm (g : (eqConst y).Garbage → Bool) :
      ((eqConst y).krausOp (fun _ ↦ true) g * pureState (ket x) *
          ((eqConst y).krausOp (fun _ ↦ true) g)ᴴ).trace =
        if (eqConst y).outSplitEquiv.symm (((fun _ ↦ true), Fin.elim0), g) = outStr' then 1
        else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      pureState_apply, ket_apply, krausOp_apply]
    have h0 : ∀ q : Fin 0 → Bool, q = Fin.elim0 := fun q ↦ funext fun i ↦ Fin.elim0 i
    rw [Fintype.sum_eq_single Fin.elim0 (fun q hq ↦ (hq (h0 q)).elim),
      Fintype.sum_eq_single x (fun b hb ↦ by simp [hb]),
      Fintype.sum_eq_single x (fun a ha ↦ by simp [ha])]
    simp only [↓reduceIte, star_one, mul_one]
    rw [hiso']
    split_ifs <;> simp
  simp_rw [hterm]
  let gOut : (eqConst y).Garbage → Bool := fun j ↦ outStr' j.1
  by_cases hxy : x = y
  · have hEq : (eqConst y).outSplitEquiv.symm (((fun _ ↦ true), Fin.elim0), gOut) = outStr' := by
      funext w
      by_cases hc : w = Fin.last (2 * m)
      · subst hc
        have hL := (eqConst y).outSplitEquiv_symm_outC (fun _ ↦ true) Fin.elim0 gOut 0
        exact hL.trans (by simp [outStr', hout_last, hxy])
      · have hw : ¬∃ s, (eqConst y).outWires s = w := by
          rintro ⟨s, hs⟩
          cases s with
          | inl i => exact hc hs.symm
          | inr i => exact Fin.elim0 i
        exact (eqConst y).outSplitEquiv_symm_garbage (fun _ ↦ true) Fin.elim0 gOut ⟨w, hw⟩
    rw [Fintype.sum_eq_single gOut]
    · rw [hEq, ite_eq_left rfl, ite_eq_left hxy]
      exact Complex.one_re
    · intro g hg
      have hne : (eqConst y).outSplitEquiv.symm (((fun _ ↦ true), Fin.elim0), g) ≠ outStr' := by
        intro heq
        apply hg
        have h1 := (eqConst y).outSplitEquiv.symm.injective (heq.trans hEq.symm)
        exact congrArg Prod.snd h1
      simp [hne]
  · have hzero : ∀ g : (eqConst y).Garbage → Bool,
        (eqConst y).outSplitEquiv.symm (((fun _ ↦ true), Fin.elim0), g) ≠ outStr' := by
      intro g heq
      have hlast := congrFun heq (Fin.last (2 * m))
      have hL := (eqConst y).outSplitEquiv_symm_outC (fun _ ↦ true) Fin.elim0 g 0
      have hcw : (eqConst y).outCWires 0 = Fin.last (2 * m) := rfl
      rw [hcw] at hL
      rw [hL] at hlast
      change true = outStr (Fin.last (2 * m)) at hlast
      rw [hout_last] at hlast
      simp [hxy] at hlast
    simp [hzero, hxy]

end QCircuit

/-! ### Polynomial-size lifts to `QPTFamily` -/

namespace QPTFamily

/-- Family of deletion-state preparation circuits for any family of distinct pairs `x₀ λ ≠ x₁ λ`. -/
noncomputable def prepDeletionState {n : ℕ → ℕ} (hn : PolynomiallyBounded n)
    (x₀ x₁ : ∀ k, Fin (n k) → Bool) (h : ∀ k, x₀ k ≠ x₁ k) (b : ℕ → Bool) :
    QPTFamily (fun _ ↦ 0) (fun _ ↦ 0) n where
  circuit k := QCircuit.prepDeletionState (x₀ k) (x₁ k) (h k) (b k)
  poly_width := by
    have heq : (fun k ↦ (QCircuit.prepDeletionState (x₀ k) (x₁ k) (h k) (b k)).width) = n :=
      funext fun k ↦ QCircuit.prepDeletionState_width (x₀ k) (x₁ k) (h k) (b k)
    rw [heq]
    exact hn
  poly_gates :=
    (((PolynomiallyBounded.const 2).mul hn).add (PolynomiallyBounded.const 2)).mono_of_le
      fun k ↦ QCircuit.prepDeletionState_gates_length_le (x₀ k) (x₁ k) (h k) (b k)

theorem prepDeletionState_circuit {n : ℕ → ℕ} (hn : PolynomiallyBounded n)
    (x₀ x₁ : ∀ k, Fin (n k) → Bool) (h : ∀ k, x₀ k ≠ x₁ k) (b : ℕ → Bool) (k : ℕ) :
    (prepDeletionState hn x₀ x₁ h b).circuit k =
      QCircuit.prepDeletionState (x₀ k) (x₁ k) (h k) (b k) := by rfl

/-- Family of constant-equality check circuits `eqConst (y λ)`. -/
def eqConst {m : ℕ → ℕ} (hm : PolynomiallyBounded m) (y : ∀ k, Fin (m k) → Bool) :
    QPTFamily m (fun _ ↦ 1) (fun _ ↦ 0) where
  circuit k := QCircuit.eqConst (y k)
  poly_width := by
    have heq : (fun k ↦ (QCircuit.eqConst (y k)).width) = fun k ↦ 2 * m k + 1 :=
      funext fun k ↦ QCircuit.eqConst_width (y k)
    rw [heq]
    exact ((PolynomiallyBounded.const 2).mul hm).add (PolynomiallyBounded.const 1)
  poly_gates :=
    (((PolynomiallyBounded.const 2).mul hm).add (PolynomiallyBounded.const 1)).mono_of_le
      fun k ↦ QCircuit.eqConst_gates_length_le (y k)

theorem eqConst_circuit {m : ℕ → ℕ} (hm : PolynomiallyBounded m) (y : ∀ k, Fin (m k) → Bool)
    (k : ℕ) : (eqConst hm y).circuit k = QCircuit.eqConst (y k) := by rfl

/-- Family of zero-gate always-reject circuits. -/
def constFalse {m : ℕ → ℕ} (hm : PolynomiallyBounded m) :
    QPTFamily m (fun _ ↦ 1) (fun _ ↦ 0) where
  circuit k := QCircuit.constFalse (m k)
  poly_width := hm.add (PolynomiallyBounded.const 1)
  poly_gates := by simpa [QCircuit.constFalse] using PolynomiallyBounded.const 0

theorem constFalse_circuit {m : ℕ → ℕ} (hm : PolynomiallyBounded m) (k : ℕ) :
    (constFalse hm).circuit k = QCircuit.constFalse (m k) := by rfl

end QPTFamily

end Papers.arxiv_2304_09846
