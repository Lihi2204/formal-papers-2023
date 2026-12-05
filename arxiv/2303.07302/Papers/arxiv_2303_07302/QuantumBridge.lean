module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothée Goubault de Brugière, Simon
   Martiel, "Shallower CNOT circuits on realistic quantum hardware", arXiv:2303.07302,
   https://arxiv.org/abs/2303.07302. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import Papers.arxiv_2303_07302.Defs

import Mathlib.Tactic.FinCases

/-!
# Quantum Circuit Semantics Bridge (`Cslib.Quantum`)

This module connects the layered `ZMod 2` linear-reversible `CNOTCircuit` model of
`Papers.arxiv_2303_07302.Defs` to the upstream `Cslib.Quantum.Circuit` unitary semantics in
`CslibFrontier.Computability.Circuit.Quantum.{Basic,GateMatrix}`:

- `boolToVec` and `vecToBool`: canonical bijection between computational basis bitstrings
  `Fin n → Bool` and binary vectors `Fin n → ZMod 2`.
- `CNOTGate.toPlacedGate`, `CNOTLayer.toQuantumCircuit`, and `CNOTCircuit.toQuantumCircuit`:
  embedding of connectivity-constrained CNOT circuits into `Cslib.Quantum.Circuit n` over the
  CNOT gate set `{⟨2, Cslib.Quantum.Gate.cnot⟩}`.
- `CNOTCircuit.toQuantumCircuit_eval_ket`, `CNOTCircuit.toQuantumCircuit_run`, and
  `CNOTCircuit.toQuantumCircuit_measure`: exact unitary equivalence proving that evaluating
  `C.toQuantumCircuit` on computational basis state `|x⟩` produces `|C.toMatrix *ᵥ x⟩`
  (Section 2.1 of `arXiv:2303.07302`).
-/

public section

namespace Papers.arxiv_2303_07302

open scoped Matrix

/-! ## Computational Basis Bitstring–Binary Vector Equivalence -/

/-- Convert a computational basis bitstring `Fin n → Bool` to a binary vector `Fin n → ZMod 2`. -/
def boolToVec {n : ℕ} (x : Fin n → Bool) : Fin n → ZMod 2 :=
  fun i ↦ if x i then 1 else 0

/-- Convert a binary vector `Fin n → ZMod 2` to a computational basis bitstring `Fin n → Bool`. -/
def vecToBool {n : ℕ} (v : Fin n → ZMod 2) : Fin n → Bool :=
  fun i ↦ v i == 1

private theorem zmod2_beq_bool (a : Bool) : ((if a then (1 : ZMod 2) else 0) == 1) = a := by
  cases a <;> decide

private theorem zmod2_bool_beq (z : ZMod 2) : (if (z == 1) then (1 : ZMod 2) else 0) = z := by
  fin_cases z <;> rfl

private theorem zmod2_add_bool (a b : Bool) :
    (((if a then (1 : ZMod 2) else 0) + (if b then 1 else 0)) == 1) = (a ^^ b) := by
  cases a <;> cases b <;> decide

theorem vecToBool_boolToVec {n : ℕ} (x : Fin n → Bool) :
    vecToBool (boolToVec x) = x := by
  funext i
  exact zmod2_beq_bool (x i)

theorem boolToVec_vecToBool {n : ℕ} (v : Fin n → ZMod 2) :
    boolToVec (vecToBool v) = v := by
  funext i
  exact zmod2_bool_beq (v i)

theorem vecToBool_add_boolToVec {n : ℕ} (x y : Fin n → Bool) (i : Fin n) :
    vecToBool (boolToVec x + boolToVec y) i = (x i ^^ y i) :=
  zmod2_add_bool (x i) (y i)

/-! ## Embedding CNOT Gates, Layers, and Circuits into `Cslib.Quantum.Circuit` -/

/-- Embed a hardware-compliant `CNOTGate G` on `Fin n` as a `Cslib.Quantum.PlacedGate n`
implementing `Cslib.Quantum.Gate.cnot` on wires `0 ↦ g.ctrl`, `1 ↦ g.tgt`. -/
noncomputable def CNOTGate.toPlacedGate {n : ℕ} {G : SimpleGraph (Fin n)} (g : CNOTGate G) :
    Cslib.Quantum.PlacedGate n where
  arity := 2
  gate := Cslib.Quantum.Gate.cnot
  wires :=
    ⟨fun i ↦ if i = 0 then g.ctrl else g.tgt, fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij g.ne
      · exact absurd hij g.ne.symm
      · rfl⟩

/-- Flatten a depth-1 parallel CNOT layer into a sequential `Cslib.Quantum.Circuit n`. -/
noncomputable def CNOTLayer.toQuantumCircuit {n : ℕ} {G : SimpleGraph (Fin n)} (L : CNOTLayer G) :
    Cslib.Quantum.Circuit n :=
  L.gates.reverse.map CNOTGate.toPlacedGate

/-- Flatten a layered `CNOTCircuit G` into a `Cslib.Quantum.Circuit n`. -/
noncomputable def CNOTCircuit.toQuantumCircuit {n : ℕ} {G : SimpleGraph (Fin n)}
    (C : CNOTCircuit G) : Cslib.Quantum.Circuit n :=
  C.layers.flatMap CNOTLayer.toQuantumCircuit

/-- Every gate in `C.toQuantumCircuit` is the `2`-qubit CNOT gate. -/
theorem CNOTCircuit.toQuantumCircuit_isOver_cnot {n : ℕ} {G : SimpleGraph (Fin n)}
    (C : CNOTCircuit G) :
    Cslib.Quantum.Circuit.IsOver {⟨2, Cslib.Quantum.Gate.cnot⟩} C.toQuantumCircuit := by
  intro pg hpg
  simp only [toQuantumCircuit, CNOTLayer.toQuantumCircuit, List.mem_flatMap, List.mem_map,
    List.mem_reverse] at hpg
  rcases hpg with ⟨_, _, g, _, rfl⟩
  rfl

private theorem gate_mulVec_apply {n : ℕ} {G : SimpleGraph (Fin n)} (g : CNOTGate G)
    (v : Fin n → ZMod 2) (r : Fin n) :
    (g.toMatrix *ᵥ v) r = if r = g.tgt then v g.tgt + v g.ctrl else v r := by
  have h := g.toMatrix_mul_apply (Matrix.of fun i (_ : Unit) ↦ v i) r ()
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

private theorem gate_vecToBool_apply {n : ℕ} {G : SimpleGraph (Fin n)} (g : CNOTGate G)
    (x : Fin n → Bool) (r : Fin n) :
    vecToBool (g.toMatrix *ᵥ boolToVec x) r =
      if r = g.tgt then (x g.tgt ^^ x g.ctrl) else x r := by
  simp only [vecToBool, gate_mulVec_apply]
  split_ifs with hr
  · exact zmod2_add_bool (x g.tgt) (x g.ctrl)
  · exact zmod2_beq_bool (x r)

/-- A single `CNOTGate` embedded via `toPlacedGate` acts on computational basis kets as
`|x⟩ ↦ |g.toMatrix *ᵥ x⟩`. -/
theorem CNOTGate.toPlacedGate_eval_ket {n : ℕ} {G : SimpleGraph (Fin n)}
    (g : CNOTGate G) (x : Fin n → Bool) :
    g.toPlacedGate.eval (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (vecToBool (g.toMatrix *ᵥ boolToVec x)) := by
  classical
  apply PiLp.ext
  intro y
  rw [Cslib.Quantum.PlacedGate.eval_ket_apply, Cslib.Quantum.PlacedGate.matrix_apply,
    Cslib.Quantum.ket_apply]
  dsimp only [CNOTGate.toPlacedGate]
  rw [Cslib.Quantum.Gate.cnot_apply]
  let w : Fin 2 ↪ Fin n :=
    ⟨fun i ↦ if i = 0 then g.ctrl else g.tgt, fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij g.ne
      · exact absurd hij g.ne.symm
      · rfl⟩
  change (if ∀ j : Fin n, (¬∃ i : Fin 2, w i = j) → y j = x j then
      if y ∘ w = Function.update (x ∘ w) 1 ((x ∘ w) 1 ^^ (x ∘ w) 0) then 1 else 0
    else 0) = if y = vecToBool (g.toMatrix *ᵥ boolToVec x) then 1 else 0
  have hw0 : w 0 = g.ctrl := rfl
  have hw1 : w 1 = g.tgt := rfl
  by_cases hy : y = vecToBool (g.toMatrix *ᵥ boolToVec x)
  · subst hy
    have hrest : ∀ j : Fin n, (¬∃ i : Fin 2, w i = j) →
        vecToBool (g.toMatrix *ᵥ boolToVec x) j = x j := by
      intro j hj
      rw [gate_vecToBool_apply]
      have hne : j ≠ g.tgt := fun h ↦ hj ⟨1, h.symm⟩
      simp [hne]
    have hwire : (vecToBool (g.toMatrix *ᵥ boolToVec x)) ∘ w =
        Function.update (x ∘ w) 1 ((x ∘ w) 1 ^^ (x ∘ w) 0) := by
      funext i
      fin_cases i
      · change vecToBool (g.toMatrix *ᵥ boolToVec x) (w 0) =
          Function.update (x ∘ w) 1 ((x ∘ w) 1 ^^ (x ∘ w) 0) 0
        rw [gate_vecToBool_apply, hw0, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        simp [g.ne, hw0]
      · change vecToBool (g.toMatrix *ᵥ boolToVec x) (w 1) =
          Function.update (x ∘ w) 1 ((x ∘ w) 1 ^^ (x ∘ w) 0) 1
        rw [gate_vecToBool_apply, hw1, Function.update_self]
        simp [hw0, hw1]
    simp only [hwire, ↓reduceIte]
    split_ifs
    rfl
  · simp only [hy, ↓reduceIte]
    split_ifs with hrest hwire
    · exfalso
      apply hy
      funext j
      rw [gate_vecToBool_apply]
      by_cases hjt : j = g.tgt
      · subst hjt
        have h1 := congr_fun hwire 1
        simpa [Function.comp_apply, hw0, hw1] using h1
      · simp only [hjt, ↓reduceIte]
        by_cases hjc : j = g.ctrl
        · subst hjc
          have h0 := congr_fun hwire 0
          simpa [Function.comp_apply, hw0] using h0
        · apply hrest j
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hjc hi.symm
          · exact hjt hi.symm
    · rfl
    · rfl

private theorem gateList_eval_ket {n : ℕ} {G : SimpleGraph (Fin n)}
    (gs : List (CNOTGate G)) (x : Fin n → Bool) :
    Cslib.Quantum.Circuit.eval (gs.reverse.map CNOTGate.toPlacedGate) (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (vecToBool ((gs.map CNOTGate.toMatrix).prod *ᵥ boolToVec x)) := by
  induction gs generalizing x with
  | nil =>
    simp [Cslib.Quantum.Circuit.eval_nil, vecToBool_boolToVec]
  | cons g tl ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_cons]
    rw [Cslib.Quantum.Circuit.eval_append, ih, Cslib.Quantum.Circuit.eval_cons,
      Cslib.Quantum.Circuit.eval_nil, g.toPlacedGate_eval_ket, boolToVec_vecToBool,
      Matrix.mulVec_mulVec]

private theorem gateList_prod_mul_apply_of_not_tgt {n : ℕ} {G : SimpleGraph (Fin n)}
    (gs : List (CNOTGate G)) (v : Fin n → ZMod 2) (r : Fin n) (hr : ∀ g ∈ gs, r ≠ g.tgt) :
    ((gs.map CNOTGate.toMatrix).prod *ᵥ v) r = v r := by
  induction gs with
  | nil => simp
  | cons g tl ih =>
    simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
    rw [gate_mulVec_apply]
    simp only [hr g (List.mem_cons_self ..), ↓reduceIte]
    exact ih (fun g' hg' ↦ hr g' (List.mem_cons_of_mem _ hg'))

private theorem disjoint_tgt_ne_tgt {n : ℕ} {G : SimpleGraph (Fin n)} {g₁ g₂ : CNOTGate G}
    (h : g₁.Disjoint g₂) : g₁.tgt ≠ g₂.tgt := by
  rw [CNOTGate.disjoint_iff_support, Set.disjoint_left] at h
  intro heq
  exact h (by rw [CNOTGate.support_eq]; exact Or.inr rfl)
    (by rw [CNOTGate.support_eq, heq]; exact Or.inr rfl)

private theorem disjoint_ctrl_ne_tgt {n : ℕ} {G : SimpleGraph (Fin n)} {g₁ g₂ : CNOTGate G}
    (h : g₁.Disjoint g₂) : g₁.ctrl ≠ g₂.tgt := by
  rw [CNOTGate.disjoint_iff_support, Set.disjoint_left] at h
  intro heq
  exact h (by rw [CNOTGate.support_eq]; exact Or.inl rfl)
    (by rw [CNOTGate.support_eq, heq]; exact Or.inr rfl)

private theorem gateList_prod_mul_apply_of_mem {n : ℕ} {G : SimpleGraph (Fin n)}
    (gs : List (CNOTGate G)) (hpd : gs.Pairwise CNOTGate.Disjoint)
    (v : Fin n → ZMod 2) {g : CNOTGate G} (hg : g ∈ gs) :
    ((gs.map CNOTGate.toMatrix).prod *ᵥ v) g.tgt = v g.tgt + v g.ctrl := by
  induction gs with
  | nil => cases hg
  | cons g' tl ih =>
    rw [List.pairwise_cons] at hpd
    simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
    rcases List.mem_cons.mp hg with rfl | hmem
    · rw [gate_mulVec_apply]
      simp only [↓reduceIte]
      rw [gateList_prod_mul_apply_of_not_tgt tl v g.tgt
            (fun g'' hg'' ↦ disjoint_tgt_ne_tgt (hpd.1 g'' hg'')),
          gateList_prod_mul_apply_of_not_tgt tl v g.ctrl
            (fun g'' hg'' ↦ disjoint_ctrl_ne_tgt (hpd.1 g'' hg''))]
    · rw [gate_mulVec_apply]
      simp only [(disjoint_tgt_ne_tgt (hpd.1 g hmem)).symm, ↓reduceIte]
      exact ih hpd.2 hmem

private theorem layer_mulVec_eq_prod {n : ℕ} {G : SimpleGraph (Fin n)}
    (L : CNOTLayer G) (v : Fin n → ZMod 2) :
    (L.gates.map CNOTGate.toMatrix).prod *ᵥ v = L.toMatrix *ᵥ v := by
  funext r
  by_cases h : ∃ g ∈ L.gates, r = g.tgt
  · rcases h with ⟨g, hg, rfl⟩
    rw [gateList_prod_mul_apply_of_mem L.gates L.pairwise_disjoint v hg]
    have hL := L.toMatrix_mul_apply_of_mem (Matrix.of fun i (_ : Unit) ↦ v i) hg ()
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hL.symm
  · push Not at h
    rw [gateList_prod_mul_apply_of_not_tgt L.gates v r h]
    have hL := L.toMatrix_mul_apply_of_not_tgt (Matrix.of fun i (_ : Unit) ↦ v i) r () h
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hL.symm

/-- A depth-1 `CNOTLayer` acts on computational basis states as `|x⟩ ↦ |L.toMatrix *ᵥ x⟩`. -/
theorem CNOTLayer.toQuantumCircuit_eval_ket {n : ℕ} {G : SimpleGraph (Fin n)}
    (L : CNOTLayer G) (x : Fin n → Bool) :
    Cslib.Quantum.Circuit.eval L.toQuantumCircuit (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (vecToBool (L.toMatrix *ᵥ boolToVec x)) := by
  rw [toQuantumCircuit, gateList_eval_ket, layer_mulVec_eq_prod]

/-- **Unitary semantics of layered CNOT circuits (`arXiv:2303.07302`, Section 2.1)**:
evaluating `C.toQuantumCircuit` on any computational basis state `|x⟩` produces
`|C.toMatrix *ᵥ x⟩`. -/
theorem CNOTCircuit.toQuantumCircuit_eval_ket {n : ℕ} {G : SimpleGraph (Fin n)}
    (C : CNOTCircuit G) (x : Fin n → Bool) :
    Cslib.Quantum.Circuit.eval C.toQuantumCircuit (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (vecToBool (C.toMatrix *ᵥ boolToVec x)) := by
  rcases C with ⟨ls⟩
  induction ls generalizing x with
  | nil =>
    simp [toQuantumCircuit, toMatrix_nil, Cslib.Quantum.Circuit.eval_nil, vecToBool_boolToVec]
  | cons L tl ih =>
    have hq : (⟨L :: tl⟩ : CNOTCircuit G).toQuantumCircuit =
        L.toQuantumCircuit ++ (⟨tl⟩ : CNOTCircuit G).toQuantumCircuit := rfl
    rw [hq, Cslib.Quantum.Circuit.eval_append, L.toQuantumCircuit_eval_ket, ih, boolToVec_vecToBool,
      Matrix.mulVec_mulVec, ← toMatrix_cons]

/-- Running `C.toQuantumCircuit` on input bitstring `x` produces `|C.toMatrix *ᵥ x⟩`. -/
theorem CNOTCircuit.toQuantumCircuit_run {n : ℕ} {G : SimpleGraph (Fin n)}
    (C : CNOTCircuit G) (x : Fin n → Bool) :
    Cslib.Quantum.Circuit.run C.toQuantumCircuit x =
      Cslib.Quantum.ket (vecToBool (C.toMatrix *ᵥ boolToVec x)) :=
  C.toQuantumCircuit_eval_ket x

/-- Computational-basis measurement of `C.toQuantumCircuit` on input `x` deterministically yields
`vecToBool (C.toMatrix *ᵥ boolToVec x)` with probability `1`. -/
theorem CNOTCircuit.toQuantumCircuit_measure {n : ℕ} {G : SimpleGraph (Fin n)}
    (C : CNOTCircuit G) (x y : Fin n → Bool) :
    Cslib.Quantum.Circuit.measure C.toQuantumCircuit x y =
      if y = vecToBool (C.toMatrix *ᵥ boolToVec x) then 1 else 0 := by
  rw [Cslib.Quantum.Circuit.measure_apply, C.toQuantumCircuit_run, Cslib.Quantum.ket_apply]
  split_ifs <;> simp

/-- Any matrix synthesis bound `Synthesizes G d A` yields a `Cslib.Quantum.Circuit n` over CNOT
gates whose unitary action on computational basis kets is `|x⟩ ↦ |A *ᵥ x⟩`. -/
theorem Synthesizes.exists_quantumCircuit {n : ℕ} {G : SimpleGraph (Fin n)} {d : ℕ}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)} (h : Synthesizes G d A) :
    ∃ Q : Cslib.Quantum.Circuit n,
      Cslib.Quantum.Circuit.IsOver {⟨2, Cslib.Quantum.Gate.cnot⟩} Q ∧
      ∀ x : Fin n → Bool,
        Cslib.Quantum.Circuit.eval Q (Cslib.Quantum.ket x) =
          Cslib.Quantum.ket (vecToBool (A *ᵥ boolToVec x)) := by
  rw [synthesizes_iff] at h
  rcases h with ⟨C, _, hmat⟩
  refine ⟨C.toQuantumCircuit, C.toQuantumCircuit_isOver_cnot, fun x ↦ ?_⟩
  rw [C.toQuantumCircuit_eval_ket, hmat]

end Papers.arxiv_2303_07302

end
