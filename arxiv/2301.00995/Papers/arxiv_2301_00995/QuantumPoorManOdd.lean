module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bene Watts, Natalie Parham,
   "Unconditional Quantum Advantage for Sampling with Shallow Circuits", arXiv:2301.00995,
   https://arxiv.org/abs/2301.00995, DOI: https://doi.org/10.22331/q-2026-08-12-2188. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00995.QuantumPoorManBlock
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7 (continued): Depth-6 even-qubit extension for `pmmajmodOdd`

This module lifts the depth-5 circuit `pmSamplingCircuit` on `2m + 1` qubits to a depth-6 unitary
circuit `pmOddSamplingCircuit` on `2m + 2` qubits sampling `pmmajmodOdd`, ensuring Theorem 1.3
holds for every `N ∈ ℕ`.
-/

public section

namespace Papers.arxiv_2301_00995

open Finset Matrix
open scoped Cslib.Probability.PMF

/-! ### Even-qubit extension (`2m + 2` qubits) for `pmmajmodOdd` -/

/-- Embedding of `2m + 1` wires `{0..m-1, m..2m-1, 2m}` into `2m + 2` wires by skipping wire
`2m` (which holds the extra vertex bit `xExtra`, while wire `2m + 1` holds the root). -/
@[expose] def liftOddEmb (m : ℕ) : Fin (2 * m + 1) ↪ Fin (2 * m + 2) where
  toFun i := if h : i.1 < 2 * m then ⟨i.1, by omega⟩ else ⟨2 * m + 1, by omega⟩
  inj' a b hab := by
    have hval := congrArg Fin.val hab
    dsimp only at hval
    have ha := a.2
    have hb := b.2
    apply Fin.ext
    split_ifs at hval <;> (dsimp only at hval; omega)

private theorem liftOddEmb_val (m : ℕ) (i : Fin (2 * m + 1)) :
    (liftOddEmb m i).1 = if i.1 < 2 * m then i.1 else 2 * m + 1 := by
  change (if h : i.1 < 2 * m then (⟨i.1, by omega⟩ : Fin (2 * m + 2))
    else ⟨2 * m + 1, by omega⟩).1 = _
  split_ifs <;> rfl

private theorem liftOddEmb_ne_2m (m : ℕ) (i : Fin (2 * m + 1)) :
    liftOddEmb m i ≠ ⟨2 * m, by omega⟩ := by
  intro h
  have hv := congrArg Fin.val h
  rw [liftOddEmb_val] at hv
  dsimp only at hv
  split_ifs at hv <;> omega

/-- Lift a placed gate from `2m + 1` wires to `2m + 2` wires along `liftOddEmb m`. -/
@[expose] def liftOddLayer (m : ℕ) (L : List (Cslib.Quantum.PlacedGate (2 * m + 1))) :
    List (Cslib.Quantum.PlacedGate (2 * m + 2)) :=
  L.map fun g => ⟨g.arity, g.gate, g.wires.trans (liftOddEmb m)⟩

private theorem isValidLayer_liftOddLayer (m : ℕ)
    {L : List (Cslib.Quantum.PlacedGate (2 * m + 1))}
    (hL : List.Pairwise (fun g₁ g₂ => ∀ a b, g₁.wires a ≠ g₂.wires b) L) :
    List.Pairwise (fun g₁ g₂ => ∀ a b, g₁.wires a ≠ g₂.wires b) (liftOddLayer m L) := by
  rw [liftOddLayer, List.pairwise_map]
  refine hL.imp fun h a b hab => h a b ((liftOddEmb m).injective hab)

/-- Depth-6 unitary sampling circuit on `2m + 2` qubits for `pmmajmodOdd p` (odd `N = 2m + 1`):
Prepares `|G_m⟩` on `{0..2m-1, 2m+1}` (3 layers), applies `CNOT(root 2m+1 → extra 2m)` (layer 4),
applies `H` on `{m..2m+1}` (layer 5), and applies `pmBlockGate` on `m / m'` vertex blocks plus
`expPauliX (-π/4)` on root `2m + 1` (layer 6). -/
@[expose] noncomputable def pmOddSamplingCircuit (m m' : ℕ) (hm' : 0 < m') (θ : ℝ)
    (hθ : |Real.sin θ| < 1) : LayeredQuantumCircuit (2 * m + 2) where
  layers :=
    [liftOddLayer m (poorManLayer1 m),
     liftOddLayer m (poorManCnotLayer m 0),
     liftOddLayer m (poorManCnotLayer m 1),
     [⟨2, Cslib.Quantum.Gate.cnot, pairEmb ⟨2 * m + 1, by omega⟩ ⟨2 * m, by omega⟩
        (by intro h; have h' := congrArg Fin.val h; dsimp at h'; omega)⟩],
     liftOddLayer m (poorManHLayer m) ++
        [⟨1, Cslib.Quantum.Gate.hadamard, wireEmb ⟨2 * m, by omega⟩⟩],
     liftOddLayer m (pmRotLayer m m' hm' θ hθ)]
  disjoint_layers := by
    have hdisj := (poorManGHZCircuit m).disjoint_layers
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro L (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact isValidLayer_liftOddLayer m (hdisj _ (by simp [poorManGHZCircuit_layers]))
    · exact isValidLayer_liftOddLayer m (hdisj _ (by simp [poorManGHZCircuit_layers]))
    · exact isValidLayer_liftOddLayer m (hdisj _ (by simp [poorManGHZCircuit_layers]))
    · exact List.pairwise_singleton _ _
    · rw [List.pairwise_append]
      refine ⟨isValidLayer_liftOddLayer m (isValidLayer_poorManHLayer m),
        List.pairwise_singleton _ _, ?_⟩
      intro g1 hg1 g2 hg2
      rcases List.mem_map.mp hg1 with ⟨g, _, rfl⟩
      rw [List.mem_singleton] at hg2; subst hg2
      intro a b hab
      exact liftOddEmb_ne_2m m (g.wires a) hab
    · exact isValidLayer_liftOddLayer m (isValidLayer_pmRotLayer m m' hm' θ hθ)

theorem pmOddSamplingCircuit_depth (m m' : ℕ) (hm' : 0 < m') (θ : ℝ) (hθ : |Real.sin θ| < 1) :
    (pmOddSamplingCircuit m m' hm' θ hθ).depth = 6 := rfl

theorem pmOddSamplingCircuit_arityAtMost (m m' : ℕ) (hm' : 0 < m') (θ : ℝ)
    (hθ : |Real.sin θ| < 1) :
    (pmOddSamplingCircuit m m' hm' θ hθ).ArityAtMost (max 2 m') := by
  intro L hL g hg
  simp only [pmOddSamplingCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases List.mem_map.mp hg with ⟨g0, hg0, rfl⟩
    simp only [poorManLayer1_eq, List.mem_append, List.mem_map, List.mem_singleton] at hg0
    rcases hg0 with ⟨_, _, rfl⟩ | rfl <;> (dsimp; omega)
  · rcases List.mem_map.mp hg with ⟨g0, hg0, rfl⟩
    rcases List.mem_map.mp hg0 with ⟨_, _, rfl⟩; dsimp; omega
  · rcases List.mem_map.mp hg with ⟨g0, hg0, rfl⟩
    rcases List.mem_map.mp hg0 with ⟨_, _, rfl⟩; dsimp; omega
  · rw [List.mem_singleton] at hg; subst hg; dsimp; omega
  · simp only [liftOddLayer, List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with ⟨g0, hg0, rfl⟩ | rfl
    · rcases List.mem_map.mp hg0 with ⟨_, _, rfl⟩; dsimp; omega
    · dsimp; omega
  · rcases List.mem_map.mp hg with ⟨g0, hg0, rfl⟩
    simp only [pmRotLayer_eq, List.mem_append, List.mem_map, List.mem_singleton] at hg0
    rcases hg0 with ⟨_, _, rfl⟩ | rfl <;> (dsimp; omega)

/-- Exact relation between `pmOddSamplingCircuit` and `pmSamplingCircuit`:
wire `2m` (the extra bit `xExtra`) only receives `CNOT(root → extra)` then `H`,
so the final amplitude at `(d, x, xExtra, b)` equals `2^{-1/2}` times the amplitude
of `pmSamplingCircuit` at `(d, x, b ⊕ xExtra)`. -/
theorem pmOddSamplingCircuit_eval_apply (m m' : ℕ) (hm' : 0 < m') (θ : ℝ) (hθ : |Real.sin θ| < 1)
    (z : Fin (2 * m + 2) → Bool) :
    ((pmOddSamplingCircuit m m' hm' θ hθ).eval (Cslib.Quantum.ket (fun _ => false))).ofLp z =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((pmSamplingCircuit m m' hm' θ hθ).eval (Cslib.Quantum.ket (fun _ => false))).ofLp
          (fun i => if i.1 = 2 * m then xor (z ⟨2 * m + 1, by omega⟩) (z ⟨2 * m, by omega⟩)
                    else z (liftOddEmb m i)) := by
  -- Helper: lifting any circuit C along liftOddEmb commutes with splitting off wire 2m
  have hlift_mat : ∀ (C : Cslib.Quantum.Circuit (2 * m + 1)) (y w : Fin (2 * m + 2) → Bool),
      (Cslib.Quantum.Circuit.matrix (liftOddLayer m C) : Matrix _ _ ℂ) y w =
        if y ⟨2 * m, by omega⟩ = w ⟨2 * m, by omega⟩ then
          (Cslib.Quantum.Circuit.matrix C : Matrix _ _ ℂ)
            (y ∘ liftOddEmb m) (w ∘ liftOddEmb m)
        else 0 := by
    intro C
    have hmapW : liftOddLayer m C = Cslib.Quantum.Circuit.mapWires (liftOddEmb m) C := rfl
    rw [hmapW]
    intro y w
    rw [Cslib.Quantum.Circuit.matrix_mapWires]
    have hiff : Cslib.Quantum.AgreeOff (liftOddEmb m) y w ↔
        y ⟨2 * m, by omega⟩ = w ⟨2 * m, by omega⟩ := by
      unfold Cslib.Quantum.AgreeOff
      constructor
      · intro h; apply h ⟨2 * m, by omega⟩
        intro i; exact liftOddEmb_ne_2m m i
      · intro h j hj
        by_cases hjm : j.1 < 2 * m
        · exfalso
          exact hj ⟨j.1, by omega⟩ (Fin.ext (by rw [liftOddEmb_val]; simp [hjm]))
        · by_cases hj2 : j.1 = 2 * m
          · have : j = ⟨2 * m, by omega⟩ := Fin.ext hj2; rw [this]; exact h
          · exfalso
            exact hj ⟨2 * m, by omega⟩ (Fin.ext (by rw [liftOddEmb_val]; simp; omega))
    simp only [hiff]
  -- Evaluate layers 1-3: |G_m⟩ on liftOddEmb wires, |0⟩ on wire 2m
  have h123 : Cslib.Quantum.Circuit.eval
        (liftOddLayer m (poorManLayer1 m) ++ liftOddLayer m (poorManCnotLayer m 0) ++
          liftOddLayer m (poorManCnotLayer m 1)) (Cslib.Quantum.ket (fun _ => false)) =
      WithLp.toLp 2 fun w =>
        if w ⟨2 * m, by omega⟩ = false then (poorManGHZState m).ofLp (w ∘ liftOddEmb m) else 0 := by
    have hjoin : liftOddLayer m (poorManLayer1 m) ++ liftOddLayer m (poorManCnotLayer m 0) ++
        liftOddLayer m (poorManCnotLayer m 1) =
        liftOddLayer m (poorManLayer1 m ++ poorManCnotLayer m 0 ++ poorManCnotLayer m 1) := by
      simp [liftOddLayer]
    rw [hjoin]
    ext w
    simp only [Cslib.Quantum.Circuit.eval, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
      dotProduct, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hlift_mat]
    split_ifs with hw
    · have hprep := (thm_Binary_Tree_Poor_Man_Construction m).2.2
      simp only [LayeredQuantumCircuit.eval_eq, LayeredQuantumCircuit.toCircuit_eq,
        poorManGHZCircuit_layers,
        List.flatten_cons, List.flatten_nil, List.append_nil] at hprep
      have hcomp : ((fun _ : Fin (2 * m + 2) => false) ∘ liftOddEmb m) = fun _ => false := rfl
      rw [hcomp]
      have h0 := congrFun (congrArg WithLp.ofLp hprep) (w ∘ liftOddEmb m)
      simpa [Cslib.Quantum.Circuit.eval, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
        dotProduct, Cslib.Quantum.ket_apply, List.append_assoc] using h0
    · rfl
  -- Evaluate layer 4 (CNOT root -> extra): copies wire 2m+1 onto wire 2m
  have h4 : ∀ (ψ : Cslib.Quantum.Qubits (2 * m + 2)) (w : Fin (2 * m + 2) → Bool),
      (Cslib.Quantum.Circuit.eval
        [⟨2, Cslib.Quantum.Gate.cnot, pairEmb ⟨2 * m + 1, by omega⟩ ⟨2 * m, by omega⟩
          (by intro h; have h' := congrArg Fin.val h; dsimp at h'; omega)⟩] ψ).ofLp w =
      ψ.ofLp (Function.update w ⟨2 * m, by omega⟩
        (xor (w ⟨2 * m, by omega⟩) (w ⟨2 * m + 1, by omega⟩))) := by
    intro ψ w
    simp only [Cslib.Quantum.Circuit.eval, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
      dotProduct, Cslib.Quantum.Circuit.matrix, one_mul,
      Cslib.Quantum.PlacedGate.matrix_apply]
    set a : Fin (2 * m + 2) := ⟨2 * m + 1, by omega⟩
    set b : Fin (2 * m + 2) := ⟨2 * m, by omega⟩
    have hab : a ≠ b := by intro h; have h' := congrArg Fin.val h; dsimp [a, b] at h'; omega
    have he0 : pairEmb a b hab 0 = a := rfl
    have he1 : pairEmb a b hab 1 = b := rfl
    have hcnot : ∀ y z : Fin 2 → Bool,
        (Cslib.Quantum.Gate.cnot.1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y z =
          if y = Function.update z 1 (z 1 ^^ z 0) then 1 else 0 := fun y z => by
      change (Cslib.Quantum.Gate.ofPerm (Function.Involutive.toPerm
        (fun x : Fin 2 → Bool => Function.update x 1 (x 1 ^^ x 0))
        (fun x => by funext i; fin_cases i <;> simp [Function.update]))).1 y z = _
      rw [Cslib.Quantum.Gate.ofPerm_apply]; rfl
    set w' : Fin (2 * m + 2) → Bool := Function.update w b (xor (w b) (w a))
    have hmat : ∀ u : Fin (2 * m + 2) → Bool,
        (if ∀ j : Fin (2 * m + 2), (¬ ∃ i : Fin 2, pairEmb a b hab i = j) → w j = u j then
          (Cslib.Quantum.Gate.cnot.1 : Matrix _ _ ℂ) (w ∘ pairEmb a b hab) (u ∘ pairEmb a b hab)
        else 0) = if u = w' then 1 else 0 := by
      intro u
      rw [hcnot]
      by_cases hu : u = w'
      · subst hu
        have hag : ∀ j : Fin (2 * m + 2), (¬ ∃ i : Fin 2, pairEmb a b hab i = j) → w j = w' j := by
          intro j hj
          have hjb : j ≠ b := fun h => hj ⟨1, h ▸ he1⟩
          simp [w', hjb]
        have hperm : (w ∘ pairEmb a b hab) =
            Function.update (w' ∘ pairEmb a b hab) 1
              ((w' ∘ pairEmb a b hab) 1 ^^ (w' ∘ pairEmb a b hab) 0) := by
          funext i; fin_cases i
          · simp [Function.comp_apply, he0, w', hab]
          · simp [Function.comp_apply, he0, he1, w', hab]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hag), ite_eq_left_of_eq_true _ _ (eq_true hperm)]
        simp
      · simp only [hu, ↓reduceIte]
        by_cases hag : ∀ j : Fin (2 * m + 2), (¬ ∃ i : Fin 2, pairEmb a b hab i = j) → w j = u j
        · have hne : (w ∘ pairEmb a b hab) ≠
              Function.update (u ∘ pairEmb a b hab) 1
                ((u ∘ pairEmb a b hab) 1 ^^ (u ∘ pairEmb a b hab) 0) := by
            intro h; apply hu; funext j
            have h0 := congrFun h 0
            have h1 := congrFun h 1
            simp only [Function.comp_apply, he0, he1, Function.update, Fin.isValue,
              Fin.zero_ne_one, ↓reduceDIte] at h0 h1
            by_cases hja : j = a
            · subst hja; simp [w', hab, h0]
            · by_cases hjb : j = b
              · subst hjb; simp only [w', Function.update_self]
                rw [h1, h0]; cases u b <;> cases u a <;> rfl
              · have hnot : ¬ ∃ i : Fin 2, pairEmb a b hab i = j := by
                  rintro ⟨i, hi⟩; fin_cases i
                  · exact hja (he0 ▸ hi.symm)
                  · exact hjb (he1 ▸ hi.symm)
                simp [w', hjb, hag j hnot]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hag), ite_eq_right_of_eq_false _ _ (eq_false hne)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hag)]
    refine (Finset.sum_congr rfl fun u _ => congrArg (· * ψ.ofLp u) (hmat u)).trans ?_
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- Shared equivalence splitting off wire 2m
  let split2m : (Fin (2 * m + 2) → Bool) ≃ Bool × (Fin (2 * m + 1) → Bool) :=
    { toFun := fun v => (v ⟨2 * m, by omega⟩, v ∘ liftOddEmb m)
      invFun := fun ⟨b0, u⟩ k =>
        if h1 : k.1 < 2 * m then u ⟨k.1, by omega⟩
        else if h2 : k.1 = 2 * m then b0
        else u ⟨2 * m, by omega⟩
      left_inv := fun v => by
        funext ⟨k, hk⟩
        by_cases h1 : k < 2 * m
        · have hlt : liftOddEmb m ⟨k, by omega⟩ = ⟨k, hk⟩ :=
            Fin.ext (by rw [liftOddEmb_val]; simp [h1])
          simp [h1, hlt]
        · by_cases h2 : k = 2 * m
          · subst h2; simp
          · have hk' : k = 2 * m + 1 := by omega
            subst hk'
            have hge : liftOddEmb m ⟨2 * m, by omega⟩ = ⟨2 * m + 1, hk⟩ :=
              Fin.ext (by rw [liftOddEmb_val]; simp)
            simp [hge]
      right_inv := fun ⟨b0, u⟩ => by
        ext i
        · simp
        · change (if h1 : (liftOddEmb m i).1 < 2 * m then u ⟨(liftOddEmb m i).1, by omega⟩
            else if h2 : (liftOddEmb m i).1 = 2 * m then b0
            else u ⟨2 * m, by omega⟩) = u i
          simp only [liftOddEmb_val]
          by_cases h1 : i.1 < 2 * m
          · simp [h1]
          · have hi2 := i.2
            have hieq : i = ⟨2 * m, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hieq]; simp }
  -- Evaluate layers 1-5: H on wire 2m and H on lifted vertex+root wires
  have h5_eval : ∀ w : Fin (2 * m + 2) → Bool,
      (Cslib.Quantum.Circuit.eval
        (liftOddLayer m (poorManLayer1 m) ++ liftOddLayer m (poorManCnotLayer m 0) ++
          liftOddLayer m (poorManCnotLayer m 1) ++
          [⟨2, Cslib.Quantum.Gate.cnot, pairEmb ⟨2 * m + 1, by omega⟩ ⟨2 * m, by omega⟩
            (by intro h; have h' := congrArg Fin.val h; dsimp at h'; omega)⟩] ++
          (liftOddLayer m (poorManHLayer m) ++
            [⟨1, Cslib.Quantum.Gate.hadamard, wireEmb ⟨2 * m, by omega⟩⟩]))
        (Cslib.Quantum.ket (fun _ => false))).ofLp w =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (Cslib.Quantum.Circuit.eval (poorManHLayer m) (poorManGHZState m)).ofLp
          (fun i => if i.1 = 2 * m then xor (w ⟨2 * m + 1, by omega⟩) (w ⟨2 * m, by omega⟩)
                    else w (liftOddEmb m i)) := by
    intro w
    rw [Cslib.Quantum.Circuit.eval_append, Cslib.Quantum.Circuit.eval_append,
      Cslib.Quantum.Circuit.eval_append]
    set s4 := Cslib.Quantum.Circuit.eval
      [⟨2, Cslib.Quantum.Gate.cnot, pairEmb ⟨2 * m + 1, by omega⟩ ⟨2 * m, by omega⟩
        (by intro h; have h' := congrArg Fin.val h; dsimp at h'; omega)⟩]
      (Cslib.Quantum.Circuit.eval
        (liftOddLayer m (poorManLayer1 m) ++ liftOddLayer m (poorManCnotLayer m 0) ++
          liftOddLayer m (poorManCnotLayer m 1)) (Cslib.Quantum.ket (fun _ => false)))
    have hs4 : ∀ u : Fin (2 * m + 2) → Bool,
        s4.ofLp u = if u ⟨2 * m, by omega⟩ = u ⟨2 * m + 1, by omega⟩ then
          (poorManGHZState m).ofLp (u ∘ liftOddEmb m) else 0 := by
      intro u
      simp only [s4, h4, h123, Function.update_self]
      have hupd : (Function.update u ⟨2 * m, by omega⟩
            (xor (u ⟨2 * m, by omega⟩) (u ⟨2 * m + 1, by omega⟩))) ∘ liftOddEmb m =
          u ∘ liftOddEmb m := by
        funext i
        simp [Function.update, liftOddEmb_ne_2m m i]
      rw [hupd]
      have hiff : (xor (u ⟨2 * m, by omega⟩) (u ⟨2 * m + 1, by omega⟩) = false) ↔
          (u ⟨2 * m, by omega⟩ = u ⟨2 * m + 1, by omega⟩) := by
        cases u ⟨2 * m, by omega⟩ <;> cases u ⟨2 * m + 1, by omega⟩ <;> decide
      simp [hiff]
    -- Apply H on wire 2m (outermost) to lifted poorManHLayer (s4)
    have hH2m : ∀ (φ : Cslib.Quantum.Qubits (2 * m + 2)),
        (Cslib.Quantum.Circuit.eval
          [⟨1, Cslib.Quantum.Gate.hadamard, wireEmb ⟨2 * m, by omega⟩⟩] φ).ofLp w =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (φ.ofLp (Function.update w ⟨2 * m, by omega⟩ false) +
            (if w ⟨2 * m, by omega⟩ then (-1 : ℂ) else 1) *
              φ.ofLp (Function.update w ⟨2 * m, by omega⟩ true)) := by
      intro φ
      simp only [Cslib.Quantum.Circuit.eval, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
        dotProduct, Cslib.Quantum.Circuit.matrix, one_mul,
        Cslib.Quantum.PlacedGate.matrix_apply]
      let wF := Function.update w ⟨2 * m, by omega⟩ false
      let wT := Function.update w ⟨2 * m, by omega⟩ true
      have hneFT : wF ≠ wT := fun h => by
        have := congrFun h ⟨2 * m, by omega⟩; simp [wF, wT] at this
      rw [← Finset.sum_subset (s₁ := {wF, wT}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hneFT]
        have hagF : ∀ j, (¬ ∃ i : Fin 1, wireEmb ⟨2 * m, by omega⟩ i = j) → w j = wF j :=
          fun j hj => by
            have : j ≠ ⟨2 * m, by omega⟩ := fun h => hj ⟨0, h.symm⟩
            simp [wF, this]
        have hagT : ∀ j, (¬ ∃ i : Fin 1, wireEmb ⟨2 * m, by omega⟩ i = j) → w j = wT j :=
          fun j hj => by
            have : j ≠ ⟨2 * m, by omega⟩ := fun h => hj ⟨0, h.symm⟩
            simp [wT, this]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hagF),
          ite_eq_left_of_eq_true _ _ (eq_true hagT)]
        have hwF0 : (wF ∘ wireEmb ⟨2 * m, by omega⟩) 0 = false := by
          change wF ⟨2 * m, by omega⟩ = false; simp [wF]
        have hwT0 : (wT ∘ wireEmb ⟨2 * m, by omega⟩) 0 = true := by
          change wT ⟨2 * m, by omega⟩ = true; simp [wT]
        have hw0 : (w ∘ wireEmb ⟨2 * m, by omega⟩) 0 = w ⟨2 * m, by omega⟩ := rfl
        simp only [Cslib.Quantum.Gate.hadamard_apply, hwF0, hwT0, hw0,
          Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        ring
      · intro u _ hu
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        have hnot : ¬ ∀ j, (¬ ∃ i : Fin 1, wireEmb ⟨2 * m, by omega⟩ i = j) → w j = u j := by
          intro h
          cases hub : u ⟨2 * m, by omega⟩
          · apply hu.1; funext j
            by_cases hj : j = ⟨2 * m, by omega⟩
            · subst hj; simp [wF, hub]
            · have := h j (by rintro ⟨_, h'⟩; exact hj h'.symm)
              simp [wF, hj, this]
          · apply hu.2; funext j
            by_cases hj : j = ⟨2 * m, by omega⟩
            · subst hj; simp [wT, hub]
            · have := h j (by rintro ⟨_, h'⟩; exact hj h'.symm)
              simp [wT, hj, this]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_mul]
    rw [hH2m]
    -- Compute (eval (liftOddLayer m (poorManHLayer m)) s4) at wF and wT
    have hslice (e : Bool) :
        (Cslib.Quantum.Circuit.eval (liftOddLayer m (poorManHLayer m)) s4).ofLp
          (Function.update w ⟨2 * m, by omega⟩ e) =
        ∑ u : Fin (2 * m + 1) → Bool,
          (Cslib.Quantum.Circuit.matrix (poorManHLayer m) : Matrix _ _ ℂ)
            (w ∘ liftOddEmb m) u *
          (if u ⟨2 * m, by omega⟩ = e then (poorManGHZState m).ofLp u else 0) := by
      simp only [Cslib.Quantum.Circuit.eval, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
        dotProduct, hlift_mat, Function.update_self]
      rw [← Equiv.sum_comp split2m.symm, Fintype.sum_prod_type, Finset.sum_eq_single e]
      · refine Finset.sum_congr rfl fun u _ => ?_
        have h1 : (split2m.symm (e, u)) ⟨2 * m, by omega⟩ = e := by simp [split2m]
        have h2 : (split2m.symm (e, u)) ∘ liftOddEmb m = u :=
          congrArg Prod.snd (split2m.apply_symm_apply (e, u))
        have h3 : (split2m.symm (e, u)) ⟨2 * m + 1, by omega⟩ = u ⟨2 * m, by omega⟩ := by
          simp [split2m]
        have hupd : (Function.update w ⟨2 * m, by omega⟩ e) ∘ liftOddEmb m = w ∘ liftOddEmb m := by
          funext i
          simp [Function.update, liftOddEmb_ne_2m m i]
        rw [h1, h2, hupd, hs4, h1, h2, h3]
        simp only [↓reduceIte, eq_comm]
      · intro e' _ he'
        refine Finset.sum_eq_zero fun u _ => ?_
        have h1 : (split2m.symm (e', u)) ⟨2 * m, by omega⟩ = e' := by simp [split2m]
        rw [h1]; simp [he'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hslice false, hslice true]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [Cslib.Quantum.Circuit.eval, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
      dotProduct]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hHflip : (Cslib.Quantum.Circuit.matrix (poorManHLayer m) : Matrix _ _ ℂ)
          (fun i => if i.1 = 2 * m then xor (w ⟨2 * m + 1, by omega⟩) (w ⟨2 * m, by omega⟩)
                    else w (liftOddEmb m i)) u =
        (if w ⟨2 * m, by omega⟩ && u ⟨2 * m, by omega⟩ then (-1 : ℂ) else 1) *
          (Cslib.Quantum.Circuit.matrix (poorManHLayer m) : Matrix _ _ ℂ) (w ∘ liftOddEmb m) u := by
      simp only [poorManHLayer_matrix_apply]
      have hedge : (poorManEquiv m (fun i =>
            if i.1 = 2 * m then xor (w ⟨2 * m + 1, by omega⟩) (w ⟨2 * m, by omega⟩)
            else w (liftOddEmb m i))).1 = (poorManEquiv m (w ∘ liftOddEmb m)).1 := by
        funext i; simp [poorManEquiv_apply, show i.1 ≠ 2 * m by omega]
      rw [hedge]
      by_cases he : (poorManEquiv m (w ∘ liftOddEmb m)).1 = (poorManEquiv m u).1
      · simp only [he, ↓reduceIte]
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc]
        have hbody : ∀ i : Fin m,
            (if (if m + i.1 = 2 * m then xor (w ⟨2 * m + 1, by omega⟩) (w ⟨2 * m, by omega⟩)
                 else w (liftOddEmb m ⟨m + i.1, by omega⟩)) && u ⟨m + i.1, by omega⟩
             then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
            (if (w ∘ liftOddEmb m) ⟨m + i.1, by omega⟩ && u ⟨m + i.1, by omega⟩
             then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
          intro i; simp [show m + i.1 ≠ 2 * m by omega]
        have hprod_eq : (∏ i : Fin m,
              (if (if m + i.1 = 2 * m then xor (w ⟨2 * m + 1, by omega⟩) (w ⟨2 * m, by omega⟩)
                   else w (liftOddEmb m ⟨m + i.1, by omega⟩)) && u ⟨m + i.1, by omega⟩
               then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) =
            ∏ i : Fin m,
              (if (w ∘ liftOddEmb m) ⟨m + i.1, by omega⟩ && u ⟨m + i.1, by omega⟩
               then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) :=
          Finset.prod_congr rfl fun i _ => hbody i
        rw [hprod_eq]
        have hlast_eq : (⟨m + m, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have h2m_emb : liftOddEmb m ⟨2 * m, by omega⟩ = ⟨2 * m + 1, by omega⟩ :=
          Fin.ext (by rw [liftOddEmb_val]; simp)
        simp only [Fin.val_last, hlast_eq, Function.comp_apply, h2m_emb]
        have h2m_eq : m + m = 2 * m := by omega
        simp only [h2m_eq, ↓reduceIte]
        cases w ⟨2 * m + 1, by omega⟩ <;> cases w ⟨2 * m, by omega⟩ <;>
          cases u ⟨2 * m, by omega⟩ <;> simp
      · simp only [he, ↓reduceIte, mul_zero]
    rw [hHflip]
    cases u ⟨2 * m, by omega⟩ <;> cases w ⟨2 * m, by omega⟩ <;> simp
  -- Finally apply Layer 6 (lifted pmRotLayer): since expPauliX commutes with bit flip on root 2m!
  have h6_comm : ∀ (y u : Fin (2 * m + 1) → Bool) (e : Bool),
      (Cslib.Quantum.Circuit.matrix (pmRotLayer m m' hm' θ hθ) : Matrix _ _ ℂ)
        (fun i => if i.1 = 2 * m then xor (y i) e else y i)
        (fun i => if i.1 = 2 * m then xor (u i) e else u i) =
      (Cslib.Quantum.Circuit.matrix (pmRotLayer m m' hm' θ hθ) : Matrix _ _ ℂ) y u := by
    intro y u e
    rw [pmRotLayer_matrix_eq]
    simp only [pmBlockLayerOp_apply]
    have h1 : (poorManEquiv m (fun i => if i.1 = 2 * m then xor (y i) e else y i)).1 =
        (poorManEquiv m y).1 := by
      funext i; simp [poorManEquiv_apply, show i.1 ≠ 2 * m by omega]
    have h2 : (poorManEquiv m (fun i => if i.1 = 2 * m then xor (u i) e else u i)).1 =
        (poorManEquiv m u).1 := by
      funext i; simp [poorManEquiv_apply, show i.1 ≠ 2 * m by omega]
    have h3 : (poorManEquiv m (fun i => if i.1 = 2 * m then xor (y i) e else y i)).2.1 =
        (poorManEquiv m y).2.1 := by
      funext i; simp [poorManEquiv_apply, show m + i.1 ≠ 2 * m by omega]
    have h4 : (poorManEquiv m (fun i => if i.1 = 2 * m then xor (u i) e else u i)).2.1 =
        (poorManEquiv m u).2.1 := by
      funext i; simp [poorManEquiv_apply, show m + i.1 ≠ 2 * m by omega]
    rw [h1, h2, h3, h4]
    split_ifs with hc
    · congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hblk : ∀ (v : Fin (2 * m + 1) → Bool),
            (fun i => if i.1 = 2 * m then xor (v i) e else v i) ∘ pmBlockEmb m m' j =
            v ∘ pmBlockEmb m m' j := by
          intro v; funext l
          have hne : (pmBlockEmb m m' j l).1 ≠ 2 * m := by
            rw [pmBlockEmb_val]
            have h1' : (j.1 + 1) * m' ≤ m :=
              (Nat.mul_le_mul_right m' (Nat.succ_le_of_lt j.2)).trans (Nat.div_mul_le_self m m')
            have := l.2; nlinarith
          simp only [Function.comp_apply, hne, ↓reduceIte]
        rw [hblk y, hblk u]
      · simp only [poorManEquiv_apply, expPauliX_apply]
        have heq : (xor (y ⟨2 * m, by omega⟩) e = xor (u ⟨2 * m, by omega⟩) e) ↔
            (y ⟨2 * m, by omega⟩ = u ⟨2 * m, by omega⟩) := by
          cases y ⟨2 * m, by omega⟩ <;> cases u ⟨2 * m, by omega⟩ <;> cases e <;> decide
        simp [heq]
    · rfl
  -- Combine layers 1-5 and layer 6
  have hodd_split : (pmOddSamplingCircuit m m' hm' θ hθ).eval
        (Cslib.Quantum.ket (fun _ => false)) =
      Cslib.Quantum.Circuit.eval (liftOddLayer m (pmRotLayer m m' hm' θ hθ))
        (Cslib.Quantum.Circuit.eval
          (liftOddLayer m (poorManLayer1 m) ++ liftOddLayer m (poorManCnotLayer m 0) ++
            liftOddLayer m (poorManCnotLayer m 1) ++
            [⟨2, Cslib.Quantum.Gate.cnot, pairEmb ⟨2 * m + 1, by omega⟩ ⟨2 * m, by omega⟩
              (by intro h; have h' := congrArg Fin.val h; dsimp at h'; omega)⟩] ++
            (liftOddLayer m (poorManHLayer m) ++
              [⟨1, Cslib.Quantum.Gate.hadamard, wireEmb ⟨2 * m, by omega⟩⟩]))
          (Cslib.Quantum.ket (fun _ => false))) := by
    simp only [LayeredQuantumCircuit.eval_eq, LayeredQuantumCircuit.toCircuit_eq,
      pmOddSamplingCircuit, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.append_assoc, Cslib.Quantum.Circuit.eval_append]
  rw [hodd_split]
  simp only [Cslib.Quantum.Circuit.eval, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
    dotProduct, hlift_mat]
  rw [← Equiv.sum_comp split2m.symm, Fintype.sum_prod_type,
    Finset.sum_eq_single (z ⟨2 * m, by omega⟩)]
  · set e : Bool := z ⟨2 * m, by omega⟩
    let Cpre : Cslib.Quantum.Circuit (2 * m + 2) :=
      liftOddLayer m (poorManLayer1 m) ++ liftOddLayer m (poorManCnotLayer m 0) ++
        liftOddLayer m (poorManCnotLayer m 1) ++
      [⟨2, Cslib.Quantum.Gate.cnot, pairEmb ⟨2 * m + 1, by omega⟩ ⟨2 * m, by omega⟩
        (by intro h; have h' := congrArg Fin.val h; dsimp at h'; omega)⟩] ++
      (liftOddLayer m (poorManHLayer m) ++
        [⟨1, Cslib.Quantum.Gate.hadamard, wireEmb ⟨2 * m, by omega⟩⟩])
    have hterm : ∀ u : Fin (2 * m + 1) → Bool,
        (if e = (split2m.symm (e, u)) ⟨2 * m, by omega⟩ then
          (Cslib.Quantum.Circuit.matrix (pmRotLayer m m' hm' θ hθ) : Matrix _ _ ℂ)
            (z ∘ liftOddEmb m) ((split2m.symm (e, u)) ∘ liftOddEmb m)
        else 0) *
        (Cslib.Quantum.Circuit.eval Cpre (Cslib.Quantum.ket (fun _ => false))).ofLp
          (split2m.symm (e, u)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          ((Cslib.Quantum.Circuit.matrix (pmRotLayer m m' hm' θ hθ) : Matrix _ _ ℂ)
            (fun i => if i.1 = 2 * m then xor (z ⟨2 * m + 1, by omega⟩) e else z (liftOddEmb m i))
            (fun i => if i.1 = 2 * m then xor (u i) e else u i) *
          (Cslib.Quantum.Circuit.eval (poorManHLayer m) (poorManGHZState m)).ofLp
            (fun i => if i.1 = 2 * m then xor (u i) e else u i)) := by
      intro u
      have h1 : (split2m.symm (e, u)) ⟨2 * m, by omega⟩ = e := by simp [split2m]
      have h2 : (split2m.symm (e, u)) ∘ liftOddEmb m = u :=
        congrArg Prod.snd (split2m.apply_symm_apply (e, u))
      have h3 : (split2m.symm (e, u)) ⟨2 * m + 1, by omega⟩ = u ⟨2 * m, by omega⟩ := by
        simp [split2m]
      rw [h1, h2, h5_eval, h1, h3]
      simp only [↓reduceIte]
      have harg_u : (fun i : Fin (2 * m + 1) =>
            if i.1 = 2 * m then xor (u ⟨2 * m, by omega⟩) e else (split2m.symm (e,
              u)) (liftOddEmb m i)) =
          (fun i => if i.1 = 2 * m then xor (u i) e else u i) := by
        funext i
        by_cases hi : i.1 = 2 * m
        · have hieq : i = ⟨2 * m, by omega⟩ := Fin.ext hi
          rw [hieq]; simp
        · simp only [hi, ↓reduceIte]; exact congrFun h2 i
      have harg_z : (fun i : Fin (2 * m + 1) =>
            if i.1 = 2 * m then xor (z ⟨2 * m + 1, by omega⟩) e else z (liftOddEmb m i)) =
          (fun i => if i.1 =
            2 * m then xor ((z ∘ liftOddEmb m) i) e else (z ∘ liftOddEmb m) i) := by
        funext i
        by_cases hi : i.1 = 2 * m
        · have hieq : i = ⟨2 * m, by omega⟩ := Fin.ext hi
          have h2m_emb : liftOddEmb m ⟨2 * m, by omega⟩ = ⟨2 * m + 1, by omega⟩ :=
            Fin.ext (by rw [liftOddEmb_val]; simp)
          rw [hieq]; simp [h2m_emb]
        · simp [hi]
      rw [harg_u, harg_z, h6_comm (z ∘ liftOddEmb m) u e]
      ring
    refine (Finset.sum_congr rfl fun u _ => hterm u).trans ?_
    rw [← Finset.mul_sum]
    congr 1
    -- Reindex sum over u by the involution flipping coordinate 2m by e
    let flip2m : Equiv.Perm (Fin (2 * m + 1) → Bool) :=
      { toFun := fun u i => if i.1 = 2 * m then xor (u i) e else u i
        invFun := fun u i => if i.1 = 2 * m then xor (u i) e else u i
        left_inv := fun u => by funext i; dsimp only; split_ifs <;> simp
        right_inv := fun u => by funext i; dsimp only; split_ifs <;> simp }
    refine (Equiv.sum_comp flip2m (fun u =>
      (Cslib.Quantum.Circuit.matrix (pmRotLayer m m' hm' θ hθ) : Matrix _ _ ℂ)
        (fun i => if i.1 = 2 * m then xor (z ⟨2 * m + 1, by omega⟩) e else z (liftOddEmb m i)) u *
      (Cslib.Quantum.Circuit.eval (poorManHLayer m) (poorManGHZState m)).ofLp u)).trans ?_
    have hsplit_even : (pmSamplingCircuit m m' hm' θ hθ).eval
          (Cslib.Quantum.ket (fun _ => false)) =
        Cslib.Quantum.Circuit.eval (pmRotLayer m m' hm' θ hθ)
          (Cslib.Quantum.Circuit.eval (poorManHLayer m) (poorManGHZState m)) := by
      have hprep := (thm_Binary_Tree_Poor_Man_Construction m).2.2
      simp only [LayeredQuantumCircuit.eval_eq, LayeredQuantumCircuit.toCircuit_eq,
        pmSamplingCircuit_layers, poorManGHZCircuit_layers, List.flatten_cons, List.flatten_nil,
        List.append_nil, Cslib.Quantum.Circuit.eval_append] at hprep ⊢
      rw [hprep]
    rw [hsplit_even]
    rfl
  · intro e' _ he'
    refine Finset.sum_eq_zero fun u _ => ?_
    have h1 : (split2m.symm (e', u)) ⟨2 * m, by omega⟩ = e' := by simp [split2m]
    rw [h1]; simp [he'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Depth-6 unitary sampling bound for `pmmajmodOdd` (odd `N = 2m + 1`, total `2m + 2` qubits). -/
theorem thm_Urot_pmmajmodOdd_sampling {m m' p : ℕ} (hm' : 0 < m') (hp : Nat.Prime p)
    (hodd : p % 2 = 1) (hp_gt : 4 ≤ p)
    (hsmall : ((m / m' : ℕ) : ℝ) * (Real.sqrt ((2 : ℝ) ^ m') * (Real.pi / (p : ℝ)) ^ m') ≤ 1) :
    let θ : ℝ := Real.pi / (p : ℝ)
    have hθ : |Real.sin θ| < 1 := by
      have hpos : 0 < θ := by positivity
      have hlt : θ < Real.pi / 2 := by
        have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
        exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) hp2
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpos.le (by linarith)),
        ← Real.sin_pi_div_two]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hlt
    (pmOddSamplingCircuit m m' hm' θ hθ).depth = 6 ∧
    (pmOddSamplingCircuit m m' hm' θ hθ).ArityAtMost (max 2 m') ∧
    tvd ((pmOddSamplingCircuit m m' hm' θ hθ).measureState
          (Cslib.Quantum.ket (fun _ => false)) (Cslib.Quantum.norm_ket _))
        (targetDist (pmmajmodOdd p (m := m))) ≤
      1 / 2 - 1 / Real.pi + 5 / (2 * (p : ℝ)) + (m' : ℝ) * Real.pi / (p : ℝ) +
        4 * ((m / m' : ℕ) : ℝ) * (Real.sqrt ((2 : ℝ) ^ m') * (Real.pi / (p : ℝ)) ^ m') +
        3 * Real.exp (-(m : ℝ) / 8) +
        3 * Real.sqrt p * Real.exp (-(m : ℝ) / (4 * (p : ℝ) ^ 2)) := by
  intro θ hθ
  refine ⟨pmOddSamplingCircuit_depth m m' hm' θ hθ,
    pmOddSamplingCircuit_arityAtMost m m' hm' θ hθ, ?_⟩
  -- Define intermediate target `g0 z := pmmajmod p z' ⊕ xExtra` (without the +1 in mmMod)
  let g0 (z : Fin (2 * m + 1) → Bool) : Bool :=
    xor (pmmajmod p (m := m) (fun i => z ⟨i.1, by omega⟩)) (z ⟨2 * m, by omega⟩)
  -- Step 1: TVD(pmOddSamplingCircuit, targetDist g0) = TVD(pmSamplingCircuit, targetDist (pmmajmod
  -- p))
  have hstep1 : tvd ((pmOddSamplingCircuit m m' hm' θ hθ).measureState
        (Cslib.Quantum.ket (fun _ => false)) (Cslib.Quantum.norm_ket _))
      (targetDist g0) =
      tvd ((pmSamplingCircuit m m' hm' θ hθ).measureState
        (Cslib.Quantum.ket (fun _ => false)) (Cslib.Quantum.norm_ket _))
      (targetDist (pmmajmod p (m := m))) := by
    rw [tvd_eq_half_sum, tvd_eq_half_sum]
    congr 1
    let split2m : (Fin (2 * m + 2) → Bool) ≃ Bool × (Fin (2 * m + 1) → Bool) :=
      { toFun := fun v => (v ⟨2 * m, by omega⟩, fun i =>
          if i.1 = 2 * m then xor (v ⟨2 * m + 1, by omega⟩) (v ⟨2 * m, by omega⟩)
          else v (liftOddEmb m i))
        invFun := fun ⟨e, u⟩ k =>
          if h1 : k.1 < 2 * m then u ⟨k.1, by omega⟩
          else if h2 : k.1 = 2 * m then e
          else xor (u ⟨2 * m, by omega⟩) e
        left_inv := fun v => by
          funext ⟨k, hk⟩
          by_cases h1 : k < 2 * m
          · have hlt : liftOddEmb m ⟨k, by omega⟩ = ⟨k, hk⟩ :=
              Fin.ext (by rw [liftOddEmb_val]; simp [h1])
            simp [h1, show k ≠ 2 * m by omega, hlt]
          · by_cases h2 : k = 2 * m
            · subst h2; simp
            · have hk' : k = 2 * m + 1 := by omega
              subst hk'; simp
        right_inv := fun ⟨e, u⟩ => by
          ext i
          · simp
          · by_cases hi : i.1 = 2 * m
            · have hieq : i = ⟨2 * m, by omega⟩ := Fin.ext hi
              rw [hieq]; simp
            · have hlt : i.1 < 2 * m := by omega
              change (if i.1 = 2 * m then _ else
                if h1 : (liftOddEmb m i).1 < 2 * m then u ⟨(liftOddEmb m i).1, by omega⟩
                else if h2 : (liftOddEmb m i).1 = 2 * m then e
                else xor (u ⟨2 * m, by omega⟩) e) = u i
              simp [hi, liftOddEmb_val, hlt] }
    rw [← Equiv.sum_comp split2m.symm, Fintype.sum_prod_type]
    have hfor_e : ∀ e : Bool,
        ∑ u : Fin (2 * m + 1) → Bool,
          |(((pmOddSamplingCircuit m m' hm' θ hθ).measureState
              (Cslib.Quantum.ket (fun _ => false)) (Cslib.Quantum.norm_ket _))
              (split2m.symm (e, u))).toReal -
            (targetDist g0 (split2m.symm (e, u))).toReal| =
        (1 / 2 : ℝ) * ∑ u : Fin (2 * m + 1) → Bool,
          |(((pmSamplingCircuit m m' hm' θ hθ).measureState
              (Cslib.Quantum.ket (fun _ => false)) (Cslib.Quantum.norm_ket _)) u).toReal -
            (targetDist (pmmajmod p (m := m)) u).toReal| := by
      intro e
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hm_eq : (((pmOddSamplingCircuit m m' hm' θ hθ).measureState
            (Cslib.Quantum.ket (fun _ => false)) (Cslib.Quantum.norm_ket _))
            (split2m.symm (e, u))).toReal =
          (1 / 2 : ℝ) * (((pmSamplingCircuit m m' hm' θ hθ).measureState
            (Cslib.Quantum.ket (fun _ => false)) (Cslib.Quantum.norm_ket _)) u).toReal := by
        simp only [LayeredQuantumCircuit.measureState_eq, Cslib.Quantum.measure_apply,
          pmOddSamplingCircuit_eval_apply]
        have harg : (fun i : Fin (2 * m + 1) =>
              if i.1 = 2 * m then xor (split2m.symm (e, u) ⟨2 * m + 1, by omega⟩)
                (split2m.symm (e, u) ⟨2 * m, by omega⟩)
              else split2m.symm (e, u) (liftOddEmb m i)) = u :=
          congrArg Prod.snd (split2m.apply_symm_apply (e, u))
        rw [harg, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
          Real.sq_sqrt (by norm_num)]
        norm_num
      have ht_eq : (targetDist g0 (split2m.symm (e, u))).toReal =
          (1 / 2 : ℝ) * (targetDist (pmmajmod p (m := m)) u).toReal := by
        have hu_snoc : u = Fin.snoc (Fin.init u) (u (Fin.last (2 * m))) :=
          (Fin.snoc_init_self u).symm
        have hsu_snoc : split2m.symm (e, u) =
            Fin.snoc (Fin.snoc (Fin.init u) e) (xor (u (Fin.last (2 * m))) e) := by
          funext ⟨k, hk⟩
          by_cases h1 : k < 2 * m
          · simp [split2m, Fin.snoc, Fin.init, h1, show k < 2 * m + 1 by omega]
          · by_cases h2 : k = 2 * m
            · subst h2; simp [split2m, Fin.snoc]
            · have hk' : k = 2 * m + 1 := by omega
              subst hk'; simp [split2m, Fin.snoc, Fin.last]
        rw [hsu_snoc, targetDist_apply]
        conv_rhs => rw [hu_snoc, targetDist_apply]
        simp only [Fin.snoc_last, Fin.init_snoc]
        have hg0_eq : g0 (Fin.snoc (Fin.init u) e) = xor (pmmajmod p (Fin.init u)) e := by
          simp only [g0]
          have hlast :
              (Fin.snoc (Fin.init u) e : Fin (2 * m + 1) → Bool) ⟨2 * m, by omega⟩ = e := by
            change Fin.snoc (Fin.init u) e (Fin.last (2 * m)) = e
            exact Fin.snoc_last _ _
          have hinit : (fun i : Fin (2 * m) => Fin.snoc (Fin.init u) e ⟨i.1, by omega⟩) =
              Fin.init u := by
            funext i; simp [Fin.snoc, i.2]
          rw [hlast, hinit]
        rw [hg0_eq]
        have hiff : (xor (u (Fin.last (2 * m))) e = xor (pmmajmod p (Fin.init u)) e) ↔
            (u (Fin.last (2 * m)) = pmmajmod p (Fin.init u)) := by
          cases u (Fin.last (2 * m)) <;> cases pmmajmod p (Fin.init u) <;> cases e <;> decide
        simp only [hiff]
        split_ifs
        · rw [pow_succ]; ring
        · simp
      rw [hm_eq, ht_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    simp_rw [hfor_e, Fintype.sum_bool]; ring
  -- Step 2: TVD(targetDist g0, targetDist (pmmajmodOdd p)) ≤ Pr[mmMod p (S + 1) ≠ mmMod p S]
  --   ≤ 2 / p + √p * exp(-m / (4 p²))!
  have hstep2 : tvd (targetDist g0) (targetDist (pmmajmodOdd p (m := m))) ≤
      2 / (p : ℝ) + Real.exp (-(m : ℝ) / 8) +
        Real.sqrt p * Real.exp (-(m : ℝ) / (4 * (p : ℝ) ^ 2)) := by
    have htvd_le : tvd (targetDist g0) (targetDist (pmmajmodOdd p (m := m))) ≤
        ((2 : ℝ) ^ (2 * m))⁻¹ *
          ((Finset.univ.filter fun p_1 : (Fin m → Bool) × (Fin m → Bool) =>
              mmMod p (pmmajmodSum p_1.2 p_1.1 + 1) ≠
                mmMod p (pmmajmodSum p_1.2 p_1.1)).card : ℝ) := by
      rw [tvd_eq_half_sum, ← (Fin.snocEquiv (fun _ : Fin (2 * m + 2) => Bool)).sum_comp,
        Fintype.sum_prod_type_right]
      simp only [Fin.snocEquiv_apply]
      have hfor_z : ∀ z : Fin (2 * m + 1) → Bool,
          ∑ b : Bool, |(targetDist g0 (Fin.snoc z b)).toReal -
              (targetDist (pmmajmodOdd p (m := m)) (Fin.snoc z b)).toReal| =
          if g0 z ≠ pmmajmodOdd p z then 2 * ((2 : ℝ) ^ (2 * m + 1))⁻¹ else 0 := by
        intro z
        simp_rw [targetDist_apply, Fin.snoc_last, Fin.init_snoc]
        rw [Fintype.sum_bool]
        have hinv : (2⁻¹ : ℝ) ^ (2 * m + 1) = ((2 : ℝ) ^ (2 * m + 1))⁻¹ := by rw [inv_pow]
        cases g0 z <;> cases pmmajmodOdd p z <;> simp [hinv] <;> ring
      simp_rw [hfor_z]
      rw [← (Fin.snocEquiv (fun _ : Fin (2 * m + 1) => Bool)).sum_comp,
        Fintype.sum_prod_type_right]
      simp only [Fin.snocEquiv_apply]
      rw [← Equiv.sum_comp (edgeVertexEquiv m).symm]
      have hterm : ∀ dx : (Fin m → Bool) × (Fin m → Bool),
          (∑ e : Bool, if g0 (Fin.snoc ((edgeVertexEquiv m).symm dx) e) ≠
              pmmajmodOdd p (Fin.snoc ((edgeVertexEquiv m).symm dx) e)
            then 2 * ((2 : ℝ) ^ (2 * m + 1))⁻¹ else 0) =
          if mmMod p (pmmajmodSum dx.2 dx.1 + 1) ≠ mmMod p (pmmajmodSum dx.2 dx.1)
            then 2 * ((2 : ℝ) ^ (2 * m + 1))⁻¹ else 0 := by
        intro ⟨d, x⟩
        rw [Fintype.sum_bool]
        have hlast_e : ∀ e : Bool,
            (Fin.snoc (α := fun _ => Bool) (joinEdgeVertex d x) e) ⟨2 * m, by omega⟩ = e := by
          intro e
          change Fin.snoc (α := fun _ => Bool) (joinEdgeVertex d x) e (Fin.last (2 * m)) = e
          exact Fin.snoc_last _ _
        have hsub_e : ∀ e : Bool,
            (fun i : Fin (2 * m) =>
              (Fin.snoc (α := fun _ => Bool) (joinEdgeVertex d x) e) ⟨i.1, by omega⟩) =
            joinEdgeVertex d x := by
          intro e; funext i; simp [Fin.snoc, i.2]
        have heq_f : g0 (Fin.snoc (joinEdgeVertex d x) false) =
            pmmajmodOdd p (Fin.snoc (joinEdgeVertex d x) false) := by
          simp only [g0, pmmajmodOdd_eq, pmmajmod_eq, hlast_e, hsub_e, Bool.toNat_false,
            Nat.cast_zero, add_zero, splitEdgeBits_joinEdgeVertex,
            splitVertexBits_joinEdgeVertex, Bool.xor_false]
        have hiff_t : (g0 (Fin.snoc (joinEdgeVertex d x) true) ≠
              pmmajmodOdd p (Fin.snoc (joinEdgeVertex d x) true)) ↔
            (mmMod p (pmmajmodSum x d + 1) ≠ mmMod p (pmmajmodSum x d)) := by
          simp only [g0, pmmajmodOdd_eq, pmmajmod_eq, hlast_e, hsub_e, Bool.toNat_true,
            Nat.cast_one, splitEdgeBits_joinEdgeVertex, splitVertexBits_joinEdgeVertex]
          cases mmMod p (pmmajmodSum x d + 1) <;> cases mmMod p (pmmajmodSum x d) <;>
            cases parity x <;> decide
        simp [edgeVertexEquiv_symm_apply, heq_f, hiff_t]
      have hsum_eq' : (∑ dx : (Fin m → Bool) × (Fin m → Bool),
            ∑ e : Bool, if g0 (Fin.snoc ((edgeVertexEquiv m).symm dx) e) ≠
                pmmajmodOdd p (Fin.snoc ((edgeVertexEquiv m).symm dx) e)
              then 2 * ((2 : ℝ) ^ (2 * m + 1))⁻¹ else 0) =
          ∑ dx : (Fin m → Bool) × (Fin m → Bool),
            if mmMod p (pmmajmodSum dx.2 dx.1 + 1) ≠ mmMod p (pmmajmodSum dx.2 dx.1)
              then 2 * ((2 : ℝ) ^ (2 * m + 1))⁻¹ else 0 :=
        Finset.sum_congr rfl fun dx _ => by convert hterm dx
      have hlhs_eq : (1 / 2 : ℝ) * (∑ dx : (Fin m → Bool) × (Fin m → Bool),
            ∑ e : Bool, if g0 (Fin.snoc ((edgeVertexEquiv m).symm dx) e) ≠
                pmmajmodOdd p (Fin.snoc ((edgeVertexEquiv m).symm dx) e)
              then 2 * ((2 : ℝ) ^ (2 * m + 1))⁻¹ else 0) =
          (1 / 2 : ℝ) * (∑ dx : (Fin m → Bool) × (Fin m → Bool),
            if mmMod p (pmmajmodSum dx.2 dx.1 + 1) ≠ mmMod p (pmmajmodSum dx.2 dx.1)
              then 2 * ((2 : ℝ) ^ (2 * m + 1))⁻¹ else 0) :=
        congrArg ((1 / 2 : ℝ) * ·) hsum_eq'
      calc _ = (1 / 2 : ℝ) * (∑ dx : (Fin m → Bool) × (Fin m → Bool),
            ∑ e : Bool, if g0 (Fin.snoc ((edgeVertexEquiv m).symm dx) e) ≠
                pmmajmodOdd p (Fin.snoc ((edgeVertexEquiv m).symm dx) e)
              then 2 * ((2 : ℝ) ^ (2 * m + 1))⁻¹ else 0) := rfl
        _ = (1 / 2 : ℝ) * (∑ dx : (Fin m → Bool) × (Fin m → Bool),
              if mmMod p (pmmajmodSum dx.2 dx.1 + 1) ≠ mmMod p (pmmajmodSum dx.2 dx.1)
                then 2 * ((2 : ℝ) ^ (2 * m + 1))⁻¹ else 0) := hlhs_eq
        _ ≤ _ := by
            simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
            have hhalf : (1 / 2 : ℝ) * (2 * ((2 : ℝ) ^ (2 * m + 1))⁻¹) ≤ ((2 : ℝ) ^ (2 * m))⁻¹ := by
              rw [pow_succ, mul_inv]
              have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ (2 * m))⁻¹ := by positivity
              linarith
            have hcard_nn : (0 : ℝ) ≤
                ((Finset.univ.filter fun q : (Fin m → Bool) × (Fin m → Bool) =>
                  mmMod p (pmmajmodSum q.2 q.1 + 1) ≠ mmMod p (pmmajmodSum q.2 q.1)).card : ℝ) :=
              Nat.cast_nonneg _
            nlinarith
    -- Bound the fraction of (d, x) where mmMod p (S + 1) ≠ mmMod p S:
    -- only possible when (S : ZMod p) ∈ {((p-1)/2 : ZMod p), (p-1 : ZMod p)} (2 residues!)
    have : NeZero p := ⟨hp.ne_zero⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    let Bset : Finset (ZMod p) := {(((p - 1) / 2 : ℕ) : ZMod p), ((p - 1 : ℕ) : ZMod p)}
    have hBcard : Bset.card ≤ 2 := Finset.card_le_two
    have hbad_mem : ∀ z : ℤ, mmMod p (z + 1) ≠ mmMod p z → (z : ZMod p) ∈ Bset := by
      intro z hne
      have h1 : (((z : ZMod p).val : ℕ) : ℤ) = z % (p : ℤ) := by
        have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
        have hnn : 0 ≤ z % (p : ℤ) := Int.emod_nonneg _ (ne_of_gt hp0)
        have hlt : (z % (p : ℤ)).toNat < p := by have := Int.emod_lt_of_pos z hp0; omega
        have hc : ((z % (p : ℤ)).toNat : ZMod p) = (z : ZMod p) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]; exact ZMod.intCast_mod z p
        rw [← hc, ZMod.val_natCast_of_lt hlt, Int.toNat_of_nonneg hnn]
      set r : ℕ := (z : ZMod p).val
      have hr_lt : r < p := ZMod.val_lt _
      have hr_eq : (z : ZMod p) = (r : ZMod p) := (ZMod.natCast_zmod_val _).symm
      rw [hr_eq]
      by_cases hlast : r = p - 1
      · rw [hlast]; simp [Bset]
      · by_cases hmid : r = (p - 1) / 2
        · rw [hmid]; simp [Bset]
        · exfalso; apply hne
          have hz1 : (z + 1) % (p : ℤ) = (r : ℤ) + 1 := by
            rw [Int.add_emod, ← h1]
            have h1mod : (1 : ℤ) % (p : ℤ) = 1 :=
              Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hp.one_lt)
            rw [h1mod]
            exact Int.emod_eq_of_lt (by omega) (by omega)
          simp only [mmMod_eq]
          rw [hz1, ← h1]
          have hiff : ((p : ℤ) ≤ 2 * ((r : ℤ) + 1)) ↔ ((p : ℤ) ≤ 2 * (r : ℤ)) := by omega
          simp [hiff]
    -- Reindex d by s = treePathParity d, then for each x with |x| ≥ m / 4 apply TVD mod p!
    have hreidx : ((2 : ℝ) ^ (2 * m))⁻¹ *
        ((Finset.univ.filter fun dx : (Fin m → Bool) × (Fin m → Bool) =>
            mmMod p (pmmajmodSum dx.2 dx.1 + 1) ≠ mmMod p (pmmajmodSum dx.2 dx.1)).card : ℝ) ≤
        2 / (p : ℝ) + Real.exp (-(m : ℝ) / 8) +
          Real.sqrt p * Real.exp (-(m : ℝ) / (4 * (p : ℝ) ^ 2)) := by
      -- For fixed x, Pr_s[(S(x, s) : ZMod p) ∈ Bset] ≤ 2/p + √p exp(-|x|/p²)
      have hcard_le : ((Finset.univ.filter fun dx : (Fin m → Bool) × (Fin m → Bool) =>
            mmMod p (pmmajmodSum dx.2 dx.1 + 1) ≠ mmMod p (pmmajmodSum dx.2 dx.1)).card : ℝ) ≤
          ∑ x : Fin m → Bool, ∑ s : Fin m → Bool,
            if ((∑ i : Fin m, (if s i then (-1 : ℤ) else 1) * ((x i).toNat : ℤ) : ℤ) : ZMod p) ∈
                Bset then (1 : ℝ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum]
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_le_sum fun x _ => ?_
        conv_rhs => rw [← Equiv.sum_comp (treePathParityEquiv m)]
        refine Finset.sum_le_sum fun d _ => ?_
        have hsum_eq : (∑ i : Fin m,
              (if treePathParity d i then (-1 : ℤ) else 1) * ((x i).toNat : ℤ)) =
            pmmajmodSum x d := by
          simp only [pmmajmodSum_eq]
          refine Finset.sum_congr rfl fun i _ => by
            cases x i <;> cases treePathParity d i <;> rfl
        change (if mmMod p (pmmajmodSum x d + 1) ≠ mmMod p (pmmajmodSum x d) then (1 : ℝ) else 0) ≤
          if ((∑ i : Fin m, (if treePathParity d i then (-1 : ℤ) else 1) *
            ((x i).toNat : ℤ) : ℤ) : ZMod p) ∈ Bset then (1 : ℝ) else 0
        rw [hsum_eq]
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (hbad_mem _ h1) h2
        · exact zero_le_one
        · exact le_rfl
      have h2m : ((2 : ℝ) ^ (2 * m))⁻¹ = ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ := by
        rw [two_mul, pow_add, mul_inv]
      -- Reuse the same fixed-x TVD bound as Lemma 7.6
      have hfixed_x : ∀ x : Fin m → Bool,
          ((2 : ℝ) ^ m)⁻¹ * ∑ s : Fin m → Bool,
            (if ((∑ i : Fin m, (if s i then (-1 : ℤ) else 1) * ((x i).toNat : ℤ) : ℤ) : ZMod p) ∈
                Bset then (1 : ℝ) else 0) ≤
          2 / (p : ℝ) + Real.sqrt p * Real.exp (-(hammingWeight x : ℝ) / (p : ℝ) ^ 2) := by
        intro x
        let S : Finset (Fin m) := Finset.univ.filter fun i => x i = true
        have hScard : S.card = hammingWeight x := by
          simp only [hammingWeight_eq]
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun i _ => by cases x i <;> simp
        let eS : Fin S.card ≃ {i : Fin m // i ∈ S} := (Fintype.equivFinOfCardEq (by simp)).symm
        let gS (y : Fin S.card → Bool) : ZMod p :=
          (((S.card : ℤ) + ∑ j : Fin S.card, (-2 : ℤ) * ((y j).toNat : ℤ)) : ZMod p)
        have hS_eq : ∀ s : Fin m → Bool,
            (∑ i : Fin m, (if s i then (-1 : ℤ) else 1) * ((x i).toNat : ℤ)) =
            (S.card : ℤ) + ∑ j : Fin S.card, (-2 : ℤ) * ((s (eS j).1).toNat : ℤ) := by
          intro s
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => x i = true)]
          have hz : ∑ i ∈ Finset.univ.filter (fun i => ¬ x i = true),
              (if s i then (-1 : ℤ) else 1) * ((x i).toNat : ℤ) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have : x i = false := by cases h : x i <;> simp_all
              simp [this]
          rw [hz, add_zero]
          have hsub : ∑ i ∈ S, (if s i then (-1 : ℤ) else 1) * ((x i).toNat : ℤ) =
              ∑ i : {i : Fin m // i ∈ S}, (1 + (-2 : ℤ) * ((s i.1).toNat : ℤ)) := by
            rw [← Finset.sum_attach S]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hxi : x i.1 = true := (Finset.mem_filter.mp i.2).2
            cases s i.1 <;> simp [hxi]
          rw [hsub, ← Equiv.sum_comp eS, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have havg : ((2 : ℝ) ^ m)⁻¹ * ∑ s : Fin m → Bool,
              (if ((∑ i : Fin m, (if s i then (-1 : ℤ) else 1) * ((x i).toNat : ℤ) : ℤ) : ZMod p) ∈
                  Bset then (1 : ℝ) else 0) =
            (((Cslib.Probability.PMF.uniformOfFintype (Fin S.card → Bool)).map gS).toOuterMeasure
              (Bset : Set (ZMod p))).toReal := by
          have hset : gS ⁻¹' (Bset : Set (ZMod p)) =
              ((Finset.univ.filter fun y : Fin S.card → Bool => gS y ∈ Bset) : Set _) := by
            ext y; simp
          rw [PMF.toOuterMeasure_map_apply, hset, PMF.toOuterMeasure_apply_finset,
            ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), Finset.sum_filter]
          let eqv1 := Equiv.piEquivPiSubtypeProd (fun i : Fin m => i ∈ S) (fun _ => Bool)
          let eqv2 : ({i : Fin m // i ∈ S} → Bool) ≃ (Fin S.card → Bool) :=
            Equiv.arrowCongr eS.symm (Equiv.refl Bool)
          rw [← Equiv.sum_comp eqv1.symm, Fintype.sum_prod_type]
          have hconst : ∀ sS : {i : Fin m // i ∈ S} → Bool,
              ∑ sC : {i : Fin m // i ∉ S} → Bool,
                (if ((∑ i : Fin m, (if eqv1.symm (sS, sC) i then (-1 : ℤ) else 1) *
                    ((x i).toNat : ℤ) : ℤ) : ZMod p) ∈ Bset then (1 : ℝ) else 0) =
              ((2 : ℝ) ^ (m - S.card)) *
                (if gS (eqv2 sS) ∈ Bset then (1 : ℝ) else 0) := by
            intro sS
            have hpt : ∀ sC : {i : Fin m // i ∉ S} → Bool,
                ((∑ i : Fin m, (if eqv1.symm (sS, sC) i then (-1 : ℤ) else 1) *
                    ((x i).toNat : ℤ) : ℤ) : ZMod p) = gS (eqv2 sS) := by
              intro sC
              rw [hS_eq]
              dsimp only [gS]
              rw [Int.cast_add]
              congr 1
              exact congrArg (Int.cast : ℤ → ZMod p) (Finset.sum_congr rfl fun j _ => by
                simp [eqv1, eqv2, Equiv.piEquivPiSubtypeProd, (eS j).2])
            simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul]
            push_cast; rfl
          simp_rw [hconst, ← Finset.mul_sum]
          rw [← Equiv.sum_comp eqv2.symm, ← mul_assoc]
          have hle : S.card ≤ m :=
            (Finset.card_le_card (Finset.subset_univ S)).trans (by simp)
          have hfac : ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ (m - S.card) = ((2 : ℝ) ^ S.card)⁻¹ := by
            have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ S.card * (2 : ℝ) ^ (m - S.card) := by
              rw [← pow_add, Nat.add_sub_of_le hle]
            rw [hpow, mul_inv]; field_simp [show (2 : ℝ) ^ (m - S.card) ≠ 0 by positivity]
          rw [hfac, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Equiv.apply_symm_apply,
            Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
            ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          split_ifs <;> simp
        rw [havg]
        have hmem := abs_prob_mem_sub_card_div_le_tvd
          ((Cslib.Probability.PMF.uniformOfFintype (Fin S.card → Bool)).map gS) Bset
        have hndvd : ¬ ((p : ℤ) ∣ (-2 : ℤ)) := by
          intro hdvd
          have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
          simp only [Int.natAbs_natCast] at h1
          norm_num at h1
          have hle := Nat.le_of_dvd (by omega) h1
          omega
        have htvd := fact_puniform hp (t := S.card) (S.card : ℤ) (fun _ => -2) (fun _ => hndvd)
        have hBdiv : (Bset.card : ℝ) / (p : ℝ) ≤ 2 / (p : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hBcard) hp_pos.le
        have hab := (abs_le.mp hmem).2
        have hrhs : Real.sqrt p * Real.exp (-(S.card : ℝ) / (p : ℝ) ^ 2) =
            Real.sqrt p * Real.exp (-(hammingWeight x : ℝ) / (p : ℝ) ^ 2) := by
          rw [hScard]
        linarith
      -- Chernoff bound on |x| < m / 4 (reuse Markov with t = 1)
      have hchernoff : ((2 : ℝ) ^ m)⁻¹ *
          ((Finset.univ.filter fun x : Fin m → Bool => (hammingWeight x : ℝ) < (m : ℝ) / 4).card :
            ℝ) ≤ Real.exp (-(m : ℝ) / 8) := by
        have hmgf : (1 + Real.exp (-1)) / 2 * Real.exp (1 / 4) ≤ Real.exp (-1 / 8) := by
          have he_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          have he_lt : Real.exp 1 < (2.719 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
          have hinv : Real.exp (-1) < (2.718 : ℝ)⁻¹ := by
            rw [Real.exp_neg]; exact inv_strictAnti₀ (by norm_num) he_gt
          have hpow8 : ((1 + Real.exp (-1)) / 2 * Real.exp (1 / 4)) ^ 8 ≤
              (Real.exp (-1 / 8)) ^ 8 := by
            rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
            have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            rw [h1, Real.exp_neg 1, div_pow, div_mul_eq_mul_div,
              div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 8)]
            have hmul : (1 + (Real.exp 1)⁻¹) ^ 8 * Real.exp 1 ^ 2 ≤ (Real.exp 1)⁻¹ * 2 ^ 8 ↔
                (1 + (Real.exp 1)⁻¹) ^ 8 * Real.exp 1 ^ 3 ≤ 2 ^ 8 := by
              constructor <;> intro h
              · calc (1 + (Real.exp 1)⁻¹) ^ 8 * Real.exp 1 ^ 3
                    = ((1 + (Real.exp 1)⁻¹) ^ 8 * Real.exp 1 ^ 2) * Real.exp 1 := by ring
                  _ ≤ ((Real.exp 1)⁻¹ * 2 ^ 8) * Real.exp 1 :=
                      mul_le_mul_of_nonneg_right h he_pos.le
                  _ = 2 ^ 8 := by field_simp [ne_of_gt he_pos]
              · calc (1 + (Real.exp 1)⁻¹) ^ 8 * Real.exp 1 ^ 2
                    = ((1 + (Real.exp 1)⁻¹) ^ 8 * Real.exp 1 ^ 3) * (Real.exp 1)⁻¹ := by
                      field_simp [ne_of_gt he_pos]
                  _ ≤ 2 ^ 8 * (Real.exp 1)⁻¹ := mul_le_mul_of_nonneg_right h (by positivity)
                  _ = (Real.exp 1)⁻¹ * 2 ^ 8 := by ring
            rw [hmul]
            have ha : 1 + (Real.exp 1)⁻¹ ≤ 1 + (2.718 : ℝ)⁻¹ := by linarith [Real.exp_neg 1 ▸ hinv]
            calc (1 + (Real.exp 1)⁻¹) ^ 8 * Real.exp 1 ^ 3
                ≤ (1 + (2.718 : ℝ)⁻¹) ^ 8 * (2.719 : ℝ) ^ 3 :=
                  mul_le_mul (pow_le_pow_left₀ (by positivity) ha 8)
                    (pow_le_pow_left₀ he_pos.le he_lt.le 3) (by positivity) (by positivity)
              _ ≤ 2 ^ 8 := by norm_num
          by_contra hlt; push Not at hlt
          linarith [pow_lt_pow_left₀ hlt (by positivity : (0 : ℝ) ≤ Real.exp (-1 / 8))
            (by norm_num : 8 ≠ 0)]
        have hmarkov : ((Finset.univ.filter fun x : Fin m → Bool =>
              (hammingWeight x : ℝ) < (m : ℝ) / 4).card : ℝ) ≤
            ∑ x : Fin m → Bool, Real.exp ((m : ℝ) / 4 - (hammingWeight x : ℝ)) := by
          rw [Finset.card_filter, Nat.cast_sum]
          simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs with hx
          · exact Real.one_le_exp (by linarith)
          · exact (Real.exp_pos _).le
        have hprod : ((2 : ℝ) ^ m)⁻¹ * ∑ x : Fin m → Bool,
              Real.exp ((m : ℝ) / 4 - (hammingWeight x : ℝ)) =
            ((1 + Real.exp (-1)) / 2 * Real.exp (1 / 4)) ^ m := by
          have hsp : ∀ x : Fin m → Bool,
              Real.exp ((m : ℝ) / 4 - (hammingWeight x : ℝ)) =
              Real.exp ((m : ℝ) / 4) * ∏ i : Fin m, Real.exp (-((x i).toNat : ℝ)) := by
            intro x; rw [← Real.exp_sum, ← Real.exp_add]; congr 1
            simp only [hammingWeight_eq]; push_cast; rw [Finset.sum_neg_distrib]; ring
          simp_rw [hsp, ← Finset.mul_sum]
          have hfp := Fintype.prod_sum
            (fun (_ : Fin m) (b : Bool) => Real.exp (-((b.toNat : ℕ) : ℝ)))
          simp only [Fintype.sum_bool, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero,
            Nat.cast_one, neg_zero, Real.exp_zero, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin] at hfp
          rw [← hfp]
          have hexpm : Real.exp ((m : ℝ) / 4) = Real.exp (1 / 4) ^ m := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [hexpm, mul_pow, div_pow]; ring
        calc ((2 : ℝ) ^ m)⁻¹ * ((Finset.univ.filter fun x : Fin m → Bool =>
                (hammingWeight x : ℝ) < (m : ℝ) / 4).card : ℝ)
            ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ x : Fin m → Bool,
                Real.exp ((m : ℝ) / 4 - (hammingWeight x : ℝ)) :=
              mul_le_mul_of_nonneg_left hmarkov (by positivity)
          _ = ((1 + Real.exp (-1)) / 2 * Real.exp (1 / 4)) ^ m := hprod
          _ ≤ (Real.exp (-1 / 8)) ^ m := pow_le_pow_left₀ (by positivity) hmgf m
          _ = Real.exp (-(m : ℝ) / 8) := by rw [← Real.exp_nat_mul]; congr 1; ring
      set C : ℝ := 2 / (p : ℝ) + Real.sqrt p * Real.exp (-(m : ℝ) / (4 * (p : ℝ) ^ 2))
      have hC_nn : 0 ≤ C := by positivity
      have hterm_le : ∀ x : Fin m → Bool,
          ((2 : ℝ) ^ m)⁻¹ * ∑ s : Fin m → Bool,
            (if ((∑ i : Fin m, (if s i then (-1 : ℤ) else 1) * ((x i).toNat : ℤ) : ℤ) : ZMod p) ∈
                Bset then (1 : ℝ) else 0) ≤
          C + if (hammingWeight x : ℝ) < (m : ℝ) / 4 then (1 : ℝ) else 0 := by
        intro x
        by_cases hx : (hammingWeight x : ℝ) < (m : ℝ) / 4
        · simp only [hx, ↓reduceIte]
          have h1 : ((2 : ℝ) ^ m)⁻¹ * ∑ s : Fin m → Bool,
                (if ((∑ i : Fin m, (if s i then (-1 : ℤ) else 1) *
                    ((x i).toNat : ℤ) : ℤ) : ZMod p) ∈ Bset then (1 : ℝ) else 0) ≤ 1 := by
            have hle : ∑ s : Fin m → Bool,
                (if ((∑ i : Fin m, (if s i then (-1 : ℤ) else 1) *
                    ((x i).toNat : ℤ) : ℤ) : ZMod p) ∈ Bset then (1 : ℝ) else 0) ≤ (2 : ℝ) ^ m := by
              calc _ ≤ ∑ _s : Fin m → Bool, (1 : ℝ) :=
                    Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
                _ = (2 : ℝ) ^ m := by simp
            calc _ ≤ ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hle (by positivity)
              _ = 1 := inv_mul_cancel₀ (pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0))
          linarith
        · simp only [hx, ↓reduceIte, add_zero]
          have hx' : (m : ℝ) / 4 ≤ (hammingWeight x : ℝ) := le_of_not_gt hx
          have hexp : Real.exp (-(hammingWeight x : ℝ) / (p : ℝ) ^ 2) ≤
              Real.exp (-(m : ℝ) / (4 * (p : ℝ) ^ 2)) := by
            apply Real.exp_le_exp.mpr
            rw [show -(m : ℝ) / (4 * (p : ℝ) ^ 2) = -((m : ℝ) / 4) / (p : ℝ) ^ 2 by ring]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          have hfx := hfixed_x x
          have hsq := mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg p)
          linarith
      calc ((2 : ℝ) ^ (2 * m))⁻¹ *
            ((Finset.univ.filter fun dx : (Fin m → Bool) × (Fin m → Bool) =>
                mmMod p (pmmajmodSum dx.2 dx.1 + 1) ≠ mmMod p (pmmajmodSum dx.2 dx.1)).card : ℝ)
          ≤ ((2 : ℝ) ^ (2 * m))⁻¹ * ∑ x : Fin m → Bool, ∑ s : Fin m → Bool,
              if ((∑ i : Fin m, (if s i then (-1 : ℤ) else 1) * ((x i).toNat : ℤ) : ℤ) : ZMod p) ∈
                Bset then (1 : ℝ) else 0 :=
            mul_le_mul_of_nonneg_left hcard_le (by positivity)
        _ = ((2 : ℝ) ^ m)⁻¹ * ∑ x : Fin m → Bool, (((2 : ℝ) ^ m)⁻¹ * ∑ s : Fin m → Bool,
              if ((∑ i : Fin m, (if s i then (-1 : ℤ) else 1) * ((x i).toNat : ℤ) : ℤ) : ZMod p) ∈
                Bset then (1 : ℝ) else 0) := by
            rw [h2m, mul_assoc, Finset.mul_sum]
        _ ≤ ((2 : ℝ) ^ m)⁻¹ * ∑ x : Fin m → Bool,
              (C + if (hammingWeight x : ℝ) < (m : ℝ) / 4 then (1 : ℝ) else 0) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hterm_le x) (by positivity)
        _ = C + ((2 : ℝ) ^ m)⁻¹ *
              ((Finset.univ.filter fun x : Fin m → Bool =>
                (hammingWeight x : ℝ) < (m : ℝ) / 4).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_add, ← mul_assoc,
              Finset.sum_boole]
            push_cast
            rw [inv_mul_cancel₀ (pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0)), one_mul]
        _ ≤ C + Real.exp (-(m : ℝ) / 8) := by linarith
        _ = 2 / (p : ℝ) + Real.exp (-(m : ℝ) / 8) +
              Real.sqrt p * Real.exp (-(m : ℝ) / (4 * (p : ℝ) ^ 2)) := by simp only [C]; ring
    exact htvd_le.trans hreidx
  have heven := (thm_Urot_pmmajmod_sampling (m := m) hm' hp hodd hp_gt hsmall).2.2
  have htri := dist_triangle
    ((pmOddSamplingCircuit m m' hm' θ hθ).measureState
      (Cslib.Quantum.ket (fun _ => false)) (Cslib.Quantum.norm_ket _))
    (targetDist g0)
    (targetDist (pmmajmodOdd p (m := m)))
  have hfrac : 1 / (2 * (p : ℝ)) + 2 / (p : ℝ) = 5 / (2 * (p : ℝ)) := by
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    field_simp [hp0]; ring
  linarith [htri, hstep1, hstep2, heven, hfrac]

end Papers.arxiv_2301_00995
