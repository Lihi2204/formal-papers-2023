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

public import Papers.arxiv_2301_00995.QuantumGHZ
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7: Poor Man's GHZ state and constant-depth sampling of `pmmajmod_p`

This module formalizes Section 7 of `arXiv:2301.00995`:
* `poorManGHZState`: the `(2m + 1)`-qubit Poor Man's GHZ state `|G_m⟩` on the balanced binary
  tree `B_{m+1}` (Definition 7.1).
* `poorManGHZCircuit` and `thm_Binary_Tree_Poor_Man_Construction` (Theorem 7.3): an exact depth-3,
  arity-≤2 unitary circuit preparing `|G_m⟩` from `|0^{2m+1}⟩`.
* `thm_pmmajmod_ideal_sampling` (Theorem 7.5): ideal non-unitary sampling on `|G_m⟩` within
  `1/2 - 1/π + 1/(2p) + 2 exp(-m/8) + 2 √p exp(-m/(4p²))` TVD of `pmmajmod_p`.
* `pmSamplingCircuit` and `thm_Urot_pmmajmod_sampling` (Theorem 7.7): a depth-5 unitary circuit
  of arity `≤ max 2 m'` sampling `pmmajmod_p` from `|0^{2m+1}⟩`, using the shifted Gram-Schmidt
  block gates `C_{m'} U_{m', π/p}ᴴ`.
* `pmOddSamplingCircuit` and `thm_Urot_pmmajmodOdd_sampling`: the depth-6 extension to even total
  qubit count `2m + 2` for `pmmajmodOdd`, ensuring Theorem 1.3 holds for every `N ∈ ℕ`.
-/

public section

namespace Papers.arxiv_2301_00995

open Finset Matrix
open scoped Cslib.Probability.PMF

/-! ### Wire layout and the Poor Man's GHZ state `|G_m⟩` -/

/-- Decomposition of a `(2m + 1)`-bit string into edge bits `d : Fin m → Bool`, non-root vertex
bits `y : Fin m → Bool`, and root bit `r : Bool`. -/
@[expose] def poorManEquiv (m : ℕ) :
    (Fin (2 * m + 1) → Bool) ≃ (Fin m → Bool) × (Fin m → Bool) × Bool where
  toFun z := (fun i => z ⟨i.1, by omega⟩, fun i => z ⟨m + i.1, by omega⟩, z ⟨2 * m, by omega⟩)
  invFun p k :=
    if h1 : k.1 < m then p.1 ⟨k.1, h1⟩
    else if h2 : k.1 < 2 * m then p.2.1 ⟨k.1 - m, by omega⟩
    else p.2.2
  left_inv z := by
    funext ⟨k, hk⟩
    by_cases h1 : k < m
    · simp [h1]
    · by_cases h2 : k < 2 * m
      · simp [h1, h2, show m + (k - m) = k by omega]
      · simp [show k = 2 * m by omega]
  right_inv := fun ⟨d, y, r⟩ => by
    ext i
    · simp [i.2]
    · simp [show ¬ m + i.1 < m by omega, show m + i.1 < 2 * m by omega]
    · simp [show ¬ 2 * m < m by omega]

theorem poorManEquiv_apply (m : ℕ) (z : Fin (2 * m + 1) → Bool) :
    poorManEquiv m z =
      (fun i => z ⟨i.1, by omega⟩, fun i => z ⟨m + i.1, by omega⟩, z ⟨2 * m, by omega⟩) := rfl

theorem poorManEquiv_symm_apply (m : ℕ) (p : (Fin m → Bool) × (Fin m → Bool) × Bool)
    (k : Fin (2 * m + 1)) :
    (poorManEquiv m).symm p k =
      if h1 : k.1 < m then p.1 ⟨k.1, h1⟩
      else if _ : k.1 < 2 * m then p.2.1 ⟨k.1 - m, by omega⟩
      else p.2.2 := rfl

/-- Combine edge bits `d` and vertex bits `x` into a `(2m)`-bit string matching `splitEdgeBits`
and `splitVertexBits`. -/
@[expose] def joinEdgeVertex {m : ℕ} (d x : Fin m → Bool) : Fin (2 * m) → Bool :=
  fun k => if h : k.1 < m then d ⟨k.1, h⟩ else x ⟨k.1 - m, by omega⟩

theorem splitEdgeBits_joinEdgeVertex {m : ℕ} (d x : Fin m → Bool) :
    splitEdgeBits (joinEdgeVertex d x) = d := by
  funext i; simp [splitEdgeBits_eq, joinEdgeVertex, i.2]

theorem splitVertexBits_joinEdgeVertex {m : ℕ} (d x : Fin m → Bool) :
    splitVertexBits (joinEdgeVertex d x) = x := by
  funext i; simp [splitVertexBits_eq, joinEdgeVertex, show ¬ m + i.1 < m by omega]

theorem poorManEquiv_symm_eq_snoc {m : ℕ} (d x : Fin m → Bool) (b : Bool) :
    (poorManEquiv m).symm (d, x, b) = Fin.snoc (joinEdgeVertex d x) b := by
  funext ⟨k, hk⟩
  by_cases h1 : k < m
  · have hlt : k < 2 * m := by omega
    simp [poorManEquiv, Fin.snoc, h1, hlt, joinEdgeVertex]
  · by_cases h2 : k < 2 * m
    · simp [poorManEquiv, Fin.snoc, h1, h2, joinEdgeVertex]
    · have hk_eq : k = 2 * m := by omega
      subst hk_eq
      simp [poorManEquiv, Fin.snoc, h1]

/-- Equivalence `(Fin (2m) → Bool) ≃ (Fin m → Bool) × (Fin m → Bool)` splitting edge and vertex
bits. -/
@[expose] def edgeVertexEquiv (m : ℕ) :
    (Fin (2 * m) → Bool) ≃ (Fin m → Bool) × (Fin m → Bool) where
  toFun z := (splitEdgeBits z, splitVertexBits z)
  invFun p := joinEdgeVertex p.1 p.2
  left_inv z := by
    funext ⟨k, hk⟩
    by_cases h : k < m
    · simp [joinEdgeVertex, splitEdgeBits_eq, h]
    · simp [joinEdgeVertex, splitVertexBits_eq, h, show m + (k - m) = k by omega]
  right_inv := fun ⟨d, x⟩ => by
    ext <;> simp [splitEdgeBits_joinEdgeVertex, splitVertexBits_joinEdgeVertex]

theorem edgeVertexEquiv_apply (m : ℕ) (z : Fin (2 * m) → Bool) :
    edgeVertexEquiv m z = (splitEdgeBits z, splitVertexBits z) := rfl

theorem edgeVertexEquiv_symm_apply (m : ℕ) (p : (Fin m → Bool) × (Fin m → Bool)) :
    (edgeVertexEquiv m).symm p = joinEdgeVertex p.1 p.2 := rfl

/-- The `(2m + 1)`-qubit Poor Man's GHZ state `|G_m⟩` on the balanced binary tree `B_{m+1}`
(Definition 7.1): uniform superposition over edge bits `d ∈ {0,1}^m` and root bit `r ∈ {0,1}`,
with non-root vertices set to `y_i = r ⊕ h(d)_i`. -/
@[expose] noncomputable def poorManGHZState (m : ℕ) : Cslib.Quantum.Qubits (2 * m + 1) :=
  WithLp.toLp 2 fun z =>
    let p := poorManEquiv m z
    if p.2.1 = fun i => xor p.2.2 (treePathParity p.1 i) then
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m + 1)
    else 0

theorem poorManGHZState_apply {m : ℕ} (d y : Fin m → Bool) (r : Bool) :
    (poorManGHZState m).ofLp ((poorManEquiv m).symm (d, y, r)) =
      if y = fun i => xor r (treePathParity d i) then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m + 1)
      else 0 := by
  simp [poorManGHZState]

theorem norm_poorManGHZState (m : ℕ) : ‖poorManGHZState m‖ = 1 := by
  have hsq : ‖poorManGHZState m‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (poorManEquiv m).symm]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (d : Fin m → Bool),
        ∑ y : Fin m → Bool, ∑ r : Bool,
          ‖(poorManGHZState m).ofLp ((poorManEquiv m).symm (d, y, r))‖ ^ 2 =
        ((2 : ℝ) ^ m)⁻¹ := by
      intro d
      rw [Finset.sum_comm]
      have hforr : ∀ r : Bool,
          ∑ y : Fin m → Bool,
            ‖(poorManGHZState m).ofLp ((poorManEquiv m).symm (d, y, r))‖ ^ 2 =
          ((2 : ℝ) ^ (m + 1))⁻¹ := by
        intro r
        rw [Finset.sum_eq_single (fun i => xor r (treePathParity d i))]
        · simp only [poorManGHZState_apply, ↓reduceIte]
          rw [norm_pow, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow, inv_pow,
            ← pow_mul, mul_comm (m + 1) 2, pow_mul, Real.sq_sqrt (by norm_num)]
        · intro y _ hy
          simp [poorManGHZState_apply, hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hforr, Fintype.sum_bool]
      rw [pow_succ, mul_inv]; ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (poorManGHZState m)]

/-! ### Theorem 7.3: Exact depth-3, arity-≤2 circuit preparing `|G_m⟩` -/

/-- Two-qubit Bell-pair preparation gate `CNOT_{0 → 1} · (H ⊗ I)`:
maps `|0, 0⟩ ↦ (|0, 0⟩ + |1, 1⟩) / √2`. -/
@[expose] noncomputable def bellPrepGate : Cslib.Quantum.Gate 2 :=
  Cslib.Quantum.Circuit.matrix
    [⟨1, Cslib.Quantum.Gate.hadamard, ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩⟩,
     ⟨2, Cslib.Quantum.Gate.cnot, Function.Embedding.refl _⟩]

private theorem cnot_matrix_apply (y z : Fin 2 → Bool) :
    (Cslib.Quantum.Gate.cnot.1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y z =
      if y = Function.update z 1 (z 1 ^^ z 0) then 1 else 0 := by
  change (Cslib.Quantum.Gate.ofPerm (Function.Involutive.toPerm
    (fun x : Fin 2 → Bool => Function.update x 1 (x 1 ^^ x 0))
    (fun x => by funext i; fin_cases i <;> simp [Function.update]))).1 y z = _
  rw [Cslib.Quantum.Gate.ofPerm_apply]; rfl

theorem bellPrepGate_apply_zero (y : Fin 2 → Bool) :
    (bellPrepGate.1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y (fun _ => false) =
      if y 0 = y 1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  simp only [bellPrepGate, Cslib.Quantum.Circuit.matrix, one_mul, Submonoid.coe_mul,
    Matrix.mul_apply, Cslib.Quantum.PlacedGate.matrix_apply]
  let z0 : Fin 2 → Bool := fun i => if i = 0 then y 0 else false
  rw [Finset.sum_eq_single z0]
  · have hcond1 : ∀ j : Fin 2, (¬ ∃ i : Fin 2, Function.Embedding.refl (Fin 2) i = j) →
        y j = z0 j := fun j hj => absurd ⟨j, rfl⟩ hj
    have hcond2 : ∀ j : Fin 2,
        (¬ ∃ i : Fin 1, (⟨fun _ => (0 : Fin 2), fun a b _ => Subsingleton.elim a b⟩ :
          Fin 1 ↪ Fin 2) i = j) → z0 j = false := by
      intro j hj
      have hj0 : j ≠ 0 := fun h => hj ⟨0, h.symm⟩
      simp [z0, hj0]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond1), ite_eq_left_of_eq_true _ _ (eq_true hcond2)]
    have hH : (Cslib.Quantum.Gate.hadamard.1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (z0 ∘ (⟨fun _ => (0 : Fin 2), fun a b _ => Subsingleton.elim a b⟩ : Fin 1 ↪ Fin 2))
        ((fun _ : Fin 2 => false) ∘
          (⟨fun _ => (0 : Fin 2), fun a b _ => Subsingleton.elim a b⟩ : Fin 1 ↪ Fin 2)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      simp [Cslib.Quantum.Gate.hadamard_apply]
    have hCNOT : (Cslib.Quantum.Gate.cnot.1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (y ∘ Function.Embedding.refl (Fin 2)) (z0 ∘ Function.Embedding.refl (Fin 2)) =
        if y 0 = y 1 then 1 else 0 := by
      simp only [Function.Embedding.coe_refl, Function.comp_id, cnot_matrix_apply]
      have hiff : (y = Function.update z0 1 (z0 1 ^^ z0 0)) ↔ y 0 = y 1 := by
        constructor
        · intro h
          have h1 := congrFun h 1
          simp [z0, Function.update] at h1
          exact h1.symm
        · intro h
          funext i; fin_cases i <;> simp [z0, Function.update, h]
      simp [hiff]
    rw [hH, hCNOT]
    split_ifs <;> simp
  · intro z _ hz
    by_cases h0 : z 1 = false
    · have hne0 : z 0 ≠ y 0 := by
        intro h0'; apply hz; funext i; fin_cases i <;> simp [z0, h0, h0']
      have hcnot0 : (Cslib.Quantum.Gate.cnot.1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
          (y ∘ Function.Embedding.refl (Fin 2)) (z ∘ Function.Embedding.refl (Fin 2)) = 0 := by
        simp only [Function.Embedding.coe_refl, Function.comp_id, cnot_matrix_apply]
        have hne : y ≠ Function.update z 1 (z 1 ^^ z 0) := by
          intro h; have := congrFun h 0; simp [Function.update] at this; exact hne0 this.symm
        simp [hne]
      split_ifs <;> simp [hcnot0]
    · have hnot : ¬ ∀ j : Fin 2,
          (¬ ∃ i : Fin 1, (⟨fun _ => (0 : Fin 2), fun a b _ => Subsingleton.elim a b⟩ :
            Fin 1 ↪ Fin 2) i = j) → z j = false := by
        intro h
        have h1 := h 1 (by rintro ⟨_, h'⟩; have : (0 : ℕ) = 1 := congrArg Fin.val h'; omega)
        exact h0 h1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Embedding of a 2-qubit gate onto distinct wires `(a, b)`. -/
@[expose] def pairEmb {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Fin 2 ↪ Fin n where
  toFun i := if i = 0 then a else b
  inj' i j hij := by fin_cases i <;> fin_cases j <;> simp_all

@[simp] theorem pairEmb_apply {n : ℕ} (a b : Fin n) (hab : a ≠ b) (i : Fin 2) :
    pairEmb a b hab i = if i = 0 then a else b :=
  rfl

theorem pairEmb_zero {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    pairEmb a b hab 0 = a :=
  rfl

theorem pairEmb_one {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    pairEmb a b hab 1 = b :=
  rfl

private theorem wireEmb_apply {n : ℕ} (w : Fin n) (i : Fin 1) : wireEmb w i = w :=
  rfl

/-- Parent wire of edge `i : Fin m` in the `(2m + 1)`-qubit binary tree register:
root `2m` if `i ∈ {0, 1}`, and vertex `m + (i - 2) / 2` otherwise. -/
@[expose] def parentWire (m : ℕ) (i : Fin m) : Fin (2 * m + 1) :=
  if h : i.1 = 0 ∨ i.1 = 1 then ⟨2 * m, by omega⟩
  else ⟨m + (i.1 - 2) / 2, by omega⟩

theorem parentWire_ge_m (m : ℕ) (i : Fin m) : m ≤ (parentWire m i).1 := by
  unfold parentWire; split_ifs <;> dsimp only <;> omega

theorem parentWire_ne_edge (m : ℕ) (i : Fin m) :
    parentWire m i ≠ (⟨i.1, by omega⟩ : Fin (2 * m + 1)) := by
  intro h
  have h1 := parentWire_ge_m m i
  have h2 := congrArg Fin.val h
  dsimp only at h2
  omega

theorem parentWire_inj_of_mod_eq {m : ℕ} {i j : Fin m}
    (hmod : i.1 % 2 = j.1 % 2) (heq : parentWire m i = parentWire m j) : i = j := by
  have hval := congrArg Fin.val heq
  unfold parentWire at hval
  apply Fin.ext
  split_ifs at hval with hi hj hj <;> dsimp only at hval <;> omega

/-- Layer 1 of `poorManGHZCircuit`: `bellPrepGate` on `(m + i, i)` for each `i : Fin m` and
`H` on the root wire `2m`. -/
@[expose] noncomputable def poorManLayer1 (m : ℕ) : List (Cslib.Quantum.PlacedGate (2 * m + 1)) :=
  ((List.finRange m).map fun i =>
      ⟨2, bellPrepGate, pairEmb ⟨m + i.1, by omega⟩ ⟨i.1, by omega⟩ (by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega)⟩) ++
    [⟨1, Cslib.Quantum.Gate.hadamard, wireEmb ⟨2 * m, by omega⟩⟩]

theorem poorManLayer1_eq (m : ℕ) :
    poorManLayer1 m =
      ((List.finRange m).map fun i =>
          ⟨2, bellPrepGate, pairEmb ⟨m + i.1, by omega⟩ ⟨i.1, by omega⟩ (by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega)⟩) ++
        [⟨1, Cslib.Quantum.Gate.hadamard, wireEmb ⟨2 * m, by omega⟩⟩] := rfl

/-- Layer 2 (for `rem = 0`) or Layer 3 (for `rem = 1`) of `poorManGHZCircuit`:
`CNOT(parentWire m i → i)` for all `i : Fin m` with `i.1 % 2 = rem`. -/
@[expose] noncomputable def poorManCnotLayer (m rem : ℕ) :
    List (Cslib.Quantum.PlacedGate (2 * m + 1)) :=
  ((List.finRange m).filter (fun i => i.1 % 2 == rem)).map fun i =>
    ⟨2, Cslib.Quantum.Gate.cnot,
      pairEmb (parentWire m i) ⟨i.1, by omega⟩ (parentWire_ne_edge m i)⟩

/-- Helper: every gate in a `List.map` of pairwise disjoint gates has pairwise disjoint wires. -/
private theorem isValidLayer_poorManLayer1 (m : ℕ) :
    (poorManLayer1 m).Pairwise (fun g₁ g₂ => ∀ i j, g₁.wires i ≠ g₂.wires j) := by
  rw [poorManLayer1, List.pairwise_append]
  refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
  · rw [List.pairwise_map]
    refine (List.nodup_finRange m).imp_of_mem fun {i j} _ _ hij => ?_
    intro a b hab
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    fin_cases a <;> fin_cases b
    · have hval : m + i.1 = m + j.1 := congrArg Fin.val hab; omega
    · have hval : m + i.1 = j.1 := congrArg Fin.val hab; omega
    · have hval : i.1 = m + j.1 := congrArg Fin.val hab; omega
    · have hval : i.1 = j.1 := congrArg (Fin.val (n := 2 * m + 1)) hab; omega
  · intro g1 hg1 g2 hg2
    rw [List.mem_map] at hg1
    rw [List.mem_singleton] at hg2
    rcases hg1 with ⟨i, _, rfl⟩
    subst hg2
    intro a b hab
    fin_cases a <;> fin_cases b
    · have hval : m + i.1 = 2 * m := congrArg Fin.val hab; omega
    · have hval : i.1 = 2 * m := congrArg Fin.val hab; omega

private theorem isValidLayer_poorManCnotLayer (m rem : ℕ) :
    (poorManCnotLayer m rem).Pairwise (fun g₁ g₂ => ∀ i j, g₁.wires i ≠ g₂.wires j) := by
  rw [poorManCnotLayer, List.pairwise_map]
  have hnd : ((List.finRange m).filter (fun i => i.1 % 2 == rem)).Nodup :=
    (List.nodup_finRange m).filter _
  refine hnd.imp_of_mem fun {i j} hi hj hij => ?_
  have himod : i.1 % 2 = rem := by simpa using (List.mem_filter.mp hi).2
  have hjmod : j.1 % 2 = rem := by simpa using (List.mem_filter.mp hj).2
  intro a b hab
  fin_cases a <;> fin_cases b
  · have hab' : parentWire m i = parentWire m j := hab
    exact hij (parentWire_inj_of_mod_eq (himod.trans hjmod.symm) hab')
  · have h1 := parentWire_ge_m m i
    have h2 : (parentWire m i).1 = j.1 := congrArg Fin.val hab
    omega
  · have h1 := parentWire_ge_m m j
    have h2 : i.1 = (parentWire m j).1 := congrArg Fin.val hab
    omega
  · have h2 : i.1 = j.1 := congrArg (Fin.val (n := 2 * m + 1)) hab
    exact hij (Fin.ext h2)

/-- Exact depth-3, arity-≤2 layered quantum circuit preparing `|G_m⟩` from `|0^{2m+1}⟩`
(Theorem 7.3, `thm:Binary_Tree_Poor_Man_Construction`). -/
@[expose] noncomputable def poorManGHZCircuit (m : ℕ) : LayeredQuantumCircuit (2 * m + 1) where
  layers := [poorManLayer1 m, poorManCnotLayer m 0, poorManCnotLayer m 1]
  disjoint_layers := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro L (rfl | rfl | rfl)
    · exact isValidLayer_poorManLayer1 m
    · exact isValidLayer_poorManCnotLayer m 0
    · exact isValidLayer_poorManCnotLayer m 1

theorem poorManGHZCircuit_layers (m : ℕ) :
    (poorManGHZCircuit m).layers =
      [poorManLayer1 m, poorManCnotLayer m 0, poorManCnotLayer m 1] := rfl

theorem poorManGHZCircuit_depth (m : ℕ) : (poorManGHZCircuit m).depth = 3 := rfl

theorem poorManGHZCircuit_arityAtMost (m : ℕ) : (poorManGHZCircuit m).ArityAtMost 2 := by
  intro L hL g hg
  simp only [poorManGHZCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · simp only [poorManLayer1, List.mem_append, List.mem_map, List.mem_singleton] at hg
    rcases hg with ⟨_, _, rfl⟩ | rfl <;> (dsimp only; omega)
  · simp only [poorManCnotLayer, List.mem_map] at hg
    rcases hg with ⟨_, _, rfl⟩; dsimp only; omega
  · simp only [poorManCnotLayer, List.mem_map] at hg
    rcases hg with ⟨_, _, rfl⟩; dsimp only; omega

/-- Helper: action of a list of pairwise-disjoint `CNOT(ctrl_k → tgt_k)` gates on a basis ket. -/
private theorem eval_cnot_list_ket {n : ℕ} (pairs : List (Fin n × Fin n))
    (hdist : ∀ p ∈ pairs, p.1 ≠ p.2)
    (htgt_nd : (pairs.map Prod.snd).Nodup)
    (hdisj_ct : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 ≠ q.2)
    (x : Fin n → Bool) :
    Cslib.Quantum.Circuit.eval
      (pairs.attach.map fun ⟨⟨a, b⟩, hmem⟩ =>
        ⟨2, Cslib.Quantum.Gate.cnot, pairEmb a b (hdist ⟨a, b⟩ hmem)⟩)
      (Cslib.Quantum.ket x) =
    Cslib.Quantum.ket (fun k =>
      match pairs.find? (fun p => p.2 == k) with
      | some p => xor (x k) (x p.1)
      | none => x k) := by
  induction pairs generalizing x with
  | nil => simp [Cslib.Quantum.Circuit.eval]
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    have hnd_ps : (ps.map Prod.snd).Nodup := (List.nodup_cons.mp htgt_nd).2
    have hb_notin : b ∉ ps.map Prod.snd := (List.nodup_cons.mp htgt_nd).1
    have hab : a ≠ b := hdist (a, b) List.mem_cons_self
    have hps_dist : ∀ q ∈ ps, q.1 ≠ q.2 := fun q hq => hdist q (List.mem_cons_of_mem _ hq)
    have hps_ct : ∀ q ∈ ps, ∀ r ∈ ps, q.1 ≠ r.2 :=
      fun q hq r hr => hdisj_ct q (List.mem_cons_of_mem _ hq) r (List.mem_cons_of_mem _ hr)
    have hhead_tail :
        ((⟨a, b⟩ :: ps).attach.map fun ⟨⟨u, v⟩, hmem⟩ =>
          (⟨2, Cslib.Quantum.Gate.cnot, pairEmb u v (hdist ⟨u, v⟩ hmem)⟩ :
            Cslib.Quantum.PlacedGate n)) =
        [(⟨2, Cslib.Quantum.Gate.cnot, pairEmb a b hab⟩ : Cslib.Quantum.PlacedGate n)] ++
          (ps.attach.map fun ⟨⟨u, v⟩, hmem⟩ =>
            (⟨2, Cslib.Quantum.Gate.cnot, pairEmb u v (hps_dist ⟨u, v⟩ hmem)⟩ :
              Cslib.Quantum.PlacedGate n)) := by
      simp [List.attach_cons]
    rw [hhead_tail, Cslib.Quantum.Circuit.eval_append]
    -- First evaluate the single CNOT gate on ket x
    have hstep1 : Cslib.Quantum.Circuit.eval
        [⟨2, Cslib.Quantum.Gate.cnot, pairEmb a b hab⟩] (Cslib.Quantum.ket x) =
        Cslib.Quantum.ket (Function.update x b (xor (x b) (x a))) := by
      have hsingle : Cslib.Quantum.Circuit.eval
          [⟨2, Cslib.Quantum.Gate.cnot, pairEmb a b hab⟩] (Cslib.Quantum.ket x) =
          (Cslib.Quantum.PlacedGate.mk 2 Cslib.Quantum.Gate.cnot (pairEmb a b hab)).eval
            (Cslib.Quantum.ket x) := by
        simp [Cslib.Quantum.Circuit.eval, Cslib.Quantum.PlacedGate.eval,
          Cslib.Quantum.Circuit.matrix]
      rw [hsingle]
      have hcnot_perm : Cslib.Quantum.Gate.cnot =
          Cslib.Quantum.Gate.ofPerm
            (Function.Involutive.toPerm (fun (f : Fin 2 → Bool) =>
              Function.update f 1 (f 1 ^^ f 0))
              (fun f => by funext i; fin_cases i <;> simp [Function.update])) := rfl
      rw [hcnot_perm, Cslib.Quantum.PlacedGate.eval_ofPerm_ket]
      congr 1
      funext k
      by_cases hka : k = a
      · rw [show k = pairEmb a b hab 0 from hka, Cslib.Quantum.splitEquiv_symm_apply_wire]
        simp only [pairEmb_zero, Function.update, hab, ↓reduceDIte]
        change Function.update (x ∘ pairEmb a b hab) 1
          ((x ∘ pairEmb a b hab) 1 ^^ (x ∘ pairEmb a b hab) 0) 0 = x a
        simp [Function.update]
      · by_cases hkb : k = b
        · rw [show k = pairEmb a b hab 1 from hkb, Cslib.Quantum.splitEquiv_symm_apply_wire]
          simp only [pairEmb_one, Function.update, ↓reduceDIte]
          change Function.update (x ∘ pairEmb a b hab) 1
            ((x ∘ pairEmb a b hab) 1 ^^ (x ∘ pairEmb a b hab) 0) 1 = (x b ^^ x a)
          simp [Function.update]
        · have hnot : ¬ ∃ i : Fin 2, pairEmb a b hab i = k := by
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hka hi.symm
            · exact hkb hi.symm
          rw [Cslib.Quantum.splitEquiv_symm_apply_of_not _ _ _ _ hnot]
          simp only [Function.update, hkb]
          rfl
    rw [hstep1, ih hps_dist hnd_ps hps_ct]
    congr 1
    funext k
    by_cases hkb : k = b
    · subst hkb
      have hfind_ps : ps.find? (fun p => p.2 == k) = none := by
        rw [List.find?_eq_none]
        intro q hq
        simp only [beq_iff_eq]
        intro hqb
        exact hb_notin (List.mem_map.mpr ⟨q, hq, hqb⟩)
      simp [hfind_ps, Function.update]
    · have hbeq : (b == k) = false := beq_false_of_ne (Ne.symm hkb)
      simp only [List.find?_cons, hbeq]
      cases hfind : ps.find? (fun p => p.2 == k) with
      | none => simp [Function.update, hkb]
      | some q =>
        have hq_mem : q ∈ ps := List.mem_of_find?_eq_some hfind
        have hq1_ne_b : q.1 ≠ b :=
          hdisj_ct q (List.mem_cons_of_mem _ hq_mem) (a, b) List.mem_cons_self
        simp [Function.update, hkb, hq1_ne_b]

/-- Exact action of `poorManLayer1` on `|0^{2m+1}⟩`: uniform superposition over `(y, r)` with
edge bits equal to vertex bits `d = y`. -/
theorem eval_poorManLayer1_zero (m : ℕ) :
    Cslib.Quantum.Circuit.eval (poorManLayer1 m) (Cslib.Quantum.ket (fun _ => false)) =
      WithLp.toLp 2 fun z =>
        let p := poorManEquiv m z
        if p.1 = p.2.1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m + 1) else 0 := by
  -- Use `eval_append` to split the Bell pairs and the root Hadamard
  rw [poorManLayer1, Cslib.Quantum.Circuit.eval_append]
  -- Evaluate the list of Bell pairs on |0^{2m+1}⟩
  have hbell : (Cslib.Quantum.Circuit.eval
      ((List.finRange m).map fun i =>
        ⟨2, bellPrepGate, pairEmb (⟨m + i.1, by omega⟩ : Fin (2 * m + 1)) ⟨i.1, by omega⟩
          (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)⟩)
      (Cslib.Quantum.ket (fun _ => false))) =
      WithLp.toLp 2 fun z =>
        let p := poorManEquiv m z
        if p.1 = p.2.1 ∧ p.2.2 = false then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m else 0 := by
    have hflat : ((List.finRange m).map fun i =>
          (⟨2, bellPrepGate, pairEmb (⟨m + i.1, by omega⟩ : Fin (2 * m + 1)) ⟨i.1, by omega⟩
            (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)⟩ :
              Cslib.Quantum.PlacedGate (2 * m + 1))) =
        ((List.finRange m).map fun i =>
          pairEmb (⟨m + i.1, by omega⟩ : Fin (2 * m + 1)) ⟨i.1, by omega⟩
            (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)).flatMap
          (Cslib.Quantum.Circuit.mapWires ·
            [⟨2, bellPrepGate, Function.Embedding.refl _⟩]) := by
      simp only [List.flatMap_map, Cslib.Quantum.Circuit.mapWires,
        Cslib.Quantum.PlacedGate.mapWires, List.map_cons, List.map_nil,
        Function.Embedding.refl_trans]
      induction List.finRange m with
      | nil => rfl
      | cons a l ih => simp [ih]
    have hpair : (((List.finRange m).map fun i =>
          pairEmb (⟨m + i.1, by omega⟩ : Fin (2 * m + 1)) ⟨i.1, by omega⟩
            (by intro h; have := congrArg Fin.val h; dsimp only at this; omega))).Pairwise
        (fun A B => ∀ a b, A a ≠ B b) := by
      rw [List.pairwise_map]
      refine (List.nodup_finRange m).imp_of_mem fun {i j} _ _ hij => ?_
      intro a b hab
      have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      fin_cases a <;> fin_cases b
      · have hval : m + i.1 = m + j.1 := congrArg Fin.val hab; omega
      · have hval : m + i.1 = j.1 := congrArg Fin.val hab; omega
      · have hval : i.1 = m + j.1 := congrArg Fin.val hab; omega
      · have hval : i.1 = j.1 := congrArg (Fin.val (n := 2 * m + 1)) hab; omega
    ext z
    simp only [Cslib.Quantum.Circuit.eval, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
      dotProduct, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [hflat, Cslib.Quantum.Circuit.matrix_flatMap_mapWires _ _ hpair]
    have hroot : (∀ j : Fin (2 * m + 1),
        (∀ A ∈ (List.finRange m).map (fun i =>
            pairEmb (⟨m + i.1, by omega⟩ : Fin (2 * m + 1)) ⟨i.1, by omega⟩
              (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)),
            ∀ a : Fin 2, A a ≠ j) → z j = false) ↔ (poorManEquiv m z).2.2 = false := by
      constructor
      · intro h
        apply h ⟨2 * m, by omega⟩
        intro A hA a ha
        rw [List.mem_map] at hA
        rcases hA with ⟨i, _, rfl⟩
        have hval := congrArg Fin.val ha
        simp only [pairEmb_apply] at hval
        split_ifs at hval <;> (dsimp only at hval; omega)
      · intro hr j hj
        by_cases h1 : j.1 < m
        · exfalso
          refine hj (pairEmb (⟨m + j.1, by omega⟩ : Fin (2 * m + 1)) ⟨j.1, by omega⟩ _)
            (List.mem_map.mpr ⟨⟨j.1, h1⟩, List.mem_finRange _, rfl⟩) 1 ?_
          apply Fin.ext; rfl
        · by_cases h2 : j.1 < 2 * m
          · exfalso
            refine hj (pairEmb (⟨m + (j.1 - m), by omega⟩ : Fin (2 * m + 1)) ⟨j.1 - m, by omega⟩ _)
              (List.mem_map.mpr ⟨⟨j.1 - m, by omega⟩, List.mem_finRange _, rfl⟩) 0 ?_
            apply Fin.ext; simp only [pairEmb_zero]; omega
          · have hjeq : j = ⟨2 * m, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hjeq]; exact hr
    simp only [hroot, List.map_map]
    by_cases hr : (poorManEquiv m z).2.2 = false
    · simp only [hr, ↓reduceIte, and_true]
      have hne_pair : ∀ i : Fin m, (⟨m + i.1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨i.1, by omega⟩ :=
        fun i h => by have := congrArg Fin.val h; dsimp only at this; omega
      have hterm : ∀ i : Fin m,
          (Cslib.Quantum.Circuit.matrix [⟨2, bellPrepGate, Function.Embedding.refl _⟩] :
              Matrix _ _ ℂ)
            (z ∘ pairEmb (⟨m + i.1, by omega⟩ : Fin (2 * m + 1)) ⟨i.1, by omega⟩ (hne_pair i))
            ((fun _ => false) ∘
              pairEmb (⟨m + i.1, by omega⟩ : Fin (2 * m + 1)) ⟨i.1, by omega⟩ (hne_pair i)) =
          if (poorManEquiv m z).1 i = (poorManEquiv m z).2.1 i then
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          else 0 := by
        intro i
        have hmat : (Cslib.Quantum.Circuit.matrix
            [⟨2, bellPrepGate, Function.Embedding.refl _⟩] : Matrix _ _ ℂ) =
            (bellPrepGate.1 : Matrix _ _ ℂ) := by
          ext y x
          simp [Cslib.Quantum.Circuit.matrix, Cslib.Quantum.PlacedGate.matrix_apply]
          rfl
        rw [hmat]
        have h0 : ((fun _ : Fin (2 * m + 1) => false) ∘
            pairEmb (⟨m + i.1, by omega⟩ : Fin (2 * m + 1)) ⟨i.1, by omega⟩ (hne_pair i)) =
            fun _ => false := rfl
        rw [h0, bellPrepGate_apply_zero]
        simp only [Function.comp_apply, pairEmb_zero, pairEmb_one, eq_comm]
        rfl
      have hprod_eq : ((List.finRange m).map fun i =>
            (Cslib.Quantum.Circuit.matrix [⟨2, bellPrepGate, Function.Embedding.refl _⟩] :
                Matrix _ _ ℂ)
              (z ∘ pairEmb (⟨m + i.1, by omega⟩ : Fin (2 * m + 1)) ⟨i.1, by omega⟩ (hne_pair i))
              ((fun _ => false) ∘
                pairEmb (⟨m + i.1, by omega⟩ : Fin (2 * m + 1)) ⟨i.1, by omega⟩
                  (hne_pair i))).prod =
          ∏ i : Fin m,
            if (poorManEquiv m z).1 i = (poorManEquiv m z).2.1 i then
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
            else 0 := by
        rw [← Fin.prod_univ_def]
        exact congrArg List.prod (List.map_congr_left fun i _ => hterm i)
      trans ∏ i : Fin m,
          if (poorManEquiv m z).1 i = (poorManEquiv m z).2.1 i then
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
          else 0
      · exact hprod_eq
      by_cases hdy : (poorManEquiv m z).1 = (poorManEquiv m z).2.1
      · simp only [hdy, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      · simp only [hdy, ↓reduceIte]
        have hex : ∃ i : Fin m, (poorManEquiv m z).1 i ≠ (poorManEquiv m z).2.1 i := by
          by_contra hall; push Not at hall; exact hdy (funext hall)
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    · simp [hr]
  rw [hbell]
  -- Now apply H on root wire 2m
  ext z
  simp only [Cslib.Quantum.Circuit.eval, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
    dotProduct, Cslib.Quantum.Circuit.matrix, one_mul, Cslib.Quantum.PlacedGate.matrix_apply]
  set z0 : Fin (2 * m + 1) → Bool := Function.update z ⟨2 * m, by omega⟩ false
  rw [Finset.sum_eq_single z0]
  · have hagree : ∀ j : Fin (2 * m + 1),
        (¬ ∃ i : Fin 1, wireEmb ⟨2 * m, by omega⟩ i = j) → z j = z0 j := by
      intro j hj
      have hjne : j ≠ ⟨2 * m, by omega⟩ := fun h => hj ⟨0, h.symm⟩
      simp [z0, hjne]
    have hpz0 : poorManEquiv m z0 = ((poorManEquiv m z).1, (poorManEquiv m z).2.1, false) := by
      ext i
      · simp [poorManEquiv, z0,
          show (⟨i.1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * m, by omega⟩ by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega]
      · simp [poorManEquiv, z0,
          show (⟨m + i.1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * m, by omega⟩ by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega]
      · simp [poorManEquiv, z0]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hagree)]
    have hHval : (Cslib.Quantum.Gate.hadamard.1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (z ∘ wireEmb ⟨2 * m, by omega⟩) (z0 ∘ wireEmb ⟨2 * m, by omega⟩) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      simp [Cslib.Quantum.Gate.hadamard_apply, wireEmb_apply, z0]
    rw [hHval, hpz0]
    dsimp only
    simp only [and_true]
    split_ifs <;> simp [pow_succ']
  · intro w _ hw
    by_cases hagree : ∀ j : Fin (2 * m + 1),
        (¬ ∃ i : Fin 1, wireEmb ⟨2 * m, by omega⟩ i = j) → z j = w j
    · have hwroot : w ⟨2 * m, by omega⟩ = true := by
        cases h : w ⟨2 * m, by omega⟩
        · exfalso; apply hw
          funext j
          by_cases hj : j = ⟨2 * m, by omega⟩
          · subst hj; simp [z0, h]
          · have h1 := hagree j (by rintro ⟨_, h'⟩; exact hj h'.symm)
            simp [z0, hj, h1]
        · rfl
      have hr : (poorManEquiv m w).2.2 = true := hwroot
      simp [hr]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hagree), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Theorem 7.3 (`thm:Binary_Tree_Poor_Man_Construction`):
`poorManGHZCircuit m` has depth 3, max gate arity ≤ 2, and prepares `|G_m⟩` exactly from
`|0^{2m+1}⟩`. -/
theorem thm_Binary_Tree_Poor_Man_Construction (m : ℕ) :
    (poorManGHZCircuit m).depth = 3 ∧
    (poorManGHZCircuit m).ArityAtMost 2 ∧
    (poorManGHZCircuit m).eval (Cslib.Quantum.ket (fun _ => false)) = poorManGHZState m := by
  refine ⟨poorManGHZCircuit_depth m, poorManGHZCircuit_arityAtMost m, ?_⟩
  simp only [LayeredQuantumCircuit.eval_eq, LayeredQuantumCircuit.toCircuit_eq, poorManGHZCircuit,
    List.flatten_cons, List.flatten_nil, List.append_nil, Cslib.Quantum.Circuit.eval_append,
    eval_poorManLayer1_zero]
  -- Express the post-Layer-1 state as a linear combination of basis kets
  have hL1_ket : (WithLp.toLp 2 fun z : Fin (2 * m + 1) → Bool =>
        let p := poorManEquiv m z
        if p.1 = p.2.1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m + 1) else 0) =
      ∑ y : Fin m → Bool, ∑ r : Bool,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m + 1)) •
          Cslib.Quantum.ket ((poorManEquiv m).symm (y, y, r)) := by
    ext z
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Cslib.Quantum.ket_apply]
    rcases hpm : poorManEquiv m z with ⟨d, y0, r0⟩
    have hz : z = (poorManEquiv m).symm (d, y0, r0) := by
      rw [← hpm, Equiv.symm_apply_apply]
    conv_rhs => rw [hz]
    have heq_iff : ∀ (y : Fin m → Bool) (r : Bool),
        ((poorManEquiv m).symm (d, y0, r0) = (poorManEquiv m).symm (y, y, r)) ↔
          (d = y ∧ y0 = y ∧ r0 = r) := by
      intro y r
      rw [(poorManEquiv m).symm.injective.eq_iff, Prod.mk.injEq, Prod.mk.injEq]
    simp_rw [heq_iff]
    by_cases hdy : d = y0
    · subst hdy
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single d]
      · rw [Finset.sum_eq_single r0]
        · simp
        · intro r _ hr; simp [hr.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy
        refine Finset.sum_eq_zero fun r _ => ?_
        simp [hy.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hdy, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun r _ => ?_
      by_cases hdy' : d = y
      · subst hdy'; simp [Ne.symm hdy]
      · simp [hdy']
  rw [hL1_ket, map_sum, map_sum]
  -- Compute action of Layer 2 followed by Layer 3 on any basis ket `(d, y, r)`
  have hcnot_layer : ∀ (rem : ℕ) (x : Fin (2 * m + 1) → Bool),
      Cslib.Quantum.Circuit.eval (poorManCnotLayer m rem) (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (fun k =>
        if h : k.1 < m ∧ k.1 % 2 = rem then
          xor (x k) (x (parentWire m ⟨k.1, h.1⟩))
        else x k) := by
    intro rem x
    let idxs := (List.finRange m).filter (fun i => i.1 % 2 == rem)
    let pairs : List (Fin (2 * m + 1) × Fin (2 * m + 1)) :=
      idxs.map fun i => (parentWire m i, ⟨i.1, by omega⟩)
    have hdist : ∀ p ∈ pairs, p.1 ≠ p.2 := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      exact parentWire_ne_edge m i
    have htgt_nd : (pairs.map Prod.snd).Nodup := by
      rw [List.map_map]
      refine ((List.nodup_finRange m).filter _).map ?_
      intro a b hab
      dsimp only [Function.comp_apply] at hab
      exact Fin.ext (congrArg (Fin.val (n := 2 * m + 1)) hab)
    have hdisj_ct : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 ≠ q.2 := by
      intro p hp q hq heq
      rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      rcases List.mem_map.mp hq with ⟨j, _, rfl⟩
      have h1 := parentWire_ge_m m i
      have h2 := congrArg Fin.val heq
      dsimp only at h2
      omega
    have hcirc : poorManCnotLayer m rem =
        pairs.attach.map fun ⟨⟨a, b⟩, hmem⟩ =>
          ⟨2, Cslib.Quantum.Gate.cnot, pairEmb a b (hdist ⟨a, b⟩ hmem)⟩ := by
      refine List.ext_getElem (by simp [poorManCnotLayer, pairs, idxs]) fun i h1 h2 => ?_
      simp [poorManCnotLayer, pairs, idxs]
    rw [hcirc, eval_cnot_list_ket pairs hdist htgt_nd hdisj_ct x]
    congr 1
    funext k
    by_cases hk : k.1 < m ∧ k.1 % 2 = rem
    · have hk_mem : (parentWire m ⟨k.1, hk.1⟩, k) ∈ pairs :=
        List.mem_map.mpr ⟨⟨k.1, hk.1⟩,
          List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hk.2]⟩, by ext <;> rfl⟩
      have hfind : pairs.find? (fun p => p.2 == k) = some (parentWire m ⟨k.1, hk.1⟩, k) := by
        cases hf : pairs.find? (fun p => p.2 == k) with
        | none =>
          have := (List.find?_eq_none.mp hf) _ hk_mem
          simp at this
        | some q =>
          have hq_mem := List.mem_of_find?_eq_some hf
          have hq_eq : q.2 = k := by simpa using List.find?_some hf
          rcases List.mem_map.mp hq_mem with ⟨i, _, rfl⟩
          have hi : i = ⟨k.1, hk.1⟩ := Fin.ext (by simpa using congrArg Fin.val hq_eq)
          subst hi; rfl
      simp [hk, hfind]
    · have hfind : pairs.find? (fun p => p.2 == k) = none := by
        rw [List.find?_eq_none]
        intro q hq
        rcases List.mem_map.mp hq with ⟨i, hi, rfl⟩
        simp only [beq_iff_eq]
        intro heq
        have hi_mod : i.1 % 2 = rem := by simpa using (List.mem_filter.mp hi).2
        have hkv : i.1 = k.1 := congrArg Fin.val heq
        exact hk ⟨hkv ▸ i.2, hkv ▸ hi_mod⟩
      simp [hk, hfind]
  -- Evaluate on each ket `(y, y, r)`
  have hterm : ∀ (y : Fin m → Bool) (r : Bool),
      Cslib.Quantum.Circuit.eval (poorManCnotLayer m 1)
        (Cslib.Quantum.Circuit.eval (poorManCnotLayer m 0)
          (Cslib.Quantum.ket ((poorManEquiv m).symm (y, y, r)))) =
      Cslib.Quantum.ket ((poorManEquiv m).symm
        (treePathParityInv (fun i => xor r (y i)), y, r)) := by
    intro y r
    rw [hcnot_layer 0, hcnot_layer 1]
    congr 1
    funext ⟨k, hk⟩
    dsimp only
    by_cases h1 : k < m
    · have hpar_ge : ∀ i : Fin m, ¬ (parentWire m i).1 < m := fun i => by
        have := parentWire_ge_m m i; omega
      have hpar_val : ∀ i : Fin m,
          (poorManEquiv m).symm (y, y, r) (parentWire m i) =
          if h : i.1 = 0 ∨ i.1 = 1 then r else y ⟨(i.1 - 2) / 2, by omega⟩ := by
        intro i
        unfold parentWire
        split_ifs with h01
        · simp [poorManEquiv, show ¬ 2 * m < m by omega]
        · simp [poorManEquiv, show ¬ m + (i.1 - 2) / 2 < m by omega,
            show m + (i.1 - 2) / 2 < 2 * m by omega]
      have hself_val : (poorManEquiv m).symm (y, y, r) ⟨k, hk⟩ = y ⟨k, h1⟩ := by
        simp [poorManEquiv, h1]
      have hrhs : (poorManEquiv m).symm (treePathParityInv (fun i => xor r (y i)), y, r) ⟨k, hk⟩ =
          xor (y ⟨k, h1⟩) (if h : k = 0 ∨ k = 1 then r else y ⟨(k - 2) / 2, by omega⟩) := by
        simp only [poorManEquiv, Equiv.coe_fn_symm_mk, h1, ↓reduceDIte, treePathParityInv_eq]
        split_ifs with h01
        · simp [Bool.xor_comm]
        · cases r <;> cases y ⟨k, h1⟩ <;> cases y ⟨(k - 2) / 2, by omega⟩ <;> rfl
      rw [hrhs]
      by_cases hmod : k % 2 = 1
      · have hc1 : k < m ∧ k % 2 = 1 := ⟨h1, hmod⟩
        have hnp : ¬ ((parentWire m ⟨k, h1⟩).1 < m ∧ (parentWire m ⟨k, h1⟩).1 % 2 = 0) :=
          fun h => hpar_ge ⟨k, h1⟩ h.1
        simp [hc1, hnp, hself_val, hpar_val ⟨k, h1⟩]
      · have hc0 : k < m ∧ k % 2 = 0 := ⟨h1, by omega⟩
        simp [hc0, hself_val, hpar_val ⟨k, h1⟩]
    · simp [h1, poorManEquiv]
  simp_rw [map_sum, map_smul, hterm]
  -- Match the resulting sum against `poorManGHZState m`
  ext z
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Cslib.Quantum.ket_apply]
  rcases hpm : poorManEquiv m z with ⟨d, y0, r0⟩
  have hz : z = (poorManEquiv m).symm (d, y0, r0) := by
    rw [← hpm, Equiv.symm_apply_apply]
  rw [hz, poorManGHZState_apply]
  have heq_iff : ∀ (y : Fin m → Bool) (r : Bool),
      ((poorManEquiv m).symm (d, y0, r0) =
          (poorManEquiv m).symm (treePathParityInv (fun i => xor r (y i)), y, r)) ↔
        (d = treePathParityInv (fun i => xor r (y i)) ∧ y0 = y ∧ r0 = r) := by
    intro y r
    rw [(poorManEquiv m).symm.injective.eq_iff, Prod.mk.injEq, Prod.mk.injEq]
  simp_rw [heq_iff]
  have hbij : d = treePathParityInv (fun i => xor r0 (y0 i)) ↔
      y0 = fun i => xor r0 (treePathParity d i) := by
    constructor
    · intro h
      have h1 := congrArg treePathParity h
      rw [treePathParity_treePathParityInv] at h1
      funext i
      have hi : treePathParity d i = xor r0 (y0 i) := congrFun h1 i
      rw [hi]
      cases r0 <;> cases y0 i <;> rfl
    · intro h
      have h1 : (fun i => xor r0 (y0 i)) = treePathParity d := by
        funext i; rw [h]; dsimp only; cases r0 <;> cases treePathParity d i <;> rfl
      rw [h1, treePathParityInv_treePathParity]
  by_cases hy0 : y0 = fun i => xor r0 (treePathParity d i)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hy0)]
    rw [Finset.sum_eq_single y0]
    · rw [Finset.sum_eq_single r0]
      · simp only [hbij.mpr hy0, and_self, ↓reduceIte, mul_one]
      · intro r _ hr; simp [hr.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hy
      exact Finset.sum_eq_zero fun r _ => by
        have hne : ¬ (d = treePathParityInv (fun i => xor r (y i)) ∧ y0 = y ∧ r0 = r) :=
          fun h => hy h.2.1.symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hy0)]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun r _ => ?_
    by_cases h1 : y0 = y ∧ r0 = r
    · rcases h1 with ⟨rfl, rfl⟩
      have hd : d ≠ treePathParityInv (fun i => xor r0 (y0 i)) := fun h => hy0 (hbij.mp h)
      simp [hd]
    · have : ¬ (d = treePathParityInv (fun i => xor r (y i)) ∧ y0 = y ∧ r0 = r) :=
        fun h => h1 ⟨h.2.1, h.2.2⟩
      simp [this]

/-! ### Hadamard layer on vertex+root qubits and Theorem 7.5 (ideal sampling) -/

/-- Hadamard layer acting on the `m + 1` vertex+root qubits `{m, ..., 2m}` of `|G_m⟩`
(leaving the `m` edge qubits `{0, ..., m - 1}` untouched). -/
@[expose] noncomputable def poorManHLayer (m : ℕ) : List (Cslib.Quantum.PlacedGate (2 * m + 1)) :=
  (List.finRange (m + 1)).map fun j =>
    ⟨1, Cslib.Quantum.Gate.hadamard, wireEmb ⟨m + j.1, by omega⟩⟩

theorem isValidLayer_poorManHLayer (m : ℕ) :
    (poorManHLayer m).Pairwise (fun g₁ g₂ => ∀ i j, g₁.wires i ≠ g₂.wires j) := by
  rw [poorManHLayer, List.pairwise_map]
  refine (List.nodup_finRange (m + 1)).imp_of_mem fun {i j} _ _ hij => ?_
  intro a b hab
  have hval : m + i.1 = m + j.1 := congrArg Fin.val hab
  exact hij (Fin.ext (by omega))

/-- Exact matrix entries of `poorManHLayer m`. -/
theorem poorManHLayer_matrix_apply (m : ℕ) (y x : Fin (2 * m + 1) → Bool) :
    (Cslib.Quantum.Circuit.matrix (poorManHLayer m) : Matrix _ _ ℂ) y x =
      if (poorManEquiv m y).1 = (poorManEquiv m x).1 then
        ∏ j : Fin (m + 1),
          (if y ⟨m + j.1, by omega⟩ && x ⟨m + j.1, by omega⟩ then (-1 : ℂ) else 1) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0 := by
  have hflat : poorManHLayer m =
      ((List.finRange (m + 1)).map fun j => wireEmb (⟨m + j.1, by omega⟩ : Fin (2 * m + 1))).flatMap
        (Cslib.Quantum.Circuit.mapWires ·
          [⟨1, Cslib.Quantum.Gate.hadamard, Function.Embedding.refl _⟩]) := by
    simp only [poorManHLayer, List.flatMap_map, Cslib.Quantum.Circuit.mapWires,
      Cslib.Quantum.PlacedGate.mapWires, List.map_cons, List.map_nil,
      Function.Embedding.refl_trans]
    induction List.finRange (m + 1) with
    | nil => rfl
    | cons a l ih => simp [ih]
  have hpair : (((List.finRange (m + 1)).map fun j =>
        wireEmb (⟨m + j.1, by omega⟩ : Fin (2 * m + 1)))).Pairwise
      (fun A B => ∀ a b, A a ≠ B b) := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange (m + 1)).imp_of_mem fun {i j} _ _ hij => ?_
    intro a b hab
    have hval : m + i.1 = m + j.1 := congrArg Fin.val hab
    exact hij (Fin.ext (by omega))
  rw [hflat, Cslib.Quantum.Circuit.matrix_flatMap_mapWires _ _ hpair]
  have hcond : (∀ k : Fin (2 * m + 1),
      (∀ A ∈ (List.finRange (m + 1)).map
          (fun j => wireEmb (⟨m + j.1, by omega⟩ : Fin (2 * m + 1))),
          ∀ a : Fin 1, A a ≠ k) → y k = x k) ↔
      (poorManEquiv m y).1 = (poorManEquiv m x).1 := by
    constructor
    · intro h; funext i
      apply h ⟨i.1, by omega⟩
      intro A hA a ha
      rcases List.mem_map.mp hA with ⟨j, _, rfl⟩
      have hval : m + j.1 = i.1 := congrArg Fin.val ha
      omega
    · intro h k hk
      by_cases hkm : k.1 < m
      · exact congrFun h ⟨k.1, hkm⟩
      · exfalso
        refine hk (wireEmb (⟨m + (k.1 - m), by omega⟩ : Fin (2 * m + 1)))
          (List.mem_map.mpr ⟨⟨k.1 - m, by omega⟩, List.mem_finRange _, rfl⟩) 0 ?_
        apply Fin.ext; simp only [wireEmb_apply]; omega
  by_cases h1 : ∀ k : Fin (2 * m + 1),
      (∀ A ∈ (List.finRange (m + 1)).map
          (fun j => wireEmb (⟨m + j.1, by omega⟩ : Fin (2 * m + 1))),
          ∀ a : Fin 1, A a ≠ k) → y k = x k
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
      ite_eq_left_of_eq_true _ _ (eq_true (hcond.mp h1))]
    rw [← Fin.prod_ofFn, List.ofFn_eq_map, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp [Cslib.Quantum.Circuit.matrix, Cslib.Quantum.PlacedGate.matrix_apply,
      Cslib.Quantum.Gate.hadamard_apply, wireEmb_apply]
    rfl
  · have h2 : (poorManEquiv m y).1 ≠ (poorManEquiv m x).1 := fun h => h1 (hcond.mpr h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]

/-- Exact amplitudes after applying `poorManHLayer m` to `|G_m⟩`:
`2^{-m} (-1)^{⟨x, h(d)⟩} 1_{b = parity(x)}`. -/
theorem eval_poorManHLayer_poorManGHZState (m : ℕ) (d x : Fin m → Bool) (b : Bool) :
    (Cslib.Quantum.Circuit.eval (poorManHLayer m) (poorManGHZState m)).ofLp
        ((poorManEquiv m).symm (d, x, b)) =
      if b = parity x then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 * m) *
          ∏ i : Fin m, if x i && treePathParity d i then (-1 : ℂ) else 1
      else 0 := by
  simp only [Cslib.Quantum.Circuit.eval, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
    dotProduct]
  rw [← Equiv.sum_comp (poorManEquiv m).symm]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single d]
  · simp_rw [poorManGHZState_apply]
    rw [Finset.sum_comm]
    have hforr : ∀ r : Bool,
        ∑ y : Fin m → Bool,
          (Cslib.Quantum.Circuit.matrix (poorManHLayer m) : Matrix _ _ ℂ)
            ((poorManEquiv m).symm (d, x, b)) ((poorManEquiv m).symm (d, y, r)) *
          (if y = fun i => xor r (treePathParity d i) then
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m + 1) else 0) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 * m + 2) *
          (if b && r then (-1 : ℂ) else 1) *
          (if r then (if parity x then (-1 : ℂ) else 1) else 1) *
          ∏ i : Fin m, if x i && treePathParity d i then (-1 : ℂ) else 1 := by
      intro r
      rw [Finset.sum_eq_single (fun i => xor r (treePathParity d i))]
      · simp only [↓reduceIte, poorManHLayer_matrix_apply, Equiv.apply_symm_apply,
          Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
        have hlast : (if (poorManEquiv m).symm (d, x, b) ⟨m + m, by omega⟩ &&
            (poorManEquiv m).symm (d, fun i => xor r (treePathParity d i), r) ⟨m + m, by omega⟩
            then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
            (if b && r then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
          simp [poorManEquiv, show ¬ m + m < m by omega, show ¬ m + m < 2 * m by omega]
        have hbody : ∀ i : Fin m,
            (if (poorManEquiv m).symm (d, x, b) ⟨m + i.1, by omega⟩ &&
              (poorManEquiv m).symm (d, fun j => xor r (treePathParity d j), r) ⟨m + i.1, by omega⟩
              then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              ((if x i && r then (-1 : ℂ) else 1) *
                (if x i && treePathParity d i then (-1 : ℂ) else 1)) := by
          intro i
          simp only [poorManEquiv, Equiv.coe_fn_symm_mk, show ¬ m + i.1 < m by omega,
            show m + i.1 < 2 * m by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
          cases x i <;> cases r <;> cases treePathParity d i <;> simp
        simp_rw [hlast, hbody, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        have hpar_prod : (∏ i : Fin m, if x i && r then (-1 : ℂ) else 1) =
            if r then (if parity x then (-1 : ℂ) else 1) else 1 := by
          cases r
          · simp
          · simp only [Bool.and_true, ↓reduceIte]
            have h1 : (∏ i : Fin m, if x i then (-1 : ℂ) else 1) =
                (-1 : ℂ) ^ hammingWeight x := by
              simp only [hammingWeight_eq]
              rw [← Finset.prod_pow_eq_pow_sum]
              refine Finset.prod_congr rfl fun i _ => by cases x i <;> simp
            rw [h1]
            simp only [parity_eq, intParity_eq]
            rcases Int.emod_two_eq_zero_or_one (hammingWeight x : ℤ) with h0 | h1'
            · have hev : Even (hammingWeight x) := by
                rw [even_iff_two_dvd]; exact_mod_cast Int.dvd_iff_emod_eq_zero.mpr h0
              simp [h0, hev.neg_one_pow]
            · have hodd : Odd (hammingWeight x) := by rw [Nat.odd_iff]; omega
              simp [h1', hodd.neg_one_pow]
        rw [hpar_prod]
        have hpow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m + 1) =
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 * m + 2) := by
          rw [show 2 * m + 2 = m + 1 + (m + 1) by omega, pow_add, pow_succ]; ring
        linear_combination (if b && r then (-1 : ℂ) else 1) *
          (if r then (if parity x then (-1 : ℂ) else 1) else 1) *
          (∏ i : Fin m, if x i && treePathParity d i then (-1 : ℂ) else 1) * hpow
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hforr, Fintype.sum_bool]
    have hsqrt2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 * m + 2) * 2 =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 * m) := by
      rw [pow_add, mul_assoc]
      have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 * 2 = 1 := by
        rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hsq, mul_one]
    cases b <;> cases parity x <;>
      simp only [Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    · linear_combination (∏ i : Fin m, if x i && treePathParity d i then (-1 : ℂ) else 1) * hsqrt2
    · ring
    · ring
    · linear_combination (∏ i : Fin m, if x i && treePathParity d i then (-1 : ℂ) else 1) * hsqrt2
  · intro d' _ hd'
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun r _ => ?_
    simp [poorManHLayer_matrix_apply, hd'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Single-qubit sign-conjugation identity (`eq:NUrot_X_commute`):
`∑_z (exp(i α X))_{x, z} (-1)^{s z} (exp(i β X))_{b, z ⊕ c} =
  (-1)^{s x} (exp(i (β + (-1)^s α) X))_{b, x ⊕ c}`. -/
private theorem sum_expPauliX_sign_mul (α β : ℝ) (s x b c : Bool) :
    ∑ z : Bool, expPauliX α x z * (if z && s then (-1 : ℂ) else 1) *
        expPauliX β b (xor z c) =
      (if x && s then (-1 : ℂ) else 1) *
        expPauliX (β + if s then -α else α) b (xor x c) := by
  have hstep : ∀ z : Bool,
      expPauliX α x z * (if z && s then (-1 : ℂ) else 1) =
        (if x && s then (-1 : ℂ) else 1) * expPauliX (if s then -α else α) x z := by
    intro z
    cases s <;> cases x <;> cases z <;> simp [expPauliX_apply]
  simp_rw [hstep, mul_assoc, ← Finset.mul_sum]
  congr 1
  have hcomm : ∀ z : Bool,
      expPauliX (if s then -α else α) x z * expPauliX β b (xor z c) =
        expPauliX β b (xor z c) * expPauliX (if s then -α else α) (xor z c) (xor x c) := by
    intro z
    have heq : (x = z) ↔ (xor z c = xor x c) := by
      cases x <;> cases z <;> cases c <;> decide
    simp only [expPauliX_apply, heq]; ring
  simp_rw [hcomm]
  let eqv : Bool ≃ Bool :=
    ⟨fun u => xor u c, fun u => xor u c,
      fun u => by cases u <;> cases c <;> decide,
      fun u => by cases u <;> cases c <;> decide⟩
  have hsum := Equiv.sum_comp eqv (fun u =>
    expPauliX β b u * expPauliX (if s then -α else α) u (xor x c))
  have hmul := congrFun (congrFun (expPauliX_add β (if s then -α else α)) b) (xor x c)
  rw [Matrix.mul_apply] at hmul
  exact hsum.trans hmul

/-- Wire-by-wire signed rotation fold on `Fin k → Bool`:
summing `∏_i expPauliX (α i) (x i) (z i) * (-1)^{⟨z, s⟩} * expPauliX β b (parity z)` over `z`
yields `(-1)^{⟨x, s⟩} * expPauliX (β + ∑_i (-1)^{s_i} α_i) b (parity x)`. -/
theorem sum_prod_expPauliX_sign {k : ℕ} (α : Fin k → ℝ) (s x : Fin k → Bool)
    (β : ℝ) (b : Bool) :
    ∑ z : Fin k → Bool,
        (∏ i : Fin k, expPauliX (α i) (x i) (z i) * (if z i && s i then (-1 : ℂ) else 1)) *
          expPauliX β b (parity z) =
      (∏ i : Fin k, if x i && s i then (-1 : ℂ) else 1) *
        expPauliX (β + ∑ i : Fin k, if s i then -(α i) else α i) b (parity x) := by
  induction k generalizing β b with
  | zero =>
    simp [parity_eq, hammingWeight_eq, intParity_eq, Unique.eq_default x]
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp, Fintype.sum_prod_type_right]
    simp only [Fin.consEquiv_apply]
    have hpar_cons : ∀ (z0 : Bool) (zr : Fin k → Bool),
        parity (Fin.cons z0 zr) = xor z0 (parity zr) := by
      intro z0 zr
      simp only [parity_eq, hammingWeight_eq]
      rw [Fin.sum_univ_succ, Nat.cast_add, intParity_add]
      congr 1
      cases z0 <;> simp [intParity_eq]
    have hinner : ∀ zr : Fin k → Bool,
        ∑ z0 : Bool,
          (∏ i : Fin (k + 1), expPauliX (α i) (x i) (Fin.cons (α := fun _ => Bool) z0 zr i) *
            (if Fin.cons (α := fun _ => Bool) z0 zr i && s i then (-1 : ℂ) else 1)) *
            expPauliX β b (parity (Fin.cons z0 zr)) =
        (if x 0 && s 0 then (-1 : ℂ) else 1) *
          ((∏ i : Fin k, expPauliX (α i.succ) (x i.succ) (zr i) *
            (if zr i && s i.succ then (-1 : ℂ) else 1)) *
            expPauliX (β + if s 0 then -(α 0) else α 0) b (xor (x 0) (parity zr))) := by
      intro zr
      have hterm : ∀ z0 : Bool,
          (∏ i : Fin (k + 1), expPauliX (α i) (x i) (Fin.cons (α := fun _ => Bool) z0 zr i) *
            (if Fin.cons (α := fun _ => Bool) z0 zr i && s i then (-1 : ℂ) else 1)) *
            expPauliX β b (parity (Fin.cons z0 zr)) =
          (∏ i : Fin k, expPauliX (α i.succ) (x i.succ) (zr i) *
            (if zr i && s i.succ then (-1 : ℂ) else 1)) *
          (expPauliX (α 0) (x 0) z0 * (if z0 && s 0 then (-1 : ℂ) else 1) *
            expPauliX β b (xor z0 (parity zr))) := by
        intro z0
        rw [Fin.prod_univ_succ, hpar_cons]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
      simp_rw [hterm, ← Finset.mul_sum, sum_expPauliX_sign_mul]
      ring
    trans ∑ zr : Fin k → Bool,
        (if x 0 && s 0 then (-1 : ℂ) else 1) *
          ((∏ i : Fin k, expPauliX (α i.succ) (x i.succ) (zr i) *
            (if zr i && s i.succ then (-1 : ℂ) else 1)) *
            expPauliX (β + if s 0 then -(α 0) else α 0) b (xor (x 0) (parity zr)))
    · exact Finset.sum_congr rfl fun zr _ => hinner zr
    rw [← Finset.mul_sum]
    have hflip : ∀ zr : Fin k → Bool,
        expPauliX (β + if s 0 then -(α 0) else α 0) b (xor (x 0) (parity zr)) =
        expPauliX (β + if s 0 then -(α 0) else α 0) (xor b (x 0)) (parity zr) := by
      intro zr
      have heq : (b = xor (x 0) (parity zr)) ↔ (xor b (x 0) = parity zr) := by
        cases b <;> cases x 0 <;> cases parity zr <;> decide
      simp only [expPauliX_apply, heq]
    simp_rw [hflip]
    rw [ih (fun i => α i.succ) (fun i => s i.succ) (fun i => x i.succ)
      (β + if s 0 then -(α 0) else α 0) (xor b (x 0))]
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hpar_x : parity x = xor (x 0) (parity (fun i : Fin k => x i.succ)) := by
      have hx : x = Fin.cons (x 0) (fun i : Fin k => x i.succ) := by
        funext i; cases i using Fin.cases <;> simp
      conv_lhs => rw [hx]
      exact hpar_cons _ _
    have hflip2 : expPauliX (β + (if s 0 then -(α 0) else α 0) +
          ∑ i : Fin k, if s i.succ then -(α i.succ) else α i.succ)
          (xor b (x 0)) (parity (fun i : Fin k => x i.succ)) =
        expPauliX (β + ((if s 0 then -(α 0) else α 0) +
          ∑ i : Fin k, if s i.succ then -(α i.succ) else α i.succ)) b (parity x) := by
      rw [add_assoc, hpar_x]
      have heq : (xor b (x 0) = parity (fun i : Fin k => x i.succ)) ↔
          (b = xor (x 0) (parity (fun i : Fin k => x i.succ))) := by
        cases b <;> cases x 0 <;> cases parity (fun i : Fin k => x i.succ) <;> decide
      simp only [expPauliX_apply, heq]
    rw [hflip2]; ring

/-- Ideal non-unitary operator `I_edge ⊗ (A_θᴴ)^{⊗ m} ⊗ exp(-i π/4 X)` acting on
`Fin (2m + 1) → Bool`. -/
@[expose] noncomputable def idealPoorManOperator (m : ℕ) (θ : ℝ) :
    Matrix (Fin (2 * m + 1) → Bool) (Fin (2 * m + 1) → Bool) ℂ :=
  fun y z =>
    let py := poorManEquiv m y
    let pz := poorManEquiv m z
    if py.1 = pz.1 then
      (∏ i : Fin m, (nuRot θ)ᴴ (py.2.1 i) (pz.2.1 i)) *
        expPauliX (-Real.pi / 4) py.2.2 pz.2.2
    else 0

/-- Output state of the ideal non-unitary sampling circuit on `|G_m⟩`. -/
@[expose] noncomputable def idealPoorManState (m : ℕ) (θ : ℝ) : Cslib.Quantum.Qubits (2 * m + 1) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (idealPoorManOperator m θ)
    (Cslib.Quantum.Circuit.eval (poorManHLayer m) (poorManGHZState m))

/-- Exact amplitude formula for `idealPoorManState m θ` at `(d, x, b)`. -/
theorem idealPoorManState_apply (m : ℕ) (θ : ℝ) (d x : Fin m → Bool) (b : Bool) :
    (idealPoorManState m θ).ofLp ((poorManEquiv m).symm (d, x, b)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 * m) *
        (∏ i : Fin m, if x i && treePathParity d i then (-1 : ℂ) else 1) *
        expPauliX (-Real.pi / 4 + θ * (pmmajmodSum x d : ℝ)) b (parity x) := by
  unfold idealPoorManState
  simp only [toEuclideanCLM_ofLp, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (poorManEquiv m).symm]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single d]
  · have hinner : ∀ z : Fin m → Bool,
        ∑ c : Bool, idealPoorManOperator m θ ((poorManEquiv m).symm (d, x, b))
            ((poorManEquiv m).symm (d, z, c)) *
          (Cslib.Quantum.Circuit.eval (poorManHLayer m) (poorManGHZState m)).ofLp
            ((poorManEquiv m).symm (d, z, c)) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 * m) *
          ((∏ i : Fin m, expPauliX (if x i then θ else 0) (x i) (z i) *
            (if z i && treePathParity d i then (-1 : ℂ) else 1)) *
            expPauliX (-Real.pi / 4) b (parity z)) := by
      intro z
      simp_rw [eval_poorManHLayer_poorManGHZState]
      rw [Finset.sum_eq_single (parity z)]
      · simp only [↓reduceIte, idealPoorManOperator, Equiv.apply_symm_apply]
        have hnu : ∀ i : Fin m, (nuRot θ)ᴴ (x i) (z i) =
            expPauliX (if x i then θ else 0) (x i) (z i) := by
          intro i
          simp only [Matrix.conjTranspose_apply, nuRot_apply]
          cases x i <;> cases z i <;>
            simp [expPauliX_apply, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.conj_ofReal]
        simp_rw [hnu, Finset.prod_mul_distrib]
        ring
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, ← Finset.mul_sum]
    rw [sum_prod_expPauliX_sign (fun i => if x i then θ else 0) (treePathParity d) x
      (-Real.pi / 4) b]
    have hsum : ∑ i : Fin m, (if treePathParity d i then -(if x i then θ else 0)
          else (if x i then θ else 0)) = θ * (pmmajmodSum x d : ℝ) := by
      unfold pmmajmodSum
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases x i <;> cases treePathParity d i <;> simp
    rw [hsum]; ring
  · intro d' _ hd'
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun c _ => ?_
    simp [idealPoorManOperator, hd'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Squared modulus of an entry of `expPauliX α`: `cos(α)²` on the diagonal and `sin(α)²`
off-diagonal. -/
theorem norm_sq_expPauliX (α : ℝ) (b c : Bool) :
    ‖expPauliX α b c‖ ^ 2 = if b = c then Real.cos α ^ 2 else Real.sin α ^ 2 := by
  cases b <;> cases c <;>
    simp only [expPauliX_apply, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem norm_idealPoorManState (m : ℕ) (θ : ℝ) : ‖idealPoorManState m θ‖ = 1 := by
  have hsq : ‖idealPoorManState m θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (poorManEquiv m).symm]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (d x : Fin m → Bool),
        ∑ b : Bool, ‖(idealPoorManState m θ).ofLp ((poorManEquiv m).symm (d, x, b))‖ ^ 2 =
        ((2 : ℝ) ^ (2 * m))⁻¹ := by
      intro d x
      have hphase : ‖∏ i : Fin m, (if x i && treePathParity d i then (-1 : ℂ) else 1)‖ = 1 := by
        rw [norm_prod]
        refine Finset.prod_eq_one fun i _ => by
          cases x i <;> cases treePathParity d i <;> simp
      have hterm : ∀ b : Bool,
          ‖(idealPoorManState m θ).ofLp ((poorManEquiv m).symm (d, x, b))‖ ^ 2 =
          ((2 : ℝ) ^ (2 * m))⁻¹ *
            (if b = parity x then
              Real.cos (-Real.pi / 4 + θ * (pmmajmodSum x d : ℝ)) ^ 2
            else
              Real.sin (-Real.pi / 4 + θ * (pmmajmodSum x d : ℝ)) ^ 2) := by
        intro b
        have h2m : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 * m)‖ ^ 2 = ((2 : ℝ) ^ (2 * m))⁻¹ := by
          rw [norm_pow, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow, inv_pow,
            ← pow_mul, mul_comm (2 * m) 2, pow_mul, Real.sq_sqrt (by norm_num)]
        rw [idealPoorManState_apply, norm_mul, norm_mul, hphase, mul_one, mul_pow, h2m]
        congr 1
        exact norm_sq_expPauliX _ b (parity x)
      simp_rw [hterm, Fintype.sum_bool]
      cases parity x <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
      · rw [← mul_add, add_comm, Real.cos_sq_add_sin_sq, mul_one]
      · rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [two_mul, pow_add, mul_inv]
    have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hpos]
  nlinarith [norm_nonneg (idealPoorManState m θ)]

/-- Theorem 7.5 (`thm:pmmajmod_ideal_sampling`):
Measuring `idealPoorManState m (π / p)` samples `(d, x, pmmajmod_p(d, x))` within TVD
`1/2 - 1/π + 1/(2p) + 2 exp(-m/8) + 2 √p exp(-m / (4 p²))`. -/
theorem thm_pmmajmod_ideal_sampling {m p : ℕ} (hp : Nat.Prime p) (hodd : p % 2 = 1) :
    tvd (Cslib.Quantum.measure (idealPoorManState m (Real.pi / (p : ℝ)))
          (norm_idealPoorManState m _))
        (targetDist (pmmajmod p (m := m))) ≤
      1 / 2 - 1 / Real.pi + 1 / (2 * (p : ℝ)) +
        2 * Real.exp (-(m : ℝ) / 8) +
        2 * Real.sqrt p * Real.exp (-(m : ℝ) / (4 * (p : ℝ) ^ 2)) := by
  set θ : ℝ := Real.pi / (p : ℝ)
  rw [tvd_eq_half_sum, ← (Fin.snocEquiv (fun _ : Fin (2 * m + 1) => Bool)).sum_comp,
    Fintype.sum_prod_type_right]
  simp only [Fin.snocEquiv_apply]
  rw [← Equiv.sum_comp (edgeVertexEquiv m).symm, Fintype.sum_prod_type]
  have hinner : ∀ (d x : Fin m → Bool),
      ∑ b : Bool,
        |(Cslib.Quantum.measure (idealPoorManState m θ) (norm_idealPoorManState m θ)
            (Fin.snoc (joinEdgeVertex d x) b)).toReal -
          (targetDist (pmmajmod p (m := m)) (Fin.snoc (joinEdgeVertex d x) b)).toReal| =
      2 * ((2 : ℝ) ^ (2 * m))⁻¹ * idealFailProb p (pmmajmodSum x d) := by
    intro d x
    have hphase : ‖∏ i : Fin m, (if x i && treePathParity d i then (-1 : ℂ) else 1)‖ = 1 := by
      rw [norm_prod]
      refine Finset.prod_eq_one fun i _ => by
        cases x i <;> cases treePathParity d i <;> simp
    have hmeas (b : Bool) :
        (Cslib.Quantum.measure (idealPoorManState m θ) (norm_idealPoorManState m θ)
            (Fin.snoc (joinEdgeVertex d x) b)).toReal =
        ((2 : ℝ) ^ (2 * m))⁻¹ *
          (if b = parity x then
            Real.cos (-Real.pi / 4 + Real.pi * (pmmajmodSum x d : ℝ) / (p : ℝ)) ^ 2
          else
            Real.sin (-Real.pi / 4 + Real.pi * (pmmajmodSum x d : ℝ) / (p : ℝ)) ^ 2) := by
      rw [← poorManEquiv_symm_eq_snoc, Cslib.Quantum.measure_apply,
        ENNReal.toReal_ofReal (sq_nonneg _)]
      have h2m : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 * m)‖ ^ 2 = ((2 : ℝ) ^ (2 * m))⁻¹ := by
        rw [norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow, inv_pow,
          ← pow_mul, mul_comm (2 * m) 2, pow_mul, Real.sq_sqrt (by norm_num)]
      rw [idealPoorManState_apply, norm_mul, norm_mul, hphase, mul_one, mul_pow, h2m]
      have hang : -Real.pi / 4 + θ * (pmmajmodSum x d : ℝ) =
          -Real.pi / 4 + Real.pi * (pmmajmodSum x d : ℝ) / (p : ℝ) := by simp only [θ]; ring
      rw [hang]
      congr 1
      exact norm_sq_expPauliX _ b (parity x)
    have htarg (b : Bool) :
        (targetDist (pmmajmod p (m := m)) (Fin.snoc (joinEdgeVertex d x) b)).toReal =
        if b = xor (mmMod p (pmmajmodSum x d)) (parity x) then ((2 : ℝ) ^ (2 * m))⁻¹ else 0 := by
      rw [targetDist_apply]
      simp only [Fin.snoc_last, Fin.init_snoc, pmmajmod_eq, splitEdgeBits_joinEdgeVertex,
        splitVertexBits_joinEdgeVertex]
      split_ifs <;> simp
    set α : ℝ := -Real.pi / 4 + Real.pi * (pmmajmodSum x d : ℝ) / (p : ℝ)
    have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    have hc0 : 0 ≤ Real.cos α ^ 2 := sq_nonneg _
    have hs0 : 0 ≤ Real.sin α ^ 2 := sq_nonneg _
    have hp0 : (0 : ℝ) ≤ ((2 : ℝ) ^ (2 * m))⁻¹ := by positivity
    rw [Fintype.sum_bool, hmeas true, hmeas false, htarg true, htarg false]
    simp only [idealFailProb_eq]
    cases mmMod p (pmmajmodSum x d) <;> cases parity x <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false, ↓reduceIte,
        Bool.true_eq_false, Bool.false_eq_true, sub_zero]
    · rw [show ((2 : ℝ) ^ (2 * m))⁻¹ * Real.cos α ^ 2 - ((2 : ℝ) ^ (2 * m))⁻¹ =
            -(((2 : ℝ) ^ (2 * m))⁻¹ * Real.sin α ^ 2) by nlinarith,
        abs_neg, abs_of_nonneg (mul_nonneg hp0 hs0)]; ring
    · rw [show ((2 : ℝ) ^ (2 * m))⁻¹ * Real.cos α ^ 2 - ((2 : ℝ) ^ (2 * m))⁻¹ =
            -(((2 : ℝ) ^ (2 * m))⁻¹ * Real.sin α ^ 2) by nlinarith,
        abs_neg, abs_of_nonneg (mul_nonneg hp0 hs0)]; ring
    · rw [show ((2 : ℝ) ^ (2 * m))⁻¹ * Real.sin α ^ 2 - ((2 : ℝ) ^ (2 * m))⁻¹ =
            -(((2 : ℝ) ^ (2 * m))⁻¹ * Real.cos α ^ 2) by nlinarith,
        abs_neg, abs_of_nonneg (mul_nonneg hp0 hc0)]; ring
    · rw [show ((2 : ℝ) ^ (2 * m))⁻¹ * Real.sin α ^ 2 - ((2 : ℝ) ^ (2 * m))⁻¹ =
            -(((2 : ℝ) ^ (2 * m))⁻¹ * Real.cos α ^ 2) by nlinarith,
        abs_neg, abs_of_nonneg (mul_nonneg hp0 hc0)]; ring
  have hsum_eq : (1 / 2 : ℝ) * ∑ d : Fin m → Bool, ∑ x : Fin m → Bool,
      ∑ b : Bool,
        |(Cslib.Quantum.measure (idealPoorManState m θ) (norm_idealPoorManState m θ)
            (Fin.snoc (joinEdgeVertex d x) b)).toReal -
          (targetDist (pmmajmod p (m := m)) (Fin.snoc (joinEdgeVertex d x) b)).toReal| =
      ((2 : ℝ) ^ (2 * m))⁻¹ * ∑ z : Fin (2 * m) → Bool,
        idealFailProb p (pmmajmodSum (splitVertexBits z) (splitEdgeBits z)) := by
    simp_rw [hinner, ← Finset.mul_sum]
    have hreidx : ∑ d : Fin m → Bool, ∑ x : Fin m → Bool, idealFailProb p (pmmajmodSum x d) =
        ∑ z : Fin (2 * m) → Bool,
          idealFailProb p (pmmajmodSum (splitVertexBits z) (splitEdgeBits z)) := by
      rw [← Equiv.sum_comp (edgeVertexEquiv m).symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun x _ => ?_
      change idealFailProb p (pmmajmodSum x d) =
        idealFailProb p (pmmajmodSum (splitVertexBits (joinEdgeVertex d x))
          (splitEdgeBits (joinEdgeVertex d x)))
      rw [splitVertexBits_joinEdgeVertex, splitEdgeBits_joinEdgeVertex]
    rw [hreidx]; ring
  change (1 / 2 : ℝ) * ∑ d : Fin m → Bool, ∑ x : Fin m → Bool, ∑ b : Bool,
      |(Cslib.Quantum.measure (idealPoorManState m θ) (norm_idealPoorManState m θ)
          (Fin.snoc (joinEdgeVertex d x) b)).toReal -
        (targetDist (pmmajmod p (m := m)) (Fin.snoc (joinEdgeVertex d x) b)).toReal| ≤ _
  rw [hsum_eq]
  exact lem_pmmajmod_circuit_failure hp hodd


end Papers.arxiv_2301_00995
