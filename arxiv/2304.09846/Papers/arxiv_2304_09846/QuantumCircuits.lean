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

public import Papers.arxiv_2304_09846.QuantumInfo
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Cslib.Crypto.Negligible
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Quantum Circuits, CPTP Kraus Semantics, and QPT Circuit Families

This module builds a concrete quantum-circuit and polynomial-size QPT execution model on top of
`Cslib.Quantum.GateCode` (`{H, NOT, CNOT, Toffoli}`), `Cslib.Quantum.Circuit`, and
`Cslib.Quantum.IsDensityMatrix`, together with exact Kraus-operator semantics, reference-register
commutation, circuit adjoints (`gs.reverse`), and `QPTFamily`.

## Main definitions

* `Papers.arxiv_2304_09846.splitBits`, `tensorBits`: bitstring splitting and reindexed Kronecker
  tensor products of density matrices.
* `Papers.arxiv_2304_09846.mapGateCode`: wire-remapping of a `GateCode` along an arbitrary
  injective wire map `e : Fin m ↪ Fin N`.
* `Papers.arxiv_2304_09846.QCircuit`: concrete `GateCode` quantum circuit with declared input,
  measured classical-output, and residual quantum-output wire embeddings.
* `Papers.arxiv_2304_09846.QCircuit.krausOp`, `evalBranch`, `evalBranchWithRef`, `evalChannel`,
  `evalChannelWithRef`, `outcomeProb`, `acceptProb`: CPTP channel and instrument semantics.
* `Papers.arxiv_2304_09846.QPTFamily`: polynomial-size families of `QCircuit`s.

## Main results

* `Papers.arxiv_2304_09846.matrix_ofCodes_reverse`: reversing a `GateCode` list computes the
  exact Hermitian adjoint unitary `U†`.
* `Papers.arxiv_2304_09846.QCircuit.sum_krausOp_conjTranspose_mul`: exact CPTP completeness
  `∑ x', ∑ g, K_{x', g}ᴴ K_{x', g} = 1`.
* `Papers.arxiv_2304_09846.QCircuit.evalBranchWithRef_comm_ref`: local operations on an
  untouched reference register commute identically with circuit execution.
-/

public section

namespace Papers.arxiv_2304_09846

open Cslib Cslib.Quantum Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

/-! ### Matrix helper lemmas -/

/-- A finite sum of positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_sum {α ι : Type*} {s : Finset α}
    {f : α → Matrix ι ι ℂ} (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Kronecker product distributes over finite sums in the right factor. -/
theorem kronecker_sum_right {α ι₁ ι₂ κ₁ κ₂ : Type*} (s : Finset α)
    (A : Matrix ι₁ ι₂ ℂ) (B : α → Matrix κ₁ κ₂ ℂ) :
    A ⊗ₖ (∑ a ∈ s, B a) = ∑ a ∈ s, A ⊗ₖ B a := by
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

/-! ### Bitstring splitting equivalences -/

/-- Split a length-`(a + b)` bitstring into its length-`a` prefix and length-`b` suffix. -/
@[expose] def splitBits (a b : ℕ) :
    (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun x := (fun i ↦ x ⟨i.val, by omega⟩, fun j ↦ x ⟨a + j.val, by omega⟩)
  invFun p k := if h : k.val < a then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - a, by omega⟩
  left_inv x := by
    funext k
    by_cases h : k.val < a
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hk : (⟨a + (k.val - a), by omega⟩ : Fin (a + b)) = k := Fin.ext (by dsimp; omega)
      rw [hk]
  right_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp [i.isLt]
    · have h : ¬(a + i.val < a) := by omega
      simp only [h, ↓reduceDIte]
      have hi : (⟨a + i.val - a, by omega⟩ : Fin b) = i := Fin.ext (by dsimp; omega)
      rw [hi]

theorem splitBits_fst_apply {a b : ℕ} (x : Fin (a + b) → Bool) (i : Fin a) :
    (splitBits a b x).1 i = x ⟨i.val, by omega⟩ := rfl

theorem splitBits_snd_apply {a b : ℕ} (x : Fin (a + b) → Bool) (j : Fin b) :
    (splitBits a b x).2 j = x ⟨a + j.val, by omega⟩ := rfl

theorem splitBits_symm_apply {a b : ℕ} (x : Fin a → Bool) (y : Fin b → Bool) (k : Fin (a + b)) :
    (splitBits a b).symm (x, y) k =
      if h : k.val < a then x ⟨k.val, h⟩ else y ⟨k.val - a, by omega⟩ := rfl

@[simp] theorem splitBits_symm_left {a b : ℕ} (x : Fin a → Bool) (y : Fin b → Bool)
    (i : Fin a) : (splitBits a b).symm (x, y) ⟨i.val, by omega⟩ = x i := by
  simp [splitBits, i.isLt]

@[simp] theorem splitBits_symm_right {a b : ℕ} (x : Fin a → Bool) (y : Fin b → Bool)
    (j : Fin b) : (splitBits a b).symm (x, y) ⟨a + j.val, by omega⟩ = y j := by
  have h : ¬(a + j.val < a) := by omega
  simp [splitBits, h]

/-- Kronecker product of two density matrices reindexed onto `(Fin (a + b) → Bool)` via
`splitBits a b`. -/
@[expose] def tensorBits {a b : ℕ}
    (ρ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
    (σ : Matrix (Fin b → Bool) (Fin b → Bool) ℂ) :
    Matrix (Fin (a + b) → Bool) (Fin (a + b) → Bool) ℂ :=
  (ρ ⊗ₖ σ).submatrix (splitBits a b) (splitBits a b)

theorem tensorBits_apply {a b : ℕ}
    (ρ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
    (σ : Matrix (Fin b → Bool) (Fin b → Bool) ℂ)
    (x y : Fin (a + b) → Bool) :
    tensorBits ρ σ x y =
      ρ (splitBits a b x).1 (splitBits a b y).1 * σ (splitBits a b x).2 (splitBits a b y).2 :=
  rfl

theorem tensorBits_pureState {a b : ℕ} (ψ : Qubits a) (φ : Qubits b) :
    tensorBits (pureState ψ) (pureState φ) =
      pureState (WithLp.toLp 2 fun z ↦ (prodState ψ φ).ofLp (splitBits a b z)) := by
  ext x y
  simp [tensorBits_apply, pureState_apply, prodState_apply]
  ring

theorem tensorBits_pureState_ket {a b : ℕ} (x : Fin a → Bool) (y : Fin b → Bool) :
    tensorBits (pureState (ket x)) (pureState (ket y)) =
      pureState (ket ((splitBits a b).symm (x, y))) := by
  ext u v
  simp only [tensorBits_apply, pureState_apply, ket_apply]
  have h1 : ((splitBits a b u).1 = x ∧ (splitBits a b u).2 = y) ↔
      u = (splitBits a b).symm (x, y) := by
    rw [(splitBits a b).eq_symm_apply, Prod.ext_iff]
  have h2 : ((splitBits a b v).1 = x ∧ (splitBits a b v).2 = y) ↔
      v = (splitBits a b).symm (x, y) := by
    rw [(splitBits a b).eq_symm_apply, Prod.ext_iff]
  by_cases hu : u = (splitBits a b).symm (x, y) <;>
    by_cases hv : v = (splitBits a b).symm (x, y)
  · simp [hu, hv]
  · have hv' : ¬((splitBits a b v).1 = x ∧ (splitBits a b v).2 = y) := mt h2.mp hv
    by_cases h1v : (splitBits a b v).1 = x <;> simp [hu, hv, h1v] at hv' ⊢
    · simp [hv']
  · have hu' : ¬((splitBits a b u).1 = x ∧ (splitBits a b u).2 = y) := mt h1.mp hu
    by_cases h1u : (splitBits a b u).1 = x <;> simp [hu, hv, h1u] at hu' ⊢
    · simp [hu']
  · have hu' : ¬((splitBits a b u).1 = x ∧ (splitBits a b u).2 = y) := mt h1.mp hu
    by_cases h1u : (splitBits a b u).1 = x <;> simp [hu, hv, h1u] at hu' ⊢
    · simp [hu']

theorem isDensityMatrix_tensorBits {a b : ℕ}
    {ρ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ}
    {σ : Matrix (Fin b → Bool) (Fin b → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (tensorBits ρ σ) where
  posSemidef := (hρ.posSemidef.kronecker hσ.posSemidef).submatrix (splitBits a b)
  trace_eq_one := by
    have htr : (tensorBits ρ σ).trace = (ρ ⊗ₖ σ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, tensorBits, Matrix.submatrix_apply]
      exact Equiv.sum_comp (splitBits a b) fun p ↦ (ρ ⊗ₖ σ) p p
    rw [htr, Matrix.trace_kronecker, hρ.trace_eq_one, hσ.trace_eq_one, mul_one]

theorem tensorBits_add_left {a b : ℕ}
    (ρ₁ ρ₂ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
    (σ : Matrix (Fin b → Bool) (Fin b → Bool) ℂ) :
    tensorBits (ρ₁ + ρ₂) σ = tensorBits ρ₁ σ + tensorBits ρ₂ σ := by
  ext x y
  simp [tensorBits_apply, add_mul]

theorem tensorBits_add_right {a b : ℕ}
    (ρ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
    (σ₁ σ₂ : Matrix (Fin b → Bool) (Fin b → Bool) ℂ) :
    tensorBits ρ (σ₁ + σ₂) = tensorBits ρ σ₁ + tensorBits ρ σ₂ := by
  ext x y
  simp [tensorBits_apply, mul_add]

theorem tensorBits_smul_left {a b : ℕ} (c : ℂ)
    (ρ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
    (σ : Matrix (Fin b → Bool) (Fin b → Bool) ℂ) :
    tensorBits (c • ρ) σ = c • tensorBits ρ σ := by
  ext x y
  simp [tensorBits_apply, mul_assoc]

theorem tensorBits_smul_right {a b : ℕ} (c : ℂ)
    (ρ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
    (σ : Matrix (Fin b → Bool) (Fin b → Bool) ℂ) :
    tensorBits ρ (c • σ) = c • tensorBits ρ σ := by
  ext x y
  simp [tensorBits_apply]
  ring

theorem tensorBits_sum_left {α : Type*} {a b : ℕ} (s : Finset α)
    (ρ : α → Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
    (σ : Matrix (Fin b → Bool) (Fin b → Bool) ℂ) :
    tensorBits (∑ i ∈ s, ρ i) σ = ∑ i ∈ s, tensorBits (ρ i) σ := by
  ext x y
  simp [tensorBits_apply, Matrix.sum_apply, Finset.sum_mul]

theorem tensorBits_sum_right {α : Type*} {a b : ℕ} (s : Finset α)
    (ρ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
    (σ : α → Matrix (Fin b → Bool) (Fin b → Bool) ℂ) :
    tensorBits ρ (∑ i ∈ s, σ i) = ∑ i ∈ s, tensorBits ρ (σ i) := by
  ext x y
  simp [tensorBits_apply, Matrix.sum_apply, Finset.mul_sum]

/-! ### Wire remapping and Hermitian adjoints for `GateCode` circuits -/

/-- Map a qubit index in `ℕ` along an embedding `e : Fin m ↪ Fin N` (identity out of range). -/
@[expose] def mapWireIdx {m N : ℕ} (e : Fin m ↪ Fin N) (i : ℕ) : ℕ :=
  if h : i < m then (e ⟨i, h⟩).val else i

/-- Remap all wire indices of a `GateCode` along an injective wire map `e : Fin m ↪ Fin N`. -/
@[expose] def mapGateCode {m N : ℕ} (e : Fin m ↪ Fin N) : GateCode → GateCode
  | (h, t, cs) => (h, mapWireIdx e t, cs.map (mapWireIdx e))

theorem mapWireIdx_lt {m N : ℕ} (e : Fin m ↪ Fin N) {i : ℕ} (hi : i < m) :
    mapWireIdx e i < N := by
  simp only [mapWireIdx, hi, ↓reduceDIte]
  exact (e ⟨i, hi⟩).isLt

theorem mapWireIdx_inj {m N : ℕ} (e : Fin m ↪ Fin N) {i j : ℕ} (hi : i < m) (hj : j < m)
    (h : mapWireIdx e i = mapWireIdx e j) : i = j := by
  simp only [mapWireIdx, hi, hj, ↓reduceDIte] at h
  have hfin : e ⟨i, hi⟩ = e ⟨j, hj⟩ := Fin.ext h
  exact congrArg Fin.val (e.injective hfin)

/-- Wire remapping preserves well-formedness of `GateCode`s. -/
theorem wellFormed_mapGateCode {m N : ℕ} (e : Fin m ↪ Fin N) {g : GateCode}
    (hg : g.WellFormed m) : (mapGateCode e g).WellFormed N := by
  rcases g with ⟨isH, t, cs⟩
  cases isH with
  | true =>
    rcases hg with ⟨ht, rfl⟩
    exact ⟨mapWireIdx_lt e ht, rfl⟩
  | false =>
    rcases hg with ⟨hlen, hnd, hlt⟩
    refine ⟨by simpa using hlen, ?_, ?_⟩
    · have hnd' : ((t :: cs).map (mapWireIdx e)).Nodup := by
        rw [List.nodup_map_iff_inj_on hnd]
        intro a ha b hb hab
        exact mapWireIdx_inj e (hlt a ha) (hlt b hb) hab
      simpa [List.map_cons] using hnd'
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact mapWireIdx_lt e (hlt t (List.mem_cons_self ..))
      · rcases List.mem_map.mp hk' with ⟨i, hi, rfl⟩
        exact mapWireIdx_lt e (hlt i (List.mem_cons_of_mem t hi))

/-- Wire-remapped gate codes denote wire-remapped placed gates. -/
theorem toPlacedGate?_mapGateCode {m N : ℕ} (e : Fin m ↪ Fin N) {g : GateCode}
    (hg : g.WellFormed m) :
    GateCode.toPlacedGate? N (mapGateCode e g) =
      (GateCode.toPlacedGate? m g).map (PlacedGate.mapWires e) := by
  rcases g with ⟨isH, t, cs⟩
  cases isH with
  | true =>
    rcases hg with ⟨ht, rfl⟩
    simp only [mapGateCode, List.map_nil, GateCode.toPlacedGate?, mapWireIdx, ht, ↓reduceDIte,
      (e ⟨t, ht⟩).isLt, Option.map_some, PlacedGate.mapWires]
    congr 2
    ext i
    fin_cases i
    rfl
  | false =>
    rcases hg with ⟨hlen, hnd, hlt⟩
    match cs with
    | [] =>
      have ht : t < m := hlt t (List.mem_cons_self ..)
      simp only [mapGateCode, List.map_nil, GateCode.toPlacedGate?, mapWireIdx, ht, ↓reduceDIte,
        (e ⟨t, ht⟩).isLt, Option.map_some, PlacedGate.mapWires]
      congr 2
      ext i
      fin_cases i
      rfl
    | [c] =>
      have ht : t < m := hlt t (by simp)
      have hc : c < m := hlt c (by simp)
      have hct : c ≠ t := by
        simp only [List.nodup_cons, List.mem_singleton] at hnd
        exact Ne.symm hnd.1
      have hne : (e ⟨c, hc⟩).val ≠ (e ⟨t, ht⟩).val := fun h ↦
        hct (congrArg Fin.val (e.injective (Fin.ext h)))
      have hcond : (e ⟨c, hc⟩).val < N ∧ (e ⟨t, ht⟩).val < N ∧
          (e ⟨c, hc⟩).val ≠ (e ⟨t, ht⟩).val := ⟨(e ⟨c, hc⟩).isLt, (e ⟨t, ht⟩).isLt, hne⟩
      simp only [mapGateCode, List.map_cons, List.map_nil, GateCode.toPlacedGate?, mapWireIdx,
        ht, hc, ↓reduceDIte]
      split_ifs with h1 h2
      · simp only [Option.map_some, PlacedGate.mapWires]
        congr 2
        ext i
        fin_cases i <;> rfl
      · exact (h2 ⟨trivial, trivial, hct⟩).elim
      · exact (h1 hcond).elim
      · exact (h1 hcond).elim
    | [c₁, c₂] =>
      have ht : t < m := hlt t (by simp)
      have hc₁ : c₁ < m := hlt c₁ (by simp)
      have hc₂ : c₂ < m := hlt c₂ (by simp)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      have h12 : c₁ ≠ c₂ := hnd.2.1
      have h1t : c₁ ≠ t := Ne.symm hnd.1.1
      have h2t : c₂ ≠ t := Ne.symm hnd.1.2
      have h12' : (e ⟨c₁, hc₁⟩).val ≠ (e ⟨c₂, hc₂⟩).val := fun h ↦
        h12 (congrArg Fin.val (e.injective (Fin.ext h)))
      have h1t' : (e ⟨c₁, hc₁⟩).val ≠ (e ⟨t, ht⟩).val := fun h ↦
        h1t (congrArg Fin.val (e.injective (Fin.ext h)))
      have h2t' : (e ⟨c₂, hc₂⟩).val ≠ (e ⟨t, ht⟩).val := fun h ↦
        h2t (congrArg Fin.val (e.injective (Fin.ext h)))
      have hcond : (e ⟨c₁, hc₁⟩).val < N ∧ (e ⟨c₂, hc₂⟩).val < N ∧ (e ⟨t, ht⟩).val < N ∧
          (e ⟨c₁, hc₁⟩).val ≠ (e ⟨c₂, hc₂⟩).val ∧ (e ⟨c₁, hc₁⟩).val ≠ (e ⟨t, ht⟩).val ∧
          (e ⟨c₂, hc₂⟩).val ≠ (e ⟨t, ht⟩).val :=
        ⟨(e ⟨c₁, hc₁⟩).isLt, (e ⟨c₂, hc₂⟩).isLt, (e ⟨t, ht⟩).isLt, h12', h1t', h2t'⟩
      simp only [mapGateCode, List.map_cons, List.map_nil, GateCode.toPlacedGate?, mapWireIdx,
        ht, hc₁, hc₂, ↓reduceDIte]
      split_ifs with h1 h2
      · simp only [Option.map_some, PlacedGate.mapWires]
        congr 2
        ext i
        fin_cases i <;> rfl
      · exact (h2 ⟨trivial, trivial, trivial, h12, h1t, h2t⟩).elim
      · exact (h1 hcond).elim
      · exact (h1 hcond).elim
    | _ :: _ :: _ :: _ => simp at hlen

/-- Mapping `mapGateCode e` across a well-formed gate-code list equals `Circuit.mapWires e`. -/
theorem ofCodes_map_mapGateCode {m N : ℕ} (e : Fin m ↪ Fin N) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed m) :
    Circuit.ofCodes N (gs.map (mapGateCode e)) = (Circuit.ofCodes m gs).mapWires e := by
  induction gs with
  | nil => simp [Circuit.ofCodes, Circuit.mapWires]
  | cons g gs ih =>
    have hg : g.WellFormed m := hgs g (List.mem_cons_self ..)
    have hrest : ∀ g' ∈ gs, g'.WellFormed m := fun g' h' ↦ hgs g' (List.mem_cons_of_mem g h')
    simp only [List.map_cons, Circuit.ofCodes, List.filterMap_cons, toPlacedGate?_mapGateCode e hg]
    cases h : GateCode.toPlacedGate? m g with
    | none =>
      exact ih hrest
    | some p =>
      simp only [Option.map_some, Circuit.mapWires_cons]
      exact congrArg (p.mapWires e :: ·) (ih hrest)

private theorem star_ofInvolutive {k : ℕ} (f : (Fin k → Bool) → Fin k → Bool)
    (hf : Function.Involutive f) : star (Gate.ofInvolutive f hf) = Gate.ofInvolutive f hf := by
  apply Subtype.ext
  ext y x
  simp only [Unitary.coe_star, Matrix.star_eq_conjTranspose, conjTranspose_apply,
    Gate.ofInvolutive, Gate.ofPerm_apply]
  have hfy : hf.toPerm f y = f y := rfl
  have hfx : hf.toPerm f x = f x := rfl
  rw [hfy, hfx]
  have heq : (x = f y) ↔ (y = f x) := by
    constructor <;> intro h
    · rw [h, hf y]
    · rw [h, hf x]
  split_ifs with h1 h2 h2
  · exact star_one ℂ
  · exact (h2 (heq.mp h1)).elim
  · exact (h1 (heq.mpr h2)).elim
  · exact star_zero ℂ

private theorem star_placedGate_of_star_gate {m : ℕ} (p : PlacedGate m)
    (hp : star p.gate = p.gate) : star p.matrix = p.matrix := by
  apply Subtype.ext
  ext y x
  have hgate : ∀ a b, star (p.gate.1 b a) = p.gate.1 a b := by
    intro a b
    have h := congrFun (congrFun (congrArg Subtype.val hp) a) b
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose, conjTranspose_apply] using h
  simp only [Unitary.coe_star, Matrix.star_eq_conjTranspose, conjTranspose_apply,
    PlacedGate.matrix_apply]
  split_ifs with h1 h2 h2
  · exact hgate _ _
  · exact (h2 fun j hj ↦ (h1 j hj).symm).elim
  · exact (h1 fun j hj ↦ (h2 j hj).symm).elim
  · exact star_zero ℂ

private theorem star_toPlacedGate? {m : ℕ} {g : GateCode} {p : PlacedGate m}
    (h : GateCode.toPlacedGate? m g = some p) : star p.matrix = p.matrix := by
  rcases g with ⟨isH, t, cs⟩
  cases isH with
  | true =>
    match cs with
    | [] =>
      simp only [GateCode.toPlacedGate?] at h
      split_ifs at h with ht
      cases h
      apply star_placedGate_of_star_gate
      apply Subtype.ext
      ext y x
      simp only [Unitary.coe_star, Matrix.star_eq_conjTranspose, conjTranspose_apply,
        Gate.hadamard_apply, Bool.and_comm]
      by_cases hyx : y 0 = true ∧ x 0 = true <;> simp [hyx]
    | _ :: _ => simp [GateCode.toPlacedGate?] at h
  | false =>
    match cs with
    | [] =>
      simp only [GateCode.toPlacedGate?] at h
      split_ifs at h with ht
      cases h
      exact star_placedGate_of_star_gate _ (star_ofInvolutive _ _)
    | [c] =>
      simp only [GateCode.toPlacedGate?] at h
      split_ifs at h with hct
      cases h
      exact star_placedGate_of_star_gate _ (star_ofInvolutive _ _)
    | [c₁, c₂] =>
      simp only [GateCode.toPlacedGate?] at h
      split_ifs at h with hct
      cases h
      exact star_placedGate_of_star_gate _ (star_ofInvolutive _ _)
    | _ :: _ :: _ :: _ => simp [GateCode.toPlacedGate?] at h

/-- **Circuit adjoint theorem**: because every gate in `{H, NOT, CNOT, Toffoli}` is Hermitian,
reversing a `GateCode` list computes the exact adjoint unitary `U†` (`main.tex:1057`). -/
theorem matrix_ofCodes_reverse (m : ℕ) (gs : List GateCode) :
    Circuit.matrix (Circuit.ofCodes m gs.reverse) =
      star (Circuit.matrix (Circuit.ofCodes m gs)) := by
  induction gs with
  | nil => simp [Circuit.ofCodes]
  | cons g gs ih =>
    rw [List.reverse_cons, Circuit.ofCodes_append, Circuit.matrix_append, ih]
    simp only [Circuit.ofCodes, List.filterMap_cons]
    cases h : GateCode.toPlacedGate? m g with
    | none => simp
    | some p =>
      have hp := star_toPlacedGate? h
      simp [star_mul, hp]

/-! ### Concrete `QCircuit` carrier and Kraus-operator semantics -/

/-- A concrete quantum circuit over `{H, NOT, CNOT, Toffoli}` taking `inW` input qubits and
producing `outC` measured classical output bits and `outQ` residual quantum output qubits. -/
structure QCircuit (inW outC outQ : ℕ) where
  /-- Total number of active qubits. -/
  width : ℕ
  /-- Elementary gate list in execution order. -/
  gates : List GateCode
  /-- Input wire positions in `Fin width`. -/
  inWires : Fin inW ↪ Fin width
  /-- Measured classical output wire positions in `Fin width`. -/
  outCWires : Fin outC ↪ Fin width
  /-- Residual quantum output wire positions in `Fin width`. -/
  outQWires : Fin outQ ↪ Fin width
  /-- Classical and residual quantum output registers are disjoint. -/
  out_disjoint : ∀ i j, outCWires i ≠ outQWires j
  /-- Every gate code is well formed on `width` qubits. -/
  wellFormed : ∀ g ∈ gates, g.WellFormed width

namespace QCircuit

variable {inW outC outQ : ℕ}

/-- Combined output wire embedding `Fin outC ⊕ Fin outQ ↪ Fin C.width`. -/
@[expose] def outWires (C : QCircuit inW outC outQ) : Fin outC ⊕ Fin outQ ↪ Fin C.width where
  toFun := Sum.elim C.outCWires C.outQWires
  inj' := by
    intro a b hab
    cases a <;> cases b
    · exact congrArg Sum.inl (C.outCWires.injective hab)
    · exact (C.out_disjoint _ _ hab).elim
    · exact (C.out_disjoint _ _ hab.symm).elim
    · exact congrArg Sum.inr (C.outQWires.injective hab)

theorem outWires_inl (C : QCircuit inW outC outQ) (i : Fin outC) :
    C.outWires (Sum.inl i) = C.outCWires i := rfl

theorem outWires_inr (C : QCircuit inW outC outQ) (j : Fin outQ) :
    C.outWires (Sum.inr j) = C.outQWires j := rfl

/-- The garbage (discarded) wires of `C`: active wires outside both output registers. -/
abbrev Garbage (C : QCircuit inW outC outQ) : Type :=
  { j : Fin C.width // ¬ ∃ s, C.outWires s = j }

/-- Partition `Fin C.width → Bool` into classical output, residual quantum output, and garbage
assignments. -/
@[expose] noncomputable def outSplitEquiv (C : QCircuit inW outC outQ) :
    (Fin C.width → Bool) ≃ ((Fin outC → Bool) × (Fin outQ → Bool)) × (C.Garbage → Bool) where
  toFun y := ((y ∘ C.outCWires, y ∘ C.outQWires), fun j ↦ y j.1)
  invFun p j :=
    if h : ∃ s, C.outWires s = j then
      Sum.elim p.1.1 p.1.2 h.choose
    else
      p.2 ⟨j, h⟩
  left_inv y := by
    funext j
    by_cases h : ∃ s, C.outWires s = j
    · simp only [h, ↓reduceDIte]
      cases hs : h.choose with
      | inl i =>
        have hi : C.outCWires i = j := by
          have := h.choose_spec
          rw [hs] at this
          exact this
        simp [← hi]
      | inr i =>
        have hi : C.outQWires i = j := by
          have := h.choose_spec
          rw [hs] at this
          exact this
        simp [← hi]
    · simp [h]
  right_inv := fun ⟨⟨x', q⟩, g⟩ ↦ by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext i
      have h : ∃ s, C.outWires s = C.outCWires i := ⟨Sum.inl i, rfl⟩
      simp only [Function.comp_apply, h, ↓reduceDIte]
      have hch : h.choose = Sum.inl i := C.outWires.injective h.choose_spec
      rw [hch]
      rfl
    · funext i
      have h : ∃ s, C.outWires s = C.outQWires i := ⟨Sum.inr i, rfl⟩
      simp only [Function.comp_apply, h, ↓reduceDIte]
      have hch : h.choose = Sum.inr i := C.outWires.injective h.choose_spec
      rw [hch]
      rfl
    · funext ⟨j, hj⟩
      simp [hj]

@[simp] theorem outSplitEquiv_symm_outC (C : QCircuit inW outC outQ)
    (x' : Fin outC → Bool) (q : Fin outQ → Bool) (g : C.Garbage → Bool) (i : Fin outC) :
    C.outSplitEquiv.symm ((x', q), g) (C.outCWires i) = x' i :=
  congrFun (congrArg (fun p ↦ p.1.1) (C.outSplitEquiv.apply_symm_apply ((x', q), g))) i

@[simp] theorem outSplitEquiv_symm_outQ (C : QCircuit inW outC outQ)
    (x' : Fin outC → Bool) (q : Fin outQ → Bool) (g : C.Garbage → Bool) (i : Fin outQ) :
    C.outSplitEquiv.symm ((x', q), g) (C.outQWires i) = q i :=
  congrFun (congrArg (fun p ↦ p.1.2) (C.outSplitEquiv.apply_symm_apply ((x', q), g))) i

@[simp] theorem outSplitEquiv_symm_garbage (C : QCircuit inW outC outQ)
    (x' : Fin outC → Bool) (q : Fin outQ → Bool) (g : C.Garbage → Bool) (j : C.Garbage) :
    C.outSplitEquiv.symm ((x', q), g) j.1 = g j :=
  congrFun (congrArg Prod.snd (C.outSplitEquiv.apply_symm_apply ((x', q), g))) j

/-- Input ancilla-initialization isometry embedding `inW` qubits along `e : Fin inW ↪ Fin W`
with all other wires initialized to `|0⟩`. -/
@[expose] noncomputable def embedInMat {k W : ℕ} (e : Fin k ↪ Fin W) :
    Matrix (Fin W → Bool) (Fin k → Bool) ℂ :=
  fun y x ↦ if y = glue e x (bitZero W) then 1 else 0

theorem embedInMat_apply {k W : ℕ} (e : Fin k ↪ Fin W) (y : Fin W → Bool) (x : Fin k → Bool) :
    embedInMat e y x = if y = glue e x (bitZero W) then 1 else 0 := rfl

theorem embedInMat_conjTranspose_mul {k W : ℕ} (e : Fin k ↪ Fin W) :
    (embedInMat e)ᴴ * embedInMat e = 1 := by
  ext x₁ x₂
  simp only [Matrix.mul_apply, conjTranspose_apply, embedInMat, Matrix.one_apply]
  have hinj : glue e x₁ (bitZero W) = glue e x₂ (bitZero W) ↔ x₁ = x₂ := by
    constructor
    · intro h
      funext i
      have := congrFun h (e i)
      simpa only [glue_apply_emb] using this
    · intro h
      rw [h]
  by_cases hx : x₁ = x₂
  · subst hx
    simp only [↓reduceIte]
    trans (∑ y : Fin W → Bool, if y = glue e x₁ (bitZero W) then (1 : ℂ) else 0)
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y = glue e x₁ (bitZero W) <;> simp [hy]
    · simp
  · simp only [hx, ↓reduceIte]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy1 : y = glue e x₁ (bitZero W)
    · have hne : glue e x₁ (bitZero W) ≠ glue e x₂ (bitZero W) := mt hinj.mp hx
      simp [hy1, hne]
    · simp [hy1]

/-- The circuit unitary on `C.width` qubits. -/
noncomputable def unitary (C : QCircuit inW outC outQ) :
    unitaryGroup (Fin C.width → Bool) ℂ :=
  Circuit.matrix (Circuit.ofCodes C.width C.gates)

theorem unitary_eq_matrix (C : QCircuit inW outC outQ) :
    C.unitary = Circuit.matrix (Circuit.ofCodes C.width C.gates) := by rfl

/-- The full isometry `U_C · E_in : ℂ^{2^{inW}} → ℂ^{2^{width}}`. -/
noncomputable def isometry (C : QCircuit inW outC outQ) :
    Matrix (Fin C.width → Bool) (Fin inW → Bool) ℂ :=
  (C.unitary : Matrix _ _ ℂ) * embedInMat C.inWires

theorem isometry_apply (C : QCircuit inW outC outQ) (y : Fin C.width → Bool)
    (x : Fin inW → Bool) :
    C.isometry y x = (C.unitary : Matrix _ _ ℂ) y (glue C.inWires x (bitZero C.width)) := by
  simp [isometry, Matrix.mul_apply, embedInMat]

theorem isometry_conjTranspose_mul (C : QCircuit inW outC outQ) :
    C.isometryᴴ * C.isometry = 1 := by
  have hU : C.unitary.1ᴴ * C.unitary.1 = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp C.unitary.2
  calc
    C.isometryᴴ * C.isometry
        = (embedInMat C.inWires)ᴴ * (C.unitary.1ᴴ * C.unitary.1) * embedInMat C.inWires := by
      simp only [isometry, conjTranspose_mul, Matrix.mul_assoc]
    _ = (embedInMat C.inWires)ᴴ * embedInMat C.inWires := by rw [hU, Matrix.mul_one]
    _ = 1 := embedInMat_conjTranspose_mul C.inWires

/-- Kraus operator `K_{x', g}` corresponding to classical output `x'` and garbage assignment `g`. -/
noncomputable def krausOp (C : QCircuit inW outC outQ) (x' : Fin outC → Bool)
    (g : C.Garbage → Bool) : Matrix (Fin outQ → Bool) (Fin inW → Bool) ℂ :=
  fun q x ↦ C.isometry (C.outSplitEquiv.symm ((x', q), g)) x

theorem krausOp_apply (C : QCircuit inW outC outQ) (x' : Fin outC → Bool)
    (g : C.Garbage → Bool) (q : Fin outQ → Bool) (x : Fin inW → Bool) :
    C.krausOp x' g q x = C.isometry (C.outSplitEquiv.symm ((x', q), g)) x := by rfl

/-- **CPTP completeness of circuit Kraus operators**: `∑ x', ∑ g, K_{x', g}ᴴ K_{x', g} = 1`. -/
theorem sum_krausOp_conjTranspose_mul (C : QCircuit inW outC outQ) :
    ∑ x' : Fin outC → Bool, ∑ g : C.Garbage → Bool,
      (C.krausOp x' g)ᴴ * C.krausOp x' g = 1 := by
  classical
  ext x₁ x₂
  rw [← C.isometry_conjTranspose_mul]
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, krausOp]
  have hsum :
      (∑ x' : Fin outC → Bool, ∑ g : C.Garbage → Bool, ∑ q : Fin outQ → Bool,
          star (C.isometry (C.outSplitEquiv.symm ((x', q), g)) x₁) *
            C.isometry (C.outSplitEquiv.symm ((x', q), g)) x₂) =
        ∑ p : ((Fin outC → Bool) × (Fin outQ → Bool)) × (C.Garbage → Bool),
          star (C.isometry (C.outSplitEquiv.symm p) x₁) *
            C.isometry (C.outSplitEquiv.symm p) x₂ := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hsum]
  exact Equiv.sum_comp C.outSplitEquiv.symm
    (fun y ↦ star (C.isometry y x₁) * C.isometry y x₂)

/-- Post-measurement unnormalized state on `outQ` qubits conditioned on classical outcome `x'`. -/
noncomputable def evalBranch (C : QCircuit inW outC outQ)
    (ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) (x' : Fin outC → Bool) :
    Matrix (Fin outQ → Bool) (Fin outQ → Bool) ℂ :=
  ∑ g : C.Garbage → Bool, C.krausOp x' g * ρ * (C.krausOp x' g)ᴴ

theorem evalBranch_eq_sum (C : QCircuit inW outC outQ)
    (ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) (x' : Fin outC → Bool) :
    C.evalBranch ρ x' = ∑ g : C.Garbage → Bool, C.krausOp x' g * ρ * (C.krausOp x' g)ᴴ := by rfl

/-- Reference-extended post-measurement branch `(I_κ ⊗ C)` conditioned on classical outcome `x'`. -/
noncomputable def evalBranchWithRef (C : QCircuit inW outC outQ) {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (κ × (Fin inW → Bool)) (κ × (Fin inW → Bool)) ℂ) (x' : Fin outC → Bool) :
    Matrix (κ × (Fin outQ → Bool)) (κ × (Fin outQ → Bool)) ℂ :=
  ∑ g : C.Garbage → Bool,
    ((1 : Matrix κ κ ℂ) ⊗ₖ C.krausOp x' g) * ρ * ((1 : Matrix κ κ ℂ) ⊗ₖ C.krausOp x' g)ᴴ

theorem evalBranchWithRef_eq_sum (C : QCircuit inW outC outQ) {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (κ × (Fin inW → Bool)) (κ × (Fin inW → Bool)) ℂ) (x' : Fin outC → Bool) :
    C.evalBranchWithRef ρ x' =
      ∑ g : C.Garbage → Bool,
        ((1 : Matrix κ κ ℂ) ⊗ₖ C.krausOp x' g) * ρ *
          ((1 : Matrix κ κ ℂ) ⊗ₖ C.krausOp x' g)ᴴ := by rfl

/-- CPTP channel output for a circuit with `0` classical outputs (`outC = 0`). -/
noncomputable def evalChannel (C : QCircuit inW 0 outQ)
    (ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) :
    Matrix (Fin outQ → Bool) (Fin outQ → Bool) ℂ :=
  C.evalBranch ρ Fin.elim0

theorem evalChannel_eq_evalBranch (C : QCircuit inW 0 outQ)
    (ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) :
    C.evalChannel ρ = C.evalBranch ρ Fin.elim0 := by rfl

/-- Reference-extended CPTP channel `(I_κ ⊗ C)` for a circuit with `0` classical outputs. -/
noncomputable def evalChannelWithRef (C : QCircuit inW 0 outQ) {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (κ × (Fin inW → Bool)) (κ × (Fin inW → Bool)) ℂ) :
    Matrix (κ × (Fin outQ → Bool)) (κ × (Fin outQ → Bool)) ℂ :=
  C.evalBranchWithRef ρ Fin.elim0

theorem evalChannelWithRef_eq_evalBranchWithRef (C : QCircuit inW 0 outQ) {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (κ × (Fin inW → Bool)) (κ × (Fin inW → Bool)) ℂ) :
    C.evalChannelWithRef ρ = C.evalBranchWithRef ρ Fin.elim0 := by rfl

/-- Probability of measuring classical outcome `x'` on input density matrix `ρ`. -/
noncomputable def outcomeProb (C : QCircuit inW outC outQ)
    (ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) (x' : Fin outC → Bool) : ℝ :=
  (C.evalBranch ρ x').trace.re

theorem outcomeProb_eq_re_trace (C : QCircuit inW outC outQ)
    (ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) (x' : Fin outC → Bool) :
    C.outcomeProb ρ x' = (C.evalBranch ρ x').trace.re := by rfl

/-- Acceptance probability (measuring bit `0` as `true`) of a 1-bit distinguisher circuit. -/
noncomputable def acceptProb (C : QCircuit inW 1 0)
    (ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) : ℝ :=
  C.outcomeProb ρ (fun _ ↦ true)

theorem acceptProb_eq_outcomeProb (C : QCircuit inW 1 0)
    (ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) :
    C.acceptProb ρ = C.outcomeProb ρ (fun _ ↦ true) := by rfl

/-! ### Algebraic, positivity, trace, and commutation properties -/

theorem evalBranch_add (C : QCircuit inW outC outQ)
    (ρ σ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) (x' : Fin outC → Bool) :
    C.evalBranch (ρ + σ) x' = C.evalBranch ρ x' + C.evalBranch σ x' := by
  simp only [evalBranch, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem evalBranch_smul (C : QCircuit inW outC outQ) (c : ℂ)
    (ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) (x' : Fin outC → Bool) :
    C.evalBranch (c • ρ) x' = c • C.evalBranch ρ x' := by
  simp only [evalBranch, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem evalBranch_sum {α : Type*} (C : QCircuit inW outC outQ) (s : Finset α)
    (ρ : α → Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) (x' : Fin outC → Bool) :
    C.evalBranch (∑ a ∈ s, ρ a) x' = ∑ a ∈ s, C.evalBranch (ρ a) x' := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalBranch]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, evalBranch_add, ih, Finset.sum_insert ha]

theorem evalChannel_sum {α : Type*} (C : QCircuit inW 0 outQ) (s : Finset α)
    (ρ : α → Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) :
    C.evalChannel (∑ a ∈ s, ρ a) = ∑ a ∈ s, C.evalChannel (ρ a) :=
  C.evalBranch_sum s ρ Fin.elim0

theorem evalChannel_smul (C : QCircuit inW 0 outQ) (c : ℂ)
    (ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) :
    C.evalChannel (c • ρ) = c • C.evalChannel ρ :=
  C.evalBranch_smul c ρ Fin.elim0

theorem evalBranchWithRef_add (C : QCircuit inW outC outQ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ σ : Matrix (κ × (Fin inW → Bool)) (κ × (Fin inW → Bool)) ℂ) (x' : Fin outC → Bool) :
    C.evalBranchWithRef (ρ + σ) x' = C.evalBranchWithRef ρ x' + C.evalBranchWithRef σ x' := by
  simp only [evalBranchWithRef, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem evalBranchWithRef_smul (C : QCircuit inW outC outQ) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : ℂ) (ρ : Matrix (κ × (Fin inW → Bool)) (κ × (Fin inW → Bool)) ℂ) (x' : Fin outC → Bool) :
    C.evalBranchWithRef (c • ρ) x' = c • C.evalBranchWithRef ρ x' := by
  simp only [evalBranchWithRef, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem evalBranch_posSemidef (C : QCircuit inW outC outQ)
    {ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ} (hρ : ρ.PosSemidef) (x' : Fin outC → Bool) :
    (C.evalBranch ρ x').PosSemidef :=
  posSemidef_sum fun g _ ↦ hρ.mul_mul_conjTranspose_same (C.krausOp x' g)

theorem evalBranchWithRef_posSemidef (C : QCircuit inW outC outQ) {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    {ρ : Matrix (κ × (Fin inW → Bool)) (κ × (Fin inW → Bool)) ℂ} (hρ : ρ.PosSemidef)
    (x' : Fin outC → Bool) :
    (C.evalBranchWithRef ρ x').PosSemidef :=
  posSemidef_sum fun g _ ↦ hρ.mul_mul_conjTranspose_same ((1 : Matrix κ κ ℂ) ⊗ₖ C.krausOp x' g)

theorem sum_trace_evalBranch (C : QCircuit inW outC outQ)
    (ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) :
    ∑ x' : Fin outC → Bool, (C.evalBranch ρ x').trace = ρ.trace := by
  simp only [evalBranch, Matrix.trace_sum]
  have hterm (x' : Fin outC → Bool) (g : C.Garbage → Bool) :
      (C.krausOp x' g * ρ * (C.krausOp x' g)ᴴ).trace =
        ((C.krausOp x' g)ᴴ * C.krausOp x' g * ρ).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp only [hterm, ← Matrix.trace_sum, ← Finset.sum_mul, C.sum_krausOp_conjTranspose_mul,
    Matrix.one_mul]

theorem sum_trace_evalBranchWithRef (C : QCircuit inW outC outQ) {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (κ × (Fin inW → Bool)) (κ × (Fin inW → Bool)) ℂ) :
    ∑ x' : Fin outC → Bool, (C.evalBranchWithRef ρ x').trace = ρ.trace := by
  simp only [evalBranchWithRef, Matrix.trace_sum]
  have hterm (x' : Fin outC → Bool) (g : C.Garbage → Bool) :
      (((1 : Matrix κ κ ℂ) ⊗ₖ C.krausOp x' g) * ρ *
          ((1 : Matrix κ κ ℂ) ⊗ₖ C.krausOp x' g)ᴴ).trace =
        (((1 : Matrix κ κ ℂ) ⊗ₖ ((C.krausOp x' g)ᴴ * C.krausOp x' g)) * ρ).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_kronecker, conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hsumK :
      (∑ x' : Fin outC → Bool, ∑ g : C.Garbage → Bool,
          (1 : Matrix κ κ ℂ) ⊗ₖ ((C.krausOp x' g)ᴴ * C.krausOp x' g)) = 1 := by
    simp_rw [← kronecker_sum_right]
    rw [C.sum_krausOp_conjTranspose_mul, Matrix.one_kronecker_one]
  simp only [hterm, ← Matrix.trace_sum, ← Finset.sum_mul, hsumK, Matrix.one_mul]

theorem isDensityMatrix_evalChannel (C : QCircuit inW 0 outQ)
    {ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (C.evalChannel ρ) where
  posSemidef := C.evalBranch_posSemidef hρ.posSemidef Fin.elim0
  trace_eq_one := by
    have h := C.sum_trace_evalBranch ρ
    have huniq : ∀ x' : Fin 0 → Bool, x' = Fin.elim0 := fun x' ↦ funext fun i ↦ Fin.elim0 i
    rw [Fintype.sum_eq_single Fin.elim0 (fun x' hx ↦ (hx (huniq x')).elim)] at h
    exact h.trans hρ.trace_eq_one

theorem isDensityMatrix_evalChannelWithRef (C : QCircuit inW 0 outQ) {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    {ρ : Matrix (κ × (Fin inW → Bool)) (κ × (Fin inW → Bool)) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (C.evalChannelWithRef ρ) where
  posSemidef := C.evalBranchWithRef_posSemidef hρ.posSemidef Fin.elim0
  trace_eq_one := by
    have h := C.sum_trace_evalBranchWithRef ρ
    have huniq : ∀ x' : Fin 0 → Bool, x' = Fin.elim0 := fun x' ↦ funext fun i ↦ Fin.elim0 i
    rw [Fintype.sum_eq_single Fin.elim0 (fun x' hx ↦ (hx (huniq x')).elim)] at h
    exact h.trans hρ.trace_eq_one

theorem outcomeProb_nonneg (C : QCircuit inW outC outQ)
    {ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ} (hρ : ρ.PosSemidef) (x' : Fin outC → Bool) :
    0 ≤ C.outcomeProb ρ x' :=
  (Complex.nonneg_iff.mp (C.evalBranch_posSemidef hρ x').trace_nonneg).1

theorem sum_outcomeProb (C : QCircuit inW outC outQ)
    {ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    ∑ x' : Fin outC → Bool, C.outcomeProb ρ x' = 1 := by
  simp only [outcomeProb, ← Complex.re_sum, C.sum_trace_evalBranch, hρ.trace_eq_one, Complex.one_re]

theorem outcomeProb_le_one (C : QCircuit inW outC outQ)
    {ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    (x' : Fin outC → Bool) : C.outcomeProb ρ x' ≤ 1 := by
  rw [← C.sum_outcomeProb hρ]
  exact Finset.single_le_sum (fun y _ ↦ C.outcomeProb_nonneg hρ.posSemidef y) (Finset.mem_univ x')

theorem acceptProb_nonneg (C : QCircuit inW 1 0)
    {ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ C.acceptProb ρ :=
  C.outcomeProb_nonneg hρ _

theorem acceptProb_le_one (C : QCircuit inW 1 0)
    {ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    C.acceptProb ρ ≤ 1 :=
  C.outcomeProb_le_one hρ _

theorem outcomeProb_sum {α : Type*} (C : QCircuit inW outC outQ) (s : Finset α)
    (p : α → ℝ) (ρ : α → Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) (x' : Fin outC → Bool) :
    C.outcomeProb (∑ a ∈ s, (p a : ℂ) • ρ a) x' = ∑ a ∈ s, p a * C.outcomeProb (ρ a) x' := by
  simp only [outcomeProb, evalBranch_sum, evalBranch_smul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

theorem acceptProb_sum {α : Type*} (C : QCircuit inW 1 0) (s : Finset α)
    (p : α → ℝ) (ρ : α → Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) :
    C.acceptProb (∑ a ∈ s, (p a : ℂ) • ρ a) = ∑ a ∈ s, p a * C.acceptProb (ρ a) :=
  C.outcomeProb_sum s p ρ _

/-- **Reference-register commutation**: any operator `M ⊗ I` acting on the reference register `κ`
commutes identically with `evalBranchWithRef`. -/
theorem evalBranchWithRef_comm_ref (C : QCircuit inW outC outQ) {κ : Type*}
    [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℂ)
    (ρ : Matrix (κ × (Fin inW → Bool)) (κ × (Fin inW → Bool)) ℂ) (x' : Fin outC → Bool) :
    (M ⊗ₖ (1 : Matrix (Fin outQ → Bool) (Fin outQ → Bool) ℂ)) *
        C.evalBranchWithRef ρ x' *
        (Mᴴ ⊗ₖ (1 : Matrix (Fin outQ → Bool) (Fin outQ → Bool) ℂ)) =
      C.evalBranchWithRef
        ((M ⊗ₖ (1 : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ)) * ρ *
          (Mᴴ ⊗ₖ (1 : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ))) x' := by
  simp only [evalBranchWithRef, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  set K : Matrix (κ × (Fin outQ → Bool)) (κ × (Fin inW → Bool)) ℂ :=
    (1 : Matrix κ κ ℂ) ⊗ₖ C.krausOp x' g
  set M_out : Matrix (κ × (Fin outQ → Bool)) (κ × (Fin outQ → Bool)) ℂ :=
    M ⊗ₖ (1 : Matrix (Fin outQ → Bool) (Fin outQ → Bool) ℂ)
  set M_in : Matrix (κ × (Fin inW → Bool)) (κ × (Fin inW → Bool)) ℂ :=
    M ⊗ₖ (1 : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ)
  set M_out' : Matrix (κ × (Fin outQ → Bool)) (κ × (Fin outQ → Bool)) ℂ :=
    Mᴴ ⊗ₖ (1 : Matrix (Fin outQ → Bool) (Fin outQ → Bool) ℂ)
  set M_in' : Matrix (κ × (Fin inW → Bool)) (κ × (Fin inW → Bool)) ℂ :=
    Mᴴ ⊗ₖ (1 : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ)
  have hL : M_out * K = K * M_in := by
    dsimp only [M_out, M_in, K]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  have hR : Kᴴ * M_out' = M_in' * Kᴴ := by
    dsimp only [M_out', M_in', K]
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  calc
    M_out * (K * ρ * Kᴴ) * M_out' = (M_out * K) * ρ * (Kᴴ * M_out') := by
      simp only [Matrix.mul_assoc]
    _ = (K * M_in) * ρ * (M_in' * Kᴴ) := by rw [hL, hR]
    _ = K * (M_in * ρ * M_in') * Kᴴ := by simp only [Matrix.mul_assoc]

/-- Product states factor cleanly through `evalBranchWithRef`. -/
theorem evalBranchWithRef_kronecker (C : QCircuit inW outC outQ) {κ : Type*}
    [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ)
    (B : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) (x' : Fin outC → Bool) :
    C.evalBranchWithRef (A ⊗ₖ B) x' = A ⊗ₖ C.evalBranch B x' := by
  simp only [evalBranchWithRef, evalBranch, kronecker_sum_right]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- Partial trace over the reference register commutes with `evalBranchWithRef`. -/
theorem partialTraceLeft_evalBranchWithRef (C : QCircuit inW outC outQ) {κ : Type*}
    [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (κ × (Fin inW → Bool)) (κ × (Fin inW → Bool)) ℂ) (x' : Fin outC → Bool) :
    partialTraceLeft (C.evalBranchWithRef ρ x') = C.evalBranch (partialTraceLeft ρ) x' := by
  ext q₁ q₂
  simp only [evalBranchWithRef, evalBranch, partialTraceLeft_apply,
    Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, star_mul']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  have hinner (c : κ) :
      (∑ x : κ, ∑ y : Fin inW → Bool,
          (∑ x_1 : κ, ∑ y_1 : Fin inW → Bool,
            (if c = x_1 then (1 : ℂ) else 0) * C.krausOp x' g q₁ y_1 * ρ (x_1, y_1) (x, y)) *
          (star (if c = x then (1 : ℂ) else 0) * star (C.krausOp x' g q₂ y))) =
        ∑ y : Fin inW → Bool,
          (∑ y_1 : Fin inW → Bool, C.krausOp x' g q₁ y_1 * ρ (c, y_1) (c, y)) *
            star (C.krausOp x' g q₂ y) := by
    have h1 (x : κ) (y : Fin inW → Bool) :
        (∑ x_1 : κ, ∑ y_1 : Fin inW → Bool,
            (if c = x_1 then (1 : ℂ) else 0) * C.krausOp x' g q₁ y_1 * ρ (x_1, y_1) (x, y)) =
          ∑ y_1 : Fin inW → Bool, C.krausOp x' g q₁ y_1 * ρ (c, y_1) (x, y) := by
      rw [Finset.sum_eq_single c]
      · simp
      · intro b _ hbc; simp [Ne.symm hbc]
      · intro hc; exact (hc (Finset.mem_univ c)).elim
    simp only [h1]
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hbc; simp [Ne.symm hbc]
    · intro hc; exact (hc (Finset.mem_univ c)).elim
  have hstep1 :
      (∑ c : κ, ∑ x : κ, ∑ y : Fin inW → Bool,
          (∑ x_1 : κ, ∑ y_1 : Fin inW → Bool,
            (if c = x_1 then (1 : ℂ) else 0) * C.krausOp x' g q₁ y_1 * ρ (x_1, y_1) (x, y)) *
          (star (if c = x then (1 : ℂ) else 0) * star (C.krausOp x' g q₂ y))) =
        ∑ c : κ, ∑ y : Fin inW → Bool,
          (∑ y_1 : Fin inW → Bool, C.krausOp x' g q₁ y_1 * ρ (c, y_1) (c, y)) *
            star (C.krausOp x' g q₂ y) :=
    Finset.sum_congr rfl fun c _ ↦ hinner c
  rw [hstep1]
  trans (∑ c : κ, ∑ y : Fin inW → Bool, ∑ y₁ : Fin inW → Bool,
      C.krausOp x' g q₁ y₁ * ρ (c, y₁) (c, y) * star (C.krausOp x' g q₂ y))
  · exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun y _ ↦ Finset.sum_mul ..
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_comm]
    trans (∑ y₁ : Fin inW → Bool, (∑ c : κ, C.krausOp x' g q₁ y₁ * ρ (c, y₁) (c, y)) *
        star (C.krausOp x' g q₂ y))
    · exact Finset.sum_congr rfl fun y₁ _ ↦ (Finset.sum_mul ..).symm
    · rw [← Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      rw [← Finset.mul_sum]

/-! ### Identity and zero-gate structural operations -/

/-- The identity quantum circuit on `n` qubits (0 gates). -/
@[expose] def id (n : ℕ) : QCircuit n 0 n where
  width := n
  gates := []
  inWires := Function.Embedding.refl _
  outCWires := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  outQWires := Function.Embedding.refl _
  out_disjoint := fun i ↦ Fin.elim0 i
  wellFormed := fun _ hg ↦ nomatch hg

theorem evalChannel_id (n : ℕ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (QCircuit.id n).evalChannel ρ = ρ := by
  have hG : IsEmpty (QCircuit.id n).Garbage := ⟨fun ⟨j, hj⟩ ↦ hj ⟨Sum.inr j, rfl⟩⟩
  have huniq : ∀ g : (QCircuit.id n).Garbage → Bool, g = isEmptyElim := fun g ↦
    funext fun j ↦ isEmptyElim j
  have hK : (QCircuit.id n).krausOp Fin.elim0 isEmptyElim = 1 := by
    ext q x
    have hq : (QCircuit.id n).outSplitEquiv.symm ((Fin.elim0, q), isEmptyElim) = q := by
      funext i
      exact (QCircuit.id n).outSplitEquiv_symm_outQ Fin.elim0 q isEmptyElim i
    have hx : glue (QCircuit.id n).inWires x (bitZero (QCircuit.id n).width) = x := by
      funext i
      exact glue_apply_emb (Function.Embedding.refl (Fin n)) x (bitZero n) i
    have hU : (QCircuit.id n).unitary.1 = (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      simp [unitary, id, Circuit.ofCodes]
    rw [krausOp, isometry_apply, hq, hx]
    exact congrFun (congrFun hU q) x
  simp only [evalChannel, evalBranch]
  rw [Fintype.sum_eq_single isEmptyElim (fun g hg ↦ (hg (huniq g)).elim), hK, conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]

/-- Forget the residual quantum register of a circuit (`outQ ↦ 0`), keeping classical outputs. -/
@[expose] def dropQuantum (C : QCircuit inW outC outQ) : QCircuit inW outC 0 where
  width := C.width
  gates := C.gates
  inWires := C.inWires
  outCWires := C.outCWires
  outQWires := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  out_disjoint := fun _ j ↦ Fin.elim0 j
  wellFormed := C.wellFormed

theorem outcomeProb_dropQuantum (C : QCircuit inW outC outQ)
    (ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) (x' : Fin outC → Bool) :
    C.dropQuantum.outcomeProb ρ x' = C.outcomeProb ρ x' := by
  classical
  let heq : (Fin 0 → Bool) × (C.dropQuantum.Garbage → Bool) ≃
      (Fin outQ → Bool) × (C.Garbage → Bool) :=
    { toFun := fun ⟨_, g⟩ ↦
        (fun j ↦ g ⟨C.outQWires j, fun ⟨s, hs⟩ ↦ by
          cases s with
          | inl i => exact C.out_disjoint i j hs
          | inr i => exact Fin.elim0 i⟩,
         fun j ↦ g ⟨j.1, fun ⟨s, hs⟩ ↦ by
          cases s with
          | inl i => exact j.2 ⟨Sum.inl i, hs⟩
          | inr i => exact Fin.elim0 i⟩)
      invFun := fun ⟨q, g⟩ ↦
        (Fin.elim0, fun j ↦
          if h : ∃ i, C.outQWires i = j.1 then q h.choose
          else g ⟨j.1, fun ⟨s, hs⟩ ↦ by
            cases s with
            | inl i => exact j.2 ⟨Sum.inl i, hs⟩
            | inr i => exact h ⟨i, hs⟩⟩)
      left_inv := fun ⟨_, g⟩ ↦ by
        refine Prod.ext (funext fun i ↦ Fin.elim0 i) ?_
        funext j
        by_cases h : ∃ i, C.outQWires i = j.1
        · simp only [h, ↓reduceDIte]
          congr 1
          exact Subtype.ext h.choose_spec
        · simp [h]
      right_inv := fun ⟨q, g⟩ ↦ by
        refine Prod.ext ?_ ?_
        · funext i
          have h : ∃ k, C.outQWires k = C.outQWires i := ⟨i, rfl⟩
          simp only [h, ↓reduceDIte]
          rw [C.outQWires.injective h.choose_spec]
        · funext j
          have h : ¬∃ i, C.outQWires i = j.1 := fun ⟨i, hi⟩ ↦ j.2 ⟨Sum.inr i, hi⟩
          simp [h] }
  have hwire (p : (Fin 0 → Bool) × (C.dropQuantum.Garbage → Bool)) :
      C.dropQuantum.outSplitEquiv.symm ((x', p.1), p.2) =
        C.outSplitEquiv.symm ((x', (heq p).1), (heq p).2) := by
    funext w
    by_cases h1 : ∃ i, C.outCWires i = w
    · rcases h1 with ⟨i, rfl⟩
      have hL := C.dropQuantum.outSplitEquiv_symm_outC x' p.1 p.2 i
      have hR := C.outSplitEquiv_symm_outC x' (heq p).1 (heq p).2 i
      exact hL.trans hR.symm
    · by_cases h2 : ∃ j, C.outQWires j = w
      · rcases h2 with ⟨j, rfl⟩
        have hw : ¬∃ s, C.dropQuantum.outWires s = C.outQWires j := by
          rintro ⟨s, hs⟩
          cases s with
          | inl i => exact C.out_disjoint i j hs
          | inr i => exact Fin.elim0 i
        have hL := C.dropQuantum.outSplitEquiv_symm_garbage x' p.1 p.2 ⟨C.outQWires j, hw⟩
        have hR := C.outSplitEquiv_symm_outQ x' (heq p).1 (heq p).2 j
        exact hL.trans hR.symm
      · have hw1 : ¬∃ s, C.dropQuantum.outWires s = w := by
          rintro ⟨s, hs⟩
          cases s with
          | inl i => exact h1 ⟨i, hs⟩
          | inr i => exact Fin.elim0 i
        have hw2 : ¬∃ s, C.outWires s = w := by
          rintro ⟨s, hs⟩
          cases s with
          | inl i => exact h1 ⟨i, hs⟩
          | inr j => exact h2 ⟨j, hs⟩
        have hL := C.dropQuantum.outSplitEquiv_symm_garbage x' p.1 p.2 ⟨w, hw1⟩
        have hR := C.outSplitEquiv_symm_garbage x' (heq p).1 (heq p).2 ⟨w, hw2⟩
        exact hL.trans hR.symm
  have htr : (C.dropQuantum.evalBranch ρ x').trace = (C.evalBranch ρ x').trace := by
    let F : (Fin C.width → Bool) → ℂ := fun y ↦
      ∑ x : Fin inW → Bool,
        (∑ x₁ : Fin inW → Bool, C.isometry y x₁ * ρ x₁ x) * star (C.isometry y x)
    have hL : (C.dropQuantum.evalBranch ρ x').trace =
        ∑ p : (Fin 0 → Bool) × (C.dropQuantum.Garbage → Bool),
          F (C.dropQuantum.outSplitEquiv.symm ((x', p.1), p.2)) := by
      rw [evalBranch, Matrix.trace_sum]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, krausOp, F]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rfl
    have hR : (C.evalBranch ρ x').trace =
        ∑ p : (Fin outQ → Bool) × (C.Garbage → Bool),
          F (C.outSplitEquiv.symm ((x', p.1), p.2)) := by
      rw [evalBranch, Matrix.trace_sum]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, krausOp, F]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hL, hR]
    simp_rw [hwire]
    exact Equiv.sum_comp heq fun p ↦ F (C.outSplitEquiv.symm ((x', p.1), p.2))
  simp [outcomeProb, htr]

/-- Reindex the input wires of a circuit along an equivalence `e : Fin inW' ≃ Fin inW` (0 gates). -/
@[expose] def relabelIn {inW' : ℕ} (C : QCircuit inW outC outQ) (e : Fin inW' ≃ Fin inW) :
    QCircuit inW' outC outQ where
  width := C.width
  gates := C.gates
  inWires := e.toEmbedding.trans C.inWires
  outCWires := C.outCWires
  outQWires := C.outQWires
  out_disjoint := C.out_disjoint
  wellFormed := C.wellFormed

/-- Reindex the residual quantum output wires along `e : Fin outQ' ≃ Fin outQ` (0 gates). -/
@[expose] def relabelOutQ {outQ' : ℕ} (C : QCircuit inW outC outQ) (e : Fin outQ' ≃ Fin outQ) :
    QCircuit inW outC outQ' where
  width := C.width
  gates := C.gates
  inWires := C.inWires
  outCWires := C.outCWires
  outQWires := e.toEmbedding.trans C.outQWires
  out_disjoint := fun i j ↦ C.out_disjoint i (e j)
  wellFormed := C.wellFormed

/-- Reclassify all `outQ` quantum outputs as measured classical outputs (0 gates). -/
@[expose] def measureQuantum (C : QCircuit inW 0 outQ) : QCircuit inW outQ 0 where
  width := C.width
  gates := C.gates
  inWires := C.inWires
  outCWires := C.outQWires
  outQWires := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  out_disjoint := fun _ j ↦ Fin.elim0 j
  wellFormed := C.wellFormed

theorem outcomeProb_measureQuantum (C : QCircuit inW 0 outQ)
    (ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) (x' : Fin outQ → Bool) :
    C.measureQuantum.outcomeProb ρ x' = (C.evalChannel ρ x' x').re := by
  classical
  let heq : C.measureQuantum.Garbage ≃ C.Garbage :=
    { toFun := fun ⟨j, hj⟩ ↦ ⟨j, fun ⟨s, hs⟩ ↦ by
        cases s with
        | inl i => exact Fin.elim0 i
        | inr i => exact hj ⟨Sum.inl i, hs⟩⟩
      invFun := fun ⟨j, hj⟩ ↦ ⟨j, fun ⟨s, hs⟩ ↦ by
        cases s with
        | inl i => exact hj ⟨Sum.inr i, hs⟩
        | inr i => exact Fin.elim0 i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let hfun : (C.measureQuantum.Garbage → Bool) ≃ (C.Garbage → Bool) :=
    Equiv.arrowCongr heq (Equiv.refl Bool)
  have hwire (g : C.measureQuantum.Garbage → Bool) :
      C.measureQuantum.outSplitEquiv.symm ((x', Fin.elim0), g) =
        C.outSplitEquiv.symm ((Fin.elim0, x'), hfun g) := by
    funext w
    by_cases h : ∃ i, C.outQWires i = w
    · rcases h with ⟨i, rfl⟩
      have hL := C.measureQuantum.outSplitEquiv_symm_outC x' Fin.elim0 g i
      have hR := C.outSplitEquiv_symm_outQ Fin.elim0 x' (hfun g) i
      exact hL.trans hR.symm
    · have hw1 : ¬∃ s, C.measureQuantum.outWires s = w := by
        rintro ⟨s, hs⟩
        cases s with
        | inl i => exact h ⟨i, hs⟩
        | inr i => exact Fin.elim0 i
      have hw2 : ¬∃ s, C.outWires s = w := by
        rintro ⟨s, hs⟩
        cases s with
        | inl i => exact Fin.elim0 i
        | inr i => exact h ⟨i, hs⟩
      have hL := C.measureQuantum.outSplitEquiv_symm_garbage x' Fin.elim0 g ⟨w, hw1⟩
      have hR := C.outSplitEquiv_symm_garbage Fin.elim0 x' (hfun g) ⟨w, hw2⟩
      exact hL.trans hR.symm
  have htr : (C.measureQuantum.evalBranch ρ x').trace = C.evalChannel ρ x' x' := by
    let F : (Fin C.width → Bool) → ℂ := fun y ↦
      ∑ x : Fin inW → Bool,
        (∑ x₁ : Fin inW → Bool, C.isometry y x₁ * ρ x₁ x) * star (C.isometry y x)
    have huniq0 : ∀ u : Fin 0 → Bool, u = Fin.elim0 := fun u ↦ funext fun i ↦ Fin.elim0 i
    have hL : (C.measureQuantum.evalBranch ρ x').trace =
        ∑ g : C.measureQuantum.Garbage → Bool,
          F (C.measureQuantum.outSplitEquiv.symm ((x', Fin.elim0), g)) := by
      rw [evalBranch, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, krausOp, F]
      rw [Fintype.sum_eq_single Fin.elim0 (fun u hu ↦ (hu (huniq0 u)).elim)]
      rfl
    have hR : C.evalChannel ρ x' x' =
        ∑ g : C.Garbage → Bool, F (C.outSplitEquiv.symm ((Fin.elim0, x'), g)) := by
      simp only [evalChannel, evalBranch, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
        krausOp, F]
    rw [hL, hR]
    simp_rw [hwire]
    exact Equiv.sum_comp hfun fun g ↦ F (C.outSplitEquiv.symm ((Fin.elim0, x'), g))
  simp [outcomeProb, htr]

end QCircuit

/-! ### Polynomial-size quantum circuit families (`QPTFamily`) -/

/-- A **polynomial-size quantum circuit family** (non-uniform QPT, equivalently QPT with
polynomial classical advice) over `{H, NOT, CNOT, Toffoli}` taking `inW λ` input qubits and
outputting `outC λ` classical bits and `outQ λ` residual qubits. -/
structure QPTFamily (inW outC outQ : ℕ → ℕ) where
  /-- Circuit at security parameter `λ`. -/
  circuit : (n : ℕ) → QCircuit (inW n) (outC n) (outQ n)
  /-- Polynomial bound on total qubit width. -/
  poly_width : PolynomiallyBounded fun n ↦ (circuit n).width
  /-- Polynomial bound on elementary gate count. -/
  poly_gates : PolynomiallyBounded fun n ↦ (circuit n).gates.length

namespace QPTFamily

/-- Identity QPT family on `n λ` qubits. -/
def id {n : ℕ → ℕ} (hn : PolynomiallyBounded n) : QPTFamily n (fun _ ↦ 0) n where
  circuit k := QCircuit.id (n k)
  poly_width := hn
  poly_gates := by simpa [QCircuit.id] using PolynomiallyBounded.const 0

theorem id_circuit {n : ℕ → ℕ} (hn : PolynomiallyBounded n) (k : ℕ) :
    (id hn).circuit k = QCircuit.id (n k) := by rfl

/-- Dropping the residual quantum register preserves polynomial size. -/
def dropQuantum {inW outC outQ : ℕ → ℕ} (F : QPTFamily inW outC outQ) :
    QPTFamily inW outC (fun _ ↦ 0) where
  circuit k := (F.circuit k).dropQuantum
  poly_width := F.poly_width
  poly_gates := F.poly_gates

theorem dropQuantum_circuit {inW outC outQ : ℕ → ℕ} (F : QPTFamily inW outC outQ) (k : ℕ) :
    F.dropQuantum.circuit k = (F.circuit k).dropQuantum := by rfl

/-- Measuring all quantum outputs as classical bits preserves polynomial size. -/
def measureQuantum {inW outQ : ℕ → ℕ} (F : QPTFamily inW (fun _ ↦ 0) outQ) :
    QPTFamily inW outQ (fun _ ↦ 0) where
  circuit k := (F.circuit k).measureQuantum
  poly_width := F.poly_width
  poly_gates := F.poly_gates

theorem measureQuantum_circuit {inW outQ : ℕ → ℕ} (F : QPTFamily inW (fun _ ↦ 0) outQ) (k : ℕ) :
    F.measureQuantum.circuit k = (F.circuit k).measureQuantum := by rfl

/-- Input wire relabeling preserves polynomial size. -/
def relabelIn {inW inW' outC outQ : ℕ → ℕ} (F : QPTFamily inW outC outQ)
    (e : ∀ k, Fin (inW' k) ≃ Fin (inW k)) : QPTFamily inW' outC outQ where
  circuit k := (F.circuit k).relabelIn (e k)
  poly_width := F.poly_width
  poly_gates := F.poly_gates

theorem relabelIn_circuit {inW inW' outC outQ : ℕ → ℕ} (F : QPTFamily inW outC outQ)
    (e : ∀ k, Fin (inW' k) ≃ Fin (inW k)) (k : ℕ) :
    (F.relabelIn e).circuit k = (F.circuit k).relabelIn (e k) := by rfl

/-- Output quantum wire relabeling preserves polynomial size. -/
def relabelOutQ {inW outC outQ outQ' : ℕ → ℕ} (F : QPTFamily inW outC outQ)
    (e : ∀ k, Fin (outQ' k) ≃ Fin (outQ k)) : QPTFamily inW outC outQ' where
  circuit k := (F.circuit k).relabelOutQ (e k)
  poly_width := F.poly_width
  poly_gates := F.poly_gates

theorem relabelOutQ_circuit {inW outC outQ outQ' : ℕ → ℕ} (F : QPTFamily inW outC outQ)
    (e : ∀ k, Fin (outQ' k) ≃ Fin (outQ k)) (k : ℕ) :
    (F.relabelOutQ e).circuit k = (F.circuit k).relabelOutQ (e k) := by rfl

end QPTFamily

end Papers.arxiv_2304_09846
