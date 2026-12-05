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

public import Papers.arxiv_2304_09846.QuantumCircuits
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sequential and Parallel Composition of Quantum Circuits

This module defines sequential composition (`QCircuit.comp`) and parallel tensor composition
(`QCircuit.tensor`) for concrete `GateCode` quantum circuits, proves their exact Kraus-operator
and CPTP channel semantics, and lifts them to polynomial-size circuit families (`QPTFamily`).

## Main definitions

* `Papers.arxiv_2304_09846.QCircuit.comp`: sequential composition of `C₁ : QCircuit inW 0 midQ`
  and `C₂ : QCircuit midQ outC outQ`.
* `Papers.arxiv_2304_09846.QCircuit.tensor`: parallel composition of `C₁ : QCircuit in₁ 0 outQ₁`
  and `C₂ : QCircuit in₂ outC₂ outQ₂`.
* `Papers.arxiv_2304_09846.QPTFamily.comp`, `tensor`: polynomial-size lifts.

## Main results

* `Papers.arxiv_2304_09846.QCircuit.evalBranchWithRef_comp`: reference-extended sequential
  composition law for `C₁.comp C₂`.
* `Papers.arxiv_2304_09846.QCircuit.evalBranch_tensor_tensorBits`: parallel tensor factorization
  for `C₁.tensor C₂` on `tensorBits ρ₁ ρ₂`.
-/

public section

namespace Papers.arxiv_2304_09846

open Cslib Cslib.Quantum Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

namespace QCircuit

/-! ### Disjoint wire-embedding helpers -/

/-- `Fin.castAddEmb b` and `Fin.natAddEmb a` have disjoint ranges in `Fin (a + b)`. -/
theorem castAdd_ne_natAdd (a b : ℕ) (i : Fin a) (j : Fin b) :
    Fin.castAddEmb b i ≠ Fin.natAddEmb a j := by
  intro h
  have hval := congrArg Fin.val h
  simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd, Fin.val_natAdd] at hval
  have := i.isLt
  omega

/-- Combine two embeddings `e₁ : Fin a ↪ Fin W` and `e₂ : Fin b ↪ Fin W` with disjoint ranges into
an embedding `Fin (a + b) ↪ Fin W`. -/
@[expose] def splitEmb {a b W : ℕ} (e₁ : Fin a ↪ Fin W) (e₂ : Fin b ↪ Fin W)
    (hdisj : ∀ i j, e₁ i ≠ e₂ j) : Fin (a + b) ↪ Fin W where
  toFun k :=
    if h : k.val < a then e₁ ⟨k.val, h⟩
    else e₂ ⟨k.val - a, by omega⟩
  inj' k₁ k₂ h := by
    by_cases h₁ : k₁.val < a <;> by_cases h₂ : k₂.val < a
    · simp only [h₁, h₂, ↓reduceDIte] at h
      have hval := congrArg Fin.val (e₁.injective h)
      exact Fin.ext hval
    · simp only [h₁, h₂, ↓reduceDIte] at h
      exact (hdisj _ _ h).elim
    · simp only [h₁, h₂, ↓reduceDIte] at h
      exact (hdisj _ _ h.symm).elim
    · simp only [h₁, h₂, ↓reduceDIte] at h
      have hval := congrArg Fin.val (e₂.injective h)
      exact Fin.ext (by dsimp at hval; omega)

@[simp] theorem splitEmb_apply {a b W : ℕ} (e₁ : Fin a ↪ Fin W) (e₂ : Fin b ↪ Fin W)
    (hdisj : ∀ i j, e₁ i ≠ e₂ j) (k : Fin (a + b)) :
    splitEmb e₁ e₂ hdisj k =
      if h : k.val < a then e₁ ⟨k.val, h⟩ else e₂ ⟨k.val - a, by omega⟩ := rfl

theorem splitEmb_left {a b W : ℕ} (e₁ : Fin a ↪ Fin W) (e₂ : Fin b ↪ Fin W)
    (hdisj : ∀ i j, e₁ i ≠ e₂ j) (i : Fin a) :
    splitEmb e₁ e₂ hdisj ⟨i.val, by omega⟩ = e₁ i := by
  simp [splitEmb_apply, i.isLt]

theorem splitEmb_right {a b W : ℕ} (e₁ : Fin a ↪ Fin W) (e₂ : Fin b ↪ Fin W)
    (hdisj : ∀ i j, e₁ i ≠ e₂ j) (j : Fin b) :
    splitEmb e₁ e₂ hdisj ⟨a + j.val, by omega⟩ = e₂ j := by
  have h : ¬(a + j.val < a) := by omega
  simp [splitEmb_apply, h]

/-! ### Sequential composition `QCircuit.comp` -/

/-- Wire embedding of the first circuit into `Fin (C₁.width + C₂.width)`. -/
@[expose] def compEmb₁ {inW midQ outC outQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ outC outQ) :
    Fin C₁.width ↪ Fin (C₁.width + C₂.width) :=
  Fin.castAddEmb C₂.width

/-- Wire embedding of the second circuit into `Fin (C₁.width + C₂.width)`, attaching `C₂.inWires`
directly to `C₁.outQWires` and placing all non-input wires of `C₂` into fresh upper wires. -/
@[expose] noncomputable def compEmb₂ {inW midQ outC outQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ outC outQ) :
    Fin C₂.width ↪ Fin (C₁.width + C₂.width) where
  toFun j :=
    if h : ∃ i, C₂.inWires i = j then
      ⟨(C₁.outQWires h.choose).val, by omega⟩
    else
      ⟨C₁.width + j.val, by omega⟩
  inj' j₁ j₂ h := by
    by_cases h₁ : ∃ i, C₂.inWires i = j₁ <;> by_cases h₂ : ∃ i, C₂.inWires i = j₂
    · simp only [h₁, h₂, ↓reduceDIte] at h
      have hval := congrArg Fin.val h
      have hfin : C₁.outQWires h₁.choose = C₁.outQWires h₂.choose := Fin.ext hval
      have hi : h₁.choose = h₂.choose := C₁.outQWires.injective hfin
      rw [← h₁.choose_spec, ← h₂.choose_spec, hi]
    · simp only [h₁, h₂, ↓reduceDIte] at h
      have hlt := (C₁.outQWires h₁.choose).isLt
      have hval := congrArg Fin.val h
      dsimp at hval
      omega
    · simp only [h₁, h₂, ↓reduceDIte] at h
      have hlt := (C₁.outQWires h₂.choose).isLt
      have hval := congrArg Fin.val h
      dsimp at hval
      omega
    · simp only [h₁, h₂, ↓reduceDIte] at h
      have hval := congrArg Fin.val h
      dsimp at hval
      exact Fin.ext (by omega)

@[simp] theorem compEmb₂_apply {inW midQ outC outQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ outC outQ) (j : Fin C₂.width) :
    compEmb₂ C₁ C₂ j =
      if h : ∃ i, C₂.inWires i = j then ⟨(C₁.outQWires h.choose).val, by omega⟩
      else ⟨C₁.width + j.val, by omega⟩ := rfl

theorem compEmb₂_inWires {inW midQ outC outQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ outC outQ) (i : Fin midQ) :
    compEmb₂ C₁ C₂ (C₂.inWires i) = compEmb₁ C₁ C₂ (C₁.outQWires i) := by
  have hex : ∃ k, C₂.inWires k = C₂.inWires i := ⟨i, rfl⟩
  apply Fin.ext
  simp only [compEmb₂_apply, compEmb₁, hex, ↓reduceDIte, Fin.castAddEmb_apply, Fin.val_castAdd]
  rw [C₂.inWires.injective hex.choose_spec]

theorem compEmb₂_not_inWires {inW midQ outC outQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ outC outQ) {j : Fin C₂.width}
    (hj : ¬∃ i, C₂.inWires i = j) :
    compEmb₂ C₁ C₂ j = ⟨C₁.width + j.val, by omega⟩ := by
  simp [compEmb₂_apply, hj]

/-- Sequential composition of `C₁ : QCircuit inW 0 midQ` followed by
`C₂ : QCircuit midQ outC outQ`. -/
noncomputable abbrev comp {inW midQ outC outQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ outC outQ) : QCircuit inW outC outQ where
  width := C₁.width + C₂.width
  gates := C₁.gates.map (mapGateCode (compEmb₁ C₁ C₂)) ++
    C₂.gates.map (mapGateCode (compEmb₂ C₁ C₂))
  inWires := C₁.inWires.trans (compEmb₁ C₁ C₂)
  outCWires := C₂.outCWires.trans (compEmb₂ C₁ C₂)
  outQWires := C₂.outQWires.trans (compEmb₂ C₁ C₂)
  out_disjoint i j h := C₂.out_disjoint i j ((compEmb₂ C₁ C₂).injective h)
  wellFormed g hg := by
    rcases List.mem_append.mp hg with hg₁ | hg₂
    · rcases List.mem_map.mp hg₁ with ⟨g₀, hg₀, rfl⟩
      exact wellFormed_mapGateCode (compEmb₁ C₁ C₂) (C₁.wellFormed g₀ hg₀)
    · rcases List.mem_map.mp hg₂ with ⟨g₀, hg₀, rfl⟩
      exact wellFormed_mapGateCode (compEmb₂ C₁ C₂) (C₂.wellFormed g₀ hg₀)

theorem comp_width {inW midQ outC outQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ outC outQ) :
    (C₁.comp C₂).width = C₁.width + C₂.width := rfl

theorem comp_gates_length {inW midQ outC outQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ outC outQ) :
    (C₁.comp C₂).gates.length = C₁.gates.length + C₂.gates.length := by
  simp

private theorem comp_unitary {inW midQ outC outQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ outC outQ) :
    (C₁.comp C₂).unitary.1 =
      (Circuit.matrix ((Circuit.ofCodes C₂.width C₂.gates).mapWires (compEmb₂ C₁ C₂))).1 *
      (Circuit.matrix ((Circuit.ofCodes C₁.width C₁.gates).mapWires (compEmb₁ C₁ C₂))).1 := by
  rw [unitary_eq_matrix]
  simp only [comp, Circuit.ofCodes_append, Circuit.matrix_append,
    ofCodes_map_mapGateCode _ C₁.wellFormed, ofCodes_map_mapGateCode _ C₂.wellFormed,
    Submonoid.coe_mul]

private def compUnusedWire {inW midQ outC outQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ outC outQ) (i : Fin midQ) :
    Fin (C₁.width + C₂.width) :=
  ⟨C₁.width + (C₂.inWires i).val, by omega⟩

private theorem compUnusedWire_not_mem_compEmb₁ {inW midQ outC outQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ outC outQ) (i : Fin midQ) :
    ¬∃ w, compEmb₁ C₁ C₂ w = compUnusedWire C₁ C₂ i := by
  rintro ⟨w, hw⟩
  have hval := congrArg Fin.val hw
  simp only [compEmb₁, compUnusedWire, Fin.castAddEmb_apply, Fin.val_castAdd] at hval
  omega

private theorem compUnusedWire_not_mem_compEmb₂ {inW midQ outC outQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ outC outQ) (i : Fin midQ) :
    ¬∃ w, compEmb₂ C₁ C₂ w = compUnusedWire C₁ C₂ i := by
  rintro ⟨w, hw⟩
  by_cases h : ∃ k, C₂.inWires k = w
  · simp only [compEmb₂_apply, h, ↓reduceDIte] at hw
    have hval := congrArg Fin.val hw
    dsimp [compUnusedWire] at hval
    have hlt := (C₁.outQWires h.choose).isLt
    omega
  · rw [compEmb₂_not_inWires C₁ C₂ h] at hw
    have hval := congrArg Fin.val hw
    dsimp [compUnusedWire] at hval
    have hw_eq : w = C₂.inWires i := Fin.ext (by omega)
    exact h ⟨i, hw_eq.symm⟩

private theorem compEmb₁_garbage_not_mem_compEmb₂ {inW midQ outC outQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ outC outQ) (j : C₁.Garbage) :
    ¬∃ w, compEmb₂ C₁ C₂ w = compEmb₁ C₁ C₂ j.1 := by
  rintro ⟨w, hw⟩
  by_cases h : ∃ k, C₂.inWires k = w
  · simp only [compEmb₂_apply, compEmb₁, h, ↓reduceDIte, Fin.castAddEmb_apply] at hw
    have hval := congrArg Fin.val hw
    have hfin : C₁.outQWires h.choose = j.1 := Fin.ext hval
    exact j.2 ⟨Sum.inr h.choose, hfin⟩
  · rw [compEmb₂_not_inWires C₁ C₂ h] at hw
    have hval := congrArg Fin.val hw
    simp only [compEmb₁, Fin.castAddEmb_apply, Fin.val_castAdd] at hval
    have hlt := j.1.isLt
    omega

/-- Equivalence partitioning `(C₁.comp C₂).Garbage` into `C₁.Garbage`, `C₂.Garbage`, and the
`midQ` unused wires in the upper block. -/
private noncomputable def compGarbageEquiv {inW midQ outC outQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ outC outQ) :
    (C₁.comp C₂).Garbage ≃ (C₁.Garbage ⊕ C₂.Garbage) ⊕ Fin midQ where
  toFun w :=
    if h1 : w.1.val < C₁.width then
      if hq : ∃ i, C₁.outQWires i = ⟨w.1.val, h1⟩ then
        Sum.inl (Sum.inr ⟨C₂.inWires hq.choose, fun ⟨s, hs⟩ ↦ w.2 ⟨s, by
          have hcomp : compEmb₂ C₁ C₂ (C₂.inWires hq.choose) = w.1 := by
            rw [compEmb₂_inWires]
            exact Fin.ext (by simp [compEmb₁, hq.choose_spec])
          cases s with
          | inl a => exact (congrArg (compEmb₂ C₁ C₂) hs).trans hcomp
          | inr a => exact (congrArg (compEmb₂ C₁ C₂) hs).trans hcomp⟩⟩)
      else
        Sum.inl (Sum.inl ⟨⟨w.1.val, h1⟩, fun ⟨s, hs⟩ ↦ by
          cases s with
          | inl i => exact Fin.elim0 i
          | inr i => exact hq ⟨i, hs⟩⟩)
    else
      if hi : ∃ i, C₂.inWires i = ⟨w.1.val - C₁.width, by
          have hw : w.1.val < C₁.width + C₂.width := w.1.isLt; omega⟩ then
        Sum.inr hi.choose
      else
        Sum.inl (Sum.inr ⟨⟨w.1.val - C₁.width, by
            have hw : w.1.val < C₁.width + C₂.width := w.1.isLt; omega⟩, fun ⟨s, hs⟩ ↦ w.2 ⟨s, by
          have hcomp : compEmb₂ C₁ C₂ ⟨w.1.val - C₁.width, by
              have hw : w.1.val < C₁.width + C₂.width := w.1.isLt; omega⟩ = w.1 := by
            rw [compEmb₂_not_inWires C₁ C₂ hi]
            exact Fin.ext (by dsimp; omega)
          cases s with
          | inl a => exact (congrArg (compEmb₂ C₁ C₂) hs).trans hcomp
          | inr a => exact (congrArg (compEmb₂ C₁ C₂) hs).trans hcomp⟩⟩)
  invFun
    | Sum.inl (Sum.inl g₁) =>
      ⟨compEmb₁ C₁ C₂ g₁.1, fun ⟨s, hs⟩ ↦ by
        cases s with
        | inl a => exact compEmb₁_garbage_not_mem_compEmb₂ C₁ C₂ g₁ ⟨C₂.outCWires a, hs⟩
        | inr a => exact compEmb₁_garbage_not_mem_compEmb₂ C₁ C₂ g₁ ⟨C₂.outQWires a, hs⟩⟩
    | Sum.inl (Sum.inr g₂) =>
      ⟨compEmb₂ C₁ C₂ g₂.1, fun ⟨s, hs⟩ ↦ by
        cases s with
        | inl a => exact g₂.2 ⟨Sum.inl a, (compEmb₂ C₁ C₂).injective hs⟩
        | inr a => exact g₂.2 ⟨Sum.inr a, (compEmb₂ C₁ C₂).injective hs⟩⟩
    | Sum.inr i =>
      ⟨compUnusedWire C₁ C₂ i, fun ⟨s, hs⟩ ↦ by
        cases s with
        | inl a => exact compUnusedWire_not_mem_compEmb₂ C₁ C₂ i ⟨C₂.outCWires a, hs⟩
        | inr a => exact compUnusedWire_not_mem_compEmb₂ C₁ C₂ i ⟨C₂.outQWires a, hs⟩⟩
  left_inv w := by
    apply Subtype.ext
    by_cases h1 : w.1.val < C₁.width
    · simp only [h1, ↓reduceDIte]
      by_cases hq : ∃ i, C₁.outQWires i = ⟨w.1.val, h1⟩
      · simp only [hq, ↓reduceDIte]
        rw [compEmb₂_inWires]
        exact Fin.ext (by simp [compEmb₁, hq.choose_spec])
      · simp only [hq, ↓reduceDIte]
        exact Fin.ext (by simp [compEmb₁])
    · simp only [h1, ↓reduceDIte]
      have hwlt : w.1.val - C₁.width < C₂.width := by
        have hw : w.1.val < C₁.width + C₂.width := w.1.isLt; omega
      by_cases hi : ∃ i, C₂.inWires i = ⟨w.1.val - C₁.width, hwlt⟩
      · simp only [hi, ↓reduceDIte]
        have hval := congrArg Fin.val hi.choose_spec
        dsimp at hval
        exact Fin.ext (by dsimp [compUnusedWire]; omega)
      · simp only [hi, ↓reduceDIte]
        rw [compEmb₂_not_inWires C₁ C₂ hi]
        exact Fin.ext (by dsimp; omega)
  right_inv x := by
    rcases x with (g₁ | g₂) | i
    · have hlt : (compEmb₁ C₁ C₂ g₁.1).val < C₁.width := g₁.1.isLt
      have hq : ¬∃ i, C₁.outQWires i = ⟨(compEmb₁ C₁ C₂ g₁.1).val, hlt⟩ := by
        rintro ⟨i, hi⟩
        exact g₁.2 ⟨Sum.inr i, Fin.ext (congrArg Fin.val hi)⟩
      simp only [hlt, hq, ↓reduceDIte]
      congr 2
    · by_cases hi : ∃ k, C₂.inWires k = g₂.1
      · have hlt : (compEmb₂ C₁ C₂ g₂.1).val < C₁.width := by
          simp only [compEmb₂_apply, hi, ↓reduceDIte]
          exact (C₁.outQWires hi.choose).isLt
        have hq : ∃ i, C₁.outQWires i = ⟨(compEmb₂ C₁ C₂ g₂.1).val, hlt⟩ := by
          refine ⟨hi.choose, Fin.ext ?_⟩
          simp [compEmb₂_apply, hi]
        simp only [hlt, hq, ↓reduceDIte]
        congr 2
        apply Subtype.ext
        dsimp only
        have hch : hq.choose = hi.choose := by
          apply C₁.outQWires.injective
          rw [hq.choose_spec]
          exact Fin.ext (by simp [compEmb₂_apply, hi])
        rw [hch, hi.choose_spec]
      · have hnotlt : ¬((compEmb₂ C₁ C₂ g₂.1).val < C₁.width) := by
          rw [compEmb₂_not_inWires C₁ C₂ hi]; dsimp; omega
        have hnoti : ¬∃ i, C₂.inWires i = ⟨(compEmb₂ C₁ C₂ g₂.1).val - C₁.width, by
            rw [compEmb₂_not_inWires C₁ C₂ hi]; dsimp; omega⟩ := by
          rintro ⟨i, hi'⟩
          apply hi
          refine ⟨i, hi'.trans (Fin.ext ?_)⟩
          dsimp only
          rw [compEmb₂_not_inWires C₁ C₂ hi]; dsimp; omega
        simp only [hnotlt, hnoti, ↓reduceDIte]
        congr 2
        apply Subtype.ext
        apply Fin.ext
        dsimp only
        rw [compEmb₂_not_inWires C₁ C₂ hi]; dsimp; omega
    · have hnotlt : ¬((compUnusedWire C₁ C₂ i).val < C₁.width) := by
        dsimp [compUnusedWire]; omega
      have hex : ∃ k, C₂.inWires k = ⟨(compUnusedWire C₁ C₂ i).val - C₁.width, by
          dsimp [compUnusedWire]; omega⟩ :=
        ⟨i, Fin.ext (by dsimp [compUnusedWire]; omega)⟩
      simp only [hnotlt, hex, ↓reduceDIte]
      congr 1
      apply C₂.inWires.injective
      rw [hex.choose_spec]
      exact Fin.ext (by dsimp [compUnusedWire]; omega)

private theorem comp_isometry_of_unused_true {inW midQ outC outQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ outC outQ)
    (y : Fin (C₁.width + C₂.width) → Bool) (x : Fin inW → Bool)
    (i : Fin midQ) (hy : y (compUnusedWire C₁ C₂ i) = true) :
    (C₁.comp C₂).isometry y x = 0 := by
  rw [(C₁.comp C₂).isometry_apply y x, comp_unitary, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  simp only [Circuit.matrix_mapWires]
  by_cases h2 : AgreeOff (compEmb₂ C₁ C₂) y z
  · by_cases h1 : AgreeOff (compEmb₁ C₁ C₂) z (glue (C₁.comp C₂).inWires x (bitZero _))
    · have hz1 : y (compUnusedWire C₁ C₂ i) = z (compUnusedWire C₁ C₂ i) :=
        h2 (compUnusedWire C₁ C₂ i) (fun w hw ↦ compUnusedWire_not_mem_compEmb₂ C₁ C₂ i ⟨w, hw⟩)
      have hz2 : z (compUnusedWire C₁ C₂ i) =
          glue (C₁.comp C₂).inWires x (bitZero _) (compUnusedWire C₁ C₂ i) :=
        h1 (compUnusedWire C₁ C₂ i) (fun w hw ↦ compUnusedWire_not_mem_compEmb₁ C₁ C₂ i ⟨w, hw⟩)
      have hw0 : glue (C₁.comp C₂).inWires x (bitZero _) (compUnusedWire C₁ C₂ i) = false :=
        glue_of_not _ _ _ fun k hk ↦ compUnusedWire_not_mem_compEmb₁ C₁ C₂ i ⟨C₁.inWires k, hk⟩
      rw [hy, hz2, hw0] at hz1
      exact Bool.noConfusion hz1
    · simp [h1]
  · simp [h2]

private theorem comp_isometry_of_unused_false {inW midQ outC outQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ outC outQ)
    (y : Fin (C₁.width + C₂.width) → Bool) (x : Fin inW → Bool)
    (hy : ∀ i : Fin midQ, y (compUnusedWire C₁ C₂ i) = false) :
    (C₁.comp C₂).isometry y x =
      ∑ m : Fin midQ → Bool,
        C₂.isometry (y ∘ compEmb₂ C₁ C₂) m *
          C₁.krausOp Fin.elim0 (fun g₁ ↦ y (compEmb₁ C₁ C₂ g₁.1)) m x := by
  classical
  let w₀ : Fin (C₁.width + C₂.width) → Bool := glue (C₁.comp C₂).inWires x (bitZero _)
  let zOf (m : Fin midQ → Bool) : Fin (C₁.width + C₂.width) → Bool := fun w ↦
    if h1 : w.val < C₁.width then
      if hq : ∃ i, C₁.outQWires i = ⟨w.val, h1⟩ then m hq.choose
      else y w
    else false
  have hzOf_inj : Function.Injective zOf := by
    intro m₁ m₂ hm
    funext i
    have h := congrFun hm (compEmb₁ C₁ C₂ (C₁.outQWires i))
    have hlt : (compEmb₁ C₁ C₂ (C₁.outQWires i)).val < C₁.width := (C₁.outQWires i).isLt
    have hq : ∃ k, C₁.outQWires k = ⟨(compEmb₁ C₁ C₂ (C₁.outQWires i)).val, hlt⟩ :=
      ⟨i, Fin.ext rfl⟩
    simp only [zOf, hlt, hq, ↓reduceDIte] at h
    have hch : hq.choose = i := C₁.outQWires.injective (hq.choose_spec.trans (Fin.ext rfl))
    simpa [hch] using h
  have hw0_comp1 : w₀ ∘ compEmb₁ C₁ C₂ = glue C₁.inWires x (bitZero C₁.width) := by
    funext w
    by_cases h : ∃ i, C₁.inWires i = w
    · rcases h with ⟨i, rfl⟩
      have hL : w₀ (compEmb₁ C₁ C₂ (C₁.inWires i)) = x i :=
        glue_apply_emb (C₁.inWires.trans (compEmb₁ C₁ C₂)) x (bitZero _) i
      have hR : glue C₁.inWires x (bitZero C₁.width) (C₁.inWires i) = x i :=
        glue_apply_emb C₁.inWires x (bitZero C₁.width) i
      exact hL.trans hR.symm
    · have hL : w₀ (compEmb₁ C₁ C₂ w) = false :=
        glue_of_not (C₁.inWires.trans (compEmb₁ C₁ C₂)) x (bitZero _) fun i hi ↦
          h ⟨i, (compEmb₁ C₁ C₂).injective hi⟩
      have hR : glue C₁.inWires x (bitZero C₁.width) w = false :=
        glue_of_not C₁.inWires x (bitZero C₁.width) fun i hi ↦ h ⟨i, hi⟩
      exact hL.trans hR.symm
  have hzOf_agree1 (m : Fin midQ → Bool) : AgreeOff (compEmb₁ C₁ C₂) (zOf m) w₀ := by
    intro w hw
    have hnotlt : ¬(w.val < C₁.width) := fun hlt ↦ hw ⟨w.val, hlt⟩ (Fin.ext rfl)
    have hz : zOf m w = false := by simp [zOf, hnotlt]
    have hw' : w₀ w = false :=
      glue_of_not _ _ _ fun i hi ↦ hw (C₁.inWires i) hi
    exact hz.trans hw'.symm
  have hzOf_agree2 (m : Fin midQ → Bool) : AgreeOff (compEmb₂ C₁ C₂) y (zOf m) := by
    intro w hw
    by_cases h1 : w.val < C₁.width
    · have hq : ¬∃ i, C₁.outQWires i = ⟨w.val, h1⟩ := by
        rintro ⟨i, hi⟩
        apply hw (C₂.inWires i)
        rw [compEmb₂_inWires]
        exact Fin.ext (by simp [compEmb₁, hi])
      simp [zOf, h1, hq]
    · have hz : zOf m w = false := by simp [zOf, h1]
      have hi : ∃ i, C₂.inWires i = ⟨w.val - C₁.width, by omega⟩ := by
        by_contra hnot
        apply hw ⟨w.val - C₁.width, by omega⟩
        rw [compEmb₂_not_inWires C₁ C₂ hnot]
        exact Fin.ext (by dsimp; omega)
      rcases hi with ⟨i, hi⟩
      have hval := congrArg Fin.val hi
      dsimp at hval
      have hw_eq : w = compUnusedWire C₁ C₂ i := Fin.ext (by dsimp [compUnusedWire]; omega)
      rw [hz, hw_eq, hy i]
  have hzOf_comp1 (m : Fin midQ → Bool) :
      zOf m ∘ compEmb₁ C₁ C₂ =
        C₁.outSplitEquiv.symm ((Fin.elim0, m), fun g₁ ↦ y (compEmb₁ C₁ C₂ g₁.1)) := by
    funext w
    have hlt : (compEmb₁ C₁ C₂ w).val < C₁.width := w.isLt
    by_cases hq : ∃ i, C₁.outQWires i = w
    · rcases hq with ⟨i, rfl⟩
      have hq' : ∃ k, C₁.outQWires k = ⟨(compEmb₁ C₁ C₂ (C₁.outQWires i)).val, hlt⟩ :=
        ⟨i, Fin.ext rfl⟩
      have hL : zOf m (compEmb₁ C₁ C₂ (C₁.outQWires i)) = m i := by
        simp only [zOf, hlt, hq', ↓reduceDIte]
        rw [C₁.outQWires.injective (hq'.choose_spec.trans (Fin.ext rfl))]
      have hR := C₁.outSplitEquiv_symm_outQ Fin.elim0 m (fun g₁ ↦ y (compEmb₁ C₁ C₂ g₁.1)) i
      exact hL.trans hR.symm
    · have hq' : ¬∃ k, C₁.outQWires k = ⟨(compEmb₁ C₁ C₂ w).val, hlt⟩ := by
        rintro ⟨k, hk⟩
        exact hq ⟨k, Fin.ext (congrArg Fin.val hk)⟩
      have hL : zOf m (compEmb₁ C₁ C₂ w) = y (compEmb₁ C₁ C₂ w) := by simp [zOf, hlt, hq']
      have hw : ¬∃ s, C₁.outWires s = w := by
        rintro ⟨s, hs⟩
        cases s with
        | inl i => exact Fin.elim0 i
        | inr i => exact hq ⟨i, hs⟩
      have hR := C₁.outSplitEquiv_symm_garbage Fin.elim0 m
        (fun g₁ ↦ y (compEmb₁ C₁ C₂ g₁.1)) ⟨w, hw⟩
      exact hL.trans hR.symm
  have hzOf_comp2 (m : Fin midQ → Bool) :
      zOf m ∘ compEmb₂ C₁ C₂ = glue C₂.inWires m (bitZero C₂.width) := by
    funext j
    by_cases hi : ∃ i, C₂.inWires i = j
    · rcases hi with ⟨i, rfl⟩
      rw [Function.comp_apply, compEmb₂_inWires, glue_apply_emb]
      have hlt : (compEmb₁ C₁ C₂ (C₁.outQWires i)).val < C₁.width := (C₁.outQWires i).isLt
      have hq : ∃ k, C₁.outQWires k = ⟨(compEmb₁ C₁ C₂ (C₁.outQWires i)).val, hlt⟩ :=
        ⟨i, Fin.ext rfl⟩
      simp only [zOf, hlt, hq, ↓reduceDIte]
      rw [C₁.outQWires.injective (hq.choose_spec.trans (Fin.ext rfl))]
    · rw [Function.comp_apply, compEmb₂_not_inWires C₁ C₂ hi,
        glue_of_not _ _ _ fun i h ↦ hi ⟨i, h⟩]
      have hnotlt : ¬(C₁.width + j.val < C₁.width) := by omega
      simp [zOf, hnotlt]
  have hterm_eq (m : Fin midQ → Bool) :
      (Circuit.matrix ((Circuit.ofCodes C₂.width C₂.gates).mapWires (compEmb₂ C₁ C₂))).1 y (zOf m) *
        (Circuit.matrix ((Circuit.ofCodes C₁.width C₁.gates).mapWires (compEmb₁ C₁ C₂))).1
          (zOf m) w₀ =
      C₂.isometry (y ∘ compEmb₂ C₁ C₂) m *
        C₁.krausOp Fin.elim0 (fun g₁ ↦ y (compEmb₁ C₁ C₂ g₁.1)) m x := by
    simp only [Circuit.matrix_mapWires, hzOf_agree2 m, hzOf_agree1 m,
      ↓reduceIte, hzOf_comp2 m, hzOf_comp1 m, hw0_comp1, isometry_apply, krausOp_apply,
      unitary_eq_matrix]
  rw [(C₁.comp C₂).isometry_apply y x, comp_unitary, Matrix.mul_apply]
  have hsub :
      (∑ z : Fin (C₁.width + C₂.width) → Bool,
          (Circuit.matrix ((Circuit.ofCodes C₂.width C₂.gates).mapWires (compEmb₂ C₁ C₂))).1 y z *
            (Circuit.matrix ((Circuit.ofCodes C₁.width C₁.gates).mapWires (compEmb₁ C₁ C₂))).1
              z w₀) =
        ∑ z ∈ Finset.univ.image zOf,
          (Circuit.matrix ((Circuit.ofCodes C₂.width C₂.gates).mapWires (compEmb₂ C₁ C₂))).1 y z *
            (Circuit.matrix ((Circuit.ofCodes C₁.width C₁.gates).mapWires (compEmb₁ C₁ C₂))).1
              z w₀ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hznot ↦ ?_
    simp only [Circuit.matrix_mapWires]
    by_cases h2 : AgreeOff (compEmb₂ C₁ C₂) y z
    · by_cases h1 : AgreeOff (compEmb₁ C₁ C₂) z w₀
      · exfalso
        apply hznot
        refine Finset.mem_image.mpr ⟨fun i ↦ z (compEmb₁ C₁ C₂ (C₁.outQWires i)), Finset.mem_univ _,
          funext fun w ↦ ?_⟩
        by_cases hlt : w.val < C₁.width
        · by_cases hq : ∃ i, C₁.outQWires i = ⟨w.val, hlt⟩
          · simp only [zOf, hlt, hq, ↓reduceDIte]
            congr 1
            exact Fin.ext (by simp [compEmb₁, hq.choose_spec])
          · simp only [zOf, hlt, hq, ↓reduceDIte]
            apply h2 w
            intro j hj
            by_cases hi : ∃ i, C₂.inWires i = j
            · simp only [compEmb₂_apply, hi, ↓reduceDIte] at hj
              have hval := congrArg Fin.val hj
              exact hq ⟨hi.choose, Fin.ext hval⟩
            · rw [compEmb₂_not_inWires C₁ C₂ hi] at hj
              have hval := congrArg Fin.val hj
              dsimp at hval
              omega
        · simp only [zOf, hlt, ↓reduceDIte]
          have hnot1 : ∀ u, compEmb₁ C₁ C₂ u ≠ w := by
            intro u hu
            have hval := congrArg Fin.val hu
            simp only [compEmb₁, Fin.castAddEmb_apply, Fin.val_castAdd] at hval
            have := u.isLt
            omega
          have hw0 : w₀ w = false :=
            glue_of_not _ _ _ fun i hi ↦ hnot1 (C₁.inWires i) hi
          exact ((h1 w hnot1).trans hw0).symm
      · simp [h1]
    · simp [h2]
  rw [hsub, Finset.sum_image (fun a _ b _ h ↦ hzOf_inj h)]
  exact Finset.sum_congr rfl fun m _ ↦ hterm_eq m

private theorem comp_krausOp_eq {inW midQ outC outQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ outC outQ)
    (x' : Fin outC → Bool) (g : (C₁.comp C₂).Garbage → Bool) :
    (C₁.comp C₂).krausOp x' g =
      if ∀ i : Fin midQ, g ((compGarbageEquiv C₁ C₂).symm (Sum.inr i)) = false then
        C₂.krausOp x' (fun g₂ ↦ g ((compGarbageEquiv C₁ C₂).symm (Sum.inl (Sum.inr g₂)))) *
          C₁.krausOp Fin.elim0 (fun g₁ ↦ g ((compGarbageEquiv C₁ C₂).symm (Sum.inl (Sum.inl g₁))))
      else 0 := by
  classical
  set yOf := fun q ↦ (C₁.comp C₂).outSplitEquiv.symm ((x', q), g)
  by_cases hu : ∀ i : Fin midQ, g ((compGarbageEquiv C₁ C₂).symm (Sum.inr i)) = false
  · rw [ite_eq_left hu]
    ext q x
    have hyu : ∀ i : Fin midQ, yOf q (compUnusedWire C₁ C₂ i) = false := fun i ↦ by
      have h := (C₁.comp C₂).outSplitEquiv_symm_garbage x' q g
        ((compGarbageEquiv C₁ C₂).symm (Sum.inr i))
      simpa [yOf, compGarbageEquiv] using h.trans (hu i)
    have hcomp2 : yOf q ∘ compEmb₂ C₁ C₂ =
        C₂.outSplitEquiv.symm ((x', q),
          fun g₂ ↦ g ((compGarbageEquiv C₁ C₂).symm (Sum.inl (Sum.inr g₂)))) := by
      funext j
      by_cases hc : ∃ i, C₂.outCWires i = j
      · rcases hc with ⟨i, rfl⟩
        have hL := (C₁.comp C₂).outSplitEquiv_symm_outC x' q g i
        have hR := C₂.outSplitEquiv_symm_outC x' q
          (fun g₂ ↦ g ((compGarbageEquiv C₁ C₂).symm (Sum.inl (Sum.inr g₂)))) i
        exact hL.trans hR.symm
      · by_cases hq : ∃ i, C₂.outQWires i = j
        · rcases hq with ⟨i, rfl⟩
          have hL := (C₁.comp C₂).outSplitEquiv_symm_outQ x' q g i
          have hR := C₂.outSplitEquiv_symm_outQ x' q
            (fun g₂ ↦ g ((compGarbageEquiv C₁ C₂).symm (Sum.inl (Sum.inr g₂)))) i
          exact hL.trans hR.symm
        · have hj : ¬∃ s, C₂.outWires s = j := by
            rintro ⟨s, hs⟩
            cases s with
            | inl i => exact hc ⟨i, hs⟩
            | inr i => exact hq ⟨i, hs⟩
          have hL := (C₁.comp C₂).outSplitEquiv_symm_garbage x' q g
            ((compGarbageEquiv C₁ C₂).symm (Sum.inl (Sum.inr ⟨j, hj⟩)))
          have hR := C₂.outSplitEquiv_symm_garbage x' q
            (fun g₂ ↦ g ((compGarbageEquiv C₁ C₂).symm (Sum.inl (Sum.inr g₂)))) ⟨j, hj⟩
          simpa [yOf, compGarbageEquiv] using hL.trans hR.symm
    have hcomp1 : (fun g₁ : C₁.Garbage ↦ yOf q (compEmb₁ C₁ C₂ g₁.1)) =
        fun g₁ ↦ g ((compGarbageEquiv C₁ C₂).symm (Sum.inl (Sum.inl g₁))) := by
      funext g₁
      simpa [yOf, compGarbageEquiv] using (C₁.comp C₂).outSplitEquiv_symm_garbage x' q g
        ((compGarbageEquiv C₁ C₂).symm (Sum.inl (Sum.inl g₁)))
    rw [krausOp_apply, comp_isometry_of_unused_false C₁ C₂ (yOf q) x hyu, hcomp2, hcomp1,
      Matrix.mul_apply]
    simp only [krausOp_apply]
  · simp only [hu, ↓reduceIte]
    push Not at hu
    rcases hu with ⟨i, hi⟩
    have hi_true : g ((compGarbageEquiv C₁ C₂).symm (Sum.inr i)) = true := by
      cases h : g ((compGarbageEquiv C₁ C₂).symm (Sum.inr i))
      · exact (hi h).elim
      · rfl
    ext q x
    have hy : yOf q (compUnusedWire C₁ C₂ i) = true := by
      have h := (C₁.comp C₂).outSplitEquiv_symm_garbage x' q g
        ((compGarbageEquiv C₁ C₂).symm (Sum.inr i))
      simpa [yOf, compGarbageEquiv] using h.trans hi_true
    rw [krausOp_apply]
    exact comp_isometry_of_unused_true C₁ C₂ (yOf q) x i hy

/-- **Reference-extended sequential composition theorem**: running `C₁` followed by `C₂` on a
bipartite state `ρ` equals applying `C₂` to the output of `C₁` on `ρ`. -/
theorem evalBranchWithRef_comp {inW midQ outC outQ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ outC outQ)
    (ρ : Matrix (κ × (Fin inW → Bool)) (κ × (Fin inW → Bool)) ℂ) (x' : Fin outC → Bool) :
    (C₁.comp C₂).evalBranchWithRef ρ x' =
      C₂.evalBranchWithRef (C₁.evalChannelWithRef ρ) x' := by
  classical
  let eG : ((C₁.comp C₂).Garbage → Bool) ≃
      ((C₁.Garbage → Bool) × (C₂.Garbage → Bool)) × (Fin midQ → Bool) :=
    (Equiv.arrowCongr (compGarbageEquiv C₁ C₂) (Equiv.refl Bool)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ _) (Equiv.refl _)))
  have hK (p : ((C₁.Garbage → Bool) × (C₂.Garbage → Bool)) × (Fin midQ → Bool)) :
      (C₁.comp C₂).krausOp x' (eG.symm p) =
        if p.2 = fun _ ↦ false then
          C₂.krausOp x' p.1.2 * C₁.krausOp Fin.elim0 p.1.1
        else 0 := by
    rw [comp_krausOp_eq]
    have hcond : (∀ i : Fin midQ, eG.symm p ((compGarbageEquiv C₁ C₂).symm (Sum.inr i)) = false) ↔
        p.2 = fun _ ↦ false := by
      constructor
      · intro h
        funext i
        have hi := h i
        simpa [eG, Equiv.sumArrowEquivProdArrow] using hi
      · intro h i
        simp [eG, Equiv.sumArrowEquivProdArrow, h]
    have h1 : (fun g₁ ↦ eG.symm p ((compGarbageEquiv C₁ C₂).symm (Sum.inl (Sum.inl g₁)))) =
        p.1.1 := by funext g₁; simp [eG, Equiv.sumArrowEquivProdArrow]
    have h2 : (fun g₂ ↦ eG.symm p ((compGarbageEquiv C₁ C₂).symm (Sum.inl (Sum.inr g₂)))) =
        p.1.2 := by funext g₂; simp [eG, Equiv.sumArrowEquivProdArrow]
    by_cases hp : p.2 = fun _ ↦ false
    · rw [ite_eq_left (hcond.mpr hp), ite_eq_left hp, h1, h2]
    · rw [ite_eq_right (mt hcond.mp hp), ite_eq_right hp]
  rw [evalBranchWithRef_eq_sum, ← Equiv.sum_comp eG.symm]
  simp_rw [hK]
  rw [Fintype.sum_prod_type]
  have hinner (ab : (C₁.Garbage → Bool) × (C₂.Garbage → Bool)) :
      (∑ u : Fin midQ → Bool,
          ((1 : Matrix κ κ ℂ) ⊗ₖ (if u = fun _ ↦ false then
              C₂.krausOp x' ab.2 * C₁.krausOp Fin.elim0 ab.1 else 0)) * ρ *
            ((1 : Matrix κ κ ℂ) ⊗ₖ (if u = fun _ ↦ false then
              C₂.krausOp x' ab.2 * C₁.krausOp Fin.elim0 ab.1 else 0))ᴴ) =
        ((1 : Matrix κ κ ℂ) ⊗ₖ (C₂.krausOp x' ab.2 * C₁.krausOp Fin.elim0 ab.1)) * ρ *
          ((1 : Matrix κ κ ℂ) ⊗ₖ (C₂.krausOp x' ab.2 * C₁.krausOp Fin.elim0 ab.1))ᴴ := by
    rw [Fintype.sum_eq_single (fun _ ↦ false)]
    · simp
    · intro u hu; simp [hu]
  simp_rw [hinner]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [evalChannelWithRef_eq_evalBranchWithRef, evalBranchWithRef_eq_sum]
  refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
  have hL : (1 : Matrix κ κ ℂ) ⊗ₖ (C₂.krausOp x' g₂ * C₁.krausOp Fin.elim0 g₁) =
      ((1 : Matrix κ κ ℂ) ⊗ₖ C₂.krausOp x' g₂) *
        ((1 : Matrix κ κ ℂ) ⊗ₖ C₁.krausOp Fin.elim0 g₁) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hL, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Sequential composition law for `evalBranch`. -/
theorem evalBranch_comp {inW midQ outC outQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ outC outQ)
    (ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) (x' : Fin outC → Bool) :
    (C₁.comp C₂).evalBranch ρ x' = C₂.evalBranch (C₁.evalChannel ρ) x' := by
  have h := evalBranchWithRef_comp (κ := Unit) C₁ C₂ ((1 : Matrix Unit Unit ℂ) ⊗ₖ ρ) x'
  simp only [evalChannelWithRef_eq_evalBranchWithRef, evalBranchWithRef_kronecker] at h
  ext q₁ q₂
  have h' := congrFun (congrFun h ((), q₁)) ((), q₂)
  simpa [evalChannel_eq_evalBranch] using h'

/-- Sequential composition law for `evalChannel`. -/
theorem evalChannel_comp {inW midQ outQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ 0 outQ)
    (ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) :
    (C₁.comp C₂).evalChannel ρ = C₂.evalChannel (C₁.evalChannel ρ) := by
  rw [evalChannel_eq_evalBranch, evalChannel_eq_evalBranch]
  exact evalBranch_comp C₁ C₂ ρ Fin.elim0

/-- Sequential composition law for `outcomeProb`. -/
theorem outcomeProb_comp {inW midQ outC outQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ outC outQ)
    (ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) (x' : Fin outC → Bool) :
    (C₁.comp C₂).outcomeProb ρ x' = C₂.outcomeProb (C₁.evalChannel ρ) x' := by
  simp [outcomeProb_eq_re_trace, evalBranch_comp]

/-- Sequential composition law for `acceptProb`. -/
theorem acceptProb_comp {inW midQ : ℕ}
    (C₁ : QCircuit inW 0 midQ) (C₂ : QCircuit midQ 1 0)
    (ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) :
    (C₁.comp C₂).acceptProb ρ = C₂.acceptProb (C₁.evalChannel ρ) := by
  rw [acceptProb_eq_outcomeProb, acceptProb_eq_outcomeProb]
  exact outcomeProb_comp C₁ C₂ ρ _

/-! ### Parallel tensor composition `QCircuit.tensor` -/

/-- Parallel tensor composition of `C₁ : QCircuit in₁ 0 outQ₁` and
`C₂ : QCircuit in₂ outC₂ outQ₂` on disjoint qubit blocks. -/
abbrev tensor {in₁ outQ₁ in₂ outC₂ outQ₂ : ℕ}
    (C₁ : QCircuit in₁ 0 outQ₁) (C₂ : QCircuit in₂ outC₂ outQ₂) :
    QCircuit (in₁ + in₂) outC₂ (outQ₁ + outQ₂) where
  width := C₁.width + C₂.width
  gates := C₁.gates.map (mapGateCode (Fin.castAddEmb C₂.width)) ++
    C₂.gates.map (mapGateCode (Fin.natAddEmb C₁.width))
  inWires := splitEmb (C₁.inWires.trans (Fin.castAddEmb C₂.width))
    (C₂.inWires.trans (Fin.natAddEmb C₁.width))
    (fun i j ↦ castAdd_ne_natAdd C₁.width C₂.width (C₁.inWires i) (C₂.inWires j))
  outCWires := C₂.outCWires.trans (Fin.natAddEmb C₁.width)
  outQWires := splitEmb (C₁.outQWires.trans (Fin.castAddEmb C₂.width))
    (C₂.outQWires.trans (Fin.natAddEmb C₁.width))
    (fun i j ↦ castAdd_ne_natAdd C₁.width C₂.width (C₁.outQWires i) (C₂.outQWires j))
  out_disjoint i j h := by
    change Fin.natAddEmb C₁.width (C₂.outCWires i) =
      (if hj : j.val < outQ₁ then Fin.castAddEmb C₂.width (C₁.outQWires ⟨j.val, hj⟩)
       else Fin.natAddEmb C₁.width (C₂.outQWires ⟨j.val - outQ₁, by omega⟩)) at h
    by_cases hj : j.val < outQ₁
    · simp only [hj, ↓reduceDIte] at h
      exact castAdd_ne_natAdd C₁.width C₂.width _ _ h.symm
    · simp only [hj, ↓reduceDIte] at h
      exact C₂.out_disjoint i ⟨j.val - outQ₁, by omega⟩ ((Fin.natAddEmb C₁.width).injective h)
  wellFormed g hg := by
    rcases List.mem_append.mp hg with hg₁ | hg₂
    · rcases List.mem_map.mp hg₁ with ⟨g₀, hg₀, rfl⟩
      exact wellFormed_mapGateCode (Fin.castAddEmb C₂.width) (C₁.wellFormed g₀ hg₀)
    · rcases List.mem_map.mp hg₂ with ⟨g₀, hg₀, rfl⟩
      exact wellFormed_mapGateCode (Fin.natAddEmb C₁.width) (C₂.wellFormed g₀ hg₀)

theorem tensor_width {in₁ outQ₁ in₂ outC₂ outQ₂ : ℕ}
    (C₁ : QCircuit in₁ 0 outQ₁) (C₂ : QCircuit in₂ outC₂ outQ₂) :
    (C₁.tensor C₂).width = C₁.width + C₂.width := rfl

theorem tensor_gates_length {in₁ outQ₁ in₂ outC₂ outQ₂ : ℕ}
    (C₁ : QCircuit in₁ 0 outQ₁) (C₂ : QCircuit in₂ outC₂ outQ₂) :
    (C₁.tensor C₂).gates.length = C₁.gates.length + C₂.gates.length := by
  simp

theorem tensor_inWires_apply {in₁ outQ₁ in₂ outC₂ outQ₂ : ℕ}
    (C₁ : QCircuit in₁ 0 outQ₁) (C₂ : QCircuit in₂ outC₂ outQ₂) (k : Fin (in₁ + in₂)) :
    (C₁.tensor C₂).inWires k =
      if h : k.val < in₁ then Fin.castAddEmb C₂.width (C₁.inWires ⟨k.val, h⟩)
      else Fin.natAddEmb C₁.width (C₂.inWires ⟨k.val - in₁, by omega⟩) := rfl

theorem tensor_outQWires_apply {in₁ outQ₁ in₂ outC₂ outQ₂ : ℕ}
    (C₁ : QCircuit in₁ 0 outQ₁) (C₂ : QCircuit in₂ outC₂ outQ₂) (k : Fin (outQ₁ + outQ₂)) :
    (C₁.tensor C₂).outQWires k =
      if h : k.val < outQ₁ then Fin.castAddEmb C₂.width (C₁.outQWires ⟨k.val, h⟩)
      else Fin.natAddEmb C₁.width (C₂.outQWires ⟨k.val - outQ₁, by omega⟩) := rfl

private def tensorGarbageEquiv {in₁ outQ₁ in₂ outC₂ outQ₂ : ℕ}
    (C₁ : QCircuit in₁ 0 outQ₁) (C₂ : QCircuit in₂ outC₂ outQ₂) :
    (C₁.tensor C₂).Garbage ≃ C₁.Garbage ⊕ C₂.Garbage where
  toFun w :=
    if h1 : w.1.val < C₁.width then
      Sum.inl ⟨⟨w.1.val, h1⟩, fun ⟨s, hs⟩ ↦ by
        cases s with
        | inl i => exact Fin.elim0 i
        | inr i =>
          apply w.2
          refine ⟨Sum.inr ⟨i.val, by omega⟩, ?_⟩
          have hval : (C₁.outQWires i).val = w.1.val := congrArg Fin.val hs
          apply Fin.ext
          change ((C₁.tensor C₂).outQWires ⟨i.val, by omega⟩).val = w.1.val
          rw [tensor_outQWires_apply]
          simp [i.isLt, hval]⟩
    else
      Sum.inr ⟨⟨w.1.val - C₁.width, by
          have hw : w.1.val < C₁.width + C₂.width := w.1.isLt; omega⟩,
        fun ⟨s, hs⟩ ↦ by
        cases s with
        | inl i =>
          apply w.2
          refine ⟨Sum.inl i, ?_⟩
          have hval : (C₂.outCWires i).val = w.1.val - C₁.width := congrArg Fin.val hs
          apply Fin.ext
          change ((C₁.tensor C₂).outCWires i).val = w.1.val
          simp only [tensor, Function.Embedding.trans_apply, Fin.natAddEmb_apply, Fin.val_natAdd]
          omega
        | inr j =>
          apply w.2
          refine ⟨Sum.inr ⟨outQ₁ + j.val, by omega⟩, ?_⟩
          have hval : (C₂.outQWires j).val = w.1.val - C₁.width := congrArg Fin.val hs
          apply Fin.ext
          change ((C₁.tensor C₂).outQWires ⟨outQ₁ + j.val, by omega⟩).val = w.1.val
          rw [tensor_outQWires_apply]
          have hnot : ¬(outQ₁ + j.val < outQ₁) := by omega
          simp only [hnot, ↓reduceDIte, Fin.natAddEmb_apply, Fin.val_natAdd]
          have hj' : (⟨outQ₁ + j.val - outQ₁, by omega⟩ : Fin outQ₂) = j :=
            Fin.ext (by dsimp; omega)
          rw [hj']
          omega⟩
  invFun
    | Sum.inl g₁ =>
      ⟨Fin.castAddEmb C₂.width g₁.1, fun ⟨s, hs⟩ ↦ by
        cases s with
        | inl i => exact castAdd_ne_natAdd C₁.width C₂.width g₁.1 (C₂.outCWires i) hs.symm
        | inr j =>
          change (C₁.tensor C₂).outQWires j = _ at hs
          rw [tensor_outQWires_apply] at hs
          by_cases hj : j.val < outQ₁
          · simp only [hj, ↓reduceDIte] at hs
            exact g₁.2 ⟨Sum.inr ⟨j.val, hj⟩, (Fin.castAddEmb C₂.width).injective hs⟩
          · simp only [hj, ↓reduceDIte] at hs
            exact castAdd_ne_natAdd C₁.width C₂.width g₁.1 _ hs.symm⟩
    | Sum.inr g₂ =>
      ⟨Fin.natAddEmb C₁.width g₂.1, fun ⟨s, hs⟩ ↦ by
        cases s with
        | inl i =>
          change (C₁.tensor C₂).outCWires i = _ at hs
          exact g₂.2 ⟨Sum.inl i, (Fin.natAddEmb C₁.width).injective hs⟩
        | inr j =>
          change (C₁.tensor C₂).outQWires j = _ at hs
          rw [tensor_outQWires_apply] at hs
          by_cases hj : j.val < outQ₁
          · simp only [hj, ↓reduceDIte] at hs
            exact castAdd_ne_natAdd C₁.width C₂.width _ g₂.1 hs
          · simp only [hj, ↓reduceDIte] at hs
            exact g₂.2 ⟨Sum.inr ⟨j.val - outQ₁, by omega⟩, (Fin.natAddEmb C₁.width).injective hs⟩⟩
  left_inv w := by
    apply Subtype.ext
    by_cases h1 : w.1.val < C₁.width
    · simp only [h1, ↓reduceDIte]
      exact Fin.ext rfl
    · simp only [h1, ↓reduceDIte]
      exact Fin.ext (by simp; omega)
  right_inv x := by
    cases x with
    | inl g₁ =>
      have h1 : (Fin.castAddEmb C₂.width g₁.1).val < C₁.width := g₁.1.isLt
      simp only [h1, ↓reduceDIte]
      congr 1
    | inr g₂ =>
      have h1 : ¬((Fin.natAddEmb C₁.width g₂.1).val < C₁.width) := by simp
      simp only [h1, ↓reduceDIte]
      congr 1
      exact Subtype.ext (Fin.ext (by simp))

private theorem tensor_isometry_eq {in₁ outQ₁ in₂ outC₂ outQ₂ : ℕ}
    (C₁ : QCircuit in₁ 0 outQ₁) (C₂ : QCircuit in₂ outC₂ outQ₂)
    (y : Fin (C₁.width + C₂.width) → Bool) (x : Fin (in₁ + in₂) → Bool) :
    (C₁.tensor C₂).isometry y x =
      C₁.isometry (y ∘ Fin.castAddEmb C₂.width) (splitBits in₁ in₂ x).1 *
        C₂.isometry (y ∘ Fin.natAddEmb C₁.width) (splitBits in₁ in₂ x).2 := by
  classical
  have hU : (C₁.tensor C₂).unitary.1 =
      (Circuit.matrix ((Circuit.ofCodes C₂.width C₂.gates).mapWires (Fin.natAddEmb C₁.width))).1 *
      (Circuit.matrix
        ((Circuit.ofCodes C₁.width C₁.gates).mapWires (Fin.castAddEmb C₂.width))).1 := by
    rw [unitary_eq_matrix]
    simp only [tensor, Circuit.ofCodes_append, Circuit.matrix_append,
      ofCodes_map_mapGateCode _ C₁.wellFormed, ofCodes_map_mapGateCode _ C₂.wellFormed,
      Submonoid.coe_mul]
  rw [(C₁.tensor C₂).isometry_apply y x, hU, Matrix.mul_apply]
  set w₀ : Fin (C₁.width + C₂.width) → Bool := glue (C₁.tensor C₂).inWires x (bitZero _)
  set z₀ : Fin (C₁.width + C₂.width) → Bool :=
    fun w ↦ if h : w.val < C₁.width then y w else w₀ w
  have hw0_1 : w₀ ∘ Fin.castAddEmb C₂.width =
      glue C₁.inWires (splitBits in₁ in₂ x).1 (bitZero C₁.width) := by
    funext w
    by_cases h : ∃ i, C₁.inWires i = w
    · rcases h with ⟨i, rfl⟩
      have hL : w₀ ((C₁.tensor C₂).inWires ⟨i.val, by omega⟩) = x ⟨i.val, by omega⟩ :=
        glue_apply_emb (C₁.tensor C₂).inWires x (bitZero _) ⟨i.val, by omega⟩
      have hW : (C₁.tensor C₂).inWires ⟨i.val, by omega⟩ =
          Fin.castAddEmb C₂.width (C₁.inWires i) := by
        rw [tensor_inWires_apply]; simp [i.isLt]
      rw [hW] at hL
      have hR := glue_apply_emb C₁.inWires (splitBits in₁ in₂ x).1 (bitZero C₁.width) i
      exact hL.trans hR.symm
    · have hL : w₀ (Fin.castAddEmb C₂.width w) = false :=
        glue_of_not (C₁.tensor C₂).inWires x (bitZero _) fun k hk ↦ by
          rw [tensor_inWires_apply] at hk
          by_cases hk1 : k.val < in₁
          · simp only [hk1, ↓reduceDIte] at hk
            exact h ⟨⟨k.val, hk1⟩, (Fin.castAddEmb C₂.width).injective hk⟩
          · simp only [hk1, ↓reduceDIte] at hk
            exact castAdd_ne_natAdd C₁.width C₂.width w _ hk.symm
      have hR : glue C₁.inWires (splitBits in₁ in₂ x).1 (bitZero C₁.width) w = false :=
        glue_of_not C₁.inWires (splitBits in₁ in₂ x).1 (bitZero C₁.width) fun i hi ↦ h ⟨i, hi⟩
      exact hL.trans hR.symm
  have hw0_2 : w₀ ∘ Fin.natAddEmb C₁.width =
      glue C₂.inWires (splitBits in₁ in₂ x).2 (bitZero C₂.width) := by
    funext w
    by_cases h : ∃ j, C₂.inWires j = w
    · rcases h with ⟨j, rfl⟩
      have hL : w₀ ((C₁.tensor C₂).inWires ⟨in₁ + j.val, by omega⟩) = x ⟨in₁ + j.val, by omega⟩ :=
        glue_apply_emb (C₁.tensor C₂).inWires x (bitZero _) ⟨in₁ + j.val, by omega⟩
      have hW : (C₁.tensor C₂).inWires ⟨in₁ + j.val, by omega⟩ =
          Fin.natAddEmb C₁.width (C₂.inWires j) := by
        rw [tensor_inWires_apply]
        have hnot : ¬(in₁ + j.val < in₁) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 2
        exact Fin.ext (by dsimp; omega)
      rw [hW] at hL
      have hR := glue_apply_emb C₂.inWires (splitBits in₁ in₂ x).2 (bitZero C₂.width) j
      exact hL.trans hR.symm
    · have hL : w₀ (Fin.natAddEmb C₁.width w) = false :=
        glue_of_not (C₁.tensor C₂).inWires x (bitZero _) fun k hk ↦ by
          rw [tensor_inWires_apply] at hk
          by_cases hk1 : k.val < in₁
          · simp only [hk1, ↓reduceDIte] at hk
            exact castAdd_ne_natAdd C₁.width C₂.width _ w hk
          · simp only [hk1, ↓reduceDIte] at hk
            exact h ⟨⟨k.val - in₁, by omega⟩, (Fin.natAddEmb C₁.width).injective hk⟩
      have hR : glue C₂.inWires (splitBits in₁ in₂ x).2 (bitZero C₂.width) w = false :=
        glue_of_not C₂.inWires (splitBits in₁ in₂ x).2 (bitZero C₂.width) fun j hj ↦ h ⟨j, hj⟩
      exact hL.trans hR.symm
  rw [Fintype.sum_eq_single z₀]
  · have h2 : AgreeOff (Fin.natAddEmb C₁.width) y z₀ := fun w hw ↦ by
      have hlt : w.val < C₁.width := by
        by_contra hge
        exact hw ⟨w.val - C₁.width, by omega⟩ (Fin.ext (by simp; omega))
      simp [z₀, hlt]
    have h1 : AgreeOff (Fin.castAddEmb C₂.width) z₀ w₀ := fun w hw ↦ by
      have hge : ¬(w.val < C₁.width) := fun hlt ↦ hw ⟨w.val, hlt⟩ (Fin.ext rfl)
      simp [z₀, hge]
    have hz1 : z₀ ∘ Fin.castAddEmb C₂.width = y ∘ Fin.castAddEmb C₂.width := by
      funext w; simp [z₀, w.isLt]
    have hz2 : z₀ ∘ Fin.natAddEmb C₁.width = w₀ ∘ Fin.natAddEmb C₁.width := by
      funext w
      have hnot : ¬(C₁.width + w.val < C₁.width) := by omega
      simp only [Function.comp_apply, z₀, Fin.natAddEmb_apply, Fin.val_natAdd, hnot, ↓reduceDIte]
    rw [Circuit.matrix_mapWires, Circuit.matrix_mapWires]
    simp only [h2, h1, ↓reduceIte, hz1, hz2, hw0_1, hw0_2, isometry_apply, unitary_eq_matrix]
    ring
  · intro z hz
    rw [Circuit.matrix_mapWires, Circuit.matrix_mapWires]
    by_cases h2 : AgreeOff (Fin.natAddEmb C₁.width) y z
    · by_cases h1 : AgreeOff (Fin.castAddEmb C₂.width) z w₀
      · exfalso
        apply hz
        funext w
        by_cases hlt : w.val < C₁.width
        · simp only [z₀, hlt, ↓reduceDIte]
          have hnot2 : ∀ j, Fin.natAddEmb C₁.width j ≠ w := by
            intro j hj
            have := congrArg Fin.val hj
            simp only [Fin.natAddEmb_apply, Fin.val_natAdd] at this
            omega
          exact (h2 w hnot2).symm
        · simp only [z₀, hlt, ↓reduceDIte]
          have hnot1 : ∀ i, Fin.castAddEmb C₂.width i ≠ w := by
            intro i hi
            have := congrArg Fin.val hi
            simp only [Fin.castAddEmb_apply, Fin.val_castAdd] at this
            have := i.isLt
            omega
          exact h1 w hnot1
      · simp [h1]
    · simp [h2]

/-- **Parallel tensor factorization theorem**: running `C₁ ⊗ C₂` on `tensorBits ρ₁ ρ₂` produces
`tensorBits (C₁.evalChannel ρ₁) (C₂.evalBranch ρ₂ x')`. -/
theorem evalBranch_tensor_tensorBits {in₁ outQ₁ in₂ outC₂ outQ₂ : ℕ}
    (C₁ : QCircuit in₁ 0 outQ₁) (C₂ : QCircuit in₂ outC₂ outQ₂)
    (ρ₁ : Matrix (Fin in₁ → Bool) (Fin in₁ → Bool) ℂ)
    (ρ₂ : Matrix (Fin in₂ → Bool) (Fin in₂ → Bool) ℂ) (x' : Fin outC₂ → Bool) :
    (C₁.tensor C₂).evalBranch (tensorBits ρ₁ ρ₂) x' =
      tensorBits (C₁.evalChannel ρ₁) (C₂.evalBranch ρ₂ x') := by
  classical
  let eG : ((C₁.tensor C₂).Garbage → Bool) ≃ (C₁.Garbage → Bool) × (C₂.Garbage → Bool) :=
    (Equiv.arrowCongr (tensorGarbageEquiv C₁ C₂) (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  have hK (g₁ : C₁.Garbage → Bool) (g₂ : C₂.Garbage → Bool)
      (q : Fin (outQ₁ + outQ₂) → Bool) (x : Fin (in₁ + in₂) → Bool) :
      (C₁.tensor C₂).krausOp x' (eG.symm (g₁, g₂)) q x =
        C₁.krausOp Fin.elim0 g₁ (splitBits outQ₁ outQ₂ q).1 (splitBits in₁ in₂ x).1 *
          C₂.krausOp x' g₂ (splitBits outQ₁ outQ₂ q).2 (splitBits in₁ in₂ x).2 := by
    rw [krausOp_apply, tensor_isometry_eq C₁ C₂
      ((C₁.tensor C₂).outSplitEquiv.symm ((x', q), eG.symm (g₁, g₂))) x,
      krausOp_apply, krausOp_apply]
    have h1 : (C₁.tensor C₂).outSplitEquiv.symm ((x', q), eG.symm (g₁, g₂)) ∘
        Fin.castAddEmb C₂.width =
        C₁.outSplitEquiv.symm ((Fin.elim0, (splitBits outQ₁ outQ₂ q).1), g₁) := by
      funext w
      by_cases hq : ∃ i, C₁.outQWires i = w
      · rcases hq with ⟨i, rfl⟩
        have hL := (C₁.tensor C₂).outSplitEquiv_symm_outQ x' q (eG.symm (g₁, g₂)) ⟨i.val, by omega⟩
        have hW : (C₁.tensor C₂).outQWires ⟨i.val, by omega⟩ =
            Fin.castAddEmb C₂.width (C₁.outQWires i) := by
          rw [tensor_outQWires_apply]; simp [i.isLt]
        rw [hW] at hL
        have hR := C₁.outSplitEquiv_symm_outQ Fin.elim0 (splitBits outQ₁ outQ₂ q).1 g₁ i
        exact hL.trans hR.symm
      · have hw : ¬∃ s, C₁.outWires s = w := by
          rintro ⟨s, hs⟩
          cases s with
          | inl i => exact Fin.elim0 i
          | inr i => exact hq ⟨i, hs⟩
        have hL := (C₁.tensor C₂).outSplitEquiv_symm_garbage x' q (eG.symm (g₁, g₂))
          ((tensorGarbageEquiv C₁ C₂).symm (Sum.inl ⟨w, hw⟩))
        have hR := C₁.outSplitEquiv_symm_garbage Fin.elim0 (splitBits outQ₁ outQ₂ q).1 g₁ ⟨w, hw⟩
        have hL' : (C₁.tensor C₂).outSplitEquiv.symm ((x', q), eG.symm (g₁, g₂))
            (Fin.castAddEmb C₂.width w) = g₁ ⟨w, hw⟩ := by
          simpa [eG, Equiv.sumArrowEquivProdArrow, tensorGarbageEquiv] using hL
        exact hL'.trans hR.symm
    have h2 : (C₁.tensor C₂).outSplitEquiv.symm ((x', q), eG.symm (g₁, g₂)) ∘
        Fin.natAddEmb C₁.width = C₂.outSplitEquiv.symm ((x', (splitBits outQ₁ outQ₂ q).2), g₂) := by
      funext w
      by_cases hc : ∃ i, C₂.outCWires i = w
      · rcases hc with ⟨i, rfl⟩
        have hL := (C₁.tensor C₂).outSplitEquiv_symm_outC x' q (eG.symm (g₁, g₂)) i
        have hR := C₂.outSplitEquiv_symm_outC x' (splitBits outQ₁ outQ₂ q).2 g₂ i
        exact hL.trans hR.symm
      · by_cases hq : ∃ j, C₂.outQWires j = w
        · rcases hq with ⟨j, rfl⟩
          have hL := (C₁.tensor C₂).outSplitEquiv_symm_outQ x' q (eG.symm (g₁, g₂))
            ⟨outQ₁ + j.val, by omega⟩
          have hW : (C₁.tensor C₂).outQWires ⟨outQ₁ + j.val, by omega⟩ =
              Fin.natAddEmb C₁.width (C₂.outQWires j) := by
            rw [tensor_outQWires_apply]
            have hnot : ¬(outQ₁ + j.val < outQ₁) := by omega
            simp only [hnot, ↓reduceDIte]
            congr 2
            exact Fin.ext (by dsimp; omega)
          rw [hW] at hL
          have hR := C₂.outSplitEquiv_symm_outQ x' (splitBits outQ₁ outQ₂ q).2 g₂ j
          exact hL.trans hR.symm
        · have hw : ¬∃ s, C₂.outWires s = w := by
            rintro ⟨s, hs⟩
            cases s with
            | inl i => exact hc ⟨i, hs⟩
            | inr j => exact hq ⟨j, hs⟩
          have hL := (C₁.tensor C₂).outSplitEquiv_symm_garbage x' q (eG.symm (g₁, g₂))
            ((tensorGarbageEquiv C₁ C₂).symm (Sum.inr ⟨w, hw⟩))
          have hR := C₂.outSplitEquiv_symm_garbage x' (splitBits outQ₁ outQ₂ q).2 g₂ ⟨w, hw⟩
          have hL' : (C₁.tensor C₂).outSplitEquiv.symm ((x', q), eG.symm (g₁, g₂))
              (Fin.natAddEmb C₁.width w) = g₂ ⟨w, hw⟩ := by
            simpa [eG, Equiv.sumArrowEquivProdArrow, tensorGarbageEquiv] using hL
          exact hL'.trans hR.symm
    rw [h1, h2]
  ext q₁ q₂
  rw [evalBranch_eq_sum, ← Equiv.sum_comp eG.symm]
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, tensorBits_apply,
    evalChannel_eq_evalBranch, evalBranch_eq_sum, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
  have hterm :
      (∑ x : Fin (in₁ + in₂) → Bool,
          (∑ x₁ : Fin (in₁ + in₂) → Bool,
            (C₁.tensor C₂).krausOp x' (eG.symm (g₁, g₂)) q₁ x₁ *
              (ρ₁ (splitBits in₁ in₂ x₁).1 (splitBits in₁ in₂ x).1 *
                ρ₂ (splitBits in₁ in₂ x₁).2 (splitBits in₁ in₂ x).2)) *
          star ((C₁.tensor C₂).krausOp x' (eG.symm (g₁, g₂)) q₂ x)) =
        (∑ x : (Fin in₁ → Bool) × (Fin in₂ → Bool),
          (∑ x₁ : (Fin in₁ → Bool) × (Fin in₂ → Bool),
            (C₁.krausOp Fin.elim0 g₁ (splitBits outQ₁ outQ₂ q₁).1 x₁.1 *
              C₂.krausOp x' g₂ (splitBits outQ₁ outQ₂ q₁).2 x₁.2) *
              (ρ₁ x₁.1 x.1 * ρ₂ x₁.2 x.2)) *
          (star (C₁.krausOp Fin.elim0 g₁ (splitBits outQ₁ outQ₂ q₂).1 x.1) *
            star (C₂.krausOp x' g₂ (splitBits outQ₁ outQ₂ q₂).2 x.2))) := by
    rw [← Equiv.sum_comp (splitBits in₁ in₂).symm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Equiv.sum_comp (splitBits in₁ in₂).symm]
    simp_rw [hK, Equiv.apply_symm_apply, star_mul']
  rw [hterm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hinner :
      (∑ a₁ : Fin in₁ → Bool, ∑ b₁ : Fin in₂ → Bool,
          (C₁.krausOp Fin.elim0 g₁ (splitBits outQ₁ outQ₂ q₁).1 a₁ *
            C₂.krausOp x' g₂ (splitBits outQ₁ outQ₂ q₁).2 b₁) * (ρ₁ a₁ a * ρ₂ b₁ b)) =
        (∑ a₁ : Fin in₁ → Bool, C₁.krausOp Fin.elim0 g₁ (splitBits outQ₁ outQ₂ q₁).1 a₁ * ρ₁ a₁ a) *
          (∑ b₁ : Fin in₂ → Bool, C₂.krausOp x' g₂ (splitBits outQ₁ outQ₂ q₁).2 b₁ * ρ₂ b₁ b) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    ring
  rw [hinner]
  ring

/-- Parallel tensor factorization for `evalChannel` (`outC₂ = 0`). -/
theorem evalChannel_tensor_tensorBits {in₁ outQ₁ in₂ outQ₂ : ℕ}
    (C₁ : QCircuit in₁ 0 outQ₁) (C₂ : QCircuit in₂ 0 outQ₂)
    (ρ₁ : Matrix (Fin in₁ → Bool) (Fin in₁ → Bool) ℂ)
    (ρ₂ : Matrix (Fin in₂ → Bool) (Fin in₂ → Bool) ℂ) :
    (C₁.tensor C₂).evalChannel (tensorBits ρ₁ ρ₂) =
      tensorBits (C₁.evalChannel ρ₁) (C₂.evalChannel ρ₂) := by
  rw [evalChannel_eq_evalBranch, (C₂).evalChannel_eq_evalBranch]
  exact evalBranch_tensor_tensorBits C₁ C₂ ρ₁ ρ₂ Fin.elim0

end QCircuit

/-! ### Polynomial-size lifts to `QPTFamily` -/

namespace QPTFamily

/-- Sequential composition of two polynomial-size circuit families. -/
noncomputable def comp {inW midQ outC outQ : ℕ → ℕ}
    (F₁ : QPTFamily inW (fun _ ↦ 0) midQ) (F₂ : QPTFamily midQ outC outQ) :
    QPTFamily inW outC outQ where
  circuit k := (F₁.circuit k).comp (F₂.circuit k)
  poly_width := by
    simpa [QCircuit.comp_width] using F₁.poly_width.add F₂.poly_width
  poly_gates := by
    simpa [QCircuit.comp_gates_length] using F₁.poly_gates.add F₂.poly_gates

theorem comp_circuit {inW midQ outC outQ : ℕ → ℕ}
    (F₁ : QPTFamily inW (fun _ ↦ 0) midQ) (F₂ : QPTFamily midQ outC outQ) (k : ℕ) :
    (F₁.comp F₂).circuit k = (F₁.circuit k).comp (F₂.circuit k) := by rfl

/-- Parallel tensor composition of two polynomial-size circuit families. -/
def tensor {in₁ outQ₁ in₂ outC₂ outQ₂ : ℕ → ℕ}
    (F₁ : QPTFamily in₁ (fun _ ↦ 0) outQ₁) (F₂ : QPTFamily in₂ outC₂ outQ₂) :
    QPTFamily (fun k ↦ in₁ k + in₂ k) outC₂ (fun k ↦ outQ₁ k + outQ₂ k) where
  circuit k := (F₁.circuit k).tensor (F₂.circuit k)
  poly_width := by
    simpa [QCircuit.tensor_width] using F₁.poly_width.add F₂.poly_width
  poly_gates := by
    simpa [QCircuit.tensor_gates_length] using F₁.poly_gates.add F₂.poly_gates

theorem tensor_circuit {in₁ outQ₁ in₂ outC₂ outQ₂ : ℕ → ℕ}
    (F₁ : QPTFamily in₁ (fun _ ↦ 0) outQ₁) (F₂ : QPTFamily in₂ outC₂ outQ₂) (k : ℕ) :
    (F₁.tensor F₂).circuit k = (F₁.circuit k).tensor (F₂.circuit k) := by rfl

end QPTFamily

end Papers.arxiv_2304_09846

