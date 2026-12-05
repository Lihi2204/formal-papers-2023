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

public import Papers.arxiv_2304_09846.HybridTools
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cryptographic Circuit Gadgets for PVD Constructions

This module builds the reusable polynomial-size quantum circuit gadgets needed by the concrete
publicly-verifiable deletion constructions in Sections 4–5 of `arXiv:2304.09846`
(`const:PKE-PVD-OWF`, `const:PVD-OWSG`, and the generic compiler instantiations):

1. `QCircuit.evalChannel_relabelOutQ`, `QCircuit.dropLeft`, `QCircuit.dropRight`: zero-gate wire
   routing and subsystem discard operations.
2. `QCircuit.copyClassical`: copies a `k`-bit classical basis state `|x⟩ ↦ |x⟩ ⊗ |x⟩` in `k` CNOTs.
3. `QCircuit.xorIntoSecond` and `QCircuit.eqPair`: pairwise equality test `|x, y⟩ ↦ [x = y]`.
4. `QCircuit.orGate`: 4-gate classical OR gate (`acceptProb` = `p₀ + p₁ - p₀ * p₁`).
5. `QCircuit.eqEither`: three-string membership test `|y₀, y₁, y⟩ ↦ [y ∈ {y₀, y₁}]`.
6. `QCircuit.bitInnerProdCircuit`: `n`-Toffoli circuit computing `z · w mod 2` for `PV.Dec`.

## Main definitions

* `Papers.arxiv_2304_09846.QCircuit.dropLeft`, `dropRight`: discard left or right register.
* `Papers.arxiv_2304_09846.QCircuit.copyClassical`: classical basis-state duplicator.
* `Papers.arxiv_2304_09846.QCircuit.orGate`: 2-bit classical OR gate.
* `Papers.arxiv_2304_09846.QCircuit.eqEither`: membership tester `y ∈ {y₀, y₁}`.
* `Papers.arxiv_2304_09846.QCircuit.bitInnerProdCircuit`: `𝔽₂` inner-product circuit `z · w`.

## Main results

* `Papers.arxiv_2304_09846.QCircuit.evalChannel_copyClassical`: exact copying on `|x⟩⟨x|`.
* `Papers.arxiv_2304_09846.QCircuit.acceptProb_orGate_tensor`: exact OR acceptance probability
  `p₀ + p₁ - p₀ * p₁` for independent classical-output circuits `C₀, C₁`.
* `Papers.arxiv_2304_09846.QCircuit.acceptProb_eqEither`: exact indicator for `y = y₀ ∨ y = y₁`.
* `Papers.arxiv_2304_09846.QCircuit.outcomeProb_bitInnerProdCircuit`: exact indicator for
  `bitInnerProd z w = b`.
-/

public section

namespace Papers.arxiv_2304_09846

open Cslib Cslib.Quantum Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

namespace QCircuit

/-! ### Output-wire relabeling and left/right register discard -/

/-- Exact channel action of `QCircuit.relabelOutQ`. -/
theorem evalChannel_relabelOutQ {inW outQ outQ' : ℕ} (C : QCircuit inW 0 outQ)
    (e : Fin outQ' ≃ Fin outQ) (ρ : Matrix (Fin inW → Bool) (Fin inW → Bool) ℂ) :
    (C.relabelOutQ e).evalChannel ρ =
      Matrix.of fun q₁ q₂ ↦ C.evalChannel ρ (q₁ ∘ e.symm) (q₂ ∘ e.symm) := by
  classical
  let heq : (C.relabelOutQ e).Garbage ≃ C.Garbage :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨w, fun ⟨s, hs⟩ ↦ by
        cases s with
        | inl i => exact Fin.elim0 i
        | inr j =>
          apply hw
          refine ⟨Sum.inr (e.symm j), ?_⟩
          change C.outQWires (e (e.symm j)) = w
          rw [Equiv.apply_symm_apply]
          exact hs⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨w, fun ⟨s, hs⟩ ↦ by
        cases s with
        | inl i => exact Fin.elim0 i
        | inr j => exact hw ⟨Sum.inr (e j), hs⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let hfun : ((C.relabelOutQ e).Garbage → Bool) ≃ (C.Garbage → Bool) :=
    Equiv.arrowCongr heq (Equiv.refl Bool)
  have hwire (q : Fin outQ' → Bool) (g : (C.relabelOutQ e).Garbage → Bool) :
      (C.relabelOutQ e).outSplitEquiv.symm ((Fin.elim0, q), g) =
        C.outSplitEquiv.symm ((Fin.elim0, q ∘ e.symm), hfun g) := by
    funext w
    by_cases hq : ∃ j : Fin outQ, C.outQWires j = w
    · rcases hq with ⟨j, rfl⟩
      have hL := (C.relabelOutQ e).outSplitEquiv_symm_outQ Fin.elim0 q g (e.symm j)
      have hR := C.outSplitEquiv_symm_outQ Fin.elim0 (q ∘ e.symm) (hfun g) j
      have hW : (C.relabelOutQ e).outQWires (e.symm j) = C.outQWires j := by
        change C.outQWires (e (e.symm j)) = C.outQWires j
        simp
      rw [hW] at hL
      exact hL.trans hR.symm
    · have hw1 : ¬∃ s, (C.relabelOutQ e).outWires s = w := by
        rintro ⟨s, hs⟩
        cases s with
        | inl i => exact Fin.elim0 i
        | inr j => exact hq ⟨e j, hs⟩
      have hw2 : ¬∃ s, C.outWires s = w := by
        rintro ⟨s, hs⟩
        cases s with
        | inl i => exact Fin.elim0 i
        | inr j => exact hq ⟨j, hs⟩
      have hL := (C.relabelOutQ e).outSplitEquiv_symm_garbage Fin.elim0 q g ⟨w, hw1⟩
      have hR := C.outSplitEquiv_symm_garbage Fin.elim0 (q ∘ e.symm) (hfun g) ⟨w, hw2⟩
      exact hL.trans hR.symm
  have hK (g : (C.relabelOutQ e).Garbage → Bool) (q : Fin outQ' → Bool) (x : Fin inW → Bool) :
      (C.relabelOutQ e).krausOp Fin.elim0 g q x = C.krausOp Fin.elim0 (hfun g) (q ∘ e.symm) x := by
    rw [krausOp_apply, krausOp_apply, (C.relabelOutQ e).isometry_apply, C.isometry_apply,
      (C.relabelOutQ e).unitary_eq_matrix, C.unitary_eq_matrix, hwire]
    rfl
  ext q₁ q₂
  rw [Matrix.of_apply, evalChannel_eq_evalBranch, evalChannel_eq_evalBranch, evalBranch_eq_sum,
    evalBranch_eq_sum]
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, hK]
  exact Equiv.sum_comp hfun fun g ↦
    ∑ b, (∑ a, C.krausOp Fin.elim0 g (q₁ ∘ e.symm) a * ρ a b) *
      star (C.krausOp Fin.elim0 g (q₂ ∘ e.symm) b)

/-- Zero-gate circuit discarding the left `a` qubits and keeping the right `b` qubits. -/
abbrev dropLeft (a b : ℕ) : QCircuit (a + b) 0 b :=
  ((QCircuit.id a).dropQuantum.tensor (QCircuit.id b)).relabelOutQ
    (finCongr (show b = 0 + b by omega))

theorem evalChannel_dropLeft {a b : ℕ}
    {ρ₁ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ} (hρ₁ : IsDensityMatrix ρ₁)
    (ρ₂ : Matrix (Fin b → Bool) (Fin b → Bool) ℂ) :
    (dropLeft a b).evalChannel (tensorBits ρ₁ ρ₂) = ρ₂ := by
  have h1 : ((QCircuit.id a).dropQuantum).evalChannel ρ₁ = 1 := by
    ext u v
    have hu : u = default := Subsingleton.elim _ _
    have hv : v = default := Subsingleton.elim _ _
    subst hu; subst hv
    have htr := (isDensityMatrix_evalChannel (QCircuit.id a).dropQuantum hρ₁).trace_eq_one
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_unique] at htr
    rw [Matrix.one_apply_eq]
    convert htr
  rw [evalChannel_relabelOutQ, evalChannel_tensor_tensorBits, h1, evalChannel_id,
    tensorBits_one_left]
  ext q₁ q₂
  simp only [Matrix.of_apply]
  have hq (q : Fin b → Bool) :
      (q ∘ (finCongr (show b = 0 + b by omega)).symm) ∘ finCongr (Nat.zero_add b).symm = q :=
    funext fun i ↦ congrArg q (Fin.ext (by simp [finCongr]))
  rw [hq q₁, hq q₂]

/-- Zero-gate circuit keeping the left `a` qubits and discarding the right `b` qubits. -/
abbrev dropRight (a b : ℕ) : QCircuit (a + b) 0 a :=
  ((QCircuit.id a).tensor (QCircuit.id b).dropQuantum).relabelOutQ
    (finCongr (show a = a + 0 by omega))

theorem evalChannel_dropRight {a b : ℕ}
    (ρ₁ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ)
    {ρ₂ : Matrix (Fin b → Bool) (Fin b → Bool) ℂ} (hρ₂ : IsDensityMatrix ρ₂) :
    (dropRight a b).evalChannel (tensorBits ρ₁ ρ₂) = ρ₁ := by
  have h2 : ((QCircuit.id b).dropQuantum).evalChannel ρ₂ = 1 := by
    ext u v
    have hu : u = default := Subsingleton.elim _ _
    have hv : v = default := Subsingleton.elim _ _
    subst hu; subst hv
    have htr := (isDensityMatrix_evalChannel (QCircuit.id b).dropQuantum hρ₂).trace_eq_one
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_unique] at htr
    rw [Matrix.one_apply_eq]
    convert htr
  rw [evalChannel_relabelOutQ, evalChannel_tensor_tensorBits, evalChannel_id, h2,
    tensorBits_one_right]
  ext q₁ q₂
  simp only [Matrix.of_apply]
  have hq (q : Fin a → Bool) :
      (q ∘ (finCongr (show a = a + 0 by omega)).symm) ∘ finCongr (Nat.add_zero a).symm = q :=
    funext fun i ↦ congrArg q (Fin.ext (by simp [finCongr]))
  rw [hq q₁, hq q₂]

/-! ### Classical basis-state copy (`copyClassical`) and pairwise equality (`eqPair`) -/

/-- `k`-CNOT circuit copying a classical basis state `|x⟩ ↦ |x⟩ ⊗ |x⟩`. -/
def copyClassical (k : ℕ) : QCircuit k 0 (k + k) where
  width := k + k
  gates := cnotCopyLayer (Function.Embedding.refl (Fin k))
  inWires := Fin.castAddEmb k
  outCWires := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  outQWires := Function.Embedding.refl _
  out_disjoint i _ := Fin.elim0 i
  wellFormed := wellFormed_cnotCopyLayer (Function.Embedding.refl (Fin k))

theorem copyClassical_width (k : ℕ) : (copyClassical k).width = k + k := by rfl

theorem copyClassical_gates_length (k : ℕ) : (copyClassical k).gates.length = k := by
  simp [copyClassical, cnotCopyLayer_length]

/-- Exact channel action of `copyClassical k` on any computational basis state `|x⟩⟨x|`. -/
theorem evalChannel_copyClassical (k : ℕ) (x : Fin k → Bool) :
    (copyClassical k).evalChannel (pureState (ket x)) =
      tensorBits (pureState (ket x)) (pureState (ket x)) := by
  rw [tensorBits_pureState_ket]
  have hG : IsEmpty (copyClassical k).Garbage :=
    ⟨fun ⟨w, hw⟩ ↦ hw ⟨Sum.inr w, rfl⟩⟩
  have huniq : ∀ g : (copyClassical k).Garbage → Bool, g = isEmptyElim :=
    fun g ↦ funext fun w ↦ isEmptyElim w
  let sOut0 : Fin (k + k) → Bool := (splitBits k k).symm (x, x)
  let sOut : Fin (copyClassical k).width → Bool := sOut0
  have hiso0 (q : Fin (k + k) → Bool) :
      (Circuit.matrix (Circuit.ofCodes (k + k)
          (cnotCopyLayer (Function.Embedding.refl (Fin k))))).1 q
        (glue (Fin.castAddEmb k) x (bitZero (k + k))) = if q = sOut0 then 1 else 0 := by
    have htake : (cnotCopyLayer (Function.Embedding.refl (Fin k))).take k =
        cnotCopyLayer (Function.Embedding.refl (Fin k)) := by
      rw [List.take_of_length_le]; simp [cnotCopyLayer_length]
    rw [← htake, matrix_cnotCopyLayer_prefix (Function.Embedding.refl (Fin k)) k le_rfl]
    simp only [Function.Embedding.refl_apply]
    have hglue_lt (u : Fin (k + k)) (hu : u.val < k) :
        glue (Fin.castAddEmb k) x (bitZero (k + k)) u = x ⟨u.val, hu⟩ := by
      have heq : u = Fin.castAddEmb k ⟨u.val, hu⟩ := Fin.ext rfl
      conv_lhs => rw [heq]
      exact glue_apply_emb _ _ _ _
    have hglue_ge (u : Fin (k + k)) (hu : k ≤ u.val) :
        glue (Fin.castAddEmb k) x (bitZero (k + k)) u = false :=
      glue_of_not _ _ _ fun i hi ↦ by
        have := congrArg Fin.val hi; dsimp [Fin.castAddEmb] at this; omega
    have hiff :
        ((∀ u : Fin (k + k), ¬(k ≤ u.val ∧ u.val < k + k) →
            q u = glue (Fin.castAddEmb k) x (bitZero (k + k)) u) ∧
          (∀ i : Fin k, i.val < k →
            q ⟨k + i.val, by omega⟩ =
              xor (glue (Fin.castAddEmb k) x (bitZero (k + k)) ⟨k + i.val, by omega⟩)
                (glue (Fin.castAddEmb k) x (bitZero (k + k)) ⟨i.val, by omega⟩))) ↔
        q = sOut0 := by
      constructor
      · rintro ⟨h1, h2⟩
        funext u
        by_cases hu : u.val < k
        · have hL := h1 u (by omega)
          rw [hglue_lt u hu] at hL
          have hR : sOut0 u = x ⟨u.val, hu⟩ := by simp [sOut0, splitBits_symm_apply, hu]
          exact hL.trans hR.symm
        · have hge : k ≤ u.val := by omega
          have hi : u.val - k < k := by omega
          have hL := h2 ⟨u.val - k, hi⟩ hi
          have hu_eq : (⟨k + (u.val - k), by omega⟩ : Fin (k + k)) = u :=
            Fin.ext (by dsimp; omega)
          rw [hu_eq, hglue_ge u hge, hglue_lt ⟨u.val - k, by omega⟩ hi, Bool.false_xor] at hL
          have hR : sOut0 u = x ⟨u.val - k, hi⟩ := by simp [sOut0, splitBits_symm_apply, hu]
          exact hL.trans hR.symm
      · rintro rfl
        refine ⟨fun u hu ↦ ?_, fun i _ ↦ ?_⟩
        · have hlt : u.val < k := by omega
          rw [hglue_lt u hlt]
          simp [sOut0, splitBits_symm_apply, hlt]
        · rw [hglue_ge ⟨k + i.val, by omega⟩ (by dsimp; omega),
            hglue_lt ⟨i.val, by omega⟩ i.isLt, Bool.false_xor]
          have hnotlt : ¬(k + i.val < k) := by omega
          simp only [sOut0, splitBits_symm_apply, hnotlt, ↓reduceDIte]
          exact congrArg x (Fin.ext (by dsimp; omega))
    by_cases hq : q = sOut0
    · rw [ite_eq_left hq, ite_eq_left (hiff.mpr hq)]
    · rw [ite_eq_right hq, ite_eq_right (mt hiff.mp hq)]
  have hiso (q : Fin (copyClassical k).width → Bool) :
      (copyClassical k).isometry q x = if q = sOut then 1 else 0 := by
    rw [isometry_apply, unitary_eq_matrix]
    exact hiso0 q
  rw [evalChannel_eq_evalBranch, evalBranch_eq_sum,
    Fintype.sum_eq_single isEmptyElim (fun g hg ↦ (hg (huniq g)).elim)]
  ext q₁ q₂
  simp only [Matrix.mul_apply, conjTranspose_apply, pureState_apply, ket_apply]
  rw [Fintype.sum_eq_single x (fun b hb ↦ by simp [hb]),
    Fintype.sum_eq_single x (fun a ha ↦ by simp [ha])]
  simp only [↓reduceIte, mul_one, star_one, krausOp_apply]
  have hout (q : Fin (k + k) → Bool) :
      (copyClassical k).outSplitEquiv.symm ((Fin.elim0, q), isEmptyElim) = q :=
    funext fun w ↦ (copyClassical k).outSplitEquiv_symm_outQ Fin.elim0 q isEmptyElim w
  rw [hout q₁, hout q₂]
  change (copyClassical k).isometry q₁ x * star ((copyClassical k).isometry q₂ x) = _
  rw [hiso q₁, hiso q₂]
  rfl

/-- `m`-CNOT circuit mapping `|x, y⟩ ↦ |x ⊕ y⟩` (discarding the first register `|x⟩`). -/
def xorIntoSecond (m : ℕ) : QCircuit (m + m) 0 m where
  width := m + m
  gates := cnotCopyLayer (Function.Embedding.refl (Fin m))
  inWires := Function.Embedding.refl _
  outCWires := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  outQWires := Fin.natAddEmb m
  out_disjoint i _ := Fin.elim0 i
  wellFormed := wellFormed_cnotCopyLayer (Function.Embedding.refl (Fin m))

theorem xorIntoSecond_width (m : ℕ) : (xorIntoSecond m).width = m + m := by rfl

theorem xorIntoSecond_gates_length (m : ℕ) : (xorIntoSecond m).gates.length = m := by
  simp [xorIntoSecond, cnotCopyLayer_length]

/-- Exact action of `xorIntoSecond m` on computational basis states `|x, y⟩`. -/
theorem evalChannel_xorIntoSecond (m : ℕ) (x y : Fin m → Bool) :
    (xorIntoSecond m).evalChannel (tensorBits (pureState (ket x)) (pureState (ket y))) =
      pureState (ket (bitXor x y)) := by
  classical
  rw [tensorBits_pureState_ket]
  set sIn : Fin (m + m) → Bool := (splitBits m m).symm (x, y)
  let sOut0 : Fin (m + m) → Bool := (splitBits m m).symm (x, bitXor x y)
  let sOut : Fin (xorIntoSecond m).width → Bool := sOut0
  have hiso0 (u : Fin (m + m) → Bool) :
      (Circuit.matrix (Circuit.ofCodes (m + m)
          (cnotCopyLayer (Function.Embedding.refl (Fin m))))).1 u sIn =
        if u = sOut0 then 1 else 0 := by
    have htake : (cnotCopyLayer (Function.Embedding.refl (Fin m))).take m =
        cnotCopyLayer (Function.Embedding.refl (Fin m)) := by
      rw [List.take_of_length_le]; simp [cnotCopyLayer_length]
    rw [← htake, matrix_cnotCopyLayer_prefix (Function.Embedding.refl (Fin m)) m le_rfl]
    simp only [Function.Embedding.refl_apply]
    have hiff :
        ((∀ w : Fin (m + m), ¬(m ≤ w.val ∧ w.val < m + m) → u w = sIn w) ∧
          (∀ i : Fin m, i.val < m →
            u ⟨m + i.val, by omega⟩ =
              xor (sIn ⟨m + i.val, by omega⟩) (sIn ⟨i.val, by omega⟩))) ↔
        u = sOut0 := by
      constructor
      · rintro ⟨h1, h2⟩
        funext w
        by_cases hw : w.val < m
        · have hL := h1 w (by omega)
          simpa [sIn, sOut0, splitBits_symm_apply, hw] using hL
        · have hi : w.val - m < m := by omega
          have hL := h2 ⟨w.val - m, hi⟩ hi
          have hw_eq : (⟨m + (w.val - m), by omega⟩ : Fin (m + m)) = w :=
            Fin.ext (by dsimp; omega)
          rw [hw_eq] at hL
          have hnotlt : ¬(m + (w.val - m) < m) := by omega
          have hsub : m + (w.val - m) - m = w.val - m := by omega
          have hL' : u w = xor (y ⟨w.val - m, hi⟩) (x ⟨w.val - m, hi⟩) := by
            simpa [sIn, splitBits_symm_apply, hw, hi, hsub] using hL
          have hR : sOut0 w = xor (x ⟨w.val - m, hi⟩) (y ⟨w.val - m, hi⟩) := by
            simp [sOut0, splitBits_symm_apply, hw]
          exact hL'.trans ((Bool.xor_comm _ _).trans hR.symm)
      · rintro rfl
        refine ⟨fun w hw ↦ ?_, fun i _ ↦ ?_⟩
        · have hlt : w.val < m := by omega
          simp [sIn, sOut0, splitBits_symm_apply, hlt]
        · have hnotlt : ¬(m + i.val < m) := by omega
          have hsub : m + i.val - m = i.val := by omega
          simp [sIn, sOut0, splitBits_symm_apply, hnotlt, i.isLt, hsub, Bool.xor_comm]
    by_cases hu : u = sOut0
    · rw [ite_eq_left hu, ite_eq_left (hiff.mpr hu)]
    · rw [ite_eq_right hu, ite_eq_right (mt hiff.mp hu)]
  have hiso (u : Fin (xorIntoSecond m).width → Bool) :
      (xorIntoSecond m).isometry u sIn = if u = sOut then 1 else 0 := by
    rw [isometry_apply, unitary_eq_matrix]
    have hglue : glue (xorIntoSecond m).inWires sIn (bitZero (xorIntoSecond m).width) = sIn :=
      funext fun w ↦ glue_apply_emb _ sIn _ w
    rw [hglue]
    exact hiso0 u
  let gOut : (xorIntoSecond m).Garbage → Bool := fun j ↦ sOut j.1
  have hwire (q : Fin m → Bool) (g : (xorIntoSecond m).Garbage → Bool) :
      (xorIntoSecond m).outSplitEquiv.symm ((Fin.elim0, q), g) = sOut ↔
        q = bitXor x y ∧ g = gOut := by
    have h4 (i : Fin m) : sOut ((xorIntoSecond m).outQWires i) = bitXor x y i := by
      have hnotlt : ¬(m + i.val < m) := by omega
      have hsub : m + i.val - m = i.val := by omega
      change sOut0 ⟨m + i.val, by omega⟩ = bitXor x y i
      simp [sOut0, splitBits_symm_apply, hnotlt, hsub]
    constructor
    · intro h
      refine ⟨funext fun i ↦ ?_, funext fun j ↦ ?_⟩
      · have h1 := (xorIntoSecond m).outSplitEquiv_symm_outQ Fin.elim0 q g i
        have h2 := congrFun h ((xorIntoSecond m).outQWires i)
        exact h1.symm.trans (h2.trans (h4 i))
      · have h1 := (xorIntoSecond m).outSplitEquiv_symm_garbage Fin.elim0 q g j
        have h2 := congrFun h j.1
        exact h1.symm.trans h2
    · rintro ⟨rfl, rfl⟩
      funext w
      by_cases hw : ∃ i : Fin m, (xorIntoSecond m).outQWires i = w
      · rcases hw with ⟨i, rfl⟩
        have h1 := (xorIntoSecond m).outSplitEquiv_symm_outQ Fin.elim0 (bitXor x y) gOut i
        exact h1.trans (h4 i).symm
      · have hnw : ¬∃ s, (xorIntoSecond m).outWires s = w := by
          rintro ⟨s, hs⟩
          cases s with
          | inl i => exact Fin.elim0 i
          | inr i => exact hw ⟨i, hs⟩
        exact (xorIntoSecond m).outSplitEquiv_symm_garbage Fin.elim0 (bitXor x y) gOut ⟨w, hnw⟩
  rw [evalChannel_eq_evalBranch, evalBranch_eq_sum]
  ext q₁ q₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, pureState_apply, ket_apply]
  have hterm (g : (xorIntoSecond m).Garbage → Bool) :
      (∑ b, (∑ a, (xorIntoSecond m).krausOp Fin.elim0 g q₁ a *
          ((if a = sIn then (1 : ℂ) else 0) * star (if b = sIn then (1 : ℂ) else 0))) *
        star ((xorIntoSecond m).krausOp Fin.elim0 g q₂ b)) =
        (if q₁ = bitXor x y ∧ g = gOut then (1 : ℂ) else 0) *
          (if q₂ = bitXor x y ∧ g = gOut then 1 else 0) := by
    rw [Fintype.sum_eq_single sIn (fun b hb ↦ by simp [hb]),
      Fintype.sum_eq_single sIn (fun a ha ↦ by simp [ha])]
    simp only [↓reduceIte, mul_one, star_one, krausOp_apply, hiso, hwire]
    by_cases h1 : q₁ = bitXor x y ∧ g = gOut <;>
      by_cases h2 : q₂ = bitXor x y ∧ g = gOut <;> simp [h1, h2]
  simp_rw [hterm]
  rw [Fintype.sum_eq_single gOut (fun g hg ↦ by simp [hg])]
  by_cases h1 : q₁ = bitXor x y <;> by_cases h2 : q₂ = bitXor x y <;> simp [h1, h2]

/-- Pairwise classical equality test circuit `|x, y⟩ ↦ [x = y]` (`≤ 3m + 1` gates). -/
noncomputable abbrev eqPair (m : ℕ) : QCircuit (m + m) 1 0 :=
  (xorIntoSecond m).comp (eqConst (bitZero m))

theorem acceptProb_eqPair (m : ℕ) (x y : Fin m → Bool) :
    (eqPair m).acceptProb (tensorBits (pureState (ket x)) (pureState (ket y))) =
      if x = y then 1 else 0 := by
  rw [acceptProb_comp, evalChannel_xorIntoSecond, acceptProb_eqConst]
  have hiff : bitXor x y = bitZero m ↔ x = y := by
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      simp only [bitXor_apply, bitZero_apply] at hi
      cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢
    · rintro rfl
      funext i
      simp
  by_cases h : x = y
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h)]

/-! ### 4-gate classical OR circuit (`orGate`) and 3-string membership test (`eqEither`) -/

/-- 4-gate classical OR circuit `|b₀, b₁⟩ ↦ b₀ || b₁` on 3 qubits (`X₀, X₁, Toffoli(0,1→2), X₂`). -/
def orGate : QCircuit (1 + 1) 1 0 where
  width := 3
  gates := [(false, 0, []), (false, 1, []), (false, 2, [0, 1]), (false, 2, [])]
  inWires := Fin.castAddEmb 1
  outCWires := ⟨fun _ ↦ 2, fun i j _ ↦ Subsingleton.elim i j⟩
  outQWires := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  out_disjoint _ j := Fin.elim0 j
  wellFormed g hg := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> decide

theorem orGate_width : orGate.width = 3 := by rfl

theorem orGate_gates_length : orGate.gates.length = 4 := by rfl

/-- Exact acceptance probability of `orGate` on computational basis input `|b₀, b₁⟩`. -/
theorem acceptProb_orGate (b₀ b₁ : Bool) :
    orGate.acceptProb
      (tensorBits (pureState (ket (fun _ : Fin 1 ↦ b₀)))
        (pureState (ket (fun _ : Fin 1 ↦ b₁)))) =
      if (b₀ || b₁) = true then 1 else 0 := by
  classical
  rw [tensorBits_pureState_ket]
  set xIn : Fin (1 + 1) → Bool := (splitBits 1 1).symm (fun _ ↦ b₀, fun _ ↦ b₁)
  set w0 : Fin 3 → Bool := ![b₀, b₁, false]
  set w1 : Fin 3 → Bool := ![!b₀, b₁, false]
  set w2 : Fin 3 → Bool := ![!b₀, !b₁, false]
  set w3 : Fin 3 → Bool := ![!b₀, !b₁, (!b₀) && (!b₁)]
  set w4 : Fin 3 → Bool := ![!b₀, !b₁, b₀ || b₁]
  let w4' : Fin orGate.width → Bool := w4
  have hglue : glue orGate.inWires xIn (bitZero orGate.width) = w0 := by
    funext i
    change glue (Fin.castAddEmb 1) xIn (bitZero 3) i = w0 i
    fin_cases i
    · have h := glue_apply_emb (Fin.castAddEmb 1) xIn (bitZero 3) 0
      exact h.trans (by simp [xIn, w0]; rfl)
    · have h := glue_apply_emb (Fin.castAddEmb 1) xIn (bitZero 3) 1
      exact h.trans (by simp [xIn, w0]; rfl)
    · have h := glue_of_not (Fin.castAddEmb 1) xIn (bitZero 3) (j := 2) (fun k hk ↦ by
        have hval := congrArg Fin.val hk
        change k.val = 2 at hval
        omega)
      exact h.trans (by simp [w0]; rfl)
  have hiso0 (u : Fin 3 → Bool) :
      (Circuit.matrix (Circuit.ofCodes 3
          (([(false, 0, [])] ++ [(false, 1, [])]) ++
            ([(false, 2, [0, 1])] ++ [(false, 2, [])])))).1 u w0 =
        if u = w4 then 1 else 0 := by
    simp only [Circuit.ofCodes_append, Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
    have hg4 (a b : Fin 3 → Bool) :
        (Circuit.matrix (Circuit.ofCodes 3 [(false, 2, [])])).1 a b =
          if b = (fun j ↦ if j = 2 then !a 2 else a j) then 1 else 0 :=
      matrix_single_not (2 : Fin 3) a b
    have hg3 (a b : Fin 3 → Bool) :
        (Circuit.matrix (Circuit.ofCodes 3 [(false, 2, [0, 1])])).1 a b =
          if b = (fun j ↦ if j = 2 then xor (a 2) (a 0 && a 1) else a j) then 1 else 0 :=
      matrix_single_toffoli (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) (by decide) (by decide)
        (by decide) a b
    have hg2 (a b : Fin 3 → Bool) :
        (Circuit.matrix (Circuit.ofCodes 3 [(false, 1, [])])).1 a b =
          if b = (fun j ↦ if j = 1 then !a 1 else a j) then 1 else 0 :=
      matrix_single_not (1 : Fin 3) a b
    have hg1 (a b : Fin 3 → Bool) :
        (Circuit.matrix (Circuit.ofCodes 3 [(false, 0, [])])).1 a b =
          if b = (fun j ↦ if j = 0 then !a 0 else a j) then 1 else 0 :=
      matrix_single_not (0 : Fin 3) a b
    simp_rw [hg4, hg3, hg2, hg1]
    have step1 (a : Fin 3 → Bool) :
        (if w0 = (fun j : Fin 3 ↦ if j = 0 then !a 0 else a j) then (1 : ℂ) else 0) =
          if a = w1 then 1 else 0 := by
      have hiff : w0 = (fun j : Fin 3 ↦ if j = 0 then !a 0 else a j) ↔ a = w1 := by
        simp only [w0, w1, funext_iff, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff,
          and_true]
        cases b₀ <;> cases b₁ <;> cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
          simp [h1, h2]
      by_cases ha : a = w1
      · rw [ite_eq_left ha, ite_eq_left (hiff.mpr ha)]
      · rw [ite_eq_right ha, ite_eq_right (mt hiff.mp ha)]
    have step2 (a : Fin 3 → Bool) :
        (if w1 = (fun j : Fin 3 ↦ if j = 1 then !a 1 else a j) then (1 : ℂ) else 0) =
          if a = w2 then 1 else 0 := by
      have hiff : w1 = (fun j : Fin 3 ↦ if j = 1 then !a 1 else a j) ↔ a = w2 := by
        simp only [w1, w2, funext_iff, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff,
          and_true]
        cases b₀ <;> cases b₁ <;> cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
          simp [h1, h2]
      by_cases ha : a = w2
      · rw [ite_eq_left ha, ite_eq_left (hiff.mpr ha)]
      · rw [ite_eq_right ha, ite_eq_right (mt hiff.mp ha)]
    have step3 (a : Fin 3 → Bool) :
        (if w2 = (fun j : Fin 3 ↦ if j = 2 then xor (a 2) (a 0 && a 1) else a j)
          then (1 : ℂ) else 0) = if a = w3 then 1 else 0 := by
      have hiff :
          w2 = (fun j : Fin 3 ↦ if j = 2 then xor (a 2) (a 0 && a 1) else a j) ↔ a = w3 := by
        simp only [w2, w3, funext_iff, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff,
          and_true]
        cases b₀ <;> cases b₁ <;> cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
          simp [h1, h2]
      by_cases ha : a = w3
      · rw [ite_eq_left ha, ite_eq_left (hiff.mpr ha)]
      · rw [ite_eq_right ha, ite_eq_right (mt hiff.mp ha)]
    have step4 (a : Fin 3 → Bool) :
        (if w3 = (fun j : Fin 3 ↦ if j = 2 then !a 2 else a j) then (1 : ℂ) else 0) =
          if a = w4 then 1 else 0 := by
      have hiff : w3 = (fun j : Fin 3 ↦ if j = 2 then !a 2 else a j) ↔ a = w4 := by
        simp only [w3, w4, funext_iff, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff,
          and_true]
        cases b₀ <;> cases b₁ <;> cases h0 : a 0 <;> cases h1 : a 1 <;> cases h2 : a 2 <;>
          simp [h1, h2]
      by_cases ha : a = w4
      · rw [ite_eq_left ha, ite_eq_left (hiff.mpr ha)]
      · rw [ite_eq_right ha, ite_eq_right (mt hiff.mp ha)]
    simp_rw [step1]
    have hinner1 (a : Fin 3 → Bool) :
        (∑ y, (if y = (fun j ↦ if j = 1 then !a 1 else a j) then (1 : ℂ) else 0) *
          (if y = w1 then 1 else 0)) = if a = w2 then 1 else 0 := by
      rw [Fintype.sum_eq_single w1 (fun y hy ↦ by simp [hy]), ite_eq_left rfl, mul_one, step2]
    simp_rw [hinner1]
    have hinner2 (a : Fin 3 → Bool) :
        (∑ x, (∑ y, (if y = (fun j ↦ if j = 2 then !a 2 else a j) then (1 : ℂ) else 0) *
            (if x = (fun j ↦ if j = 2 then xor (y 2) (y 0 && y 1) else y j) then 1 else 0)) *
          (if x = w2 then 1 else 0)) = if a = w4 then 1 else 0 := by
      rw [Fintype.sum_eq_single w2 (fun x hx ↦ by simp [hx]), ite_eq_left rfl, mul_one]
      simp_rw [step3]
      rw [Fintype.sum_eq_single w3 (fun y hy ↦ by simp [hy]), ite_eq_left rfl, mul_one, step4]
    exact hinner2 u
  have hiso (u : Fin orGate.width → Bool) : orGate.isometry u xIn = if u = w4' then 1 else 0 := by
    rw [isometry_apply, unitary_eq_matrix, hglue]
    exact hiso0 u
  rw [acceptProb_eq_outcomeProb, outcomeProb_eq_re_trace, evalBranch_eq_sum, Matrix.trace_sum]
  have hterm (g : orGate.Garbage → Bool) :
      (orGate.krausOp (fun _ ↦ true) g * pureState (ket xIn) *
          (orGate.krausOp (fun _ ↦ true) g)ᴴ).trace =
        if orGate.outSplitEquiv.symm (((fun _ ↦ true), Fin.elim0), g) = w4' then 1 else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      pureState_apply, ket_apply, krausOp_apply]
    have h0 : ∀ q : Fin 0 → Bool, q = Fin.elim0 := fun q ↦ funext fun i ↦ Fin.elim0 i
    rw [Fintype.sum_eq_single Fin.elim0 (fun q hq ↦ (hq (h0 q)).elim),
      Fintype.sum_eq_single xIn (fun b hb ↦ by simp [hb]),
      Fintype.sum_eq_single xIn (fun a ha ↦ by simp [ha])]
    simp only [↓reduceIte, star_one, mul_one]
    rw [hiso]
    split_ifs <;> simp
  simp_rw [hterm]
  let gOut : orGate.Garbage → Bool := fun j ↦ w4' j.1
  have hw4_cw : w4' (orGate.outCWires 0) = (b₀ || b₁) := rfl
  by_cases hor : (b₀ || b₁) = true
  · have hEq : orGate.outSplitEquiv.symm (((fun _ ↦ true), Fin.elim0), gOut) = w4' := by
      funext w
      by_cases h2 : w = orGate.outCWires 0
      · subst h2
        have hL := orGate.outSplitEquiv_symm_outC (fun _ ↦ true) Fin.elim0 gOut 0
        exact hL.trans (hw4_cw.trans hor).symm
      · have hw : ¬∃ s, orGate.outWires s = w := by
          rintro ⟨s, hs⟩
          cases s with
          | inl i =>
            have hi : i = 0 := Subsingleton.elim i 0
            subst hi; exact h2 hs.symm
          | inr i => exact Fin.elim0 i
        exact orGate.outSplitEquiv_symm_garbage (fun _ ↦ true) Fin.elim0 gOut ⟨w, hw⟩
    rw [Fintype.sum_eq_single gOut]
    · rw [hEq, ite_eq_left rfl, ite_eq_left hor]; exact Complex.one_re
    · intro g hg
      have hne : orGate.outSplitEquiv.symm (((fun _ ↦ true), Fin.elim0), g) ≠ w4' := fun heq ↦
        hg (congrArg Prod.snd (orGate.outSplitEquiv.symm.injective (heq.trans hEq.symm)))
      simp [hne]
  · have hzero : ∀ g : orGate.Garbage → Bool,
        orGate.outSplitEquiv.symm (((fun _ ↦ true), Fin.elim0), g) ≠ w4' := by
      intro g heq
      have h2 := congrFun heq (orGate.outCWires 0)
      have hL := orGate.outSplitEquiv_symm_outC (fun _ ↦ true) Fin.elim0 g 0
      rw [hL, hw4_cw] at h2
      exact hor h2.symm
    simp [hzero, hor]

/-- **Exact OR-composition law**: running independent classical-output verifiers `C₀, C₁` in
parallel and combining their decision bits via `orGate` accepts with probability
`p₀ + p₁ - p₀ * p₁`. -/
theorem acceptProb_orGate_tensor {a b : ℕ} (C₀ : QCircuit a 1 0) (C₁ : QCircuit b 1 0)
    {ρ₀ : Matrix (Fin a → Bool) (Fin a → Bool) ℂ} (hρ₀ : IsDensityMatrix ρ₀)
    {ρ₁ : Matrix (Fin b → Bool) (Fin b → Bool) ℂ} (hρ₁ : IsDensityMatrix ρ₁) :
    ((C₀.decohClassical.tensor C₁.decohClassical).comp orGate).acceptProb (tensorBits ρ₀ ρ₁) =
      C₀.acceptProb ρ₀ + C₁.acceptProb ρ₁ - C₀.acceptProb ρ₀ * C₁.acceptProb ρ₁ := by
  rw [acceptProb_comp, evalChannel_tensor_tensorBits,
    evalChannel_decohClassical C₀ hρ₀.posSemidef, evalChannel_decohClassical C₁ hρ₁.posSemidef]
  have hsum_one {c : ℕ} (C : QCircuit c 1 0) {ρ : Matrix (Fin c → Bool) (Fin c → Bool) ℂ}
      (hρ : IsDensityMatrix ρ) :
      C.outcomeProb ρ (fun _ ↦ false) + C.outcomeProb ρ (fun _ ↦ true) = 1 := by
    have htot := C.sum_outcomeProb hρ
    let e : Bool ≃ (Fin 1 → Bool) :=
      { toFun := fun b _ ↦ b
        invFun := fun f ↦ f 0
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl }
    have hbij : (∑ x : Fin 1 → Bool, C.outcomeProb ρ x) =
        C.outcomeProb ρ (fun _ ↦ false) + C.outcomeProb ρ (fun _ ↦ true) := by
      rw [← Equiv.sum_comp e, Fintype.sum_bool]
      change C.outcomeProb ρ (fun _ ↦ true) + C.outcomeProb ρ (fun _ ↦ false) = _
      ring
    linarith
  have hdec {c : ℕ} (C : QCircuit c 1 0) {ρ : Matrix (Fin c → Bool) (Fin c → Bool) ℂ}
      (hρ : IsDensityMatrix ρ) :
      (∑ x : Fin 1 → Bool, (C.outcomeProb ρ x : ℂ) • pureState (ket x)) =
        ((1 - C.acceptProb ρ : ℝ) : ℂ) • pureState (ket (fun _ ↦ false)) +
          (C.acceptProb ρ : ℂ) • pureState (ket (fun _ ↦ true)) := by
    let e : Bool ≃ (Fin 1 → Bool) :=
      { toFun := fun b _ ↦ b
        invFun := fun f ↦ f 0
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_bool]
    have hf : C.outcomeProb ρ (fun _ ↦ false) = 1 - C.acceptProb ρ := by
      have h1 := hsum_one C hρ
      rw [acceptProb_eq_outcomeProb]
      linarith
    rw [acceptProb_eq_outcomeProb] at hf ⊢
    change (C.outcomeProb ρ (fun _ ↦ true) : ℂ) • pureState (ket (fun _ ↦ true)) +
        (C.outcomeProb ρ (fun _ ↦ false) : ℂ) • pureState (ket (fun _ ↦ false)) = _
    rw [hf, add_comm]
  rw [hdec C₀ hρ₀, hdec C₁ hρ₁]
  set p₀ := C₀.acceptProb ρ₀
  set p₁ := C₁.acceptProb ρ₁
  have hexp :
      tensorBits (((1 - p₀ : ℝ) : ℂ) • pureState (ket (fun _ : Fin 1 ↦ false)) +
          (p₀ : ℂ) • pureState (ket (fun _ : Fin 1 ↦ true)))
        (((1 - p₁ : ℝ) : ℂ) • pureState (ket (fun _ : Fin 1 ↦ false)) +
          (p₁ : ℂ) • pureState (ket (fun _ : Fin 1 ↦ true))) =
        ∑ q : Bool × Bool,
          (((if q.1 then p₀ else 1 - p₀) * (if q.2 then p₁ else 1 - p₁) : ℝ) : ℂ) •
            tensorBits (pureState (ket (fun _ : Fin 1 ↦ q.1)))
              (pureState (ket (fun _ : Fin 1 ↦ q.2))) := by
    ext u v
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, tensorBits_add_left,
      tensorBits_add_right, tensorBits_smul_left, tensorBits_smul_right, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [hexp, acceptProb_sum]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, acceptProb_orGate]
  norm_num
  ring

/-- Wire-routing permutation mapping `(y₀, y₁, y, y)` to `((y₀, y), (y₁, y))`. -/
def routeTwoPairs (m : ℕ) : Fin ((m + m) + (m + m)) ≃ Fin ((m + m) + (m + m)) where
  toFun i :=
    if h1 : i.val < m then ⟨i.val, by omega⟩
    else if h2 : i.val < m + m then ⟨2 * m + (i.val - m), by omega⟩
    else if h3 : i.val < 3 * m then ⟨m + (i.val - 2 * m), by omega⟩
    else ⟨3 * m + (i.val - 3 * m), by omega⟩
  invFun j :=
    if h1 : j.val < m then ⟨j.val, by omega⟩
    else if h2 : j.val < m + m then ⟨2 * m + (j.val - m), by omega⟩
    else if h3 : j.val < 3 * m then ⟨m + (j.val - 2 * m), by omega⟩
    else ⟨3 * m + (j.val - 3 * m), by omega⟩
  left_inv i := by
    ext
    by_cases h1 : i.val < m
    · simp [h1]
    · by_cases h2 : i.val < m + m
      · have ha : ¬(2 * m + (i.val - m) < m) := by omega
        have hb : ¬(2 * m + (i.val - m) < m + m) := by omega
        have hc : 2 * m + (i.val - m) < 3 * m := by omega
        simp [h1, h2, ha, hb, hc]; omega
      · by_cases h3 : i.val < 3 * m
        · have ha : ¬(m + (i.val - 2 * m) < m) := by omega
          have hb : m + (i.val - 2 * m) < m + m := by omega
          simp [h1, h2, h3, ha, hb]; omega
        · have ha : ¬(3 * m + (i.val - 3 * m) < m) := by omega
          have hb : ¬(3 * m + (i.val - 3 * m) < m + m) := by omega
          have hc : ¬(3 * m + (i.val - 3 * m) < 3 * m) := by omega
          simp [h1, h2, h3, ha, hb, hc]; omega
  right_inv j := by
    ext
    by_cases h1 : j.val < m
    · simp [h1]
    · by_cases h2 : j.val < m + m
      · have ha : ¬(2 * m + (j.val - m) < m) := by omega
        have hb : ¬(2 * m + (j.val - m) < m + m) := by omega
        have hc : 2 * m + (j.val - m) < 3 * m := by omega
        simp [h1, h2, ha, hb, hc]; omega
      · by_cases h3 : j.val < 3 * m
        · have ha : ¬(m + (j.val - 2 * m) < m) := by omega
          have hb : m + (j.val - 2 * m) < m + m := by omega
          simp [h1, h2, h3, ha, hb]; omega
        · have ha : ¬(3 * m + (j.val - 3 * m) < m) := by omega
          have hb : ¬(3 * m + (j.val - 3 * m) < m + m) := by omega
          have hc : ¬(3 * m + (j.val - 3 * m) < 3 * m) := by omega
          simp [h1, h2, h3, ha, hb, hc]; omega

/-- Effect of `routeTwoPairs m` on a four-block tensor product `ρ₀ ⊗ ρ₁ ⊗ σ₀ ⊗ σ₁`. -/
theorem matrix_of_routeTwoPairs {m : ℕ}
    (ρ₀ ρ₁ σ₀ σ₁ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) :
    Matrix.of (fun u v ↦
        tensorBits (tensorBits ρ₀ ρ₁) (tensorBits σ₀ σ₁)
          (u ∘ routeTwoPairs m) (v ∘ routeTwoPairs m)) =
      tensorBits (tensorBits ρ₀ σ₀) (tensorBits ρ₁ σ₁) := by
  ext u v
  simp only [Matrix.of_apply, tensorBits_apply]
  have hblocks (w : Fin ((m + m) + (m + m)) → Bool) :
      (splitBits m m (splitBits (m + m) (m + m) (w ∘ routeTwoPairs m)).1).1 =
        (splitBits m m (splitBits (m + m) (m + m) w).1).1 ∧
      (splitBits m m (splitBits (m + m) (m + m) (w ∘ routeTwoPairs m)).1).2 =
        (splitBits m m (splitBits (m + m) (m + m) w).2).1 ∧
      (splitBits m m (splitBits (m + m) (m + m) (w ∘ routeTwoPairs m)).2).1 =
        (splitBits m m (splitBits (m + m) (m + m) w).1).2 ∧
      (splitBits m m (splitBits (m + m) (m + m) (w ∘ routeTwoPairs m)).2).2 =
        (splitBits m m (splitBits (m + m) (m + m) w).2).2 := by
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · simp only [splitBits_fst_apply, Function.comp_apply, routeTwoPairs, Equiv.coe_fn_mk, i.isLt,
        ↓reduceDIte]
    · have h1 : ¬(m + i.val < m) := by omega
      have h2 : m + i.val < m + m := by omega
      simp only [splitBits_fst_apply, splitBits_snd_apply, Function.comp_apply, routeTwoPairs,
        Equiv.coe_fn_mk, h1, h2, ↓reduceDIte]
      exact congrArg w (Fin.ext (by dsimp; omega))
    · have h1 : ¬(m + m + i.val < m) := by omega
      have h2 : ¬(m + m + i.val < m + m) := by omega
      have h3 : m + m + i.val < 3 * m := by omega
      simp only [splitBits_fst_apply, splitBits_snd_apply, Function.comp_apply, routeTwoPairs,
        Equiv.coe_fn_mk, h1, h2, h3, ↓reduceDIte]
      exact congrArg w (Fin.ext (by dsimp; omega))
    · have h1 : ¬(m + m + (m + i.val) < m) := by omega
      have h2 : ¬(m + m + (m + i.val) < m + m) := by omega
      have h3 : ¬(m + m + (m + i.val) < 3 * m) := by omega
      simp only [splitBits_snd_apply, Function.comp_apply, routeTwoPairs, Equiv.coe_fn_mk, h1,
        h2, h3, ↓reduceDIte]
      exact congrArg w (Fin.ext (by dsimp; omega))
  rcases hblocks u with ⟨hu1, hu2, hu3, hu4⟩
  rcases hblocks v with ⟨hv1, hv2, hv3, hv4⟩
  rw [hu1, hu2, hu3, hu4, hv1, hv2, hv3, hv4]
  ring

/-- Three-string membership test circuit `|y₀, y₁, y⟩ ↦ [y = y₀ ∨ y = y₁]` (`O(m)` gates). -/
noncomputable abbrev eqEither (m : ℕ) : QCircuit ((m + m) + m) 1 0 :=
  ((QCircuit.id (m + m)).tensor (copyClassical m)).comp
    ((((eqPair m).decohClassical.tensor (eqPair m).decohClassical).comp orGate).relabelIn
      (routeTwoPairs m))

theorem acceptProb_eqEither (m : ℕ) (y₀ y₁ y : Fin m → Bool) :
    (eqEither m).acceptProb
      (tensorBits (tensorBits (pureState (ket y₀)) (pureState (ket y₁))) (pureState (ket y))) =
      if y = y₀ ∨ y = y₁ then 1 else 0 := by
  rw [acceptProb_comp, evalChannel_tensor_tensorBits, evalChannel_id, evalChannel_copyClassical,
    acceptProb_eq_outcomeProb, outcomeProb_relabelIn, ← acceptProb_eq_outcomeProb,
    matrix_of_routeTwoPairs,
    acceptProb_orGate_tensor (eqPair m) (eqPair m)
      (isDensityMatrix_tensorBits (isDensityMatrix_pureState (norm_ket y₀))
        (isDensityMatrix_pureState (norm_ket y)))
      (isDensityMatrix_tensorBits (isDensityMatrix_pureState (norm_ket y₁))
        (isDensityMatrix_pureState (norm_ket y))),
    acceptProb_eqPair, acceptProb_eqPair]
  by_cases h0 : y₀ = y <;> by_cases h1 : y₁ = y
  · simp [h0, h1]
  · simp [h0, h1]
  · simp [h0, h1]
  · have hnor : ¬(y = y₀ ∨ y = y₁) := by
      rintro (h | h)
      · exact h0 h.symm
      · exact h1 h.symm
    simp [h0, h1, hnor]

/-! ### `𝔽₂` inner-product circuit `bitInnerProdCircuit` (for `PV.Dec`) -/

/-- `n`-Toffoli layer computing `z · w mod 2` into ancilla wire `n + n`. -/
@[expose] def bitInnerProdLayer (n : ℕ) : List GateCode :=
  (List.finRange n).map fun i ↦ (false, n + n, [i.val, n + i.val])

theorem wellFormed_bitInnerProdLayer (n : ℕ) :
    ∀ g ∈ bitInnerProdLayer n, g.WellFormed ((n + n) + 1) := by
  intro g hg
  rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
  have hi := i.isLt
  refine ⟨by simp, by simp; omega, fun u hu ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl <;> omega

private def partialInnerProd {n : ℕ} (r : ℕ) (z w : Fin n → Bool) : Bool :=
  decide ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < r),
    if z i && w i then (1 : ZMod 2) else 0) = 1)

private theorem partialInnerProd_zero {n : ℕ} (z w : Fin n → Bool) :
    partialInnerProd 0 z w = false := by
  simp [partialInnerProd]

private theorem partialInnerProd_succ {n : ℕ} (r : ℕ) (hr : r < n) (z w : Fin n → Bool) :
    partialInnerProd (r + 1) z w = xor (partialInnerProd r z w) (z ⟨r, hr⟩ && w ⟨r, hr⟩) := by
  unfold partialInnerProd
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val < r + 1) =
      insert ⟨r, hr⟩ (Finset.univ.filter (fun i : Fin n ↦ i.val < r)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨r, hr⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦ i.val < r) := by
    simp
  rw [hfilt, Finset.sum_insert hnotmem]
  have haux (a : Bool) (s : ZMod 2) :
      decide (((if a then (1 : ZMod 2) else 0) + s) = 1) = xor (decide (s = 1)) a := by
    revert a s; decide
  exact haux (z ⟨r, hr⟩ && w ⟨r, hr⟩) _

private theorem partialInnerProd_eq_bitInnerProd {n : ℕ} (z w : Fin n → Bool) :
    partialInnerProd n z w = bitInnerProd z w := by
  unfold partialInnerProd
  rw [bitInnerProd_eq_decide]
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val < n) = Finset.univ := by
    ext i; simp
  rw [hfilt]

private theorem matrix_bitInnerProdLayer_prefix (n r : ℕ) (hr : r ≤ n)
    (y u : Fin ((n + n) + 1) → Bool) :
    (Circuit.matrix (Circuit.ofCodes ((n + n) + 1) ((bitInnerProdLayer n).take r))).1 y u =
      if (∀ w : Fin ((n + n) + 1), w ≠ Fin.last (n + n) → y w = u w) ∧
          y (Fin.last (n + n)) =
            xor (u (Fin.last (n + n)))
              (partialInnerProd r (fun i : Fin n ↦ u ⟨i.val, by omega⟩)
                (fun i : Fin n ↦ u ⟨n + i.val, by omega⟩)) then
        1
      else 0 := by
  induction r generalizing y with
  | zero =>
    simp only [List.take_zero, Circuit.ofCodes, List.filterMap_nil, Circuit.matrix_nil,
      OneMemClass.coe_one, Matrix.one_apply, partialInnerProd_zero, Bool.xor_false]
    have hiff : y = u ↔
        (∀ w : Fin ((n + n) + 1), w ≠ Fin.last (n + n) → y w = u w) ∧
          y (Fin.last (n + n)) = u (Fin.last (n + n)) := by
      constructor
      · rintro rfl; exact ⟨fun _ _ ↦ rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        funext w
        by_cases hw : w = Fin.last (n + n)
        · subst hw; exact h2
        · exact h1 w hw
    by_cases h : y = u
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  | succ r ih =>
    have hlt : r < n := by omega
    have hlen : r < (bitInnerProdLayer n).length := by simp [bitInnerProdLayer, hlt]
    have htake : (bitInnerProdLayer n).take (r + 1) =
        (bitInnerProdLayer n).take r ++ [(false, n + n, [r, n + r])] := by
      rw [List.take_succ_eq_append_getElem hlen]
      simp [bitInnerProdLayer]
    rw [htake, Circuit.ofCodes_append, Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
    let c₁ : Fin ((n + n) + 1) := ⟨r, by omega⟩
    let c₂ : Fin ((n + n) + 1) := ⟨n + r, by omega⟩
    let t : Fin ((n + n) + 1) := Fin.last (n + n)
    have h12 : c₁ ≠ c₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [c₁, c₂] at this; omega
    have h1t : c₁ ≠ t := fun h ↦ by have := congrArg Fin.val h; dsimp [c₁, t] at this; omega
    have h2t : c₂ ≠ t := fun h ↦ by have := congrArg Fin.val h; dsimp [c₂, t] at this; omega
    let flipY : Fin ((n + n) + 1) → Bool := fun w ↦
      if w = t then xor (y t) (y c₁ && y c₂) else y w
    have hgate (a : Fin ((n + n) + 1) → Bool) :
        (Circuit.matrix (Circuit.ofCodes ((n + n) + 1) [(false, n + n, [r, n + r])])).1 y a =
          if a = flipY then 1 else 0 :=
      matrix_single_toffoli c₁ c₂ t h12 h1t h2t y a
    simp_rw [hgate]
    rw [Fintype.sum_eq_single flipY (fun a ha ↦ by simp [ha]), ite_eq_left rfl, one_mul,
      ih (by omega) flipY]
    have hiff :
        ((∀ w : Fin ((n + n) + 1), w ≠ t → flipY w = u w) ∧
          flipY t = xor (u t)
            (partialInnerProd r (fun i : Fin n ↦ u ⟨i.val, by omega⟩)
              (fun i : Fin n ↦ u ⟨n + i.val, by omega⟩))) ↔
        ((∀ w : Fin ((n + n) + 1), w ≠ t → y w = u w) ∧
          y t = xor (u t)
            (partialInnerProd (r + 1) (fun i : Fin n ↦ u ⟨i.val, by omega⟩)
              (fun i : Fin n ↦ u ⟨n + i.val, by omega⟩))) := by
      have hoff (w : Fin ((n + n) + 1)) (hw : w ≠ t) : flipY w = y w := by simp [flipY, hw]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : ∀ w, w ≠ t → y w = u w := fun w hw ↦ (hoff w hw).symm.trans (h1 w hw)
        refine ⟨h1', ?_⟩
        simp only [flipY, ↓reduceIte, h1' c₁ h1t, h1' c₂ h2t] at h2
        rw [partialInnerProd_succ r hlt]
        have hxor := congrArg (fun b ↦ xor b (u c₁ && u c₂)) h2
        simpa [c₁, c₂, Bool.xor_assoc, Bool.xor_self, Bool.xor_false] using hxor
      · rintro ⟨h1, h2⟩
        refine ⟨fun w hw ↦ (hoff w hw).trans (h1 w hw), ?_⟩
        simp only [flipY, ↓reduceIte, h1 c₁ h1t, h1 c₂ h2t]
        rw [partialInnerProd_succ r hlt] at h2
        rw [h2]
        simp [c₁, c₂]
    by_cases h :
        (∀ w : Fin ((n + n) + 1), w ≠ t → flipY w = u w) ∧
          flipY t = xor (u t)
            (partialInnerProd r (fun i : Fin n ↦ u ⟨i.val, by omega⟩)
              (fun i : Fin n ↦ u ⟨n + i.val, by omega⟩))
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- `n`-Toffoli circuit computing the `𝔽₂` inner product `|z, w⟩ ↦ bitInnerProd z w`. -/
def bitInnerProdCircuit (n : ℕ) : QCircuit (n + n) 1 0 where
  width := (n + n) + 1
  gates := bitInnerProdLayer n
  inWires := Fin.castAddEmb 1
  outCWires := ⟨fun _ ↦ Fin.last (n + n), fun i j _ ↦ Subsingleton.elim i j⟩
  outQWires := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  out_disjoint _ j := Fin.elim0 j
  wellFormed := wellFormed_bitInnerProdLayer n

theorem bitInnerProdCircuit_width (n : ℕ) : (bitInnerProdCircuit n).width = (n + n) + 1 := by rfl

theorem bitInnerProdCircuit_gates_length (n : ℕ) : (bitInnerProdCircuit n).gates.length = n := by
  simp [bitInnerProdCircuit, bitInnerProdLayer]

/-- Exact outcome probability of `bitInnerProdCircuit n` on basis input `|z, w⟩`. -/
theorem outcomeProb_bitInnerProdCircuit (n : ℕ) (z w : Fin n → Bool) (b : Bool) :
    (bitInnerProdCircuit n).outcomeProb
      (tensorBits (pureState (ket z)) (pureState (ket w))) (fun _ ↦ b) =
      if bitInnerProd z w = b then 1 else 0 := by
  classical
  rw [tensorBits_pureState_ket]
  set xIn : Fin (n + n) → Bool := (splitBits n n).symm (z, w)
  set sIn : Fin ((n + n) + 1) → Bool := glue (Fin.castAddEmb 1) xIn (bitZero _)
  set sOut : Fin ((n + n) + 1) → Bool := fun j ↦
    if j = Fin.last (n + n) then bitInnerProd z w else sIn j
  let sOut' : Fin (bitInnerProdCircuit n).width → Bool := sOut
  have hsIn_last : sIn (Fin.last (n + n)) = false :=
    glue_of_not _ _ _ fun i hi ↦ by
      have hval := congrArg Fin.val hi
      change i.val = n + n at hval
      omega
  have hsIn_z (i : Fin n) : sIn ⟨i.val, by omega⟩ = z i := by
    have h1 := glue_apply_emb (Fin.castAddEmb 1) xIn (bitZero ((n + n) + 1)) ⟨i.val, by omega⟩
    have h2 : (Fin.castAddEmb 1 : Fin (n + n) ↪ Fin ((n + n) + 1)) ⟨i.val, by omega⟩ =
        ⟨i.val, by omega⟩ := rfl
    rw [h2] at h1
    simpa [sIn, xIn, splitBits_symm_apply, i.isLt] using h1
  have hsIn_w (i : Fin n) : sIn ⟨n + i.val, by omega⟩ = w i := by
    have h1 := glue_apply_emb (Fin.castAddEmb 1) xIn (bitZero ((n + n) + 1)) ⟨n + i.val, by omega⟩
    have h2 : (Fin.castAddEmb 1 : Fin (n + n) ↪ Fin ((n + n) + 1)) ⟨n + i.val, by omega⟩ =
        ⟨n + i.val, by omega⟩ := rfl
    rw [h2] at h1
    have hnotlt : ¬(n + i.val < n) := by omega
    have hsub : n + i.val - n = i.val := by omega
    simpa [sIn, xIn, splitBits_symm_apply, hnotlt, hsub] using h1
  have hiso0 (u : Fin ((n + n) + 1) → Bool) :
      (Circuit.matrix (Circuit.ofCodes ((n + n) + 1) (bitInnerProdLayer n))).1 u sIn =
        if u = sOut then 1 else 0 := by
    have htake : (bitInnerProdLayer n).take n = bitInnerProdLayer n := by
      rw [List.take_of_length_le]; simp [bitInnerProdLayer]
    rw [← htake, matrix_bitInnerProdLayer_prefix n n le_rfl u sIn]
    have hz_eq : (fun i : Fin n ↦ sIn ⟨i.val, by omega⟩) = z := funext hsIn_z
    have hw_eq : (fun i : Fin n ↦ sIn ⟨n + i.val, by omega⟩) = w := funext hsIn_w
    rw [hsIn_last, hz_eq, hw_eq, Bool.false_xor, partialInnerProd_eq_bitInnerProd]
    have hiff :
        ((∀ j : Fin ((n + n) + 1), j ≠ Fin.last (n + n) → u j = sIn j) ∧
          u (Fin.last (n + n)) = bitInnerProd z w) ↔ u = sOut := by
      constructor
      · rintro ⟨h1, h2⟩
        funext j
        by_cases hj : j = Fin.last (n + n)
        · subst hj; simpa [sOut] using h2
        · simpa [sOut, hj] using h1 j hj
      · rintro rfl
        exact ⟨fun j hj ↦ by simp [sOut, hj], by simp [sOut]⟩
    by_cases hu : u = sOut
    · rw [ite_eq_left hu, ite_eq_left (hiff.mpr hu)]
    · rw [ite_eq_right hu, ite_eq_right (mt hiff.mp hu)]
  have hiso (u : Fin (bitInnerProdCircuit n).width → Bool) :
      (bitInnerProdCircuit n).isometry u xIn = if u = sOut' then 1 else 0 := by
    rw [isometry_apply, unitary_eq_matrix]
    exact hiso0 u
  rw [outcomeProb_eq_re_trace, evalBranch_eq_sum, Matrix.trace_sum]
  have hterm (g : (bitInnerProdCircuit n).Garbage → Bool) :
      ((bitInnerProdCircuit n).krausOp (fun _ ↦ b) g * pureState (ket xIn) *
          ((bitInnerProdCircuit n).krausOp (fun _ ↦ b) g)ᴴ).trace =
        if (bitInnerProdCircuit n).outSplitEquiv.symm (((fun _ ↦ b), Fin.elim0), g) = sOut' then 1
        else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      pureState_apply, ket_apply, krausOp_apply]
    have h0 : ∀ q : Fin 0 → Bool, q = Fin.elim0 := fun q ↦ funext fun i ↦ Fin.elim0 i
    rw [Fintype.sum_eq_single Fin.elim0 (fun q hq ↦ (hq (h0 q)).elim),
      Fintype.sum_eq_single xIn (fun b' hb ↦ by simp [hb]),
      Fintype.sum_eq_single xIn (fun a ha ↦ by simp [ha])]
    simp only [↓reduceIte, star_one, mul_one]
    rw [hiso]
    split_ifs <;> simp
  simp_rw [hterm]
  let gOut : (bitInnerProdCircuit n).Garbage → Bool := fun j ↦ sOut' j.1
  have hsOut_cw : sOut' ((bitInnerProdCircuit n).outCWires 0) = bitInnerProd z w := by
    have hcw : (bitInnerProdCircuit n).outCWires 0 = Fin.last (n + n) := rfl
    change sOut (Fin.last (n + n)) = bitInnerProd z w
    simp [sOut]
  by_cases hbi : bitInnerProd z w = b
  · have hEq : (bitInnerProdCircuit n).outSplitEquiv.symm (((fun _ ↦ b), Fin.elim0), gOut) =
        sOut' := by
      funext j
      by_cases hj : j = (bitInnerProdCircuit n).outCWires 0
      · subst hj
        have hL := (bitInnerProdCircuit n).outSplitEquiv_symm_outC (fun _ ↦ b) Fin.elim0 gOut 0
        exact hL.trans (hsOut_cw.trans hbi).symm
      · have hnw : ¬∃ s, (bitInnerProdCircuit n).outWires s = j := by
          rintro ⟨s, hs⟩
          cases s with
          | inl i =>
            have hi : i = 0 := Subsingleton.elim i 0
            subst hi; exact hj hs.symm
          | inr i => exact Fin.elim0 i
        exact (bitInnerProdCircuit n).outSplitEquiv_symm_garbage (fun _ ↦ b) Fin.elim0 gOut
          ⟨j, hnw⟩
    rw [Fintype.sum_eq_single gOut]
    · rw [hEq, ite_eq_left rfl, ite_eq_left hbi]; exact Complex.one_re
    · intro g hg
      have hne : (bitInnerProdCircuit n).outSplitEquiv.symm (((fun _ ↦ b), Fin.elim0), g) ≠
          sOut' := fun heq ↦
        hg (congrArg Prod.snd ((bitInnerProdCircuit n).outSplitEquiv.symm.injective
          (heq.trans hEq.symm)))
      simp [hne]
  · have hzero : ∀ g : (bitInnerProdCircuit n).Garbage → Bool,
        (bitInnerProdCircuit n).outSplitEquiv.symm (((fun _ ↦ b), Fin.elim0), g) ≠ sOut' := by
      intro g heq
      have hl := congrFun heq ((bitInnerProdCircuit n).outCWires 0)
      have hL := (bitInnerProdCircuit n).outSplitEquiv_symm_outC (fun _ ↦ b) Fin.elim0 g 0
      rw [hL, hsOut_cw] at hl
      exact hbi hl.symm
    simp [hzero, hbi]

end QCircuit

/-! ### Polynomial-size lifts to `QPTFamily` -/

namespace QPTFamily

/-- Family of left-register discard circuits. -/
def dropLeft {a b : ℕ → ℕ} (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) :
    QPTFamily (fun k ↦ a k + b k) (fun _ ↦ 0) b where
  circuit k := QCircuit.dropLeft (a k) (b k)
  poly_width := ha.add hb
  poly_gates := by
    have h0 : (fun k ↦ (QCircuit.dropLeft (a k) (b k)).gates.length) = fun _ ↦ 0 :=
      funext fun _ ↦ rfl
    rw [h0]; exact PolynomiallyBounded.const 0

theorem dropLeft_circuit {a b : ℕ → ℕ} (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b)
    (k : ℕ) : (dropLeft ha hb).circuit k = QCircuit.dropLeft (a k) (b k) := by rfl

/-- Family of right-register discard circuits. -/
def dropRight {a b : ℕ → ℕ} (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) :
    QPTFamily (fun k ↦ a k + b k) (fun _ ↦ 0) a where
  circuit k := QCircuit.dropRight (a k) (b k)
  poly_width := ha.add hb
  poly_gates := by
    have h0 : (fun k ↦ (QCircuit.dropRight (a k) (b k)).gates.length) = fun _ ↦ 0 :=
      funext fun _ ↦ rfl
    rw [h0]; exact PolynomiallyBounded.const 0

theorem dropRight_circuit {a b : ℕ → ℕ} (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b)
    (k : ℕ) : (dropRight ha hb).circuit k = QCircuit.dropRight (a k) (b k) := by rfl

/-- Family of classical basis-state copying circuits `|x⟩ ↦ |x⟩ ⊗ |x⟩`. -/
def copyClassical {k : ℕ → ℕ} (hk : PolynomiallyBounded k) :
    QPTFamily k (fun _ ↦ 0) (fun n ↦ k n + k n) where
  circuit n := QCircuit.copyClassical (k n)
  poly_width := by
    have h : (fun n ↦ (QCircuit.copyClassical (k n)).width) = fun n ↦ k n + k n :=
      funext fun n ↦ QCircuit.copyClassical_width (k n)
    rw [h]; exact hk.add hk
  poly_gates := by
    have h : (fun n ↦ (QCircuit.copyClassical (k n)).gates.length) = k :=
      funext fun n ↦ QCircuit.copyClassical_gates_length (k n)
    rw [h]; exact hk

theorem copyClassical_circuit {k : ℕ → ℕ} (hk : PolynomiallyBounded k) (n : ℕ) :
    (copyClassical hk).circuit n = QCircuit.copyClassical (k n) := by rfl

/-- Family of 4-gate classical OR circuits. -/
def orGate : QPTFamily (fun _ ↦ 1 + 1) (fun _ ↦ 1) (fun _ ↦ 0) where
  circuit _ := QCircuit.orGate
  poly_width := by
    have h : (fun _ : ℕ ↦ QCircuit.orGate.width) = fun _ ↦ 3 :=
      funext fun _ ↦ QCircuit.orGate_width
    rw [h]; exact PolynomiallyBounded.const 3
  poly_gates := by
    have h : (fun _ : ℕ ↦ QCircuit.orGate.gates.length) = fun _ ↦ 4 :=
      funext fun _ ↦ QCircuit.orGate_gates_length
    rw [h]; exact PolynomiallyBounded.const 4

theorem orGate_circuit (k : ℕ) : orGate.circuit k = QCircuit.orGate := by rfl

/-- Family of three-string membership test circuits `|y₀, y₁, y⟩ ↦ [y ∈ {y₀, y₁}]`. -/
noncomputable def eqEither {m : ℕ → ℕ} (hm : PolynomiallyBounded m) :
    QPTFamily (fun k ↦ (m k + m k) + m k) (fun _ ↦ 1) (fun _ ↦ 0) where
  circuit k := QCircuit.eqEither (m k)
  poly_width := by
    have hbound : PolynomiallyBounded (fun k ↦
        ((m k + m k) + (m k + m k)) +
          (((((m k + m k) + (2 * m k + 1)) + 1) + (((m k + m k) + (2 * m k + 1)) + 1)) + 3)) :=
      let h1 := hm.add hm
      let h2 := ((PolynomiallyBounded.const 2).mul hm).add (PolynomiallyBounded.const 1)
      let h3 := (h1.add h2).add (PolynomiallyBounded.const 1)
      (h1.add h1).add ((h3.add h3).add (PolynomiallyBounded.const 3))
    refine hbound.mono_of_le fun k ↦ ?_
    have hc : (QCircuit.copyClassical (m k)).width = m k + m k := QCircuit.copyClassical_width _
    have hx : (QCircuit.xorIntoSecond (m k)).width = m k + m k := QCircuit.xorIntoSecond_width _
    have he : (QCircuit.eqConst (bitZero (m k))).width = 2 * m k + 1 := QCircuit.eqConst_width _
    have ho : QCircuit.orGate.width = 3 := QCircuit.orGate_width
    change ((m k + m k) + (QCircuit.copyClassical (m k)).width) +
        (((((QCircuit.xorIntoSecond (m k)).width + (QCircuit.eqConst (bitZero (m k))).width) + 1) +
          (((QCircuit.xorIntoSecond (m k)).width + (QCircuit.eqConst (bitZero (m k))).width) + 1)) +
          QCircuit.orGate.width) ≤
        ((m k + m k) + (m k + m k)) +
          (((((m k + m k) + (2 * m k + 1)) + 1) + (((m k + m k) + (2 * m k + 1)) + 1)) + 3)
    omega
  poly_gates := by
    have hbound : PolynomiallyBounded (fun k ↦
        m k + (((m k + (2 * m k + 1)) + 1) + ((m k + (2 * m k + 1)) + 1) + 4)) :=
      let h1 := hm.add (((PolynomiallyBounded.const 2).mul hm).add (PolynomiallyBounded.const 1))
      let h2 := h1.add (PolynomiallyBounded.const 1)
      hm.add ((h2.add h2).add (PolynomiallyBounded.const 4))
    refine hbound.mono_of_le fun k ↦ ?_
    have hc : (QCircuit.copyClassical (m k)).gates.length = m k :=
      QCircuit.copyClassical_gates_length _
    have hx : (QCircuit.xorIntoSecond (m k)).gates.length = m k :=
      QCircuit.xorIntoSecond_gates_length _
    have he := QCircuit.eqConst_gates_length_le (bitZero (m k))
    have ho : QCircuit.orGate.gates.length = 4 := QCircuit.orGate_gates_length
    have hid : (QCircuit.id (m k + m k)).gates.length = 0 := rfl
    have hrel : ∀ {a b c d : ℕ} (C : QCircuit a c d) (e : Fin b ≃ Fin a),
        (C.relabelIn e).gates.length = C.gates.length := fun _ _ ↦ rfl
    have h1 : (QCircuit.eqEither (m k)).gates.length =
        ((QCircuit.id (m k + m k)).tensor (QCircuit.copyClassical (m k))).gates.length +
          ((((QCircuit.eqPair (m k)).decohClassical.tensor
              (QCircuit.eqPair (m k)).decohClassical).comp QCircuit.orGate).relabelIn
            (QCircuit.routeTwoPairs (m k))).gates.length :=
      QCircuit.comp_gates_length _ _
    rw [h1, QCircuit.tensor_gates_length, hrel, QCircuit.comp_gates_length,
      QCircuit.tensor_gates_length, QCircuit.decohClassical_gates_length,
      QCircuit.comp_gates_length]
    dsimp only
    omega

/-- Family of `𝔽₂` inner-product circuits `|z, w⟩ ↦ bitInnerProd z w`. -/
def bitInnerProdCircuit {n : ℕ → ℕ} (hn : PolynomiallyBounded n) :
    QPTFamily (fun k ↦ n k + n k) (fun _ ↦ 1) (fun _ ↦ 0) where
  circuit k := QCircuit.bitInnerProdCircuit (n k)
  poly_width := by
    have h : (fun k ↦ (QCircuit.bitInnerProdCircuit (n k)).width) = fun k ↦ (n k + n k) + 1 :=
      funext fun k ↦ QCircuit.bitInnerProdCircuit_width (n k)
    rw [h]; exact (hn.add hn).add (PolynomiallyBounded.const 1)
  poly_gates := by
    have h : (fun k ↦ (QCircuit.bitInnerProdCircuit (n k)).gates.length) = n :=
      funext fun k ↦ QCircuit.bitInnerProdCircuit_gates_length (n k)
    rw [h]; exact hn

theorem eqEither_circuit {m : ℕ → ℕ} (hm : PolynomiallyBounded m) (k : ℕ) :
    (eqEither hm).circuit k = QCircuit.eqEither (m k) := by rfl

theorem bitInnerProdCircuit_circuit {n : ℕ → ℕ} (hn : PolynomiallyBounded n) (k : ℕ) :
    (bitInnerProdCircuit hn).circuit k = QCircuit.bitInnerProdCircuit (n k) := by rfl

end QPTFamily

end Papers.arxiv_2304_09846
