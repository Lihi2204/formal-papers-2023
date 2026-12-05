module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben DalFavero, Rahul Sarkar, Jeremiah
   Rowland, Daan Camps, Nicolas Sawaya, Ryan LaRose, "Measurement reduction for expectation
   values via fine-grained commutativity", arXiv:2312.11840, https://arxiv.org/abs/2312.11840.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11840.KCommutativity

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Clifford Group Gates, Reachability Count, and Diagonalized Pauli Subgroups

This module formalizes the first part of Appendix A
(`sec:lower-bound-diagonalization-gate-complexity`, `main.tex:495-535,560-564`) of DalFavero et al.,
*Measurement reduction for expectation values via fine-grained commutativity* (`arXiv:2312.11840`):

1. Verification that every placed gate from `{CNOT, H, S, I}` belongs to `CliffordGroup n` and
   that `cliffordReachable n d` has cardinality at most `(n ^ 2 + n + 1) ^ d` (`main.tex:561-563`).
2. **Appendix Lemma 1 (`lem:helper1`, `main.tex:507-534`)**: for any `U ∈ CliffordGroup n`, the
   unique `n`-qubit Pauli operators (modulo phase factors) diagonalized by `U` upon conjugation form
   a commuting subgroup of `PauliOp (Fin n)` of size `2 ^ n`, whose symplectic vectors form an
   `n`-dimensional `ZMod 2`-subspace `diagSymplecticSubspace U`.
-/

public section

namespace Papers.arxiv_2312_11840

open InformationTheory.Coding Cslib.Quantum
open scoped Matrix

section SingleQubitPaulisAndCliffordGates

/-- Single-qubit `X` operator on qubit `j : Fin n`. -/
def singleX {n : ℕ} (j : Fin n) : PauliOp (Fin n) :=
  PauliOp.pauliX (Pi.single j 1)

/-- Single-qubit `Z` operator on qubit `j : Fin n`. -/
def singleZ {n : ℕ} (j : Fin n) : PauliOp (Fin n) :=
  PauliOp.pauliZ (Pi.single j 1)

/-- Single-qubit `Y = i X Z` operator on qubit `j : Fin n`. -/
def singleY {n : ℕ} (j : Fin n) : PauliOp (Fin n) :=
  PauliOp.ofLocalFactors 0 (Pi.single j (1, 1))

private lemma boolEquivZMod2_add_one (b : Bool) :
    boolEquivZMod2 (!b) = boolEquivZMod2 b + 1 := by
  cases b
  · simp [boolEquivZMod2_false, boolEquivZMod2_true]
  · simp only [Bool.not_true, boolEquivZMod2_false, boolEquivZMod2_true]; decide

private lemma bitStringEquiv_update_not {n : ℕ} (x : Fin n → Bool) (j : Fin n) :
    bitStringEquiv n (Function.update x j (!x j)) = bitStringEquiv n x + Pi.single j 1 := by
  funext i
  by_cases hij : i = j
  · subst hij
    simp [boolEquivZMod2_add_one]
  · simp [hij]

private lemma pauliBoolMatrix_phaseShift {n : ℕ} (α : ZMod 4) :
    pauliBoolMatrix (phaseShift (ι := Fin n) α) = (Complex.I ^ α.val) • 1 := by
  ext y x
  simp only [pauliBoolMatrix_apply, PauliOp.toMatrix_apply, xVec_phaseShift, zVec_phaseShift,
    phase_phaseShift, add_zero, Pi.zero_apply, zero_mul, ZMod.val_zero, pow_zero,
    Finset.prod_const_one, mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hyx : y = x
  · subst hyx; simp
  · have hne : bitStringEquiv n y ≠ bitStringEquiv n x := (bitStringEquiv n).injective.ne hyx
    simp [hyx, hne]

private lemma pauliBoolMatrix_singleZ_apply {n : ℕ} (j : Fin n) (y x : Fin n → Bool) :
    pauliBoolMatrix (singleZ j) y x = if y = x then (if x j then -1 else 1) else 0 := by
  rw [pauliBoolMatrix_apply, PauliOp.toMatrix_apply]
  simp only [singleZ, PauliOp.phase_pauliZ, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ,
    ZMod.val_zero, pow_zero, one_mul, add_zero]
  rw [if_congr (bitStringEquiv n).injective.eq_iff rfl rfl]
  by_cases hyx : y = x
  · simp only [hyx, ↓reduceIte]
    rw [Finset.prod_eq_single j]
    · cases hx : x j <;> simp [hx, ZMod.val_one]
    · intro q _ hqj; simp [hqj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · simp [hyx]

private lemma pauliBoolMatrix_singleX_apply {n : ℕ} (j : Fin n) (y x : Fin n → Bool) :
    pauliBoolMatrix (singleX j) y x = if y = Function.update x j (!x j) then 1 else 0 := by
  rw [pauliBoolMatrix_apply, PauliOp.toMatrix_apply]
  simp only [singleX, PauliOp.phase_pauliX, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX,
    ZMod.val_zero, pow_zero, one_mul, Pi.zero_apply, zero_mul, Finset.prod_const_one]
  rw [← bitStringEquiv_update_not x j, if_congr (bitStringEquiv n).injective.eq_iff rfl rfl]

private lemma pauliBoolMatrix_singleY_apply {n : ℕ} (j : Fin n) (y x : Fin n → Bool) :
    pauliBoolMatrix (singleY j) y x =
      if y = Function.update x j (!x j) then (if x j then -Complex.I else Complex.I) else 0 := by
  rw [pauliBoolMatrix_apply, PauliOp.toMatrix_apply]
  have hxvec : (singleY j).xVec = Pi.single j 1 := by
    funext q
    by_cases hqj : q = j
    · subst hqj; simp [singleY]
    · simp [singleY, hqj]
  have hzvec : (singleY j).zVec = Pi.single j 1 := by
    funext q
    by_cases hqj : q = j
    · subst hqj; simp [singleY]
    · simp [singleY, hqj]
  have hphase : (singleY j).phase = 1 := by
    unfold singleY
    rw [PauliOp.ofLocalFactors_def]
    simp only [zero_add]
    rw [Finset.sum_eq_single j]
    · simp [ZMod.val_one]
    · intro q _ hqj; simp [hqj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  rw [hxvec, hzvec, hphase, ← bitStringEquiv_update_not x j,
    if_congr (bitStringEquiv n).injective.eq_iff rfl rfl]
  by_cases hyx : y = Function.update x j (!x j)
  · simp only [hyx, ↓reduceIte]
    have hI : (Complex.I : ℂ) ^ (1 : ZMod 4).val = Complex.I := by
      have h1 : (1 : ZMod 4).val = 1 := by decide
      rw [h1, pow_one]
    rw [hI, Finset.prod_eq_single j]
    · cases hx : x j <;> simp [hx, ZMod.val_one]
    · intro q _ hqj; simp [hqj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · simp [hyx]

private lemma pauliOp_mem_closure_single {n : ℕ} (P : PauliOp (Fin n)) :
    P ∈ Subgroup.closure
      ({Q | ∃ α : ZMod 4, Q = phaseShift α} ∪
        {Q | ∃ j : Fin n, Q = singleX j} ∪
        {Q | ∃ j : Fin n, Q = singleZ j}) := by
  let G := Subgroup.closure
    ({Q : PauliOp (Fin n) | ∃ α : ZMod 4, Q = phaseShift α} ∪
      {Q | ∃ j : Fin n, Q = singleX j} ∪
      {Q | ∃ j : Fin n, Q = singleZ j})
  have hph : ∀ α : ZMod 4, phaseShift (ι := Fin n) α ∈ G := fun α ↦
    Subgroup.subset_closure (.inl (.inl ⟨α, rfl⟩))
  have hX : ∀ x : Fin n → ZMod 2, PauliOp.pauliX x ∈ G := by
    intro x
    have hx_sum : x = ∑ j : Fin n, Pi.single j (x j) := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hfin : ∀ s : Finset (Fin n), PauliOp.pauliX (∑ j ∈ s, Pi.single j (x j)) ∈ G := by
      intro s
      induction s using Finset.induction with
      | empty => simp [G.one_mem]
      | insert j s hjs ih =>
        rw [Finset.sum_insert hjs, ← PauliOp.pauliX_mul_pauliX]
        refine G.mul_mem ?_ ih
        have hcases : x j = 0 ∨ x j = 1 := by generalize x j = a; revert a; decide
        rcases hcases with hj0 | hj1
        · rw [hj0, Pi.single_zero, PauliOp.pauliX_zero]; exact G.one_mem
        · rw [hj1]; exact Subgroup.subset_closure (.inl (.inr ⟨j, rfl⟩))
    rw [hx_sum]
    exact hfin Finset.univ
  have hZ : ∀ z : Fin n → ZMod 2, PauliOp.pauliZ z ∈ G := by
    intro z
    have hz_sum : z = ∑ j : Fin n, Pi.single j (z j) := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hfin : ∀ s : Finset (Fin n), PauliOp.pauliZ (∑ j ∈ s, Pi.single j (z j)) ∈ G := by
      intro s
      induction s using Finset.induction with
      | empty => simp [G.one_mem]
      | insert j s hjs ih =>
        rw [Finset.sum_insert hjs, ← PauliOp.pauliZ_mul_pauliZ]
        refine G.mul_mem ?_ ih
        have hcases : z j = 0 ∨ z j = 1 := by generalize z j = a; revert a; decide
        rcases hcases with hj0 | hj1
        · rw [hj0, Pi.single_zero, PauliOp.pauliZ_zero]; exact G.one_mem
        · rw [hj1]; exact Subgroup.subset_closure (.inr ⟨j, rfl⟩)
    rw [hz_sum]
    exact hfin Finset.univ
  have hdecomp : P = phaseShift P.phase * (PauliOp.pauliX P.xVec * PauliOp.pauliZ P.zVec) := by
    rw [PauliOp.pauliX_mul_pauliZ, phaseShift_mul, add_zero]
  rw [hdecomp]
  exact G.mul_mem (hph P.phase) (G.mul_mem (hX P.xVec) (hZ P.zVec))

/-- To prove `U ∈ CliffordGroup n`, it suffices to check that `U` conjugates every single-qubit
`X_j` and `Z_j` into the Pauli group. -/
private lemma mem_cliffordGroup_of_single {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hX : ∀ j : Fin n, ∃ Q : PauliOp (Fin n),
      U.val * pauliBoolMatrix (singleX j) * star U.val = pauliBoolMatrix Q)
    (hZ : ∀ j : Fin n, ∃ Q : PauliOp (Fin n),
      U.val * pauliBoolMatrix (singleZ j) * star U.val = pauliBoolMatrix Q) :
    U ∈ CliffordGroup n := by
  have hU_mul : U.val * star U.val = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hU_mul' : star U.val * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  let H : Subgroup (PauliOp (Fin n)) :=
    { carrier := {P | ∃ Q : PauliOp (Fin n),
        U.val * pauliBoolMatrix P * star U.val = pauliBoolMatrix Q}
      one_mem' := ⟨1, by simp [hU_mul]⟩
      mul_mem' := fun {P₁ P₂} ⟨Q₁, hQ₁⟩ ⟨Q₂, hQ₂⟩ ↦ ⟨Q₁ * Q₂, by
        calc U.val * pauliBoolMatrix (P₁ * P₂) * star U.val
            = (U.val * pauliBoolMatrix P₁ * star U.val) *
                (U.val * pauliBoolMatrix P₂ * star U.val) := by
              rw [pauliBoolMatrix_mul]
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (star U.val) U.val, hU_mul', Matrix.one_mul]
          _ = pauliBoolMatrix (Q₁ * Q₂) := by rw [hQ₁, hQ₂, pauliBoolMatrix_mul]⟩
      inv_mem' := fun {P} ⟨Q, hQ⟩ ↦ ⟨Q⁻¹, by
        calc U.val * pauliBoolMatrix P⁻¹ * star U.val
            = star (U.val * pauliBoolMatrix P * star U.val) := by
              rw [← pauliBoolMatrix_conjTranspose, star_mul, star_mul, star_star, Matrix.mul_assoc]
              rfl
          _ = pauliBoolMatrix Q⁻¹ := by rw [hQ]; exact pauliBoolMatrix_conjTranspose Q⟩ }
  rw [mem_cliffordGroup_iff]
  intro P
  have hsub : Subgroup.closure
      ({Q : PauliOp (Fin n) | ∃ α : ZMod 4, Q = phaseShift α} ∪
        {Q | ∃ j : Fin n, Q = singleX j} ∪
        {Q | ∃ j : Fin n, Q = singleZ j}) ≤ H := by
    rw [Subgroup.closure_le]
    rintro Q ((⟨α, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · refine ⟨phaseShift α, ?_⟩
      rw [pauliBoolMatrix_phaseShift, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
    · exact hX j
    · exact hZ j
  exact hsub (pauliOp_mem_closure_single P)

private lemma place_single_apply {n : ℕ} (A : Fin 1 ↪ Fin n) (G : Gate 1) (y x : Fin n → Bool) :
    (place A G : Matrix _ _ ℂ) y x =
      if ∀ l, l ≠ A 0 → y l = x l then
        G.val (fun _ ↦ y (A 0)) (fun _ ↦ x (A 0))
      else 0 := by
  rw [place_apply]
  have hiff : (∀ j, (¬ ∃ i, A i = j) → y j = x j) ↔ ∀ l, l ≠ A 0 → y l = x l := by
    constructor <;> intro h l hl
    · exact h l fun ⟨i, hi⟩ ↦ hl (by rw [← hi, Fin.eq_zero i])
    · exact h l fun hEq ↦ hl ⟨0, hEq.symm⟩
  rw [if_congr hiff rfl rfl]
  have hcomp : ∀ w : Fin n → Bool, w ∘ A = fun _ ↦ w (A 0) := fun w ↦ by
    funext i; simp [Fin.eq_zero i]
  rw [hcomp y, hcomp x]

private lemma place_conj_singleZ_of_not_mem_range {k n : ℕ} (A : Fin k ↪ Fin n) (G : Gate k)
    {j : Fin n} (hj : ¬ ∃ i, A i = j) :
    (place A G).val * pauliBoolMatrix (singleZ j) * star (place A G).val =
      pauliBoolMatrix (singleZ j) := by
  have hcomm : (place A G).val * pauliBoolMatrix (singleZ j) =
      pauliBoolMatrix (singleZ j) * (place A G).val := by
    ext y x
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single x (fun z _ hzx ↦ by simp [pauliBoolMatrix_singleZ_apply, hzx])
        (fun h ↦ (h (Finset.mem_univ x)).elim),
      Finset.sum_eq_single y (fun z _ hzy ↦ by simp [pauliBoolMatrix_singleZ_apply, hzy.symm])
        (fun h ↦ (h (Finset.mem_univ y)).elim)]
    simp only [pauliBoolMatrix_singleZ_apply, ↓reduceIte]
    rw [place_apply]
    by_cases hrest : ∀ l, (¬ ∃ i, A i = l) → y l = x l
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hrest).elim), hrest j hj, mul_comm]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hrest h).elim), zero_mul, mul_zero]
  rw [hcomm, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp (place A G).2, Matrix.mul_one]

private lemma place_conj_singleX_of_not_mem_range {k n : ℕ} (A : Fin k ↪ Fin n) (G : Gate k)
    {j : Fin n} (hj : ¬ ∃ i, A i = j) :
    (place A G).val * pauliBoolMatrix (singleX j) * star (place A G).val =
      pauliBoolMatrix (singleX j) := by
  have hcomm : (place A G).val * pauliBoolMatrix (singleX j) =
      pauliBoolMatrix (singleX j) * (place A G).val := by
    ext y x
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hflip_inv : ∀ w : Fin n → Bool,
        Function.update (Function.update w j (!w j)) j (!(Function.update w j (!w j) j)) = w := by
      intro w; funext l
      by_cases hlj : l = j
      · subst hlj; simp
      · simp [hlj]
    rw [Finset.sum_eq_single (Function.update x j (!x j))
        (fun z _ hz ↦ by simp [pauliBoolMatrix_singleX_apply, hz])
        (fun h ↦ (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single (Function.update y j (!y j))
        (fun z _ hz ↦ by
          have hne : y ≠ Function.update z j (!z j) := by
            intro hy; apply hz; rw [hy, hflip_inv]
          simp [pauliBoolMatrix_singleX_apply, hne])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [pauliBoolMatrix_singleX_apply, ↓reduceIte, hflip_inv, mul_one, one_mul]
    change (place A G : Matrix _ _ ℂ) y (Function.update x j (!x j)) =
      (place A G : Matrix _ _ ℂ) (Function.update y j (!y j)) x
    rw [place_apply, place_apply]
    have hcomp_x : (Function.update x j (!x j)) ∘ A = x ∘ A := by
      funext i; have hne : A i ≠ j := fun heq ↦ hj ⟨i, heq⟩; simp [hne]
    have hcomp_y : (Function.update y j (!y j)) ∘ A = y ∘ A := by
      funext i; have hne : A i ≠ j := fun heq ↦ hj ⟨i, heq⟩; simp [hne]
    have hiff : (∀ l, (¬ ∃ i, A i = l) → y l = Function.update x j (!x j) l) ↔
        (∀ l, (¬ ∃ i, A i = l) → Function.update y j (!y j) l = x l) := by
      constructor <;> intro h l hl
      · by_cases hlj : l = j
        · subst hlj
          have h1 := h l hl
          simp only [Function.update_self] at h1 ⊢
          rw [h1, Bool.not_not]
        · simpa [hlj] using h l hl
      · by_cases hlj : l = j
        · subst hlj
          have h1 := h l hl
          simp only [Function.update_self] at h1 ⊢
          rw [← h1, Bool.not_not]
        · simpa [hlj] using h l hl
    rw [hcomp_x, hcomp_y, if_congr hiff rfl rfl]
  rw [hcomm, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp (place A G).2, Matrix.mul_one]

/-- Placing `Gate.hadamard` on any qubit wire belongs to `CliffordGroup n`. -/
theorem place_hadamard_mem_cliffordGroup {n : ℕ} (A : Fin 1 ↪ Fin n) :
    place A Gate.hadamard ∈ CliffordGroup n := by
  have hH_sq_grp : place A Gate.hadamard * place A Gate.hadamard = 1 := by
    rw [← map_mul, Gate.hadamard_mul_self, map_one]
  have hH_sq : (place A Gate.hadamard).val * (place A Gate.hadamard).val = 1 :=
    congrArg Subtype.val hH_sq_grp
  have hH_star : star (place A Gate.hadamard).val = (place A Gate.hadamard).val := by
    calc star (place A Gate.hadamard).val
        = star (place A Gate.hadamard).val *
            ((place A Gate.hadamard).val * (place A Gate.hadamard).val) := by
          rw [hH_sq, Matrix.mul_one]
      _ = (star (place A Gate.hadamard).val * (place A Gate.hadamard).val) *
            (place A Gate.hadamard).val := (Matrix.mul_assoc _ _ _).symm
      _ = (place A Gate.hadamard).val := by
          rw [Matrix.mem_unitaryGroup_iff'.mp (place A Gate.hadamard).2, Matrix.one_mul]
  have hHZ : (place A Gate.hadamard).val * pauliBoolMatrix (singleZ (A 0)) *
      star (place A Gate.hadamard).val = pauliBoolMatrix (singleX (A 0)) := by
    rw [hH_star]
    ext y x
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, pauliBoolMatrix_singleZ_apply]
    have hcollapse : ∀ z : Fin n → Bool,
        (∑ w : Fin n → Bool,
          (place A Gate.hadamard : Matrix _ _ ℂ) y w *
            (if w = z then (if z (A 0) then -1 else 1) else 0)) =
        (place A Gate.hadamard : Matrix _ _ ℂ) y z * (if z (A 0) then -1 else 1) := by
      intro z
      rw [Finset.sum_eq_single z (fun w _ hwz ↦ by simp [hwz])
        (fun h ↦ (h (Finset.mem_univ z)).elim)]
      simp
    simp_rw [hcollapse]
    rw [pauliBoolMatrix_singleX_apply]
    by_cases hrest : ∀ l, l ≠ A 0 → y l = x l
    · have hzero : ∀ z : Fin n → Bool,
          (¬ ∀ l, l ≠ A 0 → z l = x l) →
          (place A Gate.hadamard : Matrix _ _ ℂ) y z * (if z (A 0) then -1 else 1) *
            (place A Gate.hadamard : Matrix _ _ ℂ) z x = 0 := by
        intro z hz
        rw [place_single_apply (A := A) (G := Gate.hadamard) (y := z) (x := x),
          ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), mul_zero]
      have hpair : (∑ z : Fin n → Bool,
          (place A Gate.hadamard : Matrix _ _ ℂ) y z * (if z (A 0) then -1 else 1) *
            (place A Gate.hadamard : Matrix _ _ ℂ) z x) =
          ∑ b : Bool,
            (place A Gate.hadamard : Matrix _ _ ℂ) y (Function.update x (A 0) b) *
              (if b then -1 else 1) *
              (place A Gate.hadamard : Matrix _ _ ℂ) (Function.update x (A 0) b) x := by
        rw [← Finset.sum_filter_of_ne (p := fun z : Fin n → Bool ↦ ∀ l, l ≠ A 0 → z l = x l)]
        · refine Finset.sum_bij (fun z _ ↦ z (A 0)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
          · intro z₁ hz₁ z₂ hz₂ hEq
            funext l
            by_cases hl : l = A 0
            · subst hl; exact hEq
            · rw [(Finset.mem_filter.mp hz₁).2 l hl, (Finset.mem_filter.mp hz₂).2 l hl]
          · intro b _
            refine ⟨Function.update x (A 0) b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              by simp⟩
            intro l hl; simp [hl]
          · intro z hz
            have hzeq : Function.update x (A 0) (z (A 0)) = z := by
              funext l
              by_cases hl : l = A 0
              · subst hl; simp
              · simp [hl, (Finset.mem_filter.mp hz).2 l hl]
            rw [hzeq]
        · intro z _ hne
          by_contra hnot
          exact hne (hzero z hnot)
      rw [hpair, Fintype.sum_bool]
      have hcond1 : ∀ b : Bool, ∀ l, l ≠ A 0 → y l = Function.update x (A 0) b l := fun b l hl ↦ by
        simp [hl, hrest l hl]
      have hcond2 : ∀ b : Bool, ∀ l, l ≠ A 0 → Function.update x (A 0) b l = x l := fun b l hl ↦ by
        simp [hl]
      simp only [place_single_apply]
      rw [ite_eq_left (hcond1 true), ite_eq_left (hcond2 true),
        ite_eq_left (hcond1 false), ite_eq_left (hcond2 false)]
      simp only [Gate.hadamard_apply, Function.update_self, ↓reduceIte]
      have hinv_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
        push_cast; ring
      have hyx_iff : (y = Function.update x (A 0) (!x (A 0))) ↔ y (A 0) = !x (A 0) := by
        constructor
        · intro h; rw [h, Function.update_self]
        · intro h; funext l
          by_cases hl : l = A 0
          · subst hl; simp [h]
          · simp [hl, hrest l hl]
      rw [if_congr hyx_iff rfl rfl]
      cases hy : y (A 0) <;> cases hx : x (A 0) <;>
        simp only [Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true, ↓reduceIte,
          Bool.false_eq_true, Bool.true_eq_false]
      · ring
      · linear_combination 2 * hinv_sq
      · linear_combination 2 * hinv_sq
      · ring
    · have hne : y ≠ Function.update x (A 0) (!x (A 0)) := by
        intro heq; apply hrest; intro l hl
        rw [heq, Function.update_of_ne hl]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hzx : ∀ l, l ≠ A 0 → z l = x l
      · have hyz : ¬ ∀ l, l ≠ A 0 → y l = z l := by
          intro h; apply hrest; intro l hl; rw [h l hl, hzx l hl]
        rw [place_single_apply (A := A) (G := Gate.hadamard) (y := y) (x := z),
          ite_eq_right_iff.mpr (fun h ↦ (hyz h).elim), zero_mul, zero_mul]
      · rw [place_single_apply (A := A) (G := Gate.hadamard) (y := z) (x := x),
          ite_eq_right_iff.mpr (fun h ↦ (hzx h).elim), mul_zero]
  have hHX : (place A Gate.hadamard).val * pauliBoolMatrix (singleX (A 0)) *
      star (place A Gate.hadamard).val = pauliBoolMatrix (singleZ (A 0)) := by
    rw [← hHZ, hH_star]
    calc (place A Gate.hadamard).val *
          ((place A Gate.hadamard).val * pauliBoolMatrix (singleZ (A 0)) *
            (place A Gate.hadamard).val) *
          (place A Gate.hadamard).val
        = ((place A Gate.hadamard).val * (place A Gate.hadamard).val) *
            pauliBoolMatrix (singleZ (A 0)) *
            ((place A Gate.hadamard).val * (place A Gate.hadamard).val) := by
          simp only [Matrix.mul_assoc]
      _ = pauliBoolMatrix (singleZ (A 0)) := by rw [hH_sq, Matrix.one_mul, Matrix.mul_one]
  refine mem_cliffordGroup_of_single _ (fun j ↦ ?_) (fun j ↦ ?_)
  · by_cases hj : j = A 0
    · subst hj; exact ⟨singleZ (A 0), hHX⟩
    · refine ⟨singleX j, place_conj_singleX_of_not_mem_range A Gate.hadamard ?_⟩
      rintro ⟨i, hi⟩; exact hj (by rw [← hi, Fin.eq_zero i])
  · by_cases hj : j = A 0
    · subst hj; exact ⟨singleX (A 0), hHZ⟩
    · refine ⟨singleZ j, place_conj_singleZ_of_not_mem_range A Gate.hadamard ?_⟩
      rintro ⟨i, hi⟩; exact hj (by rw [← hi, Fin.eq_zero i])

/-- Placing `gateS` on any qubit wire belongs to `CliffordGroup n`. -/
theorem place_gateS_mem_cliffordGroup {n : ℕ} (A : Fin 1 ↪ Fin n) :
    place A gateS ∈ CliffordGroup n := by
  have hS_apply : ∀ y x : Fin n → Bool,
      (place A gateS : Matrix _ _ ℂ) y x =
        if y = x then (if x (A 0) then Complex.I else 1) else 0 := by
    intro y x
    rw [place_single_apply, gateS_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hyx h).elim)]
      by_cases hrest : ∀ l, l ≠ A 0 → y l = x l
      · have hne : y (A 0) ≠ x (A 0) := by
          intro hEq; apply hyx; funext l
          by_cases hl : l = A 0
          · subst hl; exact hEq
          · exact hrest l hl
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hrest).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hrest h).elim)]
  have hSZ : (place A gateS).val * pauliBoolMatrix (singleZ (A 0)) * star (place A gateS).val =
      pauliBoolMatrix (singleZ (A 0)) := by
    ext y x
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.star_apply, hS_apply, pauliBoolMatrix_singleZ_apply]
    rw [Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx.symm])
      (fun h ↦ (h (Finset.mem_univ x)).elim)]
    rw [Finset.sum_eq_single y (fun w _ hwy ↦ by simp [hwy.symm])
      (fun h ↦ (h (Finset.mem_univ y)).elim)]
    by_cases hyx : y = x
    · subst hyx
      cases h : y (A 0) <;> simp
    · simp [hyx]
  have hSX : (place A gateS).val * pauliBoolMatrix (singleX (A 0)) * star (place A gateS).val =
      pauliBoolMatrix (singleY (A 0)) := by
    ext y x
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.star_apply, hS_apply, pauliBoolMatrix_singleX_apply,
      pauliBoolMatrix_singleY_apply]
    rw [Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx.symm])
      (fun h ↦ (h (Finset.mem_univ x)).elim)]
    rw [Finset.sum_eq_single y (fun w _ hwy ↦ by simp [hwy.symm])
      (fun h ↦ (h (Finset.mem_univ y)).elim)]
    by_cases hyx : y = Function.update x (A 0) (!x (A 0))
    · subst hyx
      cases h : x (A 0) <;> simp
    · simp [hyx]
  refine mem_cliffordGroup_of_single _ (fun j ↦ ?_) (fun j ↦ ?_)
  · by_cases hj : j = A 0
    · subst hj; exact ⟨singleY (A 0), hSX⟩
    · refine ⟨singleX j, place_conj_singleX_of_not_mem_range A gateS ?_⟩
      rintro ⟨i, hi⟩; exact hj (by rw [← hi, Fin.eq_zero i])
  · by_cases hj : j = A 0
    · subst hj; exact ⟨singleZ (A 0), hSZ⟩
    · refine ⟨singleZ j, place_conj_singleZ_of_not_mem_range A gateS ?_⟩
      rintro ⟨i, hi⟩; exact hj (by rw [← hi, Fin.eq_zero i])

/-- Placing `Gate.cnot` on any pair of distinct qubit wires belongs to `CliffordGroup n`. -/
theorem place_cnot_mem_cliffordGroup {n : ℕ} (A : Fin 2 ↪ Fin n) :
    place A Gate.cnot ∈ CliffordGroup n := by
  let c : Fin n := A 0
  let t : Fin n := A 1
  have hct : c ≠ t := A.injective.ne (by decide)
  let σ : (Fin n → Bool) → (Fin n → Bool) := fun x ↦ Function.update x t (x t ^^ x c)
  have hσ_inv : Function.Involutive σ := by
    intro x; funext l
    by_cases hlt : l = t
    · subst hlt
      simp only [σ, Function.update_self, Function.update_of_ne hct]
      cases x t <;> cases x c <;> decide
    · simp [σ, hlt]
  have hCNOT_apply : ∀ y x : Fin n → Bool,
      (place A Gate.cnot : Matrix _ _ ℂ) y x = if y = σ x then 1 else 0 := by
    intro y x
    rw [place_apply, Gate.cnot_apply]
    by_cases hy : y = σ x
    · subst hy
      have h1 : ∀ l, (¬ ∃ i, A i = l) → σ x l = x l := by
        intro l hl
        have hlt : l ≠ t := fun h ↦ hl ⟨1, h.symm⟩
        simp [σ, hlt]
      have h2 : (σ x) ∘ A = Function.update (x ∘ A) 1 ((x ∘ A) 1 ^^ (x ∘ A) 0) := by
        funext i; fin_cases i
        · simp [σ, c, hct]
        · simp [σ, c, t]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h h2).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hy h).elim)]
      by_cases h1 : ∀ l, (¬ ∃ i, A i = l) → y l = x l
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim)]
        have h2 : y ∘ A ≠ Function.update (x ∘ A) 1 ((x ∘ A) 1 ^^ (x ∘ A) 0) := by
          intro hEq; apply hy; funext l
          by_cases hlc : l = c
          · subst hlc
            have h0 := congrFun hEq 0
            simp only [Function.comp_apply, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
              at h0
            simpa [σ, c, hct] using h0
          · by_cases hlt : l = t
            · subst hlt
              have h1' := congrFun hEq 1
              simp only [Function.comp_apply, Function.update_self] at h1'
              simpa [σ, c, t] using h1'
            · simp only [σ, Function.update_of_ne hlt]
              exact h1 l fun ⟨i, hi⟩ ↦ by
                fin_cases i
                · exact hlc hi.symm
                · exact hlt hi.symm
        rw [ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim)]
  have hconj_perm : ∀ (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (y x : Fin n → Bool),
      ((place A Gate.cnot).val * M * star (place A Gate.cnot).val) y x = M (σ y) (σ x) := by
    intro M y x
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.star_apply, hCNOT_apply]
    rw [Finset.sum_eq_single (σ x) (fun z _ hz ↦ by
        have hne : x ≠ σ z := fun h ↦ hz (by rw [h, hσ_inv])
        simp [hne])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single (σ y) (fun w _ hw ↦ by
        have hne : y ≠ σ w := fun h ↦ hw (by rw [h, hσ_inv])
        simp [hne])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [hσ_inv x, hσ_inv y]
    simp
  refine mem_cliffordGroup_of_single _ (fun j ↦ ?_) (fun j ↦ ?_)
  · by_cases hjc : j = c
    · subst hjc
      refine ⟨singleX c * singleX t, ?_⟩
      ext y x
      rw [hconj_perm, pauliBoolMatrix_singleX_apply, pauliBoolMatrix_mul, Matrix.mul_apply]
      rw [Finset.sum_eq_single (Function.update x t (!x t))
        (fun z _ hz ↦ by simp [pauliBoolMatrix_singleX_apply, hz])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [pauliBoolMatrix_singleX_apply, ↓reduceIte, mul_one]
      have hiff : (σ y = Function.update (σ x) c (!(σ x c))) ↔
          y = Function.update (Function.update x t (!x t)) c
            (!(Function.update x t (!x t) c)) := by
        constructor <;> intro h
        · have h1 := congrArg σ h
          rw [hσ_inv] at h1
          rw [h1]
          funext l
          by_cases hlc : l = c
          · subst hlc; simp [σ, hct]
          · by_cases hlt : l = t
            · subst hlt
              simp only [σ, Function.update_self, Function.update_of_ne hct,
                Function.update_of_ne hct.symm]
              cases x t <;> cases x c <;> decide
            · simp [σ, hlc, hlt]
        · rw [h]
          funext l
          by_cases hlc : l = c
          · subst hlc; simp [σ, hct]
          · by_cases hlt : l = t
            · subst hlt
              simp only [σ, Function.update_self, Function.update_of_ne hct,
                Function.update_of_ne hct.symm]
              cases x t <;> cases x c <;> decide
            · simp [σ, hlc, hlt]
      rw [if_congr hiff rfl rfl]
    · by_cases hjt : j = t
      · subst hjt
        refine ⟨singleX t, ?_⟩
        ext y x
        rw [hconj_perm, pauliBoolMatrix_singleX_apply, pauliBoolMatrix_singleX_apply]
        have hiff : (σ y = Function.update (σ x) t (!(σ x t))) ↔
            y = Function.update x t (!x t) := by
          constructor <;> intro h
          · have h1 := congrArg σ h
            rw [hσ_inv] at h1
            rw [h1]
            funext l
            by_cases hlt : l = t
            · subst hlt
              simp only [σ, Function.update_self, Function.update_of_ne hct]
              cases x t <;> cases x c <;> decide
            · simp [σ, hlt]
          · rw [h]
            funext l
            by_cases hlt : l = t
            · subst hlt
              simp only [σ, Function.update_self, Function.update_of_ne hct]
              cases x t <;> cases x c <;> decide
            · simp [σ, hlt]
        rw [if_congr hiff rfl rfl]
      · refine ⟨singleX j, place_conj_singleX_of_not_mem_range A Gate.cnot ?_⟩
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hjc hi.symm
        · exact hjt hi.symm
  · by_cases hjt : j = t
    · subst hjt
      refine ⟨singleZ c * singleZ t, ?_⟩
      ext y x
      rw [hconj_perm, pauliBoolMatrix_singleZ_apply, pauliBoolMatrix_mul, Matrix.mul_apply]
      rw [Finset.sum_eq_single x (fun z _ hz ↦ by simp [pauliBoolMatrix_singleZ_apply, hz])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [pauliBoolMatrix_singleZ_apply, ↓reduceIte]
      have hiff : (σ y = σ x) ↔ y = x := hσ_inv.injective.eq_iff
      rw [if_congr hiff rfl rfl]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, σ, Function.update_self]
        cases y t <;> cases y c <;> norm_num
      · simp [hyx]
    · by_cases hjc : j = c
      · subst hjc
        refine ⟨singleZ c, ?_⟩
        ext y x
        rw [hconj_perm, pauliBoolMatrix_singleZ_apply, pauliBoolMatrix_singleZ_apply]
        have hiff : (σ y = σ x) ↔ y = x := hσ_inv.injective.eq_iff
        rw [if_congr hiff rfl rfl]
        simp [σ, hct]
      · refine ⟨singleZ j, place_conj_singleZ_of_not_mem_range A Gate.cnot ?_⟩
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hjc hi.symm
        · exact hjt hi.symm

/-- Every `d`-gate circuit over `{CNOT, H, S, I}` implements a Clifford unitary in
`CliffordGroup n`. -/
theorem cliffordReachable_subset_cliffordGroup (n d : ℕ) :
    cliffordReachable n d ⊆ (CliffordGroup n : Set _) := by
  intro U hU
  obtain ⟨C, _, hOver, rfl⟩ := (mem_cliffordReachable_iff U).mp hU
  have hrec : ∀ C : Circuit n, C.IsOver cliffordGateBasis → C.matrix ∈ CliffordGroup n := by
    intro C
    induction C with
    | nil =>
      intro _
      rw [Circuit.matrix_nil]
      exact (CliffordGroup n).one_mem
    | cons g rest ih =>
      intro hO
      rw [Circuit.matrix_cons]
      have hg := (mem_cliffordGateBasis_iff ⟨g.arity, g.gate⟩).mp (hO g (List.mem_cons_self ..))
      have hrest : Circuit.IsOver cliffordGateBasis rest :=
        fun g' hg' ↦ hO g' (List.mem_cons_of_mem g hg')
      refine (CliffordGroup n).mul_mem (ih hrest) ?_
      change place g.wires g.gate ∈ CliffordGroup n
      rcases hg with h1 | h2 | h3 | h4
      · rcases g with ⟨k, G, A⟩
        cases h1
        exact place_cnot_mem_cliffordGroup A
      · rcases g with ⟨k, G, A⟩
        cases h2
        exact place_hadamard_mem_cliffordGroup A
      · rcases g with ⟨k, G, A⟩
        cases h3
        exact place_gateS_mem_cliffordGroup A
      · rcases g with ⟨k, G, A⟩
        cases h4
        change place A 1 ∈ CliffordGroup n
        rw [map_one]
        exact (CliffordGroup n).one_mem
  exact hrec C hOver

private noncomputable def singleWireEmb {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Upper bound `|𝒰| ≤ (n ^ 2 + n + 1) ^ d` on the number of distinct `n`-qubit Clifford unitaries
obtainable by `d` applications of gates from `{CNOT, H, S, I}` (`main.tex:561-563`). -/
theorem cliffordReachable_finite_and_ncard_le (n d : ℕ) :
    (cliffordReachable n d).Finite ∧
      (cliffordReachable n d).ncard ≤ (n ^ 2 + n + 1) ^ d := by
  classical
  let sCNOT : Finset (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    Finset.univ.image fun A : Fin 2 ↪ Fin n ↦ place A Gate.cnot
  let sH : Finset (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    Finset.univ.image fun i : Fin n ↦ place (singleWireEmb i) Gate.hadamard
  let sS : Finset (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    Finset.univ.image fun i : Fin n ↦ place (singleWireEmb i) gateS
  let stepSet : Finset (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
    sCNOT ∪ sH ∪ sS ∪ {1}
  have hstep_card : stepSet.card ≤ n ^ 2 + n + 1 := by
    have hCNOT_card : sCNOT.card ≤ n * (n - 1) := by
      calc sCNOT.card ≤ (Finset.univ : Finset (Fin 2 ↪ Fin n)).card := Finset.card_image_le
        _ = Fintype.card (Fin 2 ↪ Fin n) := Finset.card_univ
        _ = n.descFactorial 2 := by simp [Fintype.card_embedding_eq]
        _ = n * (n - 1) := by simp [Nat.descFactorial_succ, mul_comm]
    have hH_card : sH.card ≤ n := by
      calc sH.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := by simp
    have hS_card : sS.card ≤ n := by
      calc sS.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
        _ = n := by simp
    have hsum : n * (n - 1) + n + n + 1 = n ^ 2 + n + 1 := by
      rcases n with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]; ring
    have h1 : stepSet.card ≤ (sCNOT ∪ sH ∪ sS).card + 1 := by
      have h := Finset.card_union_le (sCNOT ∪ sH ∪ sS) {1}
      rw [Finset.card_singleton] at h
      exact h
    have h2 : (sCNOT ∪ sH ∪ sS).card ≤ (sCNOT ∪ sH).card + sS.card := Finset.card_union_le _ _
    have h3 : (sCNOT ∪ sH).card ≤ sCNOT.card + sH.card := Finset.card_union_le _ _
    omega
  have hmem_step : ∀ g : PlacedGate n,
      (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ cliffordGateBasis → g.matrix ∈ stepSet := by
    intro g hg
    have hg' := (mem_cliffordGateBasis_iff ⟨g.arity, g.gate⟩).mp hg
    change place g.wires g.gate ∈ stepSet
    rcases hg' with h1 | h2 | h3 | h4
    · rcases g with ⟨k, G, A⟩
      cases h1
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ A))))
    · rcases g with ⟨k, G, A⟩
      cases h2
      have hA : A = singleWireEmb (A 0) := by ext i; rw [Fin.eq_zero i]; rfl
      rw [hA]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (A 0)))))
    · rcases g with ⟨k, G, A⟩
      cases h3
      have hA : A = singleWireEmb (A 0) := by ext i; rw [Fin.eq_zero i]; rfl
      rw [hA]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (A 0))))
    · rcases g with ⟨k, G, A⟩
      cases h4
      change place A 1 ∈ stepSet
      rw [map_one]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self 1)
  let evalWord : (Fin d → stepSet) → Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    fun w ↦ (List.ofFn (fun i : Fin d ↦ (w i).1)).reverse.prod
  have hsub : cliffordReachable n d ⊆
      (Finset.univ.image evalWord : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ)) := by
    intro U hU
    obtain ⟨C, hlen, hOver, rfl⟩ := (mem_cliffordReachable_iff U).mp hU
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    have hex : ∀ (l : Circuit n), Circuit.IsOver cliffordGateBasis l →
        ∃ w : Fin l.length → stepSet,
          (List.ofFn (fun i ↦ (w i).1)).reverse.prod = Circuit.matrix l := by
      intro l
      induction l with
      | nil =>
        intro _
        refine ⟨Fin.elim0, ?_⟩
        simp [Circuit.matrix_nil]
      | cons g rest ih =>
        intro hO
        have hg : g.matrix ∈ stepSet := hmem_step g (hO g (List.mem_cons_self ..))
        obtain ⟨w', hw'⟩ := ih fun g' hg' ↦ hO g' (List.mem_cons_of_mem g hg')
        refine ⟨Fin.cons ⟨g.matrix, hg⟩ w', ?_⟩
        rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
          Fin.cons_zero]
        simp only [Fin.cons_succ]
        rw [hw', Circuit.matrix_cons]
    obtain ⟨w, hw⟩ := hex C hOver
    subst hlen
    exact ⟨w, hw⟩
  refine ⟨(Finset.univ.image evalWord).finite_toSet.subset hsub, ?_⟩
  calc (cliffordReachable n d).ncard
      ≤ (Finset.univ.image evalWord : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.univ.image evalWord).finite_toSet
    _ = (Finset.univ.image evalWord).card := Set.ncard_coe_finset _
    _ ≤ (Finset.univ : Finset (Fin d → stepSet)).card := Finset.card_image_le
    _ = stepSet.card ^ d := by simp
    _ ≤ (n ^ 2 + n + 1) ^ d := Nat.pow_le_pow_left hstep_card d

end SingleQubitPaulisAndCliffordGates

section AppendixLemma1

/-- Group automorphism of `PauliOp (Fin n)` induced by conjugation `P ↦ U P U†` by a Clifford
unitary `U ∈ CliffordGroup n`. -/
noncomputable def cliffordConjEquiv {n : ℕ} (U : CliffordGroup n) :
    PauliOp (Fin n) ≃* PauliOp (Fin n) :=
  let hU : ∀ P : PauliOp (Fin n), ∃ Q : PauliOp (Fin n),
      U.1.val * pauliBoolMatrix P * star U.1.val = pauliBoolMatrix Q :=
    (mem_cliffordGroup_iff U.1).mp U.2
  let hUinv : ∀ P : PauliOp (Fin n), ∃ Q : PauliOp (Fin n),
      star U.1.val * pauliBoolMatrix P * U.1.val = pauliBoolMatrix Q := by
    intro P
    have h := (mem_cliffordGroup_iff U.1⁻¹).mp ((CliffordGroup n).inv_mem U.2) P
    simpa using h
  let toF : PauliOp (Fin n) → PauliOp (Fin n) := fun P ↦ (hU P).choose
  let invF : PauliOp (Fin n) → PauliOp (Fin n) := fun P ↦ (hUinv P).choose
  have hto : ∀ P, U.1.val * pauliBoolMatrix P * star U.1.val = pauliBoolMatrix (toF P) :=
    fun P ↦ (hU P).choose_spec
  have hinv : ∀ P, star U.1.val * pauliBoolMatrix P * U.1.val = pauliBoolMatrix (invF P) :=
    fun P ↦ (hUinv P).choose_spec
  have hU_mul : U.1.val * star U.1.val = 1 := Matrix.mem_unitaryGroup_iff.mp U.1.2
  have hU_mul' : star U.1.val * U.1.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.1.2
  { toFun := toF
    invFun := invF
    left_inv := fun P ↦ by
      apply pauliBoolMatrix_injective
      rw [← hinv, ← hto]
      calc star U.1.val * (U.1.val * pauliBoolMatrix P * star U.1.val) * U.1.val
          = ((star U.1.val * U.1.val) * pauliBoolMatrix P) * (star U.1.val * U.1.val) := by
            simp only [Matrix.mul_assoc]
        _ = pauliBoolMatrix P := by rw [hU_mul', Matrix.one_mul, Matrix.mul_one]
    right_inv := fun P ↦ by
      apply pauliBoolMatrix_injective
      rw [← hto, ← hinv]
      calc U.1.val * (star U.1.val * pauliBoolMatrix P * U.1.val) * star U.1.val
          = ((U.1.val * star U.1.val) * pauliBoolMatrix P) * (U.1.val * star U.1.val) := by
            simp only [Matrix.mul_assoc]
        _ = pauliBoolMatrix P := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
    map_mul' := fun P Q ↦ by
      apply pauliBoolMatrix_injective
      rw [pauliBoolMatrix_mul, ← hto (P * Q), ← hto P, ← hto Q, pauliBoolMatrix_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U.1.val) U.1.val, hU_mul', Matrix.one_mul] }

theorem pauliBoolMatrix_cliffordConjEquiv {n : ℕ} (U : CliffordGroup n) (P : PauliOp (Fin n)) :
    pauliBoolMatrix (cliffordConjEquiv U P) = U.1.val * pauliBoolMatrix P * star U.1.val :=
  (((mem_cliffordGroup_iff U.1).mp U.2 P).choose_spec).symm

theorem cliffordConjEquiv_phaseShift {n : ℕ} (U : CliffordGroup n) (α : ZMod 4) :
    cliffordConjEquiv U (phaseShift α) = phaseShift α := by
  apply pauliBoolMatrix_injective
  rw [pauliBoolMatrix_cliffordConjEquiv, pauliBoolMatrix_phaseShift, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.mem_unitaryGroup_iff.mp U.1.2]

theorem cliffordConjEquiv_symm_phaseShift {n : ℕ} (U : CliffordGroup n) (α : ZMod 4) :
    (cliffordConjEquiv U).symm (phaseShift α) = phaseShift α := by
  apply (cliffordConjEquiv U).injective
  rw [MulEquiv.apply_symm_apply, cliffordConjEquiv_phaseShift]

/-- Subgroup `𝒵_n = { pauliZ z | z : Fin n → ZMod 2 }` of phase-zero diagonal Pauli operators. -/
def diagZSubgroup (n : ℕ) : Subgroup (PauliOp (Fin n)) where
  carrier := Set.range PauliOp.pauliZ
  one_mem' := ⟨0, PauliOp.pauliZ_zero⟩
  mul_mem' := by
    rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
    exact ⟨z₁ + z₂, (PauliOp.pauliZ_mul_pauliZ z₁ z₂).symm⟩
  inv_mem' := by
    rintro _ ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [PauliOp.pauliZ_mul_pauliZ]
    have hz : z + z = 0 := by
      funext i; change z i + z i = 0; generalize z i = a; revert a; decide
    rw [hz, PauliOp.pauliZ_zero]

/-- **Appendix Lemma 1 (`lem:helper1`, `main.tex:507-534`)**:
For every Clifford unitary `U ∈ CliffordGroup n`, there is a commuting subgroup
`𝒬 ≤ PauliOp (Fin n)` of size `2 ^ n` with no two distinct elements equal modulo phase factors
(`Set.InjOn PauliOp.symplecticVec`), such that an `n`-qubit Pauli `P` is diagonalized by `U` upon
conjugation iff `P` equals an element of `𝒬` modulo a global phase factor. -/
theorem clifford_diag_subgroup {n : ℕ} (U : CliffordGroup n) :
    ∃ Q : Subgroup (PauliOp (Fin n)),
      (∀ P₁ ∈ Q, ∀ P₂ ∈ Q, Commute P₁ P₂) ∧
      Nat.card Q = 2 ^ n ∧
      Set.InjOn PauliOp.symplecticVec (Q : Set (PauliOp (Fin n))) ∧
      (∀ P : PauliOp (Fin n), IsDiagonalizedBy U.1 P ↔ ∃ R ∈ Q, SameModPhase P R) := by
  let Q : Subgroup (PauliOp (Fin n)) :=
    (diagZSubgroup n).map (cliffordConjEquiv U).symm.toMonoidHom
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨z₁, rfl⟩, rfl⟩ _ ⟨_, ⟨z₂, rfl⟩, rfl⟩
    have hZcomm : Commute (PauliOp.pauliZ z₁) (PauliOp.pauliZ z₂) := by
      rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
      simp
    exact hZcomm.map (cliffordConjEquiv U).symm.toMonoidHom
  · let e : (Fin n → ZMod 2) ≃ Q :=
      Equiv.ofBijective
        (fun z ↦ ⟨(cliffordConjEquiv U).symm (PauliOp.pauliZ z), ⟨PauliOp.pauliZ z, ⟨z, rfl⟩, rfl⟩⟩)
        ⟨fun z₁ z₂ h ↦ by
          have h1 : (cliffordConjEquiv U).symm (PauliOp.pauliZ z₁) =
              (cliffordConjEquiv U).symm (PauliOp.pauliZ z₂) :=
            congrArg (Subtype.val : Q → PauliOp (Fin n)) h
          have h2 := (cliffordConjEquiv U).symm.injective h1
          simpa using congrArg PauliOp.zVec h2,
         by rintro ⟨_, _, ⟨z, rfl⟩, rfl⟩; exact ⟨z, rfl⟩⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  · rintro _ ⟨_, ⟨z₁, rfl⟩, rfl⟩ _ ⟨_, ⟨z₂, rfl⟩, rfl⟩ hsymp
    obtain ⟨α, hα⟩ := (sameModPhase_iff_exists_phase _ _).mp ((sameModPhase_iff _ _).mpr hsymp)
    have hmap := congrArg (cliffordConjEquiv U) hα
    simp only [MulEquiv.coe_toMonoidHom, map_mul, MulEquiv.apply_symm_apply,
      cliffordConjEquiv_phaseShift] at hmap
    have hph := congrArg PauliOp.phase hmap
    simp only [PauliOp.phase_pauliZ, phaseShift_mul, add_zero] at hph
    rw [← hph, phaseShift_zero, one_mul] at hα
    exact hα
  · intro P
    rw [isDiagonalizedBy_iff, ← pauliBoolMatrix_cliffordConjEquiv, pauliBoolMatrix_isDiag_iff]
    constructor
    · intro hx0
      let R : PauliOp (Fin n) :=
        (cliffordConjEquiv U).symm (PauliOp.pauliZ (cliffordConjEquiv U P).zVec)
      have hRmem : R ∈ Q := ⟨PauliOp.pauliZ _, ⟨_, rfl⟩, rfl⟩
      refine ⟨R, hRmem, ?_⟩
      rw [sameModPhase_iff_exists_phase]
      refine ⟨(cliffordConjEquiv U P).phase, ?_⟩
      apply (cliffordConjEquiv U).injective
      rw [map_mul, cliffordConjEquiv_phaseShift]
      simp only [R, MulEquiv.apply_symm_apply]
      ext q
      · simp
      · simp [hx0]
      · simp
    · rintro ⟨R, ⟨_, ⟨z, rfl⟩, rfl⟩, hsame⟩
      obtain ⟨α, hα⟩ := (sameModPhase_iff_exists_phase P _).mp hsame
      rw [hα, map_mul, cliffordConjEquiv_phaseShift]
      simp only [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      simp

/-- The `ZMod 2`-submodule of symplectic vectors diagonalized by `U ∈ CliffordGroup n`. -/
noncomputable def diagSymplecticSubspace {n : ℕ} (U : CliffordGroup n) :
    Submodule (ZMod 2) (Fin n → ZMod 2 × ZMod 2) where
  carrier := {v | IsDiagonalizedBy U.1 (PauliOp.ofLocalFactors 0 v)}
  zero_mem' := by
    have h0 : PauliOp.ofLocalFactors 0 (0 : Fin n → ZMod 2 × ZMod 2) = 1 := by
      ext q <;> simp [PauliOp.ofLocalFactors_def]
    rw [Set.mem_ofPred_eq, h0, isDiagonalizedBy_iff, pauliBoolMatrix_one, Matrix.mul_one,
      Matrix.mem_unitaryGroup_iff.mp U.1.2]
    exact Matrix.isDiag_one
  add_mem' := fun {u v} hu hv ↦ by
    obtain ⟨Q, _, _, _, hdiag⟩ := clifford_diag_subgroup U
    obtain ⟨R₁, hR₁, h1⟩ := (hdiag _).mp hu
    obtain ⟨R₂, hR₂, h2⟩ := (hdiag _).mp hv
    rw [Set.mem_ofPred_eq, hdiag]
    refine ⟨R₁ * R₂, Q.mul_mem hR₁ hR₂, ?_⟩
    rw [sameModPhase_iff] at h1 h2 ⊢
    rw [PauliOp.symplecticVec_ofLocalFactors] at h1 h2 ⊢
    rw [PauliOp.symplecticVec_mul, ← h1, ← h2]
  smul_mem' := fun c {v} hv ↦ by
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl | rfl
    · rw [zero_smul]
      have h0 : PauliOp.ofLocalFactors 0 (0 : Fin n → ZMod 2 × ZMod 2) = 1 := by
        ext q <;> simp [PauliOp.ofLocalFactors_def]
      rw [Set.mem_ofPred_eq, h0, isDiagonalizedBy_iff, pauliBoolMatrix_one, Matrix.mul_one,
        Matrix.mem_unitaryGroup_iff.mp U.1.2]
      exact Matrix.isDiag_one
    · rwa [one_smul]

theorem mem_diagSymplecticSubspace_iff {n : ℕ} (U : CliffordGroup n)
    (v : Fin n → ZMod 2 × ZMod 2) :
    v ∈ diagSymplecticSubspace U ↔ IsDiagonalizedBy U.1 (PauliOp.ofLocalFactors 0 v) := by rfl

/-- `IsDiagonalizedBy U P` depends only on `P.symplecticVec`. -/
theorem isDiagonalizedBy_congr_sameModPhase {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {P Q : PauliOp (Fin n)} (h : SameModPhase P Q) :
    IsDiagonalizedBy U P ↔ IsDiagonalizedBy U Q := by
  obtain ⟨α, rfl⟩ := (sameModPhase_iff_exists_phase P Q).mp h
  rw [isDiagonalizedBy_iff, isDiagonalizedBy_iff, pauliBoolMatrix_mul, pauliBoolMatrix_phaseShift,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hne : (Complex.I : ℂ) ^ α.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  constructor
  · intro hd y x hyx
    have h0 := hd hyx
    simp only [Matrix.smul_apply, smul_eq_mul, mul_eq_zero, hne, false_or] at h0
    exact h0
  · intro hd
    exact hd.smul _

/-- For every `U ∈ CliffordGroup n`, `diagSymplecticSubspace U` has `ZMod 2`-dimension `n`. -/
theorem finrank_diagSymplecticSubspace {n : ℕ} (U : CliffordGroup n) :
    Module.finrank (ZMod 2) (diagSymplecticSubspace U) = n := by
  obtain ⟨Q, _, hQcard, hQinj, hQdiag⟩ := clifford_diag_subgroup U
  let e : Q ≃ diagSymplecticSubspace U :=
    Equiv.ofBijective
      (fun R ↦ ⟨R.1.symplecticVec, (mem_diagSymplecticSubspace_iff U _).mpr <|
        (hQdiag _).mpr ⟨R.1, R.2, by
          rw [sameModPhase_iff, PauliOp.symplecticVec_ofLocalFactors]⟩⟩)
      ⟨fun R₁ R₂ h ↦ Subtype.ext (hQinj R₁.2 R₂.2 (congrArg Subtype.val h)),
       fun ⟨v, hv⟩ ↦ by
        obtain ⟨R, hR, hsame⟩ := (hQdiag _).mp ((mem_diagSymplecticSubspace_iff U v).mp hv)
        refine ⟨⟨R, hR⟩, Subtype.ext ?_⟩
        rw [sameModPhase_iff, PauliOp.symplecticVec_ofLocalFactors] at hsame
        exact hsame.symm⟩
  have hcard : Nat.card (diagSymplecticSubspace U) = 2 ^ n := by
    rw [← Nat.card_congr e, hQcard]
  rw [natCard_submodule_symplectic] at hcard
  exact Nat.pow_right_injective (by decide) hcard

end AppendixLemma1

end Papers.arxiv_2312_11840
