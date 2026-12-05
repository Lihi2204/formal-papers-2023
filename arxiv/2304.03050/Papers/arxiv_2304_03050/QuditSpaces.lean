module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Saha, Om Khanna, "Intermediate-qudit
   assisted Improved quantum algorithm for string matching with an Advanced Decomposition of
   Fredkin gate", arXiv:2304.03050, https://arxiv.org/abs/2304.03050. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Qudit State Spaces, Placement Homomorphisms, and Elementary Operations

Defines `d`-level qudit registers `Qudits d n = EuclideanSpace ℂ (Fin n → Fin d)`, unitary
placement `placeQudit`, permutation gates `quditOfPerm`, the isometric binary-subspace embedding
`bitToQuditIsometry : Cslib.Quantum.Qubits n →ₗᵢ[ℂ] Qudits d n`, single-qubit gate lifting
`liftQubitGate1`, and the elementary ternary and quaternary CNOT permutations used throughout
`Papers/arxiv_2304_03050/`.

## Main definitions

* `Qudits`, `QuditGate`, `placeQudit`, `quditOfPerm`, `liftPerm`: qudit Hilbert spaces and gates.
* `embedBit`, `embedBits`, `bitToQuditIsometry`, `RealizesQubitUnitary`: binary-subspace embedding.
* `liftQubitGate1`: lifting single-qubit unitaries to qudit gates.
* `TernaryOp`, `QuaternaryOp`, `ctrlPerm2`, `flip01Perm`, `pauliXPerm`, `binaryCNOTPerm`,
  `ternaryCNOTPerm`, `quaternaryCNOTPerm`: elementary reversible qudit operations.
-/

public section

namespace Papers.arxiv_2304_03050

open Matrix Finset Cslib.Quantum
open scoped Kronecker

/-! ### 1. Qudit Hilbert space, placement, and binary-subspace isometry -/

/-- State space `ℂ^{{0, …, d - 1}^n}` of an `n`-qudit register of local dimension `d`. -/
abbrev Qudits (d n : ℕ) := EuclideanSpace ℂ (Fin n → Fin d)

/-- A unitary `k`-qudit gate on local dimension `d`. -/
abbrev QuditGate (d k : ℕ) := Matrix.unitaryGroup (Fin k → Fin d) ℂ

/-- Splitting a qudit basis string along an ordered injection `A : Fin k ↪ Fin n`. -/
@[expose]
noncomputable def quditSplitEquiv {d k n : ℕ} (A : Fin k ↪ Fin n) :
    (Fin n → Fin d) ≃ (Fin k → Fin d) × ({j // ¬∃ i, A i = j} → Fin d) :=
  (Equiv.piEquivPiSubtypeProd (fun j ↦ ∃ i, A i = j) fun _ ↦ Fin d).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective A A.injective).symm (Equiv.refl _))
      (Equiv.refl _))

@[simp]
theorem quditSplitEquiv_apply_fst {d k n : ℕ} (A : Fin k ↪ Fin n) (x : Fin n → Fin d) :
    (quditSplitEquiv A x).1 = x ∘ A :=
  rfl

@[simp]
theorem quditSplitEquiv_apply_snd {d k n : ℕ} (A : Fin k ↪ Fin n) (x : Fin n → Fin d) :
    (quditSplitEquiv A x).2 = fun j ↦ x j.1 :=
  rfl

@[simp]
theorem quditSplitEquiv_symm_apply_wire {d k n : ℕ} (A : Fin k ↪ Fin n) (b : Fin k → Fin d)
    (r : {j // ¬∃ i, A i = j} → Fin d) (i : Fin k) :
    (quditSplitEquiv A).symm (b, r) (A i) = b i :=
  congrFun (congrArg Prod.fst ((quditSplitEquiv A).apply_symm_apply (b, r))) i

theorem quditSplitEquiv_symm_apply_of_not {d k n : ℕ} (A : Fin k ↪ Fin n) (b : Fin k → Fin d)
    (r : {j // ¬∃ i, A i = j} → Fin d) (j : Fin n) (hj : ¬∃ i, A i = j) :
    (quditSplitEquiv A).symm (b, r) j = r ⟨j, hj⟩ :=
  congrFun (congrArg Prod.snd ((quditSplitEquiv A).apply_symm_apply (b, r))) ⟨j, hj⟩

/-- Placing a `k`-qudit unitary gate on wires `A : Fin k ↪ Fin n` of an `n`-qudit register. -/
noncomputable def placeQudit {d k n : ℕ} (A : Fin k ↪ Fin n) :
    QuditGate d k →* QuditGate d n where
  toFun U :=
    ⟨((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix ({j // ¬∃ i, A i = j} → Fin d) _ ℂ)).submatrix
        (quditSplitEquiv A) (quditSplitEquiv A),
      submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary U.2 (one_mem _))⟩
  map_one' := Subtype.ext <| by simp [submatrix_one_equiv]
  map_mul' U V := Subtype.ext <| by
    simp only [Submonoid.coe_mul, submatrix_mul_equiv, ← mul_kronecker_mul, mul_one]

/-- Matrix entries of a placed qudit unitary `placeQudit A U`. -/
theorem placeQudit_apply {d k n : ℕ} (A : Fin k ↪ Fin n) (U : QuditGate d k)
    (y x : Fin n → Fin d) :
    (placeQudit A U : Matrix _ _ ℂ) y x =
      if ∀ j, (¬∃ i, A i = j) → y j = x j then (U : Matrix _ _ ℂ) (y ∘ A) (x ∘ A) else 0 := by
  simp only [placeQudit, MonoidHom.coe_mk, OneHom.coe_mk, submatrix_apply, kroneckerMap_apply,
    quditSplitEquiv_apply_fst, quditSplitEquiv_apply_snd, Matrix.one_apply, funext_iff,
    Subtype.forall]
  split_ifs <;> simp

/-- Composition of placements along nested wire embeddings `A : Fin k ↪ Fin m` and
`B : Fin m ↪ Fin n`. -/
theorem placeQudit_comp {d k m n : ℕ} (B : Fin m ↪ Fin n) (A : Fin k ↪ Fin m) (U : QuditGate d k) :
    placeQudit B (placeQudit A U) = placeQudit (A.trans B) U := by
  apply Subtype.ext
  ext y x
  rw [placeQudit_apply]
  symm
  rw [placeQudit_apply]
  symm
  by_cases hB : ∀ j, (¬∃ i, B i = j) → y j = x j
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hB h, placeQudit_apply]
    by_cases hA : ∀ j, (¬∃ i, A i = j) → (y ∘ B) j = (x ∘ B) j
    · have hBA : ∀ j, (¬∃ i, (A.trans B) i = j) → y j = x j := by
        intro j hj
        by_cases hm : ∃ i, B i = j
        · obtain ⟨i, rfl⟩ := hm
          exact hA i fun ⟨l, hl⟩ ↦
            hj ⟨l, by simpa [Function.Embedding.trans_apply] using congrArg B hl⟩
        · exact hB j hm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hA h, ite_eq_left_iff.mpr fun h ↦ absurd hBA h]
      rfl
    · have hnot : ¬∀ j, (¬∃ i, (A.trans B) i = j) → y j = x j := by
        intro hBA
        apply hA
        intro j hj
        exact hBA (B j) fun ⟨l, hl⟩ ↦ hj ⟨l, B.injective hl⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hA, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  · have hnot : ¬∀ j, (¬∃ i, (A.trans B) i = j) → y j = x j := by
      intro hBA
      apply hB
      intro j hj
      exact hBA j fun ⟨l, hl⟩ ↦ hj ⟨A l, hl⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hB, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

/-- Placed qudit unitaries acting on disjoint sets of wires commute. -/
theorem placeQudit_comm_of_disjoint {d k₁ k₂ n : ℕ} {A : Fin k₁ ↪ Fin n} {B : Fin k₂ ↪ Fin n}
    (hdisj : Disjoint (Finset.univ.image A) (Finset.univ.image B))
    (U : QuditGate d k₁) (V : QuditGate d k₂) :
    placeQudit A U * placeQudit B V = placeQudit B V * placeQudit A U := by
  have hAB : ∀ i₁ i₂, A i₁ ≠ B i₂ := fun i₁ i₂ h ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem A (Finset.mem_univ i₁))
      (h ▸ Finset.mem_image_of_mem B (Finset.mem_univ i₂))
  have entry (k₁' k₂' : ℕ) (A' : Fin k₁' ↪ Fin n) (B' : Fin k₂' ↪ Fin n)
      (hdisj' : ∀ i₁ i₂, A' i₁ ≠ B' i₂) (U' : QuditGate d k₁') (V' : QuditGate d k₂')
      (y x : Fin n → Fin d) :
      ((placeQudit A' U' * placeQudit B' V' : QuditGate d n) : Matrix _ _ ℂ) y x =
        if ∀ j, (¬∃ i, A' i = j) → (¬∃ i, B' i = j) → y j = x j then
          (U' : Matrix _ _ ℂ) (y ∘ A') (x ∘ A') * (V' : Matrix _ _ ℂ) (y ∘ B') (x ∘ B')
        else 0 := by
    classical
    rw [Submonoid.coe_mul, Matrix.mul_apply]
    let z₀ : Fin n → Fin d := fun j ↦ if ∃ i, A' i = j then x j else y j
    by_cases hoff : ∀ j, (¬∃ i, A' i = j) → (¬∃ i, B' i = j) → y j = x j
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hoff h, Finset.sum_eq_single z₀]
      · have hzA : ∀ j, (¬∃ i, A' i = j) → y j = z₀ j := by
          intro j hj; simp [z₀, hj]
        have hzB : ∀ j, (¬∃ i, B' i = j) → z₀ j = x j := by
          intro j hj
          by_cases hAj : ∃ i, A' i = j
          · simp [z₀, hAj]
          · simp [z₀, hAj, hoff j hAj hj]
        have hz_compA : z₀ ∘ A' = x ∘ A' := funext fun i ↦ by simp [z₀]
        have hz_compB : z₀ ∘ B' = y ∘ B' := funext fun i ↦ by
          have hnot : ¬∃ l, A' l = B' i := fun ⟨l, hl⟩ ↦ hdisj' l i hl
          simp [z₀, hnot]
        rw [placeQudit_apply, placeQudit_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd hzA h,
          ite_eq_left_iff.mpr fun h ↦ absurd hzB h, hz_compA, hz_compB]
      · intro z _ hzne
        rw [placeQudit_apply, placeQudit_apply]
        by_cases h1 : ∀ j, (¬∃ i, A' i = j) → y j = z j
        · by_cases h2 : ∀ j, (¬∃ i, B' i = j) → z j = x j
          · exfalso; apply hzne; funext j
            by_cases hAj : ∃ i, A' i = j
            · obtain ⟨i, rfl⟩ := hAj
              have hnotB : ¬∃ l, B' l = A' i := fun ⟨l, hl⟩ ↦ hdisj' i l hl.symm
              simpa [z₀] using h2 (A' i) hnotB
            · simpa [z₀, hAj] using (h1 j hAj).symm
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ z₀) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hoff]
      apply Finset.sum_eq_zero
      intro z _
      rw [placeQudit_apply, placeQudit_apply]
      by_cases h1 : ∀ j, (¬∃ i, A' i = j) → y j = z j
      · by_cases h2 : ∀ j, (¬∃ i, B' i = j) → z j = x j
        · exfalso; exact hoff fun j hAj hBj ↦ (h1 j hAj).trans (h2 j hBj)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul]
  apply Subtype.ext
  ext y x
  rw [entry k₁ k₂ A B hAB U V y x, entry k₂ k₁ B A (fun i₂ i₁ h ↦ hAB i₁ i₂ h.symm) V U y x]
  by_cases h : ∀ j, (¬∃ i, A i = j) → (¬∃ i, B i = j) → y j = x j
  · have h' : ∀ j, (¬∃ i, B i = j) → (¬∃ i, A i = j) → y j = x j := fun j hb ha ↦ h j ha hb
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd h' hn, mul_comm]
  · have h' : ¬∀ j, (¬∃ i, B i = j) → (¬∃ i, A i = j) → y j = x j :=
      fun h' ↦ h fun j ha hb ↦ h' j hb ha
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h,
      ite_eq_right_iff.mpr fun hp ↦ absurd hp h']

/-- Classical reversible qudit gate `|x⟩ ↦ |σ x⟩` for a permutation `σ` of `Fin k → Fin d`. -/
noncomputable def quditOfPerm {d k : ℕ} (σ : Equiv.Perm (Fin k → Fin d)) : QuditGate d k :=
  ⟨σ⁻¹.permMatrix ℂ, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul,
      inv_mul_cancel, permMatrix_one]⟩

/-- Matrix entry characterization of `quditOfPerm`. -/
theorem quditOfPerm_apply {d k : ℕ} (σ : Equiv.Perm (Fin k → Fin d)) (y x : Fin k → Fin d) :
    (quditOfPerm σ : Matrix _ _ ℂ) y x = if y = σ x then 1 else 0 := by
  by_cases h : y = σ x
  · simp [quditOfPerm, h]
  · simp [quditOfPerm, h, Equiv.symm_apply_eq]

/-- `quditOfPerm` is multiplicative on permutations. -/
theorem quditOfPerm_mul {d k : ℕ} (σ τ : Equiv.Perm (Fin k → Fin d)) :
    quditOfPerm σ * quditOfPerm τ = quditOfPerm (σ * τ) := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, quditOfPerm_apply]
  trans ∑ z : Fin k → Fin d, (if y = σ z then (1 : ℂ) else 0) * (if z = τ x then 1 else 0)
  · exact Finset.sum_congr rfl fun z _ ↦ by rw [quditOfPerm_apply, quditOfPerm_apply]
  · rw [Finset.sum_eq_single (τ x)]
    · simp only [↓reduceIte, mul_one, Equiv.Perm.mul_apply]
      congr
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `quditOfPerm` maps `1` to the identity unitary. -/
theorem quditOfPerm_one {d k : ℕ} : quditOfPerm (1 : Equiv.Perm (Fin k → Fin d)) = 1 := by
  apply Subtype.ext
  ext y x
  rw [quditOfPerm_apply, Submonoid.coe_one, Matrix.one_apply]
  rfl

/-- `quditOfPerm` sends permutation inverses to unitary inverses. -/
theorem quditOfPerm_inv {d k : ℕ} (σ : Equiv.Perm (Fin k → Fin d)) :
    (quditOfPerm σ)⁻¹ = quditOfPerm σ⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [quditOfPerm_mul, mul_inv_cancel, quditOfPerm_one]

/-- Action of a permutation gate on a computational basis ket `|x⟩`. -/
theorem unitaryEquiv_quditOfPerm_ket {d k : ℕ} (σ : Equiv.Perm (Fin k → Fin d))
    (x : Fin k → Fin d) :
    unitaryEquiv (quditOfPerm σ) (ket x) = ket (σ x) := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, ket_apply]
  trans ∑ z : Fin k → Fin d, (if y = σ z then (1 : ℂ) else 0) * (if z = x then 1 else 0)
  · exact Finset.sum_congr rfl fun z _ ↦ by rw [quditOfPerm_apply, ket_apply]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Lifting a `k`-wire permutation `σ` along an injection `A : Fin k ↪ Fin n`. -/
noncomputable def liftPerm {d k n : ℕ} (A : Fin k ↪ Fin n)
    (σ : Equiv.Perm (Fin k → Fin d)) : Equiv.Perm (Fin n → Fin d) :=
  (quditSplitEquiv A).symm.permCongr (Equiv.prodCongr σ (Equiv.refl _))

/-- Action of `liftPerm A σ` on a wire `A i`. -/
@[simp]
theorem liftPerm_apply_wire {d k n : ℕ} (A : Fin k ↪ Fin n)
    (σ : Equiv.Perm (Fin k → Fin d)) (x : Fin n → Fin d) (i : Fin k) :
    liftPerm A σ x (A i) = σ (x ∘ A) i := by
  change (quditSplitEquiv A).symm (σ (x ∘ A), (quditSplitEquiv A x).2) (A i) = σ (x ∘ A) i
  exact quditSplitEquiv_symm_apply_wire A (σ (x ∘ A)) (quditSplitEquiv A x).2 i

/-- `liftPerm A σ` leaves wires outside the range of `A` unchanged. -/
theorem liftPerm_apply_of_not {d k n : ℕ} (A : Fin k ↪ Fin n)
    (σ : Equiv.Perm (Fin k → Fin d)) (x : Fin n → Fin d) {j : Fin n} (hj : ¬∃ i, A i = j) :
    liftPerm A σ x j = x j := by
  simp [liftPerm, Equiv.permCongr_apply, quditSplitEquiv_symm_apply_of_not A _ _ j hj]

/-- `liftPerm A` preserves the identity permutation. -/
@[simp]
theorem liftPerm_one {d k n : ℕ} (A : Fin k ↪ Fin n) :
    liftPerm (d := d) A 1 = 1 := by
  apply Equiv.ext; intro x; funext w
  by_cases hw : ∃ l, A l = w
  · obtain ⟨l, rfl⟩ := hw; simp
  · rw [liftPerm_apply_of_not A 1 x hw]; rfl

/-- `liftPerm A` is multiplicative in the permutation argument. -/
theorem liftPerm_mul {d k n : ℕ} (A : Fin k ↪ Fin n)
    (σ τ : Equiv.Perm (Fin k → Fin d)) :
    liftPerm A (σ * τ) = liftPerm A σ * liftPerm A τ := by
  apply Equiv.ext; intro x; funext w
  simp only [Equiv.Perm.mul_apply]
  by_cases hw : ∃ l, A l = w
  · obtain ⟨l, rfl⟩ := hw
    rw [liftPerm_apply_wire, liftPerm_apply_wire]
    have hcomp : liftPerm A τ x ∘ A = τ (x ∘ A) := funext fun a ↦ liftPerm_apply_wire A τ x a
    rw [hcomp, Equiv.Perm.mul_apply]
  · rw [liftPerm_apply_of_not A (σ * τ) x hw,
      liftPerm_apply_of_not A σ _ hw, liftPerm_apply_of_not A τ x hw]

/-- `liftPerm A` commutes with permutation inversion. -/
@[simp]
theorem liftPerm_inv {d k n : ℕ} (A : Fin k ↪ Fin n) (σ : Equiv.Perm (Fin k → Fin d)) :
    (liftPerm A σ)⁻¹ = liftPerm A σ⁻¹ := by
  symm
  apply eq_inv_of_mul_eq_one_left
  apply Equiv.ext
  intro x
  funext w
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases hw : ∃ l, A l = w
  · obtain ⟨l, rfl⟩ := hw
    rw [liftPerm_apply_wire]
    have hcomp' : liftPerm A σ x ∘ A = σ (x ∘ A) :=
      funext fun a ↦ liftPerm_apply_wire A σ x a
    rw [hcomp']
    exact congrFun (Equiv.symm_apply_apply σ (x ∘ A)) l
  · rw [liftPerm_apply_of_not A σ⁻¹ _ hw, liftPerm_apply_of_not A σ x hw]

/-- Placing a permutation gate is the permutation gate of the lifted permutation. -/
theorem placeQudit_quditOfPerm {d k n : ℕ} (A : Fin k ↪ Fin n)
    (σ : Equiv.Perm (Fin k → Fin d)) :
    placeQudit A (quditOfPerm σ) = quditOfPerm (liftPerm A σ) := by
  apply Subtype.ext
  ext y x
  rw [placeQudit_apply, quditOfPerm_apply, quditOfPerm_apply]
  have key : y = liftPerm A σ x ↔
      (∀ j, (¬∃ i, A i = j) → y j = x j) ∧ y ∘ A = σ (x ∘ A) := by
    constructor
    · rintro rfl
      exact ⟨fun j hj ↦ liftPerm_apply_of_not A σ x hj,
        funext fun i ↦ liftPerm_apply_wire A σ x i⟩
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hj : ∃ i, A i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [liftPerm_apply_wire]
        exact congrFun hon i
      · rw [liftPerm_apply_of_not A σ x hj]
        exact hoff j hj
  by_cases h1 : ∀ j, (¬∃ i, A i = j) → y j = x j
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    by_cases h2 : y ∘ A = σ (x ∘ A)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
        ite_eq_left_iff.mpr fun h ↦ absurd (key.mpr ⟨h1, h2⟩) h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ite_eq_right_iff.mpr fun h ↦ absurd (key.mp h).2 h2]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
      ite_eq_right_iff.mpr fun h ↦ absurd (key.mp h).1 h1]

/-- Embedding a single bit `Bool` into `Fin d` (`false ↦ 0`, `true ↦ 1`) for `2 ≤ d`. -/
@[expose]
def embedBit {d : ℕ} (hd : 2 ≤ d) (b : Bool) : Fin d :=
  if b then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem embedBit_injective {d : ℕ} (hd : 2 ≤ d) : Function.Injective (embedBit hd) := by
  intro a b h
  cases a <;> cases b <;> simp [embedBit, Fin.ext_iff] at h ⊢

@[simp]
theorem embedBit_val {d : ℕ} (hd : 2 ≤ d) (b : Bool) :
    (embedBit hd b).val = if b then 1 else 0 := by
  cases b <;> rfl

@[simp]
theorem embedBit_false {d : ℕ} (hd : 2 ≤ d) : embedBit hd false = ⟨0, by omega⟩ := rfl

@[simp]
theorem embedBit_true {d : ℕ} (hd : 2 ≤ d) : embedBit hd true = ⟨1, by omega⟩ := rfl

/-- Embedding an `n`-bit string into an `n`-qudit computational basis string
(`{0, 1}^n ↪ {0, …, d - 1}^n`). -/
@[expose]
def embedBits {d n : ℕ} (hd : 2 ≤ d) (x : Fin n → Bool) : Fin n → Fin d :=
  fun i ↦ embedBit hd (x i)

/-- Coordinate value of `embedBits hd x` at wire `i`. -/
theorem embedBits_coord {d n : ℕ} (hd : 2 ≤ d) (x : Fin n → Bool) (i : Fin n) :
    embedBits hd x i = embedBit hd (x i) := rfl

@[simp]
theorem embedBits_val {d n : ℕ} (hd : 2 ≤ d) (x : Fin n → Bool) (i : Fin n) :
    (embedBits hd x i).val = if x i then 1 else 0 :=
  embedBit_val hd (x i)

theorem embedBits_injective {d n : ℕ} (hd : 2 ≤ d) :
    Function.Injective (embedBits (n := n) hd) := by
  intro x y h
  funext i
  exact embedBit_injective hd (congrFun h i)

/-- Canonical linear isometry embedding `Cslib.Quantum.Qubits n` into `Qudits d n` on the
computational basis `|x⟩ ↦ |embedBits hd x⟩`. -/
noncomputable def bitToQuditIsometry {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Qubits n →ₗᵢ[ℂ] Qudits d n where
  toLinearMap :=
    { toFun := fun ψ ↦ ∑ x : Fin n → Bool, ψ.ofLp x • ket (embedBits hd x)
      map_add' := fun ψ φ ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c ψ ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  norm_map' := fun ψ ↦ by
    have hsq : ‖∑ x : Fin n → Bool, ψ.ofLp x • ket (embedBits hd x)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ y : Fin n → Fin d,
          (∑ x : Fin n → Bool, ψ.ofLp x • ket (embedBits hd x)).ofLp y =
            ∑ x : Fin n → Bool, if y = embedBits hd x then ψ.ofLp x else 0 := by
        intro y
        change (WithLp.ofLp (∑ x : Fin n → Bool, ψ.ofLp x • ket (embedBits hd x))) y = _
        rw [WithLp.ofLp_sum]
        simp only [Finset.sum_apply, PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero]
      simp_rw [hcoord]
      have hterm : ∀ y : Fin n → Fin d,
          ‖∑ x : Fin n → Bool, if y = embedBits hd x then ψ.ofLp x else 0‖ ^ 2 =
            ∑ x : Fin n → Bool, if y = embedBits hd x then ‖ψ.ofLp x‖ ^ 2 else 0 := by
        intro y
        by_cases hy : ∃ x, y = embedBits hd x
        · obtain ⟨x₀, rfl⟩ := hy
          have hu : ∀ x, embedBits hd x₀ = embedBits hd x ↔ x = x₀ := fun x ↦
            ⟨fun h ↦ (embedBits_injective hd h).symm, fun h ↦ h ▸ rfl⟩
          simp [hu]
        · push Not at hy
          simp [hy]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `bitToQuditIsometry` maps each qubit computational basis ket `|x⟩` to `|embedBits hd x⟩`. -/
@[simp]
theorem bitToQuditIsometry_ket {d n : ℕ} (hd : 2 ≤ d) (x : Fin n → Bool) :
    bitToQuditIsometry hd n (ket x) = ket (embedBits hd x) := by
  change ∑ z : Fin n → Bool, (ket x).ofLp z • ket (embedBits hd z) = ket (embedBits hd x)
  rw [Finset.sum_eq_single x]
  · simp [ket_apply]
  · intro z _ hz; simp [ket_apply, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A qudit unitary `U : QuditGate d n` realizes a qubit unitary `V : Gate n` on the binary
subspace if it intertwines `bitToQuditIsometry hd n` on all superpositions in `Qubits n`. -/
def RealizesQubitUnitary {d n : ℕ} (hd : 2 ≤ d) (U : QuditGate d n) (V : Gate n) : Prop :=
  ∀ ψ : Qubits n,
    unitaryEquiv U (bitToQuditIsometry hd n ψ) = bitToQuditIsometry hd n (unitaryEquiv V ψ)

/-- Linearity criterion: `RealizesQubitUnitary` holds iff it holds on all binary basis kets. -/
theorem realizesQubitUnitary_iff_ket {d n : ℕ} (hd : 2 ≤ d) (U : QuditGate d n) (V : Gate n) :
    RealizesQubitUnitary hd U V ↔
      ∀ x : Fin n → Bool,
        unitaryEquiv U (ket (embedBits hd x)) =
          bitToQuditIsometry hd n (unitaryEquiv V (ket x)) := by
  constructor
  · intro h x
    simpa [bitToQuditIsometry_ket] using h (ket x)
  · intro h ψ
    rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [map_smul, bitToQuditIsometry_ket, h x]

/-- Realization is closed under unitary composition. -/
theorem realizesQubitUnitary_mul {d n : ℕ} (hd : 2 ≤ d) {U₁ U₂ : QuditGate d n} {V₁ V₂ : Gate n}
    (h₂ : RealizesQubitUnitary hd U₂ V₂) (h₁ : RealizesQubitUnitary hd U₁ V₁) :
    RealizesQubitUnitary hd (U₂ * U₁) (V₂ * V₁) := by
  intro ψ
  rw [unitaryEquiv_mul, unitaryEquiv_mul, h₁ ψ, h₂]

/-- Realization holds for permutation gates whenever the qudit permutation extends the qubit one. -/
theorem realizesQubitUnitary_ofPerm {d n : ℕ} (hd : 2 ≤ d)
    (τ : Equiv.Perm (Fin n → Fin d)) (σ : Equiv.Perm (Fin n → Bool))
    (h : ∀ x : Fin n → Bool, τ (embedBits hd x) = embedBits hd (σ x)) :
    RealizesQubitUnitary hd (quditOfPerm τ) (Gate.ofPerm σ) := by
  rw [realizesQubitUnitary_iff_ket]
  intro x
  rw [unitaryEquiv_quditOfPerm_ket, h x]
  have hV : unitaryEquiv (Gate.ofPerm σ) (ket x) = ket (σ x) := by
    ext y
    rw [unitaryEquiv_apply, mulVec, dotProduct, ket_apply]
    trans ∑ z : Fin n → Bool, (if y = σ z then (1 : ℂ) else 0) * (if z = x then 1 else 0)
    · exact Finset.sum_congr rfl fun z _ ↦ by rw [Gate.ofPerm_apply, ket_apply]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hz; simp [hz]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hV, bitToQuditIsometry_ket]

/-- Lifting any single-qubit unitary `V : Gate 1` to `QuditGate d 1`, acting as `V` on `{0, 1}`
and as the identity on all levels `≥ 2`. -/
noncomputable def liftQubitGate1 {d : ℕ} (hd : 2 ≤ d) (V : Gate 1) : QuditGate d 1 :=
  ⟨Matrix.of fun y x ↦
    if hy : (y 0).val < 2 then
      if hx : (x 0).val < 2 then
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ ↦ decide ((y 0).val = 1)) (fun _ ↦ decide ((x 0).val = 1))
      else 0
    else if y = x then 1 else 0, by
    let vMat : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := V
    have hV : vMat * star vMat = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
    have hunit (a c : Bool) :
        vMat (fun _ ↦ a) (fun _ ↦ false) * star (vMat (fun _ ↦ c) (fun _ ↦ false)) +
          vMat (fun _ ↦ a) (fun _ ↦ true) * star (vMat (fun _ ↦ c) (fun _ ↦ true)) =
          if a = c then 1 else 0 := by
      have h1 := congrFun (congrFun hV (fun _ ↦ a)) (fun _ ↦ c)
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      simp only [Matrix.star_apply] at h1
      have hsum : (∑ z : Fin 1 → Bool, vMat (fun _ ↦ a) z * star (vMat (fun _ ↦ c) z)) =
          vMat (fun _ ↦ a) (fun _ ↦ false) * star (vMat (fun _ ↦ c) (fun _ ↦ false)) +
            vMat (fun _ ↦ a) (fun _ ↦ true) * star (vMat (fun _ ↦ c) (fun _ ↦ true)) := by
        rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm
          (fun b ↦ vMat (fun _ ↦ a) (fun _ ↦ b) * star (vMat (fun _ ↦ c) (fun _ ↦ b))) _
          (fun _ ↦ rfl), Fintype.sum_bool, add_comm]
      rw [← hsum]
      refine h1.trans (if_congr ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩ rfl rfl)
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    by_cases hy : (y 0).val < 2
    · by_cases hx : (x 0).val < 2
      · let z0 : Fin 1 → Fin d := fun _ ↦ ⟨0, by omega⟩
        let z1 : Fin 1 → Fin d := fun _ ↦ ⟨1, by omega⟩
        have hz01 : z0 ≠ z1 := fun h ↦ by
          have := congrArg Fin.val (congrFun h 0); simp [z0, z1] at this
        have hsum2 : (∑ z : Fin 1 → Fin d,
            (if hz : (z 0).val < 2 then
                vMat (fun _ ↦ decide ((y 0).val = 1)) (fun _ ↦ decide ((z 0).val = 1))
              else 0) *
            star (if hz : (z 0).val < 2 then
                vMat (fun _ ↦ decide ((x 0).val = 1)) (fun _ ↦ decide ((z 0).val = 1))
              else 0)) =
            vMat (fun _ ↦ decide ((y 0).val = 1)) (fun _ ↦ false) *
              star (vMat (fun _ ↦ decide ((x 0).val = 1)) (fun _ ↦ false)) +
            vMat (fun _ ↦ decide ((y 0).val = 1)) (fun _ ↦ true) *
              star (vMat (fun _ ↦ decide ((x 0).val = 1)) (fun _ ↦ true)) := by
          rw [← Finset.sum_subset (s₁ := {z0, z1}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hz01]
            simp [z0, z1]
          · intro z _ hz
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            have hge : ¬((z 0).val < 2) := by
              intro hlt
              have hv : (z 0).val = 0 ∨ (z 0).val = 1 := by omega
              rcases hv with hv | hv
              · exact hz.1 (funext fun i ↦ by rw [Fin.eq_zero i]; exact Fin.ext hv)
              · exact hz.2 (funext fun i ↦ by rw [Fin.eq_zero i]; exact Fin.ext hv)
            simp [hge]
        simp only [hy, hx, ↓reduceDIte]
        rw [hsum2, hunit]
        refine if_congr ?_ rfl rfl
        constructor
        · intro h
          funext i
          rw [Fin.eq_zero i]
          exact Fin.ext (by
            have h' : ((y 0).val = 1) ↔ ((x 0).val = 1) := by simpa using h
            omega)
        · rintro rfl; rfl
      · have hne : y ≠ x := fun h ↦ hx (h ▸ hy)
        simp only [hy, hx, ↓reduceDIte, hne, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro z _
        by_cases hz : (z 0).val < 2
        · have hxz : x ≠ z := fun h ↦ hx (h ▸ hz)
          simp [hz, hxz]
        · simp [hz]
    · simp only [hy, ↓reduceDIte]
      rw [Finset.sum_eq_single y]
      · by_cases hx : (x 0).val < 2
        · have hne : y ≠ x := fun h ↦ hy (h ▸ hx)
          simp [hy, hx, hne]
        · by_cases hyx : y = x <;> simp [hx, hyx, eq_comm]
      · intro z _ hzy; simp [Ne.symm hzy]
      · intro h; exact absurd (Finset.mem_univ _) h⟩

/-- Matrix entries of `liftQubitGate1 hd V`. -/
theorem liftQubitGate1_apply {d : ℕ} (hd : 2 ≤ d) (V : Gate 1) (y x : Fin 1 → Fin d) :
    (liftQubitGate1 hd V : Matrix _ _ ℂ) y x =
      if (y 0).val < 2 then
        if (x 0).val < 2 then
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ ↦ decide ((y 0).val = 1)) (fun _ ↦ decide ((x 0).val = 1))
        else 0
      else if y = x then 1 else 0 := by
  rfl

/-- `liftQubitGate1 hd V` realizes `V` on the binary subspace. -/
theorem realizesQubitUnitary_liftQubitGate1 {d : ℕ} (hd : 2 ≤ d) (V : Gate 1) :
    RealizesQubitUnitary hd (liftQubitGate1 hd V) V := by
  rw [realizesQubitUnitary_iff_ket]
  intro x
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  have hL : (∑ z : Fin 1 → Fin d, (liftQubitGate1 hd V : Matrix _ _ ℂ) y z *
      (ket (embedBits hd x)).ofLp z) =
      (liftQubitGate1 hd V : Matrix _ _ ℂ) y (embedBits hd x) := by
    rw [Finset.sum_eq_single (embedBits hd x)]
    · simp [ket_apply]
    · intro z _ hz; simp [ket_apply, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, liftQubitGate1_apply]
  have hxlt : (embedBits hd x 0).val < 2 := by cases hx0 : x 0 <;> simp [embedBits, hx0]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hxlt h]
  change _ = (WithLp.ofLp (∑ b : Fin 1 → Bool,
      (unitaryEquiv V (ket x)).ofLp b • ket (embedBits hd b))) y
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hylt : (y 0).val < 2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hylt h]
    let yb : Fin 1 → Bool := fun _ ↦ decide ((y 0).val = 1)
    have hyb : y = embedBits hd yb := by
      funext i; rw [Fin.eq_zero i]
      apply Fin.ext
      simp only [yb, embedBits, embedBit_val]
      by_cases h1 : (y 0).val = 1
      · simp [h1]
      · simp [h1]; omega
    rw [Finset.sum_eq_single yb]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hyb h, unitaryEquiv_apply, mulVec, dotProduct,
        Finset.sum_eq_single x]
      · simp only [ket_apply, ↓reduceIte, mul_one]
        exact congrArg ((V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) yb)
          (funext fun i ↦ by rw [Fin.eq_zero i]; cases hx0 : x 0 <;> simp [embedBits, hx0])
      · intro z _ hz; simp [ket_apply, hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      rw [ite_eq_right_iff]
      intro heq
      exact absurd (embedBits_injective hd (heq.symm.trans hyb)) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hylt]
    have hne : y ≠ embedBits hd x := fun h ↦ hylt (h ▸ hxlt)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    symm
    apply Finset.sum_eq_zero
    intro b _
    rw [ite_eq_right_iff]
    intro h
    have hblt : (embedBits hd b 0).val < 2 := by cases hb0 : b 0 <;> simp [embedBits, hb0]
    exact absurd (h ▸ hblt) hylt

/-- `liftQubitGate1` is multiplicative on single-qubit unitaries. -/
theorem liftQubitGate1_mul {d : ℕ} (hd : 2 ≤ d) (U V : Gate 1) :
    liftQubitGate1 hd (U * V) = liftQubitGate1 hd U * liftQubitGate1 hd V := by
  let uMat : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := U
  let vMat : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := V
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, liftQubitGate1_apply]
  by_cases hylt : (y 0).val < 2
  · by_cases hxlt : (x 0).val < 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hylt h, ite_eq_left_iff.mpr fun h ↦ absurd hxlt h]
      let z0 : Fin 1 → Fin d := fun _ ↦ ⟨0, by omega⟩
      let z1 : Fin 1 → Fin d := fun _ ↦ ⟨1, by omega⟩
      have hz01 : z0 ≠ z1 := fun h ↦ by
        have := congrArg Fin.val (congrFun h 0); simp [z0, z1] at this
      have hsum : (∑ z : Fin 1 → Fin d,
          (liftQubitGate1 hd U : Matrix _ _ ℂ) y z * (liftQubitGate1 hd V : Matrix _ _ ℂ) z x) =
          uMat (fun _ ↦ decide ((y 0).val = 1)) (fun _ ↦ false) *
            vMat (fun _ ↦ false) (fun _ ↦ decide ((x 0).val = 1)) +
          uMat (fun _ ↦ decide ((y 0).val = 1)) (fun _ ↦ true) *
            vMat (fun _ ↦ true) (fun _ ↦ decide ((x 0).val = 1)) := by
        rw [← Finset.sum_subset (s₁ := {z0, z1}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hz01]
          simp [liftQubitGate1_apply, hylt, hxlt, z0, z1, uMat, vMat]
        · intro z _ hz
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          have hge : ¬((z 0).val < 2) := by
            intro hlt
            have hv : (z 0).val = 0 ∨ (z 0).val = 1 := by omega
            rcases hv with hv | hv
            · exact hz.1 (funext fun i ↦ by rw [Fin.eq_zero i]; exact Fin.ext hv)
            · exact hz.2 (funext fun i ↦ by rw [Fin.eq_zero i]; exact Fin.ext hv)
          simp [liftQubitGate1_apply, hylt, hge]
      rw [hsum, Submonoid.coe_mul, Matrix.mul_apply]
      rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm
        (fun b ↦ uMat (fun _ ↦ decide ((y 0).val = 1)) (fun _ ↦ b) *
          vMat (fun _ ↦ b) (fun _ ↦ decide ((x 0).val = 1))) _ (fun _ ↦ rfl),
        Fintype.sum_bool, add_comm]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hylt h, ite_eq_right_iff.mpr fun h ↦ absurd h hxlt]
      symm
      apply Finset.sum_eq_zero
      intro z _
      rw [liftQubitGate1_apply, liftQubitGate1_apply]
      by_cases hz : (z 0).val < 2 <;> simp [hylt, hxlt, hz]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hylt]
    symm
    rw [Finset.sum_eq_single y]
    · rw [liftQubitGate1_apply, liftQubitGate1_apply]
      by_cases hxlt : (x 0).val < 2
      · have hne : y ≠ x := fun h ↦ hylt (h ▸ hxlt)
        simp [hylt, hne]
      · simp [hylt]
    · intro z _ hzy
      rw [liftQubitGate1_apply]
      simp [hylt, Ne.symm hzy]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- `liftQubitGate1` maps `1` to `1`. -/
theorem liftQubitGate1_one {d : ℕ} (hd : 2 ≤ d) : liftQubitGate1 hd 1 = 1 := by
  apply Subtype.ext
  ext y x
  rw [liftQubitGate1_apply, Submonoid.coe_one, Matrix.one_apply]
  by_cases hylt : (y 0).val < 2
  · by_cases hxlt : (x 0).val < 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hylt h, ite_eq_left_iff.mpr fun h ↦ absurd hxlt h,
        Submonoid.coe_one, Matrix.one_apply]
      refine if_congr ?_ rfl rfl
      constructor
      · intro h
        funext i; rw [Fin.eq_zero i]
        have h0 := congrFun h 0
        exact Fin.ext (by
          have h' : ((y 0).val = 1) ↔ ((x 0).val = 1) := by simpa using h0
          omega)
      · rintro rfl; rfl
    · have hne : y ≠ x := fun h ↦ hxlt (h ▸ hylt)
      simp [hylt, hxlt, hne]
  · simp [hylt, Matrix.one_apply]

/-- `liftQubitGate1` commutes with inverses. -/
theorem liftQubitGate1_inv {d : ℕ} (hd : 2 ≤ d) (V : Gate 1) :
    (liftQubitGate1 hd V)⁻¹ = liftQubitGate1 hd V⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← liftQubitGate1_mul, mul_inv_cancel, liftQubitGate1_one]

/-! ### 2. Generalized ternary and quaternary CNOT target operations -/

/-- Target operation of a generalized ternary CNOT gate acting on `{0, 1, 2}`
(fixing levels `≥ 3`). -/
inductive TernaryOp where
  | addOne : TernaryOp
  | subOne : TernaryOp
  | flip01 : TernaryOp
  deriving DecidableEq

/-- Inverse ternary target operation. -/
@[expose]
def TernaryOp.inv : TernaryOp → TernaryOp
  | .addOne => .subOne
  | .subOne => .addOne
  | .flip01 => .flip01

/-- Action of a `TernaryOp` on `Fin d` (`3 ≤ d`), leaving levels `≥ 3` fixed. -/
@[expose]
def TernaryOp.apply {d : ℕ} (hd : 3 ≤ d) (op : TernaryOp) (a : Fin d) : Fin d :=
  if h : a.val < 3 then
    match op with
    | .addOne => ⟨(a.val + 1) % 3, by omega⟩
    | .subOne => ⟨(a.val + 2) % 3, by omega⟩
    | .flip01 => if a.val = 0 then ⟨1, by omega⟩ else if a.val = 1 then ⟨0, by omega⟩ else a
  else a

theorem TernaryOp.apply_addOne_of_lt {d : ℕ} (hd : 3 ≤ d) {a : Fin d} (ha : a.val < 3) :
    TernaryOp.addOne.apply hd a = ⟨(a.val + 1) % 3, by omega⟩ := by
  simp [TernaryOp.apply, ha]

theorem TernaryOp.apply_subOne_of_lt {d : ℕ} (hd : 3 ≤ d) {a : Fin d} (ha : a.val < 3) :
    TernaryOp.subOne.apply hd a = ⟨(a.val + 2) % 3, by omega⟩ := by
  simp [TernaryOp.apply, ha]

theorem TernaryOp.apply_flip01_of_lt {d : ℕ} (hd : 3 ≤ d) {a : Fin d} (ha : a.val < 3) :
    TernaryOp.flip01.apply hd a =
      if a.val = 0 then ⟨1, by omega⟩ else if a.val = 1 then ⟨0, by omega⟩ else a := by
  simp [TernaryOp.apply, ha]

theorem TernaryOp.apply_lt_three {d : ℕ} (hd : 3 ≤ d) (op : TernaryOp) {a : Fin d}
    (ha : a.val < 3) : (op.apply hd a).val < 3 := by
  cases op with
  | addOne => rw [TernaryOp.apply_addOne_of_lt hd ha]; exact Nat.mod_lt _ (by omega)
  | subOne => rw [TernaryOp.apply_subOne_of_lt hd ha]; exact Nat.mod_lt _ (by omega)
  | flip01 =>
    rw [TernaryOp.apply_flip01_of_lt hd ha]
    split_ifs <;> first | exact ha | simp

theorem TernaryOp.apply_inv {d : ℕ} (hd : 3 ≤ d) (op : TernaryOp) (a : Fin d) :
    op.inv.apply hd (op.apply hd a) = a := by
  unfold TernaryOp.apply TernaryOp.inv
  by_cases h : a.val < 3
  · cases op
    · simp only [h, ↓reduceDIte]
      have h1 : (a.val + 1) % 3 < 3 := Nat.mod_lt _ (by omega)
      simp only [h1, ↓reduceDIte]
      exact Fin.ext (by simp only; omega)
    · simp only [h, ↓reduceDIte]
      have h1 : (a.val + 2) % 3 < 3 := Nat.mod_lt _ (by omega)
      simp only [h1, ↓reduceDIte]
      exact Fin.ext (by simp only; omega)
    · simp only [h, ↓reduceDIte]
      by_cases h0 : a.val = 0
      · simp only [h0, ↓reduceIte]
        have h1 : (1 : ℕ) < 3 := by omega
        simp only [h1, ↓reduceDIte]
        exact Fin.ext (by simp; omega)
      · by_cases h1 : a.val = 1
        · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h0,
            ite_eq_left_iff.mpr fun h' ↦ absurd h1 h']
          have h0' : (0 : ℕ) < 3 := by omega
          simp only [h0', ↓reduceDIte]
          exact Fin.ext (by simp; omega)
        · simp [h, h0, h1]
  · cases op <;> simp [h]

/-- `TernaryOp.apply` as a permutation of `Fin d`. -/
def TernaryOp.toPerm {d : ℕ} (hd : 3 ≤ d) (op : TernaryOp) : Equiv.Perm (Fin d) where
  toFun := op.apply hd
  invFun := op.inv.apply hd
  left_inv := op.apply_inv hd
  right_inv a := by
    have h : op.inv.inv = op := by cases op <;> rfl
    simpa [h] using op.inv.apply_inv hd a

@[simp]
theorem TernaryOp.toPerm_apply {d : ℕ} (hd : 3 ≤ d) (op : TernaryOp) (a : Fin d) :
    op.toPerm hd a = op.apply hd a := by rfl

@[simp]
theorem TernaryOp.toPerm_inv {d : ℕ} (hd : 3 ≤ d) (op : TernaryOp) :
    (op.toPerm hd)⁻¹ = op.inv.toPerm hd := by
  ext a; rfl

/-- Target operation of a generalized quaternary CNOT gate acting on `{0, 1, 2, 3}`
(fixing `≥ 4`). -/
inductive QuaternaryOp where
  | addOne : QuaternaryOp
  | subOne : QuaternaryOp
  | flip01 : QuaternaryOp
  deriving DecidableEq

/-- Inverse quaternary target operation. -/
@[expose]
def QuaternaryOp.inv : QuaternaryOp → QuaternaryOp
  | .addOne => .subOne
  | .subOne => .addOne
  | .flip01 => .flip01

/-- Action of a `QuaternaryOp` on `Fin d` (`4 ≤ d`), leaving levels `≥ 4` fixed. -/
@[expose]
def QuaternaryOp.apply {d : ℕ} (hd : 4 ≤ d) (op : QuaternaryOp) (a : Fin d) : Fin d :=
  if h : a.val < 4 then
    match op with
    | .addOne => ⟨(a.val + 1) % 4, by omega⟩
    | .subOne => ⟨(a.val + 3) % 4, by omega⟩
    | .flip01 => if a.val = 0 then ⟨1, by omega⟩ else if a.val = 1 then ⟨0, by omega⟩ else a
  else a

theorem QuaternaryOp.apply_addOne_of_lt {d : ℕ} (hd : 4 ≤ d) {a : Fin d} (ha : a.val < 4) :
    QuaternaryOp.addOne.apply hd a = ⟨(a.val + 1) % 4, by omega⟩ := by
  simp [QuaternaryOp.apply, ha]

theorem QuaternaryOp.apply_subOne_of_lt {d : ℕ} (hd : 4 ≤ d) {a : Fin d} (ha : a.val < 4) :
    QuaternaryOp.subOne.apply hd a = ⟨(a.val + 3) % 4, by omega⟩ := by
  simp [QuaternaryOp.apply, ha]

theorem QuaternaryOp.apply_flip01_of_lt {d : ℕ} (hd : 4 ≤ d) {a : Fin d} (ha : a.val < 4) :
    QuaternaryOp.flip01.apply hd a =
      if a.val = 0 then ⟨1, by omega⟩ else if a.val = 1 then ⟨0, by omega⟩ else a := by
  simp [QuaternaryOp.apply, ha]

theorem QuaternaryOp.apply_inv {d : ℕ} (hd : 4 ≤ d) (op : QuaternaryOp) (a : Fin d) :
    op.inv.apply hd (op.apply hd a) = a := by
  unfold QuaternaryOp.apply QuaternaryOp.inv
  by_cases h : a.val < 4
  · cases op
    · simp only [h, ↓reduceDIte]
      have h1 : (a.val + 1) % 4 < 4 := Nat.mod_lt _ (by omega)
      simp only [h1, ↓reduceDIte]
      exact Fin.ext (by simp only; omega)
    · simp only [h, ↓reduceDIte]
      have h1 : (a.val + 3) % 4 < 4 := Nat.mod_lt _ (by omega)
      simp only [h1, ↓reduceDIte]
      exact Fin.ext (by simp only; omega)
    · simp only [h, ↓reduceDIte]
      by_cases h0 : a.val = 0
      · simp only [h0, ↓reduceIte]
        have h1 : (1 : ℕ) < 4 := by omega
        simp only [h1, ↓reduceDIte]
        exact Fin.ext (by simp; omega)
      · by_cases h1 : a.val = 1
        · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h0,
            ite_eq_left_iff.mpr fun h' ↦ absurd h1 h']
          have h0' : (0 : ℕ) < 4 := by omega
          simp only [h0', ↓reduceDIte]
          exact Fin.ext (by simp; omega)
        · simp [h, h0, h1]
  · cases op <;> simp [h]

/-- `QuaternaryOp.apply` as a permutation of `Fin d`. -/
def QuaternaryOp.toPerm {d : ℕ} (hd : 4 ≤ d) (op : QuaternaryOp) : Equiv.Perm (Fin d) where
  toFun := op.apply hd
  invFun := op.inv.apply hd
  left_inv := op.apply_inv hd
  right_inv a := by
    have h : op.inv.inv = op := by cases op <;> rfl
    simpa [h] using op.inv.apply_inv hd a

@[simp]
theorem QuaternaryOp.toPerm_apply {d : ℕ} (hd : 4 ≤ d) (op : QuaternaryOp) (a : Fin d) :
    op.toPerm hd a = op.apply hd a := by rfl

@[simp]
theorem QuaternaryOp.toPerm_inv {d : ℕ} (hd : 4 ≤ d) (op : QuaternaryOp) :
    (op.toPerm hd)⁻¹ = op.inv.toPerm hd := by
  ext a; rfl

/-- Two-qudit controlled permutation: applies `σ` to wire `1` iff wire `0` has value `ctrl`. -/
def ctrlPerm2 {d : ℕ} (ctrl : ℕ) (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin 2 → Fin d) where
  toFun x := Function.update x 1 (if (x 0).val = ctrl then σ (x 1) else x 1)
  invFun x := Function.update x 1 (if (x 0).val = ctrl then σ⁻¹ (x 1) else x 1)
  left_inv x := by
    funext i; fin_cases i
    · simp [Function.update]
    · by_cases h : (x 0).val = ctrl <;> simp [Function.update, h]
  right_inv x := by
    funext i; fin_cases i
    · simp [Function.update]
    · by_cases h : (x 0).val = ctrl <;> simp [Function.update, h]

@[simp]
theorem ctrlPerm2_apply_zero {d : ℕ} (ctrl : ℕ) (σ : Equiv.Perm (Fin d)) (x : Fin 2 → Fin d) :
    ctrlPerm2 ctrl σ x 0 = x 0 := by
  simp [ctrlPerm2, Function.update]

@[simp]
theorem ctrlPerm2_apply_one {d : ℕ} (ctrl : ℕ) (σ : Equiv.Perm (Fin d)) (x : Fin 2 → Fin d) :
    ctrlPerm2 ctrl σ x 1 = if (x 0).val = ctrl then σ (x 1) else x 1 := by
  simp [ctrlPerm2, Function.update]

@[simp]
theorem ctrlPerm2_inv {d : ℕ} (ctrl : ℕ) (σ : Equiv.Perm (Fin d)) :
    (ctrlPerm2 ctrl σ)⁻¹ = ctrlPerm2 ctrl σ⁻¹ := by
  ext x i; rfl

/-- Bit flip permutation on `{0, 1}` inside `Fin d` (`2 ≤ d`), fixing levels `≥ 2`. -/
def flip01Perm {d : ℕ} (hd : 2 ≤ d) : Equiv.Perm (Fin d) where
  toFun a := if a.val = 0 then ⟨1, by omega⟩ else if a.val = 1 then ⟨0, by omega⟩ else a
  invFun a := if a.val = 0 then ⟨1, by omega⟩ else if a.val = 1 then ⟨0, by omega⟩ else a
  left_inv a := by
    by_cases h0 : a.val = 0
    · exact Fin.ext (by simp [h0])
    · by_cases h1 : a.val = 1
      · exact Fin.ext (by simp [h1])
      · simp [h0, h1]
  right_inv a := by
    by_cases h0 : a.val = 0
    · exact Fin.ext (by simp [h0])
    · by_cases h1 : a.val = 1
      · exact Fin.ext (by simp [h1])
      · simp [h0, h1]

theorem flip01Perm_apply {d : ℕ} (hd : 2 ≤ d) (a : Fin d) :
    flip01Perm hd a =
      if a.val = 0 then ⟨1, by omega⟩ else if a.val = 1 then ⟨0, by omega⟩ else a := by
  rfl

@[simp]
theorem flip01Perm_inv {d : ℕ} (hd : 2 ≤ d) : (flip01Perm hd)⁻¹ = flip01Perm hd := by
  ext a; rfl

@[simp]
theorem flip01Perm_embedBit {d : ℕ} (hd : 2 ≤ d) (b : Bool) :
    flip01Perm hd (embedBit hd b) = embedBit hd (!b) := by
  cases b <;> exact Fin.ext (by simp [flip01Perm, embedBit])

/-- Single-qudit Pauli-`X` permutation on `Fin 1 → Fin d`. -/
def pauliXPerm {d : ℕ} (hd : 2 ≤ d) : Equiv.Perm (Fin 1 → Fin d) :=
  Equiv.piCongrRight fun _ ↦ flip01Perm hd

@[simp]
theorem pauliXPerm_apply {d : ℕ} (hd : 2 ≤ d) (x : Fin 1 → Fin d) (i : Fin 1) :
    pauliXPerm hd x i = flip01Perm hd (x i) := by rfl

@[simp]
theorem pauliXPerm_inv {d : ℕ} (hd : 2 ≤ d) : (pauliXPerm hd)⁻¹ = pauliXPerm hd :=
  Equiv.ext fun x ↦ funext fun i ↦ by
    change (flip01Perm hd)⁻¹ (x i) = flip01Perm hd (x i)
    rw [flip01Perm_inv]

/-- Binary CNOT permutation lifted to `Fin 2 → Fin d` (`2 ≤ d`). -/
def binaryCNOTPerm {d : ℕ} (hd : 2 ≤ d) : Equiv.Perm (Fin 2 → Fin d) :=
  ctrlPerm2 1 (flip01Perm hd)

theorem binaryCNOTPerm_eq {d : ℕ} (hd : 2 ≤ d) :
    binaryCNOTPerm hd = ctrlPerm2 1 (flip01Perm hd) := by rfl

@[simp]
theorem binaryCNOTPerm_inv {d : ℕ} (hd : 2 ≤ d) : (binaryCNOTPerm hd)⁻¹ = binaryCNOTPerm hd := by
  rw [binaryCNOTPerm_eq, ctrlPerm2_inv, flip01Perm_inv]

/-- Generalized ternary CNOT permutation on `Fin 2 → Fin d` (`3 ≤ d`). -/
def ternaryCNOTPerm {d : ℕ} (hd : 3 ≤ d) (ctrl : Fin 3) (op : TernaryOp) :
    Equiv.Perm (Fin 2 → Fin d) :=
  ctrlPerm2 ctrl.val (op.toPerm hd)

theorem ternaryCNOTPerm_eq {d : ℕ} (hd : 3 ≤ d) (ctrl : Fin 3) (op : TernaryOp) :
    ternaryCNOTPerm hd ctrl op = ctrlPerm2 ctrl.val (op.toPerm hd) := by rfl

@[simp]
theorem ternaryCNOTPerm_inv {d : ℕ} (hd : 3 ≤ d) (ctrl : Fin 3) (op : TernaryOp) :
    (ternaryCNOTPerm hd ctrl op)⁻¹ = ternaryCNOTPerm hd ctrl op.inv := by
  rw [ternaryCNOTPerm_eq, ternaryCNOTPerm_eq, ctrlPerm2_inv, TernaryOp.toPerm_inv]

/-- Generalized quaternary CNOT permutation on `Fin 2 → Fin d` (`4 ≤ d`). -/
def quaternaryCNOTPerm {d : ℕ} (hd : 4 ≤ d) (ctrl : Fin 4) (op : QuaternaryOp) :
    Equiv.Perm (Fin 2 → Fin d) :=
  ctrlPerm2 ctrl.val (op.toPerm hd)

theorem quaternaryCNOTPerm_eq {d : ℕ} (hd : 4 ≤ d) (ctrl : Fin 4) (op : QuaternaryOp) :
    quaternaryCNOTPerm hd ctrl op = ctrlPerm2 ctrl.val (op.toPerm hd) := by rfl

@[simp]
theorem quaternaryCNOTPerm_inv {d : ℕ} (hd : 4 ≤ d) (ctrl : Fin 4) (op : QuaternaryOp) :
    (quaternaryCNOTPerm hd ctrl op)⁻¹ = quaternaryCNOTPerm hd ctrl op.inv := by
  rw [quaternaryCNOTPerm_eq, quaternaryCNOTPerm_eq, ctrlPerm2_inv, QuaternaryOp.toPerm_inv]


end Papers.arxiv_2304_03050
