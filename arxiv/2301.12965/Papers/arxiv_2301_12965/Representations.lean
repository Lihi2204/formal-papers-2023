module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhai, Hengchao Chen, Qiang Sun,
   "Quadratic Matrix Factorization with Applications to Manifold Learning", arXiv:2301.12965
   (v1), https://arxiv.org/abs/2301.12965. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2301_12965.Defs

import Mathlib.Topology.Constructions.SumProd
import TauCeti.Topology.Instances.Matrix

/-!
# Matrix Representations of Symmetric Tensors and Quadratic Feature Liftings

Unique matrix representations of symmetric tensors and quadratic polynomial mappings, packed
parameter matrices `R = [c, A, Q]`, lifted feature matrices `Ψ(Φ)` and `T(Φ)`, and the quadratic
block selector `J` for Zhai, Chen, and Sun, *Quadratic Matrix Factorization with Applications to
Manifold Learning* (`arXiv:2301.12965v1`), proved under standard Lean axioms.

## Main declarations

* `tensorToQuadMat`, `quadMatToTensor`, `existsUnique_quadMat_tensorEval`: unique matrix
  representation `Q` of a symmetric tensor `B` satisfying `B(τ, τ) = Q ψ(τ)`.
* `quadMap`, `packR`, `unpackC`, `unpackA`, `unpackQ`, `unpackB`, `existsUnique_R_quadMap`:
  unique packed matrix representation `R = [c, A, Q]` of `f(τ) = c + A τ + B(τ, τ) = R ξ(τ)`.
* `Psi`, `liftT`, `regJ`: lifted quadratic matrix `Ψ(Φ)`, full lifted feature matrix `T(Φ)`,
  and quadratic-block selector `J` satisfying `R J = Q` and `Jᵀ J = I`.

## Source correspondence

* `manuscript.tex` (`arXiv:2301.12965v1`), equations `\eqref{equ:F}`, `\eqref{BQ}`,
  `\eqref{phi_psi}`, `\eqref{equ:10}`, and `\eqref{equ:40}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12965

open Matrix

/-! ### 1. Matrix Representation of Symmetric Tensors -/

/-- Matrix representation `Q ∈ ℝ^{D × (d^2+d)/2}` of a symmetric tensor `B`. -/
def tensorToQuadMat {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin D) (QuadIdx d) ℝ :=
  Matrix.of fun k ij ↦ if ij.1.1 = ij.1.2 then B k ij.1.1 ij.1.2 else 2 * B k ij.1.1 ij.1.2

/-- Definitional expansion of `tensorToQuadMat`. -/
theorem tensorToQuadMat_def {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ) :
    tensorToQuadMat B = Matrix.of fun k ij ↦
      if ij.1.1 = ij.1.2 then B k ij.1.1 ij.1.2 else 2 * B k ij.1.1 ij.1.2 := by rfl

@[simp]
theorem tensorToQuadMat_apply {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (k : Fin D) (ij : QuadIdx d) :
    tensorToQuadMat B k ij =
      if ij.1.1 = ij.1.2 then B k ij.1.1 ij.1.2 else 2 * B k ij.1.1 ij.1.2 := by rfl

/-- Inverse map recovering a symmetric tensor `B` from its matrix representation `Q`. -/
def quadMatToTensor {D d : ℕ} (Q : Matrix (Fin D) (QuadIdx d) ℝ) :
    Fin D → Matrix (Fin d) (Fin d) ℝ :=
  fun k ↦ Matrix.of fun i j ↦
    if h : i = j then Q k ⟨(i, j), le_of_eq h⟩
    else if h' : i ≤ j then (1 / 2 : ℝ) * Q k ⟨(i, j), h'⟩
    else (1 / 2 : ℝ) * Q k ⟨(j, i), le_of_not_ge h'⟩

/-- Definitional expansion of `quadMatToTensor`. -/
theorem quadMatToTensor_def {D d : ℕ} (Q : Matrix (Fin D) (QuadIdx d) ℝ) :
    quadMatToTensor Q = fun k ↦ Matrix.of fun i j ↦
      if h : i = j then Q k ⟨(i, j), le_of_eq h⟩
      else if h' : i ≤ j then (1 / 2 : ℝ) * Q k ⟨(i, j), h'⟩
      else (1 / 2 : ℝ) * Q k ⟨(j, i), le_of_not_ge h'⟩ := by rfl

/-- Diagonal entry of `quadMatToTensor Q`. -/
theorem quadMatToTensor_apply_diag {D d : ℕ} (Q : Matrix (Fin D) (QuadIdx d) ℝ)
    (k : Fin D) (i : Fin d) :
    quadMatToTensor Q k i i = Q k ⟨(i, i), le_rfl⟩ := by
  simp [quadMatToTensor]

/-- Strictly upper-triangular entry of `quadMatToTensor Q`. -/
theorem quadMatToTensor_apply_lt {D d : ℕ} (Q : Matrix (Fin D) (QuadIdx d) ℝ)
    (k : Fin D) {i j : Fin d} (hij : i < j) :
    quadMatToTensor Q k i j = (1 / 2 : ℝ) * Q k ⟨(i, j), hij.le⟩ := by
  simp [quadMatToTensor, hij.ne, hij.le]

/-- Strictly lower-triangular entry of `quadMatToTensor Q`. -/
theorem quadMatToTensor_apply_gt {D d : ℕ} (Q : Matrix (Fin D) (QuadIdx d) ℝ)
    (k : Fin D) {i j : Fin d} (hji : j < i) :
    quadMatToTensor Q k i j = (1 / 2 : ℝ) * Q k ⟨(j, i), hji.le⟩ := by
  simp [quadMatToTensor, hji.ne.symm, hji.not_ge]

/-- Symmetry of the tensor `quadMatToTensor Q` associated with any matrix `Q`. -/
theorem isSymTensor_quadMatToTensor {D d : ℕ} (Q : Matrix (Fin D) (QuadIdx d) ℝ) :
    IsSymTensor (quadMatToTensor Q) := by
  rw [isSymTensor_iff]
  intro k; ext i j
  rw [transpose_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [quadMatToTensor_apply_gt Q k h, quadMatToTensor_apply_lt Q k h]
  · rfl
  · rw [quadMatToTensor_apply_lt Q k h, quadMatToTensor_apply_gt Q k h]

@[simp]
theorem tensorToQuadMat_quadMatToTensor {D d : ℕ} (Q : Matrix (Fin D) (QuadIdx d) ℝ) :
    tensorToQuadMat (quadMatToTensor Q) = Q := by
  ext k ij
  rcases ij with ⟨⟨i, j⟩, hij⟩
  simp only [tensorToQuadMat_apply]
  split_ifs with h1
  · have hij_eq : (⟨(i, j), hij⟩ : QuadIdx d) = ⟨(i, i), le_rfl⟩ :=
      Subtype.ext (Prod.ext rfl h1.symm)
    rw [hij_eq, ← quadMatToTensor_apply_diag Q k i]
    exact congrArg (fun x ↦ quadMatToTensor Q k i x) h1.symm
  · rw [quadMatToTensor_apply_lt Q k (lt_of_le_of_ne hij h1)]
    ring

/-- Left-inverse property `quadMatToTensor (tensorToQuadMat B) = B` on symmetric tensors. -/
theorem quadMatToTensor_tensorToQuadMat {D d : ℕ}
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (hB : IsSymTensor B) :
    quadMatToTensor (tensorToQuadMat B) = B := by
  rw [isSymTensor_iff] at hB
  ext k i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [quadMatToTensor_apply_lt _ _ h]
    simp [tensorToQuadMat, h.ne]
  · rw [quadMatToTensor_apply_diag]
    simp [tensorToQuadMat]
  · rw [quadMatToTensor_apply_gt _ _ h]
    simp [tensorToQuadMat, h.ne, (hB k).apply j i]

/-- Decomposition of a double sum over `Fin d × Fin d` into a sum over upper-triangular pairs
`QuadIdx d`. -/
theorem sum_quadIdx_eq_sum_pairs {d : ℕ} (f : Fin d → Fin d → ℝ) :
    (∑ ij : QuadIdx d, if ij.1.1 = ij.1.2 then f ij.1.1 ij.1.2
      else f ij.1.1 ij.1.2 + f ij.1.2 ij.1.1) = ∑ i : Fin d, ∑ j : Fin d, f i j := by
  have hsub : ∀ g : Fin d × Fin d → ℝ, (∑ ij : QuadIdx d, g ij.1) =
      ∑ p : Fin d × Fin d, if p.1 ≤ p.2 then g p else 0 := by
    intro g
    rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun ij _ ↦ ij.1)
      (fun ij _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ij.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have h1 : (∑ ij : QuadIdx d, if ij.1.1 = ij.1.2 then f ij.1.1 ij.1.2
      else f ij.1.1 ij.1.2 + f ij.1.2 ij.1.1) =
      (∑ ij : QuadIdx d, f ij.1.1 ij.1.2) +
      (∑ ij : QuadIdx d, if ij.1.1 = ij.1.2 then 0 else f ij.1.2 ij.1.1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    split_ifs <;> ring
  rw [h1, hsub (fun p ↦ f p.1 p.2),
    hsub (fun p ↦ if p.1 = p.2 then (0 : ℝ) else f p.2 p.1)]
  have hswap : (∑ p : Fin d × Fin d,
      if p.1 ≤ p.2 then (if p.1 = p.2 then (0 : ℝ) else f p.2 p.1) else 0) =
      ∑ p : Fin d × Fin d, if ¬ p.1 ≤ p.2 then f p.1 p.2 else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij.le, not_le.mpr hij]
    · simp
    · simp [hji.le, hji.ne, not_le.mpr hji]
  rw [hswap, ← Finset.sum_add_distrib]
  have hall : (∑ p : Fin d × Fin d,
      ((if p.1 ≤ p.2 then f p.1 p.2 else 0) + (if ¬ p.1 ≤ p.2 then f p.1 p.2 else 0))) =
      ∑ p : Fin d × Fin d, f p.1 p.2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> ring
  rw [hall, Fintype.sum_prod_type]

/-- Quadratic evaluation `B(τ, τ) = Q ψ(τ)` for a symmetric tensor `B`. -/
theorem tensorEval_self_eq_mulVec_psi {D d : ℕ}
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (hB : IsSymTensor B) (tau : Fin d → ℝ) :
    tensorEval B tau tau = tensorToQuadMat B *ᵥ psi tau := by
  rw [isSymTensor_iff] at hB
  ext k
  rw [tensorEval_apply, dotProduct, mulVec, dotProduct]
  simp_rw [mulVec, dotProduct, Finset.mul_sum]
  symm
  have hterm : ∀ ij : QuadIdx d,
      tensorToQuadMat B k ij * psi tau ij =
      if ij.1.1 = ij.1.2 then tau ij.1.1 * (B k ij.1.1 ij.1.2 * tau ij.1.2)
      else tau ij.1.1 * (B k ij.1.1 ij.1.2 * tau ij.1.2) +
        tau ij.1.2 * (B k ij.1.2 ij.1.1 * tau ij.1.1) := by
    intro ⟨⟨i, j⟩, _⟩
    simp only [tensorToQuadMat_apply, psi_apply]
    split_ifs
    · ring
    · rw [(hB k).apply i j]; ring
  simp_rw [hterm]
  exact sum_quadIdx_eq_sum_pairs (fun i j ↦ tau i * (B k i j * tau j))

/-- Quadratic evaluation `(quadMatToTensor Q)(τ, τ) = Q ψ(τ)`. -/
theorem tensorEval_quadMatToTensor_self {D d : ℕ} (Q : Matrix (Fin D) (QuadIdx d) ℝ)
    (tau : Fin d → ℝ) :
    tensorEval (quadMatToTensor Q) tau tau = Q *ᵥ psi tau := by
  rw [tensorEval_self_eq_mulVec_psi (isSymTensor_quadMatToTensor Q) tau,
    tensorToQuadMat_quadMatToTensor]

private lemma psi_single_add_single_eq {d : ℕ} {i j : Fin d} (hij : i < j) (ab : QuadIdx d) :
    psi (Pi.single i (1 : ℝ) + Pi.single j 1) ab =
      (if ab = ⟨(i, i), le_rfl⟩ then (1 : ℝ) else 0) +
      (if ab = ⟨(j, j), le_rfl⟩ then 1 else 0) +
      (if ab = ⟨(i, j), hij.le⟩ then 1 else 0) := by
  rcases ab with ⟨⟨a, b⟩, hab⟩
  change a ≤ b at hab
  simp only [psi_apply, Pi.add_apply, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff]
  by_cases hai : a = i
  · by_cases hbi : b = i
    · simp [hai, hbi, hij.ne]
    · by_cases hbj : b = j
      · simp [hai, hbj, hij.ne, hij.ne.symm]
      · simp [hai, hbi, hbj]
  · by_cases haj : a = j
    · by_cases hbj : b = j
      · simp [haj, hbj, hij.ne.symm]
      · have hbi : b ≠ i := fun h ↦ hij.not_ge (haj ▸ h ▸ hab)
        simp [haj, hbi, hbj, hij.ne.symm]
    · simp [hai, haj]

/-- Uniqueness of the matrix representation `Q` of a symmetric tensor `B` satisfying
`B(τ, τ) = Q ψ(τ)` for all `τ`. -/
theorem existsUnique_quadMat_tensorEval {D d : ℕ}
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (hB : IsSymTensor B) :
    ∃! Q : Matrix (Fin D) (QuadIdx d) ℝ,
      ∀ tau : Fin d → ℝ, tensorEval B tau tau = Q *ᵥ psi tau := by
  refine ⟨tensorToQuadMat B, fun tau ↦ tensorEval_self_eq_mulVec_psi hB tau, ?_⟩
  intro Q hQ
  ext k ⟨⟨i, j⟩, hij⟩
  have hdiff : ∀ tau, ((tensorToQuadMat B - Q) *ᵥ psi tau) k = 0 := by
    intro tau
    rw [sub_mulVec, Pi.sub_apply, ← hQ tau, ← tensorEval_self_eq_mulVec_psi hB tau, sub_self]
  have hsingle : ∀ r : Fin d, ((tensorToQuadMat B - Q) *ᵥ psi (Pi.single r 1)) k =
      (tensorToQuadMat B - Q) k ⟨(r, r), le_rfl⟩ := by
    intro r
    rw [mulVec, dotProduct, Finset.sum_eq_single ⟨(r, r), le_rfl⟩]
    · simp [psi_apply]
    · rintro ⟨⟨a, b⟩, hab⟩ _ hne
      have : a ≠ r ∨ b ≠ r := by
        by_contra h; push Not at h; exact hne (Subtype.ext (Prod.ext h.1 h.2))
      rcases this with h | h <;> simp [psi_apply, Pi.single_apply, h]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rcases eq_or_lt_of_le hij with h | hlt
  · have h1 := hdiff (Pi.single i 1)
    rw [hsingle i, Matrix.sub_apply, sub_eq_zero] at h1
    have hij_eq : (⟨(i, j), hij⟩ : QuadIdx d) = ⟨(i, i), le_rfl⟩ :=
      Subtype.ext (Prod.ext rfl h.symm)
    rw [hij_eq]
    exact h1.symm
  · have hii := hdiff (Pi.single i 1)
    have hjj := hdiff (Pi.single j 1)
    have hij_ev := hdiff (Pi.single i 1 + Pi.single j 1)
    rw [hsingle i] at hii
    rw [hsingle j] at hjj
    have hsum : ((tensorToQuadMat B - Q) *ᵥ psi (Pi.single i 1 + Pi.single j 1)) k =
        (tensorToQuadMat B - Q) k ⟨(i, i), le_rfl⟩ +
        (tensorToQuadMat B - Q) k ⟨(j, j), le_rfl⟩ +
        (tensorToQuadMat B - Q) k ⟨(i, j), hlt.le⟩ := by
      rw [mulVec, dotProduct]
      simp_rw [psi_single_add_single_eq hlt, mul_add, mul_ite, mul_one, mul_zero,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum, hii, hjj, zero_add, zero_add, Matrix.sub_apply, sub_eq_zero] at hij_ev
    exact hij_ev.symm

/-! ### 2. Packing and Unpacking `R = [c, A, Q]`, Lifted Matrices `Psi`, `liftT`, and `regJ` -/

/-- Quadratic map `f(τ) = c + A τ + B(τ, τ)`. -/
def quadMap {D d : ℕ} (c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau : Fin d → ℝ) : Fin D → ℝ :=
  c + A *ᵥ tau + tensorEval B tau tau

/-- Definitional expansion of `quadMap`. -/
theorem quadMap_def {D d : ℕ} (c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau : Fin d → ℝ) :
    quadMap c A B tau = c + A *ᵥ tau + tensorEval B tau tau := by rfl

@[simp]
theorem quadMap_apply {D d : ℕ} (c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (tau : Fin d → ℝ) (k : Fin D) :
    quadMap c A B tau k = c k + (A *ᵥ tau) k + tensorEval B tau tau k := by rfl

/-- Pack `(c, A, Q)` into `R = [c, A, Q] ∈ ℝ^{D × (2 + 3 * d + d ^ 2) / 2}`. -/
def packR {D d : ℕ} (c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (Q : Matrix (Fin D) (QuadIdx d) ℝ) : Matrix (Fin D) (FeatureIdx d) ℝ :=
  Matrix.fromCols (Matrix.replicateCol (Fin 1) c) (Matrix.fromCols A Q)

/-- Definitional expansion of `packR`. -/
theorem packR_def {D d : ℕ} (c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (Q : Matrix (Fin D) (QuadIdx d) ℝ) :
    packR c A Q = Matrix.fromCols (Matrix.replicateCol (Fin 1) c) (Matrix.fromCols A Q) := by rfl

/-- Unpack translation vector `c` from `R`. -/
def unpackC {D d : ℕ} (R : Matrix (Fin D) (FeatureIdx d) ℝ) : Fin D → ℝ :=
  fun k ↦ R k (Sum.inl 0)

/-- Definitional expansion of `unpackC`. -/
theorem unpackC_def {D d : ℕ} (R : Matrix (Fin D) (FeatureIdx d) ℝ) :
    unpackC R = fun k ↦ R k (Sum.inl 0) := by rfl

@[simp]
theorem unpackC_apply {D d : ℕ} (R : Matrix (Fin D) (FeatureIdx d) ℝ) (k : Fin D) :
    unpackC R k = R k (Sum.inl 0) := by rfl

/-- Unpack linear part `A` from `R`. -/
def unpackA {D d : ℕ} (R : Matrix (Fin D) (FeatureIdx d) ℝ) : Matrix (Fin D) (Fin d) ℝ :=
  Matrix.of fun k i ↦ R k (Sum.inr (Sum.inl i))

/-- Definitional expansion of `unpackA`. -/
theorem unpackA_def {D d : ℕ} (R : Matrix (Fin D) (FeatureIdx d) ℝ) :
    unpackA R = Matrix.of fun k i ↦ R k (Sum.inr (Sum.inl i)) := by rfl

@[simp]
theorem unpackA_apply {D d : ℕ} (R : Matrix (Fin D) (FeatureIdx d) ℝ) (k : Fin D) (i : Fin d) :
    unpackA R k i = R k (Sum.inr (Sum.inl i)) := by rfl

/-- Unpack quadratic matrix representation `Q` from `R`. -/
def unpackQ {D d : ℕ} (R : Matrix (Fin D) (FeatureIdx d) ℝ) : Matrix (Fin D) (QuadIdx d) ℝ :=
  Matrix.of fun k ij ↦ R k (Sum.inr (Sum.inr ij))

/-- Definitional expansion of `unpackQ`. -/
theorem unpackQ_def {D d : ℕ} (R : Matrix (Fin D) (FeatureIdx d) ℝ) :
    unpackQ R = Matrix.of fun k ij ↦ R k (Sum.inr (Sum.inr ij)) := by rfl

@[simp]
theorem unpackQ_apply {D d : ℕ} (R : Matrix (Fin D) (FeatureIdx d) ℝ)
    (k : Fin D) (ij : QuadIdx d) :
    unpackQ R k ij = R k (Sum.inr (Sum.inr ij)) := by rfl

/-- Unpack symmetric tensor `B` from `R`. -/
def unpackB {D d : ℕ} (R : Matrix (Fin D) (FeatureIdx d) ℝ) :
    Fin D → Matrix (Fin d) (Fin d) ℝ :=
  quadMatToTensor (unpackQ R)

/-- Definitional expansion of `unpackB`. -/
theorem unpackB_def {D d : ℕ} (R : Matrix (Fin D) (FeatureIdx d) ℝ) :
    unpackB R = quadMatToTensor (unpackQ R) := by rfl

/-- Symmetry of the unpacked tensor `unpackB R`. -/
theorem isSymTensor_unpackB {D d : ℕ} (R : Matrix (Fin D) (FeatureIdx d) ℝ) :
    IsSymTensor (unpackB R) :=
  isSymTensor_quadMatToTensor (unpackQ R)

@[simp]
theorem packR_inl {D d : ℕ} (c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (Q : Matrix (Fin D) (QuadIdx d) ℝ) (k : Fin D) (i : Fin 1) :
    packR c A Q k (Sum.inl i) = c k := by rfl

@[simp]
theorem packR_inr_inl {D d : ℕ} (c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (Q : Matrix (Fin D) (QuadIdx d) ℝ) (k : Fin D) (i : Fin d) :
    packR c A Q k (Sum.inr (Sum.inl i)) = A k i := by rfl

@[simp]
theorem packR_inr_inr {D d : ℕ} (c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (Q : Matrix (Fin D) (QuadIdx d) ℝ) (k : Fin D) (ij : QuadIdx d) :
    packR c A Q k (Sum.inr (Sum.inr ij)) = Q k ij := by rfl

@[simp]
theorem unpackC_packR {D d : ℕ} (c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (Q : Matrix (Fin D) (QuadIdx d) ℝ) : unpackC (packR c A Q) = c := by rfl

@[simp]
theorem unpackA_packR {D d : ℕ} (c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (Q : Matrix (Fin D) (QuadIdx d) ℝ) : unpackA (packR c A Q) = A := by rfl

@[simp]
theorem unpackQ_packR {D d : ℕ} (c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (Q : Matrix (Fin D) (QuadIdx d) ℝ) : unpackQ (packR c A Q) = Q := by rfl

@[simp]
theorem unpackB_packR {D d : ℕ} (c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (Q : Matrix (Fin D) (QuadIdx d) ℝ) : unpackB (packR c A Q) = quadMatToTensor Q := by rfl

@[simp]
theorem packR_unpack {D d : ℕ} (R : Matrix (Fin D) (FeatureIdx d) ℝ) :
    packR (unpackC R) (unpackA R) (unpackQ R) = R := by
  ext k idx
  rcases idx with i | i | ij
  · simp [Fin.eq_zero i]
  · simp
  · simp

/-- Action of packed matrix `[c, A, Q]` on lifted vector `ξ(τ)`. -/
theorem packR_mulVec_xi {D d : ℕ} (c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (Q : Matrix (Fin D) (QuadIdx d) ℝ) (tau : Fin d → ℝ) :
    packR c A Q *ᵥ xi tau = c + A *ᵥ tau + Q *ᵥ psi tau := by
  ext k
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
    packR_inl, xi_inl, mul_one, packR_inr_inl, xi_inr_inl, packR_inr_inr, xi_inr_inr,
    Pi.add_apply]
  ring

/-- Equivalence between `R *ᵥ xi tau` and the quadratic map determined by `(c, A, B)`. -/
theorem mulVec_xi_eq_quadMap {D d : ℕ} (R : Matrix (Fin D) (FeatureIdx d) ℝ)
    (tau : Fin d → ℝ) :
    R *ᵥ xi tau = quadMap (unpackC R) (unpackA R) (unpackB R) tau := by
  conv_lhs => rw [← packR_unpack R]
  rw [packR_mulVec_xi, quadMap_def, unpackB_def, tensorEval_quadMatToTensor_self]

/-- Representation of `quadMap c A B tau` as `R *ᵥ xi tau` for symmetric `B`. -/
theorem quadMap_eq_mulVec {D d : ℕ} (c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (hB : IsSymTensor B) (tau : Fin d → ℝ) :
    quadMap c A B tau = packR c A (tensorToQuadMat B) *ᵥ xi tau := by
  rw [packR_mulVec_xi, quadMap_def, tensorEval_self_eq_mulVec_psi hB]

private lemma unpackC_eq_of_mulVec_xi {D d : ℕ} {R : Matrix (Fin D) (FeatureIdx d) ℝ}
    {c : Fin D → ℝ} {A : Matrix (Fin D) (Fin d) ℝ}
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ}
    (hR : ∀ tau : Fin d → ℝ, quadMap c A B tau = R *ᵥ xi tau) :
    unpackC R = c := by
  have h0 := hR 0
  rw [mulVec_xi_eq_quadMap, quadMap_def, quadMap_def] at h0
  simpa using h0.symm

private lemma unpackA_eq_of_mulVec_xi {D d : ℕ} {R : Matrix (Fin D) (FeatureIdx d) ℝ}
    {c : Fin D → ℝ} {A : Matrix (Fin D) (Fin d) ℝ}
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ}
    (hR : ∀ tau : Fin d → ℝ, quadMap c A B tau = R *ᵥ xi tau) :
    unpackA R = A := by
  have hc := unpackC_eq_of_mulVec_xi hR
  ext k i
  let v : Fin d → ℝ := Pi.single i 1
  have hi := congr_fun (hR v) k
  rw [mulVec_xi_eq_quadMap, quadMap_def, quadMap_def, hc] at hi
  have hneg := congr_fun (hR (-v)) k
  rw [mulVec_xi_eq_quadMap, quadMap_def, quadMap_def, hc] at hneg
  simp only [Pi.add_apply, mulVec_neg, Pi.neg_apply, tensorEval_neg_left, tensorEval_neg_right,
    neg_neg] at hi hneg
  have hAv : (A *ᵥ v) k = A k i := by
    simp [v, mulVec, dotProduct, Pi.single_apply]
  have hRv : (unpackA R *ᵥ v) k = unpackA R k i := by
    simp [v, mulVec, dotProduct, Pi.single_apply]
  rw [hAv, hRv] at hi hneg
  linarith

/-- Uniqueness of `R = [c, A, Q]` representing `f(τ) = c + A τ + B(τ, τ)`. -/
theorem existsUnique_R_quadMap {D d : ℕ} (c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    {B : Fin D → Matrix (Fin d) (Fin d) ℝ} (hB : IsSymTensor B) :
    ∃! R : Matrix (Fin D) (FeatureIdx d) ℝ,
      ∀ tau : Fin d → ℝ, quadMap c A B tau = R *ᵥ xi tau := by
  refine ⟨packR c A (tensorToQuadMat B), fun tau ↦ quadMap_eq_mulVec c A hB tau, ?_⟩
  intro R hR
  have hc := unpackC_eq_of_mulVec_xi hR
  have hA := unpackA_eq_of_mulVec_xi hR
  have hQ : unpackQ R = tensorToQuadMat B := by
    apply (existsUnique_quadMat_tensorEval hB).unique _
      (fun tau ↦ tensorEval_self_eq_mulVec_psi hB tau)
    intro tau
    have h1 := hR tau
    rw [mulVec_xi_eq_quadMap, quadMap_def, quadMap_def, hc, hA] at h1
    have hquad : tensorEval (unpackB R) tau tau = tensorEval B tau tau := by
      ext k
      have hk := congr_fun h1 k
      simp only [Pi.add_apply] at hk
      linarith
    rw [← hquad, unpackB_def, tensorEval_quadMatToTensor_self]
  calc R = packR (unpackC R) (unpackA R) (unpackQ R) := (packR_unpack R).symm
    _ = packR c A (tensorToQuadMat B) := by rw [hc, hA, hQ]

/-- Lifted quadratic feature matrix `Ψ(Φ) = [ψ(τ_1), ..., ψ(τ_m)]`. -/
def Psi {d m : ℕ} (Phi : Matrix (Fin d) (Fin m) ℝ) : Matrix (QuadIdx d) (Fin m) ℝ :=
  Matrix.of fun ij col ↦ psi (fun i ↦ Phi i col) ij

/-- Definitional expansion of `Psi`. -/
theorem Psi_def {d m : ℕ} (Phi : Matrix (Fin d) (Fin m) ℝ) :
    Psi Phi = Matrix.of fun ij col ↦ psi (fun i ↦ Phi i col) ij := by rfl

/-- Lifted feature matrix `T(Φ) = [ξ(τ_1), ..., ξ(τ_m)] = [1_m, Φᵀ, Ψ(Φ)ᵀ]ᵀ`. -/
def liftT {d m : ℕ} (Phi : Matrix (Fin d) (Fin m) ℝ) : Matrix (FeatureIdx d) (Fin m) ℝ :=
  Matrix.of fun row col ↦ xi (fun i ↦ Phi i col) row

/-- Definitional expansion of `liftT`. -/
theorem liftT_def {d m : ℕ} (Phi : Matrix (Fin d) (Fin m) ℝ) :
    liftT Phi = Matrix.of fun row col ↦ xi (fun i ↦ Phi i col) row := by rfl

@[simp]
theorem Psi_apply {d m : ℕ} (Phi : Matrix (Fin d) (Fin m) ℝ) (ij : QuadIdx d) (col : Fin m) :
    Psi Phi ij col = Phi ij.1.1 col * Phi ij.1.2 col := by
  simp [Psi]

@[simp]
theorem liftT_inl {d m : ℕ} (Phi : Matrix (Fin d) (Fin m) ℝ) (i : Fin 1) (col : Fin m) :
    liftT Phi (Sum.inl i) col = 1 := by
  simp [liftT]

@[simp]
theorem liftT_inr_inl {d m : ℕ} (Phi : Matrix (Fin d) (Fin m) ℝ) (i : Fin d) (col : Fin m) :
    liftT Phi (Sum.inr (Sum.inl i)) col = Phi i col := by
  simp [liftT]

@[simp]
theorem liftT_inr_inr {d m : ℕ} (Phi : Matrix (Fin d) (Fin m) ℝ)
    (ij : QuadIdx d) (col : Fin m) :
    liftT Phi (Sum.inr (Sum.inr ij)) col = Psi Phi ij col := by
  simp [liftT, Psi]

/-- Column identity `(R * liftT Φ)_{·, col} = R *ᵥ ξ(Φ_{·, col})`. -/
theorem mul_liftT_col {D d m : ℕ} (R : Matrix (Fin D) (FeatureIdx d) ℝ)
    (Φ : Matrix (Fin d) (Fin m) ℝ) (col : Fin m) :
    (fun k ↦ (R * liftT Φ) k col) = R *ᵥ xi (fun i ↦ Φ i col) := by
  ext k
  simp [Matrix.mul_apply, mulVec, dotProduct, liftT_def]

/-- Continuity of the matrix lifting `Psi`. -/
theorem continuous_Psi (d m : ℕ) :
    Continuous (Psi : Matrix (Fin d) (Fin m) ℝ → Matrix (QuadIdx d) (Fin m) ℝ) := by
  refine continuous_matrix fun ij col ↦ ?_
  simp only [Psi_apply]; fun_prop

/-- Continuity of the full feature matrix lifting `liftT`. -/
theorem continuous_liftT (d m : ℕ) :
    Continuous (liftT : Matrix (Fin d) (Fin m) ℝ → Matrix (FeatureIdx d) (Fin m) ℝ) := by
  refine continuous_matrix fun row col ↦ ?_
  rcases row with i | i | ij
  · simp only [liftT_inl]; exact continuous_const
  · simp only [liftT_inr_inl]; fun_prop
  · simp only [liftT_inr_inr, Psi_apply]; fun_prop

/-- Block product `packR c A Q * liftT Φ = c 1_mᵀ + A Φ + Q Ψ(Φ)`. -/
theorem packR_mul_liftT {D d m : ℕ} (c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (Q : Matrix (Fin D) (QuadIdx d) ℝ) (Φ : Matrix (Fin d) (Fin m) ℝ) :
    packR c A Q * liftT Φ = Matrix.replicateCol (Fin m) c + A * Φ + Q * Psi Φ := by
  ext k col
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
    packR_inl, liftT_inl, mul_one, packR_inr_inl, liftT_inr_inl, packR_inr_inr, liftT_inr_inr,
    Matrix.add_apply, Matrix.replicateCol_apply]
  ring

/-- Regularization selector matrix `J = [0, I_{(d^2+d)/2}]ᵀ` selecting `Q` from `R = [c, A, Q]`. -/
def regJ (d : ℕ) : Matrix (FeatureIdx d) (QuadIdx d) ℝ :=
  Matrix.fromRows (0 : Matrix (Fin 1) (QuadIdx d) ℝ)
    (Matrix.fromRows (0 : Matrix (Fin d) (QuadIdx d) ℝ) (1 : Matrix (QuadIdx d) (QuadIdx d) ℝ))

/-- Definitional expansion of `regJ`. -/
theorem regJ_def (d : ℕ) :
    regJ d = Matrix.fromRows (0 : Matrix (Fin 1) (QuadIdx d) ℝ)
      (Matrix.fromRows (0 : Matrix (Fin d) (QuadIdx d) ℝ)
        (1 : Matrix (QuadIdx d) (QuadIdx d) ℝ)) := by rfl

@[simp]
theorem regJ_inl (d : ℕ) (i : Fin 1) (ij : QuadIdx d) :
    regJ d (Sum.inl i) ij = 0 := by rfl

@[simp]
theorem regJ_inr_inl (d : ℕ) (i : Fin d) (ij : QuadIdx d) :
    regJ d (Sum.inr (Sum.inl i)) ij = 0 := by rfl

@[simp]
theorem regJ_inr_inr (d : ℕ) (ab ij : QuadIdx d) :
    regJ d (Sum.inr (Sum.inr ab)) ij = (1 : Matrix (QuadIdx d) (QuadIdx d) ℝ) ab ij := by rfl

@[simp]
theorem mul_regJ_eq_unpackQ {D d : ℕ} (R : Matrix (Fin D) (FeatureIdx d) ℝ) :
    R * regJ d = unpackQ R := by
  ext k ij
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, regJ_inl, regJ_inr_inl, regJ_inr_inr,
    mul_zero, Finset.sum_const_zero, zero_add, Matrix.one_apply, mul_ite, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, unpackQ_apply]

/-- Multiplying `[c, A, Q]` on the right by `J` extracts the quadratic block `Q`. -/
theorem packR_mul_regJ {D d : ℕ} (c : Fin D → ℝ) (A : Matrix (Fin D) (Fin d) ℝ)
    (Q : Matrix (Fin D) (QuadIdx d) ℝ) : packR c A Q * regJ d = Q := by
  rw [mul_regJ_eq_unpackQ, unpackQ_packR]

@[simp]
theorem transpose_regJ_mulVec {d : ℕ} (w : FeatureIdx d → ℝ) :
    (regJ d)ᵀ *ᵥ w = fun ij ↦ w (Sum.inr (Sum.inr ij)) := by
  ext ij
  simp [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

@[simp]
theorem transpose_regJ_mul_regJ (d : ℕ) :
    (regJ d)ᵀ * regJ d = (1 : Matrix (QuadIdx d) (QuadIdx d) ℝ) := by
  ext ab ij
  simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_sum_type, regJ_inl, regJ_inr_inl,
    regJ_inr_inr, mul_zero, Finset.sum_const_zero, zero_add, Matrix.one_apply, mul_ite, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : ij = ab
  · simp [h]
  · simp [h, Ne.symm h]

/-- Injectivity of `regJ d *ᵥ ·`, showing `J` has full column rank. -/
theorem injective_mulVec_regJ (d : ℕ) : Function.Injective (regJ d).mulVec := by
  intro u v huv
  have h : ((regJ d)ᵀ * regJ d) *ᵥ u = ((regJ d)ᵀ * regJ d) *ᵥ v := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, huv]
  simpa using h

end Papers.arxiv_2301_12965
