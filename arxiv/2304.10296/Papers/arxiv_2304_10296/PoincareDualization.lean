module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandar Milivojevic, "On the behavior of Massey products under field extension",
arXiv:2304.10296, https://arxiv.org/abs/2304.10296 (J. Pure Appl. Algebra 2024,
DOI: https://doi.org/10.1016/j.jpaa.2024.107645). Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.Algebra.DifferentialGraded.BaseChange
public import PaperLib.Algebra.DifferentialGraded.Commutative
public import PaperLib.Algebra.DifferentialGraded.TripleMassey

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Poincaré Dualization `P_n(A) = A ⊕ D_n A` and Base-Change Morphism `i ⊕ Φ` (Section 3.3)

This module formalizes the `n`-th Poincaré dualization `P_n^K(A) = A ⊕ D_n A` of a
graded-commutative differential graded `K`-algebra `(A, 𝒜, dA)` (`Milivojevic–Stelzig–Zoller`,
Section 3; Milivojevic `arXiv:2304.10296`, Section 3.3):

1. **Shifted dual complex `D_n A` (`ShiftedDualComplex 𝒜 n`)**:
   `(D_n A)^k = (A^{n - k})^\vee` with differential `(d φ)(a) = (-1)^{k - 1} φ(dA a)`.
2. **Poincaré dualization `P_n^K(A) = A ⊕ D_n A` (`PoincareDualization 𝒜 n`)**:
   graded-commutative differential graded `K`-algebra extending `A` with `(φ ∧ a)(b) = φ(a b)`
   and `φ ∧ ψ = 0` for `φ, ψ ∈ D_n A`.
3. **Volume class and canonical base-change morphism `i ⊕ Φ`**:
   for a connected CDGA `A`, `P_n^K(A)` carries a non-zero volume class `ω_A ∈ H^n(P_n^K(A))`, and
   for any field extension `K ⊂ F` the map `i ⊕ Φ : P_n^K(A) → P_n^F(F ⊗_K A)` defined by
   `Φ(φ)(u ⊗ a) = u • algebraMap K F (φ(a))` is a morphism of `K`-CDGAs sending `ω_A` to
   `ω_{F ⊗_K A}`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace Papers.arxiv_2304_10296

section ShiftedDual

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
  (𝒜 : ℤ → Submodule K A) [GradedAlgebra 𝒜]

/-- The shifted dual complex `(D_n A)^k = (A^{n - k})^\vee` (`arXiv:2304.10296`, Section 3.3). -/
abbrev ShiftedDualComplex (n : ℤ) : Type _ :=
  ⨁ k : ℤ, (𝒜 (n - k) →ₗ[K] K)

/-- The `n`-th Poincaré dualization `P_n(A) = A ⊕ D_n A` (`arXiv:2304.10296`, Section 3.3). -/
@[ext]
structure PoincareDualization (n : ℤ) where
  /-- Component in `A`. -/
  alg : A
  /-- Component in the shifted dual complex `D_n A`. -/
  dual : ShiftedDualComplex 𝒜 n

variable {𝒜}

/-- Homogeneous right action `(φ_k ∧ a_p)(b) = φ_k(a_p * b)` for `φ_k ∈ (D_n A)^k` and
`a_p ∈ 𝒜 p`. -/
def dualMulRight {n p k : ℤ} (a : 𝒜 p) (φ : 𝒜 (n - k) →ₗ[K] K) :
    𝒜 (n - (k + p)) →ₗ[K] K where
  toFun b := φ ⟨a.1 * b.1, by
    have hp : p + (n - (k + p)) = n - k := by omega
    rw [← hp]
    exact SetLike.mul_mem_graded a.2 b.2⟩
  map_add' b₁ b₂ := by
    have h : (⟨a.1 * (b₁ + b₂).1, by
        have hp : p + (n - (k + p)) = n - k := by omega
        rw [← hp]; exact SetLike.mul_mem_graded a.2 (b₁ + b₂).2⟩ : 𝒜 (n - k)) =
        ⟨a.1 * b₁.1, by
          have hp : p + (n - (k + p)) = n - k := by omega
          rw [← hp]; exact SetLike.mul_mem_graded a.2 b₁.2⟩ +
        ⟨a.1 * b₂.1, by
          have hp : p + (n - (k + p)) = n - k := by omega
          rw [← hp]; exact SetLike.mul_mem_graded a.2 b₂.2⟩ := by
      ext; exact mul_add a.1 b₁.1 b₂.1
    rw [h, map_add]
  map_smul' c b := by
    have h : (⟨a.1 * (c • b).1, by
        have hp : p + (n - (k + p)) = n - k := by omega
        rw [← hp]; exact SetLike.mul_mem_graded a.2 (c • b).2⟩ : 𝒜 (n - k)) =
        c • ⟨a.1 * b.1, by
          have hp : p + (n - (k + p)) = n - k := by omega
          rw [← hp]; exact SetLike.mul_mem_graded a.2 b.2⟩ := by
      ext; exact mul_smul_comm c a.1 b.1
    rw [h, map_smul, RingHom.id_apply]

/-- Homogeneous left action `(a_p ∧ φ_k)(b) = (-1)^{p k} φ_k(a_p * b)` for `a_p ∈ 𝒜 p` and
`φ_k ∈ (D_n A)^k`. -/
def dualMulLeft {n p k : ℤ} (a : 𝒜 p) (φ : 𝒜 (n - k) →ₗ[K] K) :
    𝒜 (n - (p + k)) →ₗ[K] K where
  toFun b := ((p * k).negOnePow : K) * φ ⟨a.1 * b.1, by
    have hp : p + (n - (p + k)) = n - k := by omega
    rw [← hp]
    exact SetLike.mul_mem_graded a.2 b.2⟩
  map_add' b₁ b₂ := by
    have h : (⟨a.1 * (b₁ + b₂).1, by
        have hp : p + (n - (p + k)) = n - k := by omega
        rw [← hp]; exact SetLike.mul_mem_graded a.2 (b₁ + b₂).2⟩ : 𝒜 (n - k)) =
        ⟨a.1 * b₁.1, by
          have hp : p + (n - (p + k)) = n - k := by omega
          rw [← hp]; exact SetLike.mul_mem_graded a.2 b₁.2⟩ +
        ⟨a.1 * b₂.1, by
          have hp : p + (n - (p + k)) = n - k := by omega
          rw [← hp]; exact SetLike.mul_mem_graded a.2 b₂.2⟩ := by
      ext; exact mul_add a.1 b₁.1 b₂.1
    rw [h, map_add, mul_add]
  map_smul' c b := by
    have h : (⟨a.1 * (c • b).1, by
        have hp : p + (n - (p + k)) = n - k := by omega
        rw [← hp]; exact SetLike.mul_mem_graded a.2 (c • b).2⟩ : 𝒜 (n - k)) =
        c • ⟨a.1 * b.1, by
          have hp : p + (n - (p + k)) = n - k := by omega
          rw [← hp]; exact SetLike.mul_mem_graded a.2 b.2⟩ := by
      ext; exact mul_smul_comm c a.1 b.1
    rw [h, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- Right action of `A` on `ShiftedDualComplex 𝒜 n`, extended bilinearly by direct-sum
decomposition. -/
noncomputable def dualActRight {n : ℤ} (φ : ShiftedDualComplex 𝒜 n) (a : A) :
    ShiftedDualComplex 𝒜 n := by
  classical
  exact ∑ k ∈ φ.support, ∑ p ∈ (DirectSum.decompose 𝒜 a).support,
    DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) (k + p)
      (dualMulRight (DirectSum.decompose 𝒜 a p) (φ k))

/-- Left action of `A` on `ShiftedDualComplex 𝒜 n`, extended bilinearly by direct-sum
decomposition. -/
noncomputable def dualActLeft {n : ℤ} (a : A) (φ : ShiftedDualComplex 𝒜 n) :
    ShiftedDualComplex 𝒜 n := by
  classical
  exact ∑ p ∈ (DirectSum.decompose 𝒜 a).support, ∑ k ∈ φ.support,
    DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) (p + k)
      (dualMulLeft (DirectSum.decompose 𝒜 a p) (φ k))

omit [GradedAlgebra 𝒜] in
private lemma directSum_of_dual_eq {n i j : ℤ} (hij : i = j)
    (φ : 𝒜 (n - i) →ₗ[K] K) (ψ : 𝒜 (n - j) →ₗ[K] K)
    (h : ∀ (b : 𝒜 (n - j)),
      φ ⟨b.1, by convert b.2 using 2; omega⟩ = ψ b) :
    DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) i φ =
      DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) j ψ := by
  subst hij
  congr 1
  ext b
  exact h b

lemma dualMulRight_apply {n p k : ℤ} (a : 𝒜 p) (φ : 𝒜 (n - k) →ₗ[K] K)
    (b : 𝒜 (n - (k + p))) :
    dualMulRight a φ b = φ ⟨a.1 * b.1, by
      have hp : p + (n - (k + p)) = n - k := by omega
      rw [← hp]; exact SetLike.mul_mem_graded a.2 b.2⟩ := rfl

lemma dualMulLeft_apply {n p k : ℤ} (a : 𝒜 p) (φ : 𝒜 (n - k) →ₗ[K] K)
    (b : 𝒜 (n - (p + k))) :
    dualMulLeft a φ b = ((p * k).negOnePow : K) * φ ⟨a.1 * b.1, by
      have hp : p + (n - (p + k)) = n - k := by omega
      rw [← hp]; exact SetLike.mul_mem_graded a.2 b.2⟩ := rfl

lemma dualActRight_of_of {n p k : ℤ} (φ : 𝒜 (n - k) →ₗ[K] K) (a : 𝒜 p) :
    dualActRight (DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k φ) a.1 =
      DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) (k + p) (dualMulRight a φ) := by
  classical
  dsimp [dualActRight]
  have hdec : DirectSum.decompose 𝒜 a.1 = DirectSum.of (fun m ↦ 𝒜 m) p a :=
    DirectSum.decompose_of_mem 𝒜 a.2
  rw [hdec]
  have hsubφ : (DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k φ).support ⊆ {k} := by
    intro m hm
    rw [Finset.mem_singleton]
    by_contra hmk
    rw [DFinsupp.mem_support_iff] at hm
    exact hm (DirectSum.of_eq_of_ne _ _ _ hmk)
  have hsuba : (DirectSum.of (fun m ↦ 𝒜 m) p a).support ⊆ {p} := by
    intro m hm
    rw [Finset.mem_singleton]
    by_contra hmp
    rw [DFinsupp.mem_support_iff] at hm
    exact hm (DirectSum.of_eq_of_ne _ _ _ hmp)
  rw [Finset.sum_subset hsubφ (fun m _ hm ↦ by
        have hm0 : DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) k φ m = 0 :=
          DFinsupp.notMem_support_iff.mp hm
        rw [hm0]
        refine Finset.sum_eq_zero fun p₁ _ ↦ ?_
        have hz : dualMulRight ((DirectSum.of (fun r ↦ 𝒜 r) p a) p₁)
            (0 : 𝒜 (n - m) →ₗ[K] K) = 0 := by
          ext; simp [dualMulRight]
        rw [hz, map_zero]),
      Finset.sum_singleton, DirectSum.of_eq_same,
      Finset.sum_subset hsuba (fun m _ hm ↦ by
        have hm0 : DirectSum.of (fun r ↦ 𝒜 r) p a m = 0 :=
          DFinsupp.notMem_support_iff.mp hm
        rw [hm0]
        have hz : dualMulRight (0 : 𝒜 m) φ = 0 := by
          ext x
          dsimp [dualMulRight]
          have h0 : (⟨(0 : A) * x.1, by
              have hp : m + (n - (k + m)) = n - k := by omega
              rw [← hp]; exact SetLike.mul_mem_graded (0 : 𝒜 m).2 x.2⟩ : 𝒜 (n - k)) = 0 := by
            ext; simp
          rw [h0, map_zero]
        rw [hz, map_zero]),
      Finset.sum_singleton, DirectSum.of_eq_same]

lemma dualActLeft_of_of {n p k : ℤ} (a : 𝒜 p) (φ : 𝒜 (n - k) →ₗ[K] K) :
    dualActLeft a.1 (DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k φ) =
      DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) (p + k) (dualMulLeft a φ) := by
  classical
  dsimp [dualActLeft]
  have hdec : DirectSum.decompose 𝒜 a.1 = DirectSum.of (fun m ↦ 𝒜 m) p a :=
    DirectSum.decompose_of_mem 𝒜 a.2
  rw [hdec]
  have hsubφ : (DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k φ).support ⊆ {k} := by
    intro m hm
    rw [Finset.mem_singleton]
    by_contra hmk
    rw [DFinsupp.mem_support_iff] at hm
    exact hm (DirectSum.of_eq_of_ne _ _ _ hmk)
  have hsuba : (DirectSum.of (fun m ↦ 𝒜 m) p a).support ⊆ {p} := by
    intro m hm
    rw [Finset.mem_singleton]
    by_contra hmp
    rw [DFinsupp.mem_support_iff] at hm
    exact hm (DirectSum.of_eq_of_ne _ _ _ hmp)
  rw [Finset.sum_subset hsuba (fun m _ hm ↦ by
        have hm0 : DirectSum.of (fun r ↦ 𝒜 r) p a m = 0 :=
          DFinsupp.notMem_support_iff.mp hm
        rw [hm0]
        refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
        have hz : dualMulLeft (0 : 𝒜 m)
            ((DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) k φ) k₁) = 0 := by
          ext x
          dsimp [dualMulLeft]
          have h0 : (⟨(0 : A) * x.1, by
              have hp : m + (n - (m + k₁)) = n - k₁ := by omega
              rw [← hp]; exact SetLike.mul_mem_graded (0 : 𝒜 m).2 x.2⟩ : 𝒜 (n - k₁)) = 0 := by
            ext; simp
          rw [h0, map_zero, mul_zero]
        rw [hz, map_zero]),
      Finset.sum_singleton, DirectSum.of_eq_same,
      Finset.sum_subset hsubφ (fun m _ hm ↦ by
        have hm0 : DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) k φ m = 0 :=
          DFinsupp.notMem_support_iff.mp hm
        rw [hm0]
        have hz : dualMulLeft a (0 : 𝒜 (n - m) →ₗ[K] K) = 0 := by
          ext; simp [dualMulLeft]
        rw [hz, map_zero]),
      Finset.sum_singleton, DirectSum.of_eq_same]

lemma dualActRight_zero_left {n : ℤ} (a : A) :
    dualActRight (0 : ShiftedDualComplex 𝒜 n) a = 0 := by
  classical
  simp [dualActRight]

lemma dualActLeft_zero_right {n : ℤ} (a : A) :
    dualActLeft a (0 : ShiftedDualComplex 𝒜 n) = 0 := by
  classical
  simp [dualActLeft]

lemma dualActRight_zero_right {n : ℤ} (φ : ShiftedDualComplex 𝒜 n) :
    dualActRight φ (0 : A) = 0 := by
  classical
  simp [dualActRight]

lemma dualActLeft_zero_left {n : ℤ} (φ : ShiftedDualComplex 𝒜 n) :
    dualActLeft (0 : A) φ = 0 := by
  classical
  simp [dualActLeft]

lemma dualActRight_add_left {n : ℤ} (φ₁ φ₂ : ShiftedDualComplex 𝒜 n) (a : A) :
    dualActRight (φ₁ + φ₂) a = dualActRight φ₁ a + dualActRight φ₂ a := by
  classical
  dsimp [dualActRight]
  have hsub1 : φ₁.support ⊆ φ₁.support ∪ φ₂.support := Finset.subset_union_left
  have hsub2 : φ₂.support ⊆ φ₁.support ∪ φ₂.support := Finset.subset_union_right
  have hsub12 : (φ₁ + φ₂).support ⊆ φ₁.support ∪ φ₂.support := DFinsupp.support_add
  have h0r (k p : ℤ) : dualMulRight (DirectSum.decompose 𝒜 a p) (0 : 𝒜 (n - k) →ₗ[K] K) = 0 := by
    ext; simp [dualMulRight]
  rw [Finset.sum_subset hsub12 (fun k _ hk ↦ by
        have hk0 : (φ₁ + φ₂) k = 0 := DFinsupp.notMem_support_iff.mp hk
        rw [DFinsupp.add_apply] at hk0
        simp only [hk0, h0r, map_zero, Finset.sum_const_zero]),
      Finset.sum_subset hsub1 (fun k _ hk ↦ by
        have hk0 : φ₁ k = 0 := DFinsupp.notMem_support_iff.mp hk
        simp only [hk0, h0r, map_zero, Finset.sum_const_zero]),
      Finset.sum_subset hsub2 (fun k _ hk ↦ by
        have hk0 : φ₂ k = 0 := DFinsupp.notMem_support_iff.mp hk
        simp only [hk0, h0r, map_zero, Finset.sum_const_zero]),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hlin : dualMulRight (DirectSum.decompose 𝒜 a p) (φ₁ k + φ₂ k) =
      dualMulRight (DirectSum.decompose 𝒜 a p) (φ₁ k) +
        dualMulRight (DirectSum.decompose 𝒜 a p) (φ₂ k) := by
    ext b; rfl
  rw [hlin, map_add]

lemma dualActLeft_add_right {n : ℤ} (a : A) (φ₁ φ₂ : ShiftedDualComplex 𝒜 n) :
    dualActLeft a (φ₁ + φ₂) = dualActLeft a φ₁ + dualActLeft a φ₂ := by
  classical
  dsimp [dualActLeft]
  have hsub1 : φ₁.support ⊆ φ₁.support ∪ φ₂.support := Finset.subset_union_left
  have hsub2 : φ₂.support ⊆ φ₁.support ∪ φ₂.support := Finset.subset_union_right
  have hsub12 : (φ₁ + φ₂).support ⊆ φ₁.support ∪ φ₂.support := DFinsupp.support_add
  have h0l (p k : ℤ) : dualMulLeft (DirectSum.decompose 𝒜 a p) (0 : 𝒜 (n - k) →ₗ[K] K) = 0 := by
    ext; simp [dualMulLeft]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_subset hsub12 (fun k _ hk ↦ by
        have hk0 : (φ₁ + φ₂) k = 0 := DFinsupp.notMem_support_iff.mp hk
        rw [DFinsupp.add_apply] at hk0
        rw [hk0, h0l, map_zero]),
      Finset.sum_subset hsub1 (fun k _ hk ↦ by
        have hk0 : φ₁ k = 0 := DFinsupp.notMem_support_iff.mp hk
        rw [hk0, h0l, map_zero]),
      Finset.sum_subset hsub2 (fun k _ hk ↦ by
        have hk0 : φ₂ k = 0 := DFinsupp.notMem_support_iff.mp hk
        rw [hk0, h0l, map_zero]),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlin : dualMulLeft (DirectSum.decompose 𝒜 a p) (φ₁ k + φ₂ k) =
      dualMulLeft (DirectSum.decompose 𝒜 a p) (φ₁ k) +
        dualMulLeft (DirectSum.decompose 𝒜 a p) (φ₂ k) := by
    ext b; dsimp [dualMulLeft]; simp [mul_add]
  rw [hlin, map_add]

lemma dualActRight_add_right {n : ℤ} (φ : ShiftedDualComplex 𝒜 n) (a₁ a₂ : A) :
    dualActRight φ (a₁ + a₂) = dualActRight φ a₁ + dualActRight φ a₂ := by
  classical
  dsimp [dualActRight]
  let S := (DirectSum.decompose 𝒜 a₁).support ∪ (DirectSum.decompose 𝒜 a₂).support
  have hsub1 : (DirectSum.decompose 𝒜 a₁).support ⊆ S := Finset.subset_union_left
  have hsub2 : (DirectSum.decompose 𝒜 a₂).support ⊆ S := Finset.subset_union_right
  have hsub12 : (DirectSum.decompose 𝒜 (a₁ + a₂)).support ⊆ S := by
    rw [DirectSum.decompose_add]; exact DFinsupp.support_add
  have hzero_p (k p : ℤ) : dualMulRight (0 : 𝒜 p) (φ k) = 0 := by
    ext b; dsimp [dualMulRight]
    have hz : (⟨(0 : A) * b.1, by
        have hp : p + (n - (k + p)) = n - k := by omega
        rw [← hp]; exact SetLike.mul_mem_graded (0 : 𝒜 p).2 b.2⟩ : 𝒜 (n - k)) = 0 := by
      ext; simp
    rw [hz, map_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_subset hsub12 (fun p _ hp ↦ by
        have hp0 : DirectSum.decompose 𝒜 (a₁ + a₂) p = 0 := DFinsupp.notMem_support_iff.mp hp
        rw [hp0, hzero_p, map_zero]),
      Finset.sum_subset hsub1 (fun p _ hp ↦ by
        have hp0 : DirectSum.decompose 𝒜 a₁ p = 0 := DFinsupp.notMem_support_iff.mp hp
        rw [hp0, hzero_p, map_zero]),
      Finset.sum_subset hsub2 (fun p _ hp ↦ by
        have hp0 : DirectSum.decompose 𝒜 a₂ p = 0 := DFinsupp.notMem_support_iff.mp hp
        rw [hp0, hzero_p, map_zero]),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hlin : dualMulRight (DirectSum.decompose 𝒜 (a₁ + a₂) p) (φ k) =
      dualMulRight (DirectSum.decompose 𝒜 a₁ p) (φ k) +
        dualMulRight (DirectSum.decompose 𝒜 a₂ p) (φ k) := by
    ext b
    dsimp [dualMulRight]
    have h1 : (⟨(DirectSum.decompose 𝒜 (a₁ + a₂) p).1 * b.1, by
        have hp : p + (n - (k + p)) = n - k := by omega
        rw [← hp]; exact SetLike.mul_mem_graded (DirectSum.decompose 𝒜 (a₁ + a₂) p).2 b.2⟩ :
        𝒜 (n - k)) =
        ⟨(DirectSum.decompose 𝒜 a₁ p).1 * b.1, by
          have hp : p + (n - (k + p)) = n - k := by omega
          rw [← hp]; exact SetLike.mul_mem_graded (DirectSum.decompose 𝒜 a₁ p).2 b.2⟩ +
        ⟨(DirectSum.decompose 𝒜 a₂ p).1 * b.1, by
          have hp : p + (n - (k + p)) = n - k := by omega
          rw [← hp]; exact SetLike.mul_mem_graded (DirectSum.decompose 𝒜 a₂ p).2 b.2⟩ := by
      ext; simp [DirectSum.decompose_add, add_mul]
    rw [h1, map_add]
  rw [hlin, map_add]

lemma dualActLeft_add_left {n : ℤ} (a₁ a₂ : A) (φ : ShiftedDualComplex 𝒜 n) :
    dualActLeft (a₁ + a₂) φ = dualActLeft a₁ φ + dualActLeft a₂ φ := by
  classical
  dsimp [dualActLeft]
  let S := (DirectSum.decompose 𝒜 a₁).support ∪ (DirectSum.decompose 𝒜 a₂).support
  have hsub1 : (DirectSum.decompose 𝒜 a₁).support ⊆ S := Finset.subset_union_left
  have hsub2 : (DirectSum.decompose 𝒜 a₂).support ⊆ S := Finset.subset_union_right
  have hsub12 : (DirectSum.decompose 𝒜 (a₁ + a₂)).support ⊆ S := by
    rw [DirectSum.decompose_add]; exact DFinsupp.support_add
  have hzero_p (p k : ℤ) : dualMulLeft (0 : 𝒜 p) (φ k) = 0 := by
    ext b; dsimp [dualMulLeft]
    have hz : (⟨(0 : A) * b.1, by
        have hp : p + (n - (p + k)) = n - k := by omega
        rw [← hp]; exact SetLike.mul_mem_graded (0 : 𝒜 p).2 b.2⟩ : 𝒜 (n - k)) = 0 := by
      ext; simp
    rw [hz, map_zero, mul_zero]
  rw [Finset.sum_subset hsub12 (fun p _ hp ↦ by
        have hp0 : DirectSum.decompose 𝒜 (a₁ + a₂) p = 0 := DFinsupp.notMem_support_iff.mp hp
        simp only [hp0, hzero_p, map_zero, Finset.sum_const_zero]),
      Finset.sum_subset hsub1 (fun p _ hp ↦ by
        have hp0 : DirectSum.decompose 𝒜 a₁ p = 0 := DFinsupp.notMem_support_iff.mp hp
        simp only [hp0, hzero_p, map_zero, Finset.sum_const_zero]),
      Finset.sum_subset hsub2 (fun p _ hp ↦ by
        have hp0 : DirectSum.decompose 𝒜 a₂ p = 0 := DFinsupp.notMem_support_iff.mp hp
        simp only [hp0, hzero_p, map_zero, Finset.sum_const_zero]),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlin : dualMulLeft (DirectSum.decompose 𝒜 (a₁ + a₂) p) (φ k) =
      dualMulLeft (DirectSum.decompose 𝒜 a₁ p) (φ k) +
        dualMulLeft (DirectSum.decompose 𝒜 a₂ p) (φ k) := by
    ext b
    dsimp [dualMulLeft]
    have h1 : (⟨(DirectSum.decompose 𝒜 (a₁ + a₂) p).1 * b.1, by
        have hp : p + (n - (p + k)) = n - k := by omega
        rw [← hp]; exact SetLike.mul_mem_graded (DirectSum.decompose 𝒜 (a₁ + a₂) p).2 b.2⟩ :
        𝒜 (n - k)) =
        ⟨(DirectSum.decompose 𝒜 a₁ p).1 * b.1, by
          have hp : p + (n - (p + k)) = n - k := by omega
          rw [← hp]; exact SetLike.mul_mem_graded (DirectSum.decompose 𝒜 a₁ p).2 b.2⟩ +
        ⟨(DirectSum.decompose 𝒜 a₂ p).1 * b.1, by
          have hp : p + (n - (p + k)) = n - k := by omega
          rw [← hp]; exact SetLike.mul_mem_graded (DirectSum.decompose 𝒜 a₂ p).2 b.2⟩ := by
      ext; simp [DirectSum.decompose_add, add_mul]
    rw [h1, map_add, mul_add]
  rw [hlin, map_add]

lemma dualActRight_sum_left {ι : Type*} (s : Finset ι) {n : ℤ}
    (f : ι → ShiftedDualComplex 𝒜 n) (a : A) :
    dualActRight (∑ i ∈ s, f i) a = ∑ i ∈ s, dualActRight (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dualActRight_zero_left]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, dualActRight_add_left, ih, Finset.sum_insert hi]

lemma dualActRight_sum_right {ι : Type*} (s : Finset ι) {n : ℤ}
    (φ : ShiftedDualComplex 𝒜 n) (g : ι → A) :
    dualActRight φ (∑ i ∈ s, g i) = ∑ i ∈ s, dualActRight φ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dualActRight_zero_right]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, dualActRight_add_right, ih, Finset.sum_insert hi]

lemma dualActLeft_sum_left {ι : Type*} (s : Finset ι) {n : ℤ}
    (g : ι → A) (φ : ShiftedDualComplex 𝒜 n) :
    dualActLeft (∑ i ∈ s, g i) φ = ∑ i ∈ s, dualActLeft (g i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dualActLeft_zero_left]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, dualActLeft_add_left, ih, Finset.sum_insert hi]

lemma dualActLeft_sum_right {ι : Type*} (s : Finset ι) {n : ℤ}
    (a : A) (f : ι → ShiftedDualComplex 𝒜 n) :
    dualActLeft a (∑ i ∈ s, f i) = ∑ i ∈ s, dualActLeft a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dualActLeft_zero_right]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, dualActLeft_add_right, ih, Finset.sum_insert hi]

lemma dualActRight_one {n : ℤ} (φ : ShiftedDualComplex 𝒜 n) :
    dualActRight φ (1 : A) = φ := by
  classical
  conv_lhs => arg 1; rw [← DirectSum.sum_support_of φ]
  conv_rhs => rw [← DirectSum.sum_support_of φ]
  rw [dualActRight_sum_left]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (1 : A) = (⟨1, SetLike.one_mem_graded 𝒜⟩ : 𝒜 0).1 := rfl
  rw [h1, dualActRight_of_of]
  refine directSum_of_dual_eq (by omega) _ _ fun b ↦ ?_
  simp [dualMulRight]

lemma dualActLeft_one {n : ℤ} (φ : ShiftedDualComplex 𝒜 n) :
    dualActLeft (1 : A) φ = φ := by
  classical
  conv_lhs => arg 2; rw [← DirectSum.sum_support_of φ]
  conv_rhs => rw [← DirectSum.sum_support_of φ]
  rw [dualActLeft_sum_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (1 : A) = (⟨1, SetLike.one_mem_graded 𝒜⟩ : 𝒜 0).1 := rfl
  rw [h1, dualActLeft_of_of]
  refine directSum_of_dual_eq (by omega) _ _ fun b ↦ ?_
  simp [dualMulLeft]

lemma dualActRight_assoc {n : ℤ} (φ : ShiftedDualComplex 𝒜 n) (a₁ a₂ : A) :
    dualActRight (dualActRight φ a₁) a₂ = dualActRight φ (a₁ * a₂) := by
  classical
  conv_lhs =>
    arg 1; arg 1; rw [← DirectSum.sum_support_of φ]
  conv_lhs =>
    arg 1; arg 2; rw [← DirectSum.sum_support_decompose 𝒜 a₁]
  conv_lhs =>
    arg 2; rw [← DirectSum.sum_support_decompose 𝒜 a₂]
  conv_rhs =>
    arg 1; rw [← DirectSum.sum_support_of φ]
  conv_rhs =>
    arg 2; rw [← DirectSum.sum_support_decompose 𝒜 a₁, ← DirectSum.sum_support_decompose 𝒜 a₂]
  simp only [dualActRight_sum_left, dualActRight_sum_right, Finset.sum_mul, Finset.mul_sum,
    dualActRight_of_of]
  refine Finset.sum_congr rfl fun p₂ _ ↦ Finset.sum_congr rfl fun p₁ _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : (⟨(DirectSum.decompose 𝒜 a₁ p₁).1 * (DirectSum.decompose 𝒜 a₂ p₂).1,
      SetLike.mul_mem_graded (DirectSum.decompose 𝒜 a₁ p₁).2
        (DirectSum.decompose 𝒜 a₂ p₂).2⟩ : 𝒜 (p₁ + p₂)).1 =
      (DirectSum.decompose 𝒜 a₁ p₁).1 * (DirectSum.decompose 𝒜 a₂ p₂).1 := rfl
  rw [← hmul, dualActRight_of_of]
  refine directSum_of_dual_eq (by omega) _ _ fun b ↦ ?_
  rw [dualMulRight_apply, dualMulRight_apply, dualMulRight_apply]
  exact congrArg (φ k) (by ext; exact (mul_assoc _ _ _).symm)

lemma dualActLeft_assoc [TauCeti.IsGradedCommutative 𝒜] {n : ℤ}
    (a₁ a₂ : A) (φ : ShiftedDualComplex 𝒜 n) :
    dualActLeft (a₁ * a₂) φ = dualActLeft a₁ (dualActLeft a₂ φ) := by
  classical
  conv_lhs =>
    arg 1; rw [← DirectSum.sum_support_decompose 𝒜 a₁, ← DirectSum.sum_support_decompose 𝒜 a₂]
  conv_lhs =>
    arg 2; rw [← DirectSum.sum_support_of φ]
  conv_rhs =>
    arg 1; rw [← DirectSum.sum_support_decompose 𝒜 a₁]
  conv_rhs =>
    arg 2; arg 1; rw [← DirectSum.sum_support_decompose 𝒜 a₂]
  conv_rhs =>
    arg 2; arg 2; rw [← DirectSum.sum_support_of φ]
  simp only [dualActLeft_sum_left, dualActLeft_sum_right, Finset.sum_mul, Finset.mul_sum,
    dualActLeft_of_of]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p₂ _ ↦
    Finset.sum_congr rfl fun p₁ _ ↦ ?_
  have hmul : (⟨(DirectSum.decompose 𝒜 a₁ p₁).1 * (DirectSum.decompose 𝒜 a₂ p₂).1,
      SetLike.mul_mem_graded (DirectSum.decompose 𝒜 a₁ p₁).2
        (DirectSum.decompose 𝒜 a₂ p₂).2⟩ : 𝒜 (p₁ + p₂)).1 =
      (DirectSum.decompose 𝒜 a₁ p₁).1 * (DirectSum.decompose 𝒜 a₂ p₂).1 := rfl
  rw [← hmul, dualActLeft_of_of]
  refine directSum_of_dual_eq (by omega) _ _ fun b ↦ ?_
  rw [dualMulLeft_apply, dualMulLeft_apply, dualMulLeft_apply]
  have hcomm := TauCeti.IsGradedCommutative.mul_comm_koszul
    (DirectSum.decompose 𝒜 a₂ p₂).2 (DirectSum.decompose 𝒜 a₁ p₁).2
  have hinner : (⟨(DirectSum.decompose 𝒜 a₂ p₂).1 *
      ((DirectSum.decompose 𝒜 a₁ p₁).1 * b.1), by
        have hp : p₂ + (p₁ + (n - (p₁ + (p₂ + k)))) = n - k := by omega
        rw [← hp]; exact SetLike.mul_mem_graded (DirectSum.decompose 𝒜 a₂ p₂).2
          (SetLike.mul_mem_graded (DirectSum.decompose 𝒜 a₁ p₁).2 b.2)⟩ : 𝒜 (n - k)) =
      (((p₂ * p₁).negOnePow : ℤ) • (⟨((DirectSum.decompose 𝒜 a₁ p₁).1 *
        (DirectSum.decompose 𝒜 a₂ p₂).1) * b.1, by
          have hp : p₁ + p₂ + (n - (p₁ + (p₂ + k))) = n - k := by omega
          rw [← hp]; exact SetLike.mul_mem_graded
            (SetLike.mul_mem_graded (DirectSum.decompose 𝒜 a₁ p₁).2
              (DirectSum.decompose 𝒜 a₂ p₂).2) b.2⟩ : 𝒜 (n - k))) := by
    ext
    change (DirectSum.decompose 𝒜 a₂ p₂).1 * ((DirectSum.decompose 𝒜 a₁ p₁).1 * b.1) =
      ((p₂ * p₁).negOnePow : ℤ) •
        (((DirectSum.decompose 𝒜 a₁ p₁).1 * (DirectSum.decompose 𝒜 a₂ p₂).1) * b.1)
    rw [← mul_assoc, hcomm, Units.smul_def, smul_mul_assoc]
  rw [hinner, ← Int.cast_smul_eq_zsmul K, map_smul, smul_eq_mul,
    ← mul_assoc, ← mul_assoc]
  congr 1
  have hp1 : ((p₁ + p₂) * k).negOnePow =
      (p₁ * (p₂ + k)).negOnePow * (p₂ * k).negOnePow * (p₂ * p₁).negOnePow := by
    have h2 : (p₁ + p₂) * k + (p₁ * p₂ + p₁ * p₂) =
        p₁ * (p₂ + k) + p₂ * k + p₂ * p₁ := by ring
    have hp := congrArg Int.negOnePow h2
    rw [Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_add,
      ← Int.negOnePow_add] at hp
    have hev : (p₁ * p₂ + p₁ * p₂).negOnePow = 1 :=
      Int.negOnePow_even _ ⟨p₁ * p₂, rfl⟩
    simp only [hev, mul_one, Int.negOnePow_add] at hp
    exact hp
  exact_mod_cast congrArg (fun u : ℤˣ ↦ ((u : ℤ) : K)) hp1

lemma dualAct_bimodule [TauCeti.IsGradedCommutative 𝒜] {n : ℤ}
    (a₁ : A) (φ : ShiftedDualComplex 𝒜 n) (a₂ : A) :
    dualActRight (dualActLeft a₁ φ) a₂ = dualActLeft a₁ (dualActRight φ a₂) := by
  classical
  conv_lhs =>
    arg 1; arg 1; rw [← DirectSum.sum_support_decompose 𝒜 a₁]
  conv_lhs =>
    arg 1; arg 2; rw [← DirectSum.sum_support_of φ]
  conv_lhs =>
    arg 2; rw [← DirectSum.sum_support_decompose 𝒜 a₂]
  conv_rhs =>
    arg 1; rw [← DirectSum.sum_support_decompose 𝒜 a₁]
  conv_rhs =>
    arg 2; arg 1; rw [← DirectSum.sum_support_of φ]
  conv_rhs =>
    arg 2; arg 2; rw [← DirectSum.sum_support_decompose 𝒜 a₂]
  simp only [dualActLeft_sum_left, dualActLeft_sum_right, dualActRight_sum_left,
    dualActRight_sum_right, dualActLeft_of_of, dualActRight_of_of]
  refine Finset.sum_congr rfl fun p₂ _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun p₁ _ ↦ ?_
  refine directSum_of_dual_eq (by omega) _ _ fun b ↦ ?_
  rw [dualMulRight_apply, dualMulLeft_apply, dualMulLeft_apply, dualMulRight_apply]
  have hcomm := TauCeti.IsGradedCommutative.mul_comm_koszul
    (DirectSum.decompose 𝒜 a₂ p₂).2 (DirectSum.decompose 𝒜 a₁ p₁).2
  have hinner : (⟨(DirectSum.decompose 𝒜 a₁ p₁).1 *
      ((DirectSum.decompose 𝒜 a₂ p₂).1 * b.1), by
        have hp : p₁ + (p₂ + (n - (p₁ + (k + p₂)))) = n - k := by omega
        rw [← hp]; exact SetLike.mul_mem_graded (DirectSum.decompose 𝒜 a₁ p₁).2
          (SetLike.mul_mem_graded (DirectSum.decompose 𝒜 a₂ p₂).2 b.2)⟩ : 𝒜 (n - k)) =
      (((p₂ * p₁).negOnePow : ℤ) • (⟨(DirectSum.decompose 𝒜 a₂ p₂).1 *
        ((DirectSum.decompose 𝒜 a₁ p₁).1 * b.1), by
          have hp : p₂ + (p₁ + (n - (p₁ + (k + p₂)))) = n - k := by omega
          rw [← hp]; exact SetLike.mul_mem_graded (DirectSum.decompose 𝒜 a₂ p₂).2
            (SetLike.mul_mem_graded (DirectSum.decompose 𝒜 a₁ p₁).2 b.2)⟩ : 𝒜 (n - k))) := by
    ext
    change (DirectSum.decompose 𝒜 a₁ p₁).1 * ((DirectSum.decompose 𝒜 a₂ p₂).1 * b.1) =
      ((p₂ * p₁).negOnePow : ℤ) • ((DirectSum.decompose 𝒜 a₂ p₂).1 *
        ((DirectSum.decompose 𝒜 a₁ p₁).1 * b.1))
    conv_rhs => rw [← mul_assoc, hcomm]
    rw [Units.smul_def, smul_mul_assoc, ← mul_smul, ← Units.val_mul,
      ← Int.negOnePow_add, Int.negOnePow_even _ ⟨p₂ * p₁, rfl⟩,
      Units.val_one, one_zsmul, mul_assoc]
  rw [hinner, ← Int.cast_smul_eq_zsmul K, map_smul, smul_eq_mul, ← mul_assoc]
  congr 1
  have hpow : (p₁ * k).negOnePow * (p₂ * p₁).negOnePow = (p₁ * (k + p₂)).negOnePow := by
    have heq : p₁ * k + p₂ * p₁ = p₁ * (k + p₂) := by ring
    rw [← Int.negOnePow_add, heq]
  exact_mod_cast congrArg (fun u : ℤˣ ↦ ((u : ℤ) : K)) hpow

instance instAddCommGroupPoincareDualization (n : ℤ) :
    AddCommGroup (PoincareDualization 𝒜 n) where
  add x y := ⟨x.alg + y.alg, x.dual + y.dual⟩
  add_assoc x y z := by apply PoincareDualization.ext <;> exact add_assoc _ _ _
  zero := ⟨0, 0⟩
  zero_add x := by apply PoincareDualization.ext <;> exact zero_add _
  add_zero x := by apply PoincareDualization.ext <;> exact add_zero _
  nsmul m x := ⟨m • x.alg, m • x.dual⟩
  nsmul_zero x := by apply PoincareDualization.ext <;> exact zero_nsmul _
  nsmul_succ m x := by apply PoincareDualization.ext <;> exact succ_nsmul _ _
  neg x := ⟨-x.alg, -x.dual⟩
  sub x y := ⟨x.alg - y.alg, x.dual - y.dual⟩
  sub_eq_add_neg x y := by apply PoincareDualization.ext <;> exact sub_eq_add_neg _ _
  zsmul m x := ⟨m • x.alg, m • x.dual⟩
  zsmul_zero' x := by apply PoincareDualization.ext <;> exact zero_zsmul _
  zsmul_succ' m x := by apply PoincareDualization.ext <;> exact SubNegMonoid.zsmul_succ' m _
  zsmul_neg' m x := by apply PoincareDualization.ext <;> exact SubNegMonoid.zsmul_neg' m _
  neg_add_cancel x := by apply PoincareDualization.ext <;> exact neg_add_cancel _
  add_comm x y := by apply PoincareDualization.ext <;> exact add_comm _ _

instance instModulePoincareDualization (n : ℤ) :
    Module K (PoincareDualization 𝒜 n) where
  smul c x := ⟨c • x.alg, c • x.dual⟩
  one_smul x := by apply PoincareDualization.ext <;> exact one_smul _ _
  mul_smul c₁ c₂ x := by apply PoincareDualization.ext <;> exact mul_smul _ _ _
  smul_zero c := by apply PoincareDualization.ext <;> exact smul_zero _
  smul_add c x y := by apply PoincareDualization.ext <;> exact smul_add _ _ _
  add_smul c₁ c₂ x := by apply PoincareDualization.ext <;> exact add_smul _ _ _
  zero_smul x := by apply PoincareDualization.ext <;> exact zero_smul _ _

noncomputable instance instRingPoincareDualization [TauCeti.IsGradedCommutative 𝒜] (n : ℤ) :
    Ring (PoincareDualization 𝒜 n) where
  mul x y := ⟨x.alg * y.alg, dualActLeft x.alg y.dual + dualActRight x.dual y.alg⟩
  left_distrib x y z := by
    apply PoincareDualization.ext
    · exact left_distrib _ _ _
    · change dualActLeft x.alg (y.dual + z.dual) + dualActRight x.dual (y.alg + z.alg) =
        (dualActLeft x.alg y.dual + dualActRight x.dual y.alg) +
          (dualActLeft x.alg z.dual + dualActRight x.dual z.alg)
      rw [dualActLeft_add_right, dualActRight_add_right]
      abel
  right_distrib x y z := by
    apply PoincareDualization.ext
    · exact right_distrib _ _ _
    · change dualActLeft (x.alg + y.alg) z.dual + dualActRight (x.dual + y.dual) z.alg =
        (dualActLeft x.alg z.dual + dualActRight x.dual z.alg) +
          (dualActLeft y.alg z.dual + dualActRight y.dual z.alg)
      rw [dualActLeft_add_left, dualActRight_add_left]
      abel
  zero_mul x := by
    apply PoincareDualization.ext
    · exact zero_mul _
    · change dualActLeft 0 x.dual + dualActRight 0 x.alg = 0
      rw [dualActLeft_zero_left, dualActRight_zero_left, add_zero]
  mul_zero x := by
    apply PoincareDualization.ext
    · exact mul_zero _
    · change dualActLeft x.alg 0 + dualActRight x.dual 0 = 0
      rw [dualActLeft_zero_right, dualActRight_zero_right, add_zero]
  one := ⟨1, 0⟩
  one_mul x := by
    apply PoincareDualization.ext
    · exact one_mul _
    · change dualActLeft 1 x.dual + dualActRight 0 x.alg = x.dual
      rw [dualActLeft_one, dualActRight_zero_left, add_zero]
  mul_one x := by
    apply PoincareDualization.ext
    · exact mul_one _
    · change dualActLeft x.alg 0 + dualActRight x.dual 1 = x.dual
      rw [dualActLeft_zero_right, dualActRight_one, zero_add]
  mul_assoc x y z := by
    apply PoincareDualization.ext
    · exact mul_assoc _ _ _
    · change dualActLeft (x.alg * y.alg) z.dual +
          dualActRight (dualActLeft x.alg y.dual + dualActRight x.dual y.alg) z.alg =
        dualActLeft x.alg (dualActLeft y.alg z.dual + dualActRight y.dual z.alg) +
          dualActRight x.dual (y.alg * z.alg)
      rw [dualActLeft_assoc, dualActRight_add_left, dualAct_bimodule, dualActRight_assoc,
        dualActLeft_add_right]
      abel

private lemma dfinsupp_finset_sum_apply {ι κ : Type*} {M : κ → Type*}
    [∀ k, AddCommMonoid (M k)] (s : Finset ι) (f : ι → Π₀ k, M k) (k : κ) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, DFinsupp.add_apply, ih]

noncomputable instance instAlgebraPoincareDualization [TauCeti.IsGradedCommutative 𝒜] (n : ℤ) :
    Algebra K (PoincareDualization 𝒜 n) where
  smul c x := ⟨c • x.alg, c • x.dual⟩
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap K A c, 0⟩
      map_one' := by
        apply PoincareDualization.ext
        · exact map_one _
        · rfl
      map_mul' := fun c₁ c₂ ↦ by
        apply PoincareDualization.ext
        · exact map_mul _ c₁ c₂
        · change (0 : ShiftedDualComplex 𝒜 n) =
            dualActLeft (algebraMap K A c₁) 0 + dualActRight 0 (algebraMap K A c₂)
          rw [dualActLeft_zero_right, dualActRight_zero_left, add_zero]
      map_zero' := by
        apply PoincareDualization.ext
        · exact map_zero _
        · rfl
      map_add' := fun c₁ c₂ ↦ by
        apply PoincareDualization.ext
        · exact map_add _ c₁ c₂
        · change (0 : ShiftedDualComplex 𝒜 n) = (0 : ShiftedDualComplex 𝒜 n) + 0
          rw [add_zero] }
  commutes' c x := by
    apply PoincareDualization.ext
    · exact Algebra.commutes c x.alg
    · have hc : algebraMap K A c =
          (⟨algebraMap K A c, SetLike.algebraMap_mem_graded 𝒜 c⟩ : 𝒜 0).1 := rfl
      change dualActLeft (algebraMap K A c) x.dual + dualActRight 0 x.alg =
        dualActLeft x.alg 0 + dualActRight x.dual (algebraMap K A c)
      rw [dualActRight_zero_left, dualActLeft_zero_right, add_zero, zero_add]
      classical
      conv_lhs => arg 2; rw [← DirectSum.sum_support_of x.dual]
      conv_rhs => arg 1; rw [← DirectSum.sum_support_of x.dual]
      rw [dualActLeft_sum_right, dualActRight_sum_left]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hc, dualActLeft_of_of, dualActRight_of_of]
      refine directSum_of_dual_eq (by omega) _ _ fun b ↦ ?_
      dsimp [dualMulLeft, dualMulRight]
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_mul]
  smul_def' c x := by
    apply PoincareDualization.ext
    · exact Algebra.smul_def c x.alg
    · have hc : algebraMap K A c =
          (⟨algebraMap K A c, SetLike.algebraMap_mem_graded 𝒜 c⟩ : 𝒜 0).1 := rfl
      change c • x.dual = dualActLeft (algebraMap K A c) x.dual + dualActRight 0 x.alg
      rw [dualActRight_zero_left, add_zero]
      classical
      conv_lhs => rw [← DirectSum.sum_support_of x.dual]
      conv_rhs => arg 2; rw [← DirectSum.sum_support_of x.dual]
      rw [Finset.smul_sum, dualActLeft_sum_right]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hc, dualActLeft_of_of, ← DirectSum.of_smul]
      refine directSum_of_dual_eq (by omega) _ _ fun b ↦ ?_
      dsimp [dualMulLeft]
      have hb : (⟨algebraMap K A c * b.1, by
          convert SetLike.mul_mem_graded (SetLike.algebraMap_mem_graded 𝒜 c) b.2 using 2
          omega⟩ :
          𝒜 (n - k)) = c • ⟨b.1, by convert b.2 using 2; omega⟩ := by
        ext; exact (Algebra.smul_def c b.1).symm
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_mul, ← smul_eq_mul,
        ← map_smul]
      exact congrArg (x.dual k) hb.symm

variable (𝒜) in
/-- The `ℤ`-grading on `PoincareDualization 𝒜 n`: degree `k` consists of pairs `(a, φ)` with
`a ∈ 𝒜 k` and `φ` supported in degree `k`. -/
def poincareDualizationGrading (n k : ℤ) :
    Submodule K (PoincareDualization 𝒜 n) where
  carrier := { x | x.alg ∈ 𝒜 k ∧ ∀ m ≠ k, x.dual m = 0 }
  zero_mem' := ⟨zero_mem _, fun _ _ ↦ rfl⟩
  add_mem' {x y} hx hy := ⟨add_mem hx.1 hy.1, fun m hm ↦ by
    change (x.dual + y.dual) m = 0
    rw [DFinsupp.add_apply, hx.2 m hm, hy.2 m hm, add_zero]⟩
  smul_mem' c {x} hx := ⟨Submodule.smul_mem _ c hx.1, fun m hm ↦ by
    change (c • x.dual) m = 0
    rw [DFinsupp.smul_apply, hx.2 m hm, smul_zero]⟩

/-- Projection onto the `k`-th homogeneous component of `PoincareDualization 𝒜 n`. -/
noncomputable def poincareDualizationPiece (n k : ℤ) :
    PoincareDualization 𝒜 n →ₗ[K] poincareDualizationGrading 𝒜 n k where
  toFun x :=
    ⟨⟨(DirectSum.decompose 𝒜 x.alg k).1,
        DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k (x.dual k)⟩,
      ⟨(DirectSum.decompose 𝒜 x.alg k).2,
        fun m hm ↦ DirectSum.of_eq_of_ne _ _ _ hm⟩⟩
  map_add' x y := by
    apply Subtype.ext
    apply PoincareDualization.ext
    · change (DirectSum.decompose 𝒜 (x.alg + y.alg) k).1 =
        (DirectSum.decompose 𝒜 x.alg k).1 + (DirectSum.decompose 𝒜 y.alg k).1
      rw [DirectSum.decompose_add, DFinsupp.add_apply]
      rfl
    · change DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k ((x.dual + y.dual) k) =
        DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k (x.dual k) +
          DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k (y.dual k)
      rw [DFinsupp.add_apply, map_add]
  map_smul' c x := by
    apply Subtype.ext
    apply PoincareDualization.ext
    · change (DirectSum.decompose 𝒜 (c • x.alg) k).1 = c • (DirectSum.decompose 𝒜 x.alg k).1
      rw [DirectSum.decompose_smul, DFinsupp.smul_apply, SetLike.val_smul]
    · change DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k ((c • x.dual) k) =
        c • DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k (x.dual k)
      rw [DFinsupp.smul_apply, DirectSum.of_smul]

/-- Decomposition map for `PoincareDualization 𝒜 n` into its `ℤ`-graded pieces. -/
noncomputable def poincareDualizationDecompose (n : ℤ) :
    PoincareDualization 𝒜 n →ₗ[K] ⨁ k : ℤ, poincareDualizationGrading 𝒜 n k where
  toFun x := by
    classical
    exact ∑ k ∈ (DirectSum.decompose 𝒜 x.alg).support ∪ x.dual.support,
      DirectSum.of (fun m ↦ poincareDualizationGrading 𝒜 n m) k (poincareDualizationPiece n k x)
  map_add' x y := by
    classical
    let S := ((DirectSum.decompose 𝒜 x.alg).support ∪ x.dual.support) ∪
      ((DirectSum.decompose 𝒜 y.alg).support ∪ y.dual.support)
    have hsub1 : (DirectSum.decompose 𝒜 x.alg).support ∪ x.dual.support ⊆ S :=
      Finset.subset_union_left
    have hsub2 : (DirectSum.decompose 𝒜 y.alg).support ∪ y.dual.support ⊆ S :=
      Finset.subset_union_right
    have hsub12 : (DirectSum.decompose 𝒜 (x + y).alg).support ∪ (x + y).dual.support ⊆ S := by
      intro k hk
      rcases Finset.mem_union.mp hk with hk1 | hk2
      · have hk1' : k ∈ (DirectSum.decompose 𝒜 x.alg).support ∪
            (DirectSum.decompose 𝒜 y.alg).support := by
          have hadd : (x + y).alg = x.alg + y.alg := rfl
          rw [hadd, DirectSum.decompose_add] at hk1
          exact DFinsupp.support_add hk1
        rcases Finset.mem_union.mp hk1' with h | h
        · exact hsub1 (Finset.mem_union_left _ h)
        · exact hsub2 (Finset.mem_union_left _ h)
      · have hk2' : k ∈ x.dual.support ∪ y.dual.support := by
          have hadd : (x + y).dual = x.dual + y.dual := rfl
          rw [hadd] at hk2
          exact DFinsupp.support_add hk2
        rcases Finset.mem_union.mp hk2' with h | h
        · exact hsub1 (Finset.mem_union_right _ h)
        · exact hsub2 (Finset.mem_union_right _ h)
    have hzero (z : PoincareDualization 𝒜 n) (k : ℤ)
        (hk : k ∉ (DirectSum.decompose 𝒜 z.alg).support ∪ z.dual.support) :
        poincareDualizationPiece n k z = 0 := by
      rw [Finset.mem_union, not_or, DFinsupp.notMem_support_iff, DFinsupp.notMem_support_iff] at hk
      apply Subtype.ext
      apply PoincareDualization.ext
      · change (DirectSum.decompose 𝒜 z.alg k).1 = 0
        simp [hk.1]
      · change DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k (z.dual k) = 0
        simp [hk.2]
    rw [Finset.sum_subset hsub12 (fun k _ hk ↦ by simp [hzero (x + y) k hk]),
      Finset.sum_subset hsub1 (fun k _ hk ↦ by simp [hzero x k hk]),
      Finset.sum_subset hsub2 (fun k _ hk ↦ by simp [hzero y k hk]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_add, map_add]
  map_smul' c x := by
    classical
    have hsub : (DirectSum.decompose 𝒜 (c • x).alg).support ∪ (c • x).dual.support ⊆
        (DirectSum.decompose 𝒜 x.alg).support ∪ x.dual.support := by
      intro k hk
      rcases Finset.mem_union.mp hk with hk1 | hk2
      · have hsm : (c • x).alg = c • x.alg := rfl
        rw [hsm, DirectSum.decompose_smul] at hk1
        exact Finset.mem_union_left _ (DFinsupp.support_smul _ _ hk1)
      · have hsm : (c • x).dual = c • x.dual := rfl
        rw [hsm] at hk2
        exact Finset.mem_union_right _ (DFinsupp.support_smul _ _ hk2)
    have hzero (k : ℤ)
        (hk : k ∉ (DirectSum.decompose 𝒜 (c • x).alg).support ∪ (c • x).dual.support) :
        poincareDualizationPiece n k (c • x) = 0 := by
      rw [Finset.mem_union, not_or, DFinsupp.notMem_support_iff, DFinsupp.notMem_support_iff] at hk
      apply Subtype.ext
      apply PoincareDualization.ext
      · change (DirectSum.decompose 𝒜 (c • x).alg k).1 = 0; simp [hk.1]
      · change DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k ((c • x).dual k) = 0; simp [hk.2]
    rw [Finset.sum_subset hsub (fun k _ hk ↦ by simp [hzero k hk]), RingHom.id_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, DirectSum.of_smul]

noncomputable instance instGradedAlgebraPoincareDualization [TauCeti.IsGradedCommutative 𝒜]
    (n : ℤ) : GradedAlgebra (poincareDualizationGrading 𝒜 n) where
  one_mem := ⟨SetLike.one_mem_graded 𝒜, fun _ _ ↦ rfl⟩
  mul_mem {i j} x y hx hy := by
    refine ⟨SetLike.mul_mem_graded hx.1 hy.1, fun m hm ↦ ?_⟩
    classical
    change (dualActLeft x.alg y.dual + dualActRight x.dual y.alg) m = 0
    rw [DFinsupp.add_apply]
    have hleft : dualActLeft x.alg y.dual m = 0 := by
      dsimp [dualActLeft]
      rw [dfinsupp_finset_sum_apply]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [dfinsupp_finset_sum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hpi : p = i
      · subst hpi
        by_cases hkj : k = j
        · subst hkj
          exact DirectSum.of_eq_of_ne _ _ _ hm
        · have hyk : y.dual k = 0 := hy.2 k hkj
          have h0 : dualMulLeft (DirectSum.decompose 𝒜 x.alg p) (0 : 𝒜 (n - k) →ₗ[K] K) = 0 := by
            ext; simp [dualMulLeft]
          simp [hyk, h0]
      · have hxp : DirectSum.decompose 𝒜 x.alg p = 0 :=
          Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 hx.1 (Ne.symm hpi))
        have h0 : dualMulLeft (0 : 𝒜 p) (y.dual k) = 0 := by
          ext b; dsimp [dualMulLeft]
          have hz : (⟨(0 : A) * b.1, by
              have hdeg : p + (n - (p + k)) = n - k := by omega
              rw [← hdeg]; exact SetLike.mul_mem_graded (0 : 𝒜 p).2 b.2⟩ : 𝒜 (n - k)) = 0 := by
            ext; simp
          rw [hz, map_zero, mul_zero]
        simp [hxp, h0]
    have hright : dualActRight x.dual y.alg m = 0 := by
      dsimp [dualActRight]
      rw [dfinsupp_finset_sum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [dfinsupp_finset_sum_apply]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases hki : k = i
      · subst hki
        by_cases hpj : p = j
        · subst hpj
          exact DirectSum.of_eq_of_ne _ _ _ hm
        · have hyp : DirectSum.decompose 𝒜 y.alg p = 0 :=
            Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 hy.1 (Ne.symm hpj))
          have h0 : dualMulRight (0 : 𝒜 p) (x.dual k) = 0 := by
            ext b; dsimp [dualMulRight]
            have hz : (⟨(0 : A) * b.1, by
                have hdeg : p + (n - (k + p)) = n - k := by omega
                rw [← hdeg]; exact SetLike.mul_mem_graded (0 : 𝒜 p).2 b.2⟩ : 𝒜 (n - k)) = 0 := by
              ext; simp
            rw [hz, map_zero]
          simp [hyp, h0]
      · have hxk : x.dual k = 0 := hx.2 k hki
        have h0 : dualMulRight (DirectSum.decompose 𝒜 y.alg p) (0 : 𝒜 (n - k) →ₗ[K] K) = 0 := by
          ext; simp [dualMulRight]
        simp [hxk, h0]
    rw [hleft, hright, add_zero]
  decompose' := poincareDualizationDecompose n
  left_inv x := by
    classical
    dsimp [poincareDualizationDecompose]
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    have hsum_alg (S : Finset ℤ) :
        (∑ k ∈ S, (poincareDualizationPiece n k x).1).alg =
          ∑ k ∈ S, (DirectSum.decompose 𝒜 x.alg k).1 := by
      induction S using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg (_ + ·) ih
    have hsum_dual (S : Finset ℤ) :
        (∑ k ∈ S, (poincareDualizationPiece n k x).1).dual =
          ∑ k ∈ S, DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k (x.dual k) := by
      induction S using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg (_ + ·) ih
    apply PoincareDualization.ext
    · rw [hsum_alg,
        ← Finset.sum_subset Finset.subset_union_left (fun k _ hk ↦ by
          rw [DFinsupp.notMem_support_iff] at hk; simp [hk]),
        DirectSum.sum_support_decompose 𝒜 x.alg]
    · rw [hsum_dual,
        ← Finset.sum_subset Finset.subset_union_right (fun k _ hk ↦ by
          rw [DFinsupp.notMem_support_iff] at hk; simp [hk]),
        DirectSum.sum_support_of x.dual]
  right_inv d := by
    classical
    refine DirectSum.induction_on d (map_zero _) (fun k y ↦ ?_) (fun d₁ d₂ ih₁ ih₂ ↦ by
      rw [map_add, map_add, ih₁, ih₂])
    dsimp [poincareDualizationDecompose]
    set y₀ : PoincareDualization 𝒜 n :=
      (DirectSum.coeAddMonoidHom (poincareDualizationGrading 𝒜 n)) (DirectSum.of _ k y)
    have hy₀ : y₀ = y.1 := by
      simp [y₀]
    have hsub : (DirectSum.decompose 𝒜 y₀.alg).support ∪ y₀.dual.support ⊆ {k} := by
      intro m hm
      rw [Finset.mem_singleton]
      by_contra hmk
      rw [hy₀] at hm
      rcases Finset.mem_union.mp hm with hm1 | hm2
      · rw [DFinsupp.mem_support_iff] at hm1
        exact hm1 (Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 y.2.1 (Ne.symm hmk)))
      · rw [DFinsupp.mem_support_iff] at hm2
        exact hm2 (y.2.2 m hmk)
    rw [Finset.sum_subset hsub (fun m _ hm ↦ by
          rw [Finset.mem_union, not_or, DFinsupp.notMem_support_iff,
            DFinsupp.notMem_support_iff] at hm
          have hpiece : poincareDualizationPiece n m y₀ = 0 := by
            apply Subtype.ext
            apply PoincareDualization.ext
            · change (DirectSum.decompose 𝒜 y₀.alg m).1 = 0
              simp [hm.1]
            · change DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) m (y₀.dual m) = 0
              simp [hm.2]
          simp [hpiece]),
      Finset.sum_singleton, hy₀]
    congr 1
    apply Subtype.ext
    apply PoincareDualization.ext
    · change (DirectSum.decompose 𝒜 y.1.alg k).1 = y.1.alg
      exact DirectSum.decompose_of_mem_same 𝒜 y.2.1
    · refine DFinsupp.ext fun m ↦ ?_
      by_cases hmk : m = k
      · subst hmk
        change DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) m (y.1.dual m) m = y.1.dual m
        exact DirectSum.of_eq_same _ _
      · change DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) k (y.1.dual k) m = y.1.dual m
        rw [DirectSum.of_eq_of_ne _ _ _ hmk, y.2.2 m hmk]

instance instIsGradedCommutativePoincareDualization [TauCeti.IsGradedCommutative 𝒜] (n : ℤ) :
    TauCeti.IsGradedCommutative
      (poincareDualizationGrading 𝒜 n :
        ℤ → Submodule K (PoincareDualization 𝒜 n)) where
  mul_comm_koszul {i j x y} hx hy := by
    apply PoincareDualization.ext
    · exact TauCeti.IsGradedCommutative.mul_comm_koszul hx.1 hy.1
    · have hxdual : x.dual = DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) i (x.dual i) := by
        refine DFinsupp.ext fun m ↦ ?_
        by_cases hmi : m = i
        · subst hmi; simp
        · rw [hx.2 m hmi, DirectSum.of_eq_of_ne _ _ _ hmi]
      have hydual : y.dual = DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) j (y.dual j) := by
        refine DFinsupp.ext fun m ↦ ?_
        by_cases hmj : m = j
        · subst hmj; simp
        · rw [hy.2 m hmj, DirectSum.of_eq_of_ne _ _ _ hmj]
      let xa : 𝒜 i := ⟨x.alg, hx.1⟩
      let ya : 𝒜 j := ⟨y.alg, hy.1⟩
      change dualActLeft xa.1 y.dual + dualActRight x.dual ya.1 =
        ((i * j).negOnePow : ℤ) • (dualActLeft ya.1 x.dual + dualActRight y.dual xa.1)
      rw [hxdual, hydual,
        dualActLeft_of_of xa,
        dualActRight_of_of _ ya,
        dualActLeft_of_of ya,
        dualActRight_of_of _ xa,
        smul_add, add_comm (((i * j).negOnePow : ℤ) • _)]
      congr 1
      · rw [← DirectSum.of_smul]
        refine directSum_of_dual_eq (add_comm i j) _ _ fun b ↦ ?_
        rw [dualMulLeft_apply, LinearMap.smul_apply, dualMulRight_apply,
          ← Int.cast_smul_eq_zsmul K, smul_eq_mul]
      · rw [← DirectSum.of_smul]
        refine directSum_of_dual_eq (add_comm i j) _ _ fun b ↦ ?_
        rw [dualMulRight_apply, LinearMap.smul_apply, dualMulLeft_apply]
        have hpow : ((i * j).negOnePow : K) * ((j * i).negOnePow : K) = 1 := by
          have heq : (i * j).negOnePow * (j * i).negOnePow = 1 := by
            rw [← Int.negOnePow_add]
            exact Int.negOnePow_even _ ⟨i * j, by ring⟩
          exact_mod_cast congrArg (fun u : ℤˣ ↦ ((u : ℤ) : K)) heq
        rw [← Int.cast_smul_eq_zsmul K, smul_eq_mul, ← mul_assoc, hpow, one_mul]

/-- Differential `(d_D φ)(b) = (-1)^{k - 1} φ(dA b)` on the `k`-th piece of the shifted dual
complex (`arXiv:2304.10296`, Section 3.3). -/
def dualDiffHom {dA : A →ₗ[K] A} (hA : TauCeti.IsDGAlgebra 𝒜 dA) (n k : ℤ)
    (φ : 𝒜 (n - k) →ₗ[K] K) : 𝒜 (n - (k + 1)) →ₗ[K] K where
  toFun b := (((k - 1).negOnePow : K)) * φ ⟨dA b.1, by
    have hdeg := hA.map_mem b.2
    have hidx : n - (k + 1) + 1 = n - k := by omega
    rwa [hidx] at hdeg⟩
  map_add' b₁ b₂ := by
    have h : (⟨dA (b₁ + b₂).1, by
        have hdeg := hA.map_mem (b₁ + b₂).2
        have hidx : n - (k + 1) + 1 = n - k := by omega
        rwa [hidx] at hdeg⟩ : 𝒜 (n - k)) =
        ⟨dA b₁.1, by
          have hdeg := hA.map_mem b₁.2
          have hidx : n - (k + 1) + 1 = n - k := by omega
          rwa [hidx] at hdeg⟩ +
        ⟨dA b₂.1, by
          have hdeg := hA.map_mem b₂.2
          have hidx : n - (k + 1) + 1 = n - k := by omega
          rwa [hidx] at hdeg⟩ := by
      ext; exact map_add dA b₁.1 b₂.1
    rw [h, map_add, mul_add]
  map_smul' c b := by
    have h : (⟨dA (c • b).1, by
        have hdeg := hA.map_mem (c • b).2
        have hidx : n - (k + 1) + 1 = n - k := by omega
        rwa [hidx] at hdeg⟩ : 𝒜 (n - k)) =
        c • ⟨dA b.1, by
          have hdeg := hA.map_mem b.2
          have hidx : n - (k + 1) + 1 = n - k := by omega
          rwa [hidx] at hdeg⟩ := by
      ext; exact map_smul dA c b.1
    rw [h, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

lemma dualDiffHom_apply {dA : A →ₗ[K] A} (hA : TauCeti.IsDGAlgebra 𝒜 dA) (n k : ℤ)
    (φ : 𝒜 (n - k) →ₗ[K] K) (b : 𝒜 (n - (k + 1))) :
    dualDiffHom hA n k φ b = (((k - 1).negOnePow : K)) * φ ⟨dA b.1, by
      have hdeg := hA.map_mem b.2
      have hidx : n - (k + 1) + 1 = n - k := by omega
      rwa [hidx] at hdeg⟩ := rfl

/-- Linear map `dualDiffHom hA n k` as a `K`-linear map. -/
def dualDiffLinear {dA : A →ₗ[K] A} (hA : TauCeti.IsDGAlgebra 𝒜 dA) (n k : ℤ) :
    (𝒜 (n - k) →ₗ[K] K) →ₗ[K] (𝒜 (n - (k + 1)) →ₗ[K] K) where
  toFun := dualDiffHom hA n k
  map_add' φ₁ φ₂ := by ext b; dsimp [dualDiffHom]; simp [mul_add]
  map_smul' c φ := by ext b; dsimp [dualDiffHom]; simp [mul_left_comm]

/-- The differential on the shifted dual complex `ShiftedDualComplex 𝒜 n`. -/
noncomputable def shiftedDualDiff {dA : A →ₗ[K] A} (hA : TauCeti.IsDGAlgebra 𝒜 dA) (n : ℤ) :
    ShiftedDualComplex 𝒜 n →ₗ[K] ShiftedDualComplex 𝒜 n :=
  DirectSum.toModule (M := fun m ↦ 𝒜 (n - m) →ₗ[K] K) K ℤ (ShiftedDualComplex 𝒜 n) fun k ↦
    (DirectSum.lof K ℤ (fun m ↦ 𝒜 (n - m) →ₗ[K] K) (k + 1)).comp (dualDiffLinear hA n k)

lemma shiftedDualDiff_of {dA : A →ₗ[K] A} (hA : TauCeti.IsDGAlgebra 𝒜 dA) (n k : ℤ)
    (φ : 𝒜 (n - k) →ₗ[K] K) :
    shiftedDualDiff hA n (DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k φ) =
      DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) (k + 1) (dualDiffHom hA n k φ) := by
  dsimp [shiftedDualDiff]
  rw [← DirectSum.lof_eq_of (R := K)]
  exact DirectSum.toModule_lof (M := fun m ↦ 𝒜 (n - m) →ₗ[K] K)
    (N := ShiftedDualComplex 𝒜 n) K k φ

/-- The differential `d(a, φ) = (dA a, d_D φ)` on `PoincareDualization 𝒜 n`. -/
noncomputable def poincareDualizationDiff {dA : A →ₗ[K] A} (hA : TauCeti.IsDGAlgebra 𝒜 dA)
    (n : ℤ) : PoincareDualization 𝒜 n →ₗ[K] PoincareDualization 𝒜 n where
  toFun x := ⟨dA x.alg, shiftedDualDiff hA n x.dual⟩
  map_add' x y := by apply PoincareDualization.ext <;> exact map_add _ _ _
  map_smul' c x := by apply PoincareDualization.ext <;> exact map_smul _ _ _

lemma poincareDualizationDiff_apply {dA : A →ₗ[K] A} (hA : TauCeti.IsDGAlgebra 𝒜 dA)
    (n : ℤ) (x : PoincareDualization 𝒜 n) :
    poincareDualizationDiff hA n x = ⟨dA x.alg, shiftedDualDiff hA n x.dual⟩ := rfl

lemma shiftedDualDiff_dualActRight_of {dA : A →ₗ[K] A} (hA : TauCeti.IsDGAlgebra 𝒜 dA)
    (n k p : ℤ) (φ : 𝒜 (n - k) →ₗ[K] K) (a : 𝒜 p) :
    shiftedDualDiff hA n
        (dualActRight (DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k φ) a.1) =
      dualActRight (shiftedDualDiff hA n (DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k φ)) a.1 +
        (k.negOnePow : K) •
          dualActRight (DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) k φ) (dA a.1) := by
  have hda : dA a.1 = (⟨dA a.1, hA.map_mem a.2⟩ : 𝒜 (p + 1)).1 := rfl
  rw [dualActRight_of_of, shiftedDualDiff_of, shiftedDualDiff_of, dualActRight_of_of]
  conv_rhs =>
    arg 2
    arg 2
    rw [hda, dualActRight_of_of]
  rw [← DirectSum.of_smul]
  have hof_apply (r₁ r₂ : ℤ) (hr : r₁ = r₂) (ψ : 𝒜 (n - r₁) →ₗ[K] K) (b : 𝒜 (n - r₂)) :
      DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) r₁ ψ r₂ b = ψ ⟨b.1, hr ▸ b.2⟩ := by
    subst hr; simp
  refine DFinsupp.ext fun m ↦ ?_
  rw [DFinsupp.add_apply]
  by_cases hm : m = k + 1 + p
  · subst hm
    ext b
    rw [LinearMap.add_apply,
      hof_apply (k + p + 1) (k + 1 + p) (by omega),
      DirectSum.of_eq_same,
      hof_apply (k + (p + 1)) (k + 1 + p) (by omega)]
    dsimp [dualDiffHom, dualMulRight]
    have hleib : (⟨a.1 * dA b.1, by
        have hb' : b.1 ∈ 𝒜 (n - (k + p + 1)) := by
          have hidx : n - (k + 1 + p) = n - (k + p + 1) := by omega
          exact hidx ▸ b.2
        have hp : p + (n - (k + p + 1) + 1) = n - k := by omega
        rw [← hp]; exact SetLike.mul_mem_graded a.2 (hA.map_mem hb')⟩ : 𝒜 (n - k)) =
        ((p.negOnePow : ℤ) • (⟨dA (a.1 * b.1), by
          have hp : p + (n - (k + 1 + p)) + 1 = n - k := by omega
          rw [← hp]; exact hA.map_mem (SetLike.mul_mem_graded a.2 b.2)⟩ : 𝒜 (n - k))) -
        ((p.negOnePow : ℤ) • (⟨dA a.1 * b.1, by
          have hp : p + 1 + (n - (k + 1 + p)) = n - k := by omega
          rw [← hp]; exact SetLike.mul_mem_graded (hA.map_mem a.2) b.2⟩ : 𝒜 (n - k))) := by
      ext
      change a.1 * dA b.1 =
        (p.negOnePow : ℤ) • dA (a.1 * b.1) - (p.negOnePow : ℤ) • (dA a.1 * b.1)
      rw [hA.leibniz a.2, zsmul_add, Units.smul_def, ← mul_smul, ← Units.val_mul,
        ← Int.negOnePow_add, Int.negOnePow_even _ ⟨p, rfl⟩,
        Units.val_one, one_zsmul, add_sub_cancel_left]
    rw [hleib, map_sub, ← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_sub, ← mul_assoc, ← mul_assoc]
    have hp1 : (((k + p - 1).negOnePow : ℤ) : K) * ((p.negOnePow : ℤ) : K) =
        (((k - 1).negOnePow : ℤ) : K) := by
      have heq : (k + p - 1).negOnePow * p.negOnePow = (k - 1).negOnePow := by
        have hidx : k + p - 1 + p = (k - 1) + (p + p) := by omega
        have hp := congrArg Int.negOnePow hidx
        rw [Int.negOnePow_add, Int.negOnePow_add,
          Int.negOnePow_even _ ⟨p, rfl⟩, mul_one] at hp
        exact hp
      exact_mod_cast congrArg (fun u : ℤˣ ↦ ((u : ℤ) : K)) heq
    have hp2 : -(((k - 1).negOnePow : ℤ) : K) = ((k.negOnePow : ℤ) : K) := by
      have heq : -(k - 1).negOnePow = k.negOnePow := by
        have hidx : (k - 1) + 1 = k := by omega
        have h1 : (1 : ℤ).negOnePow = -1 := by decide
        conv_rhs => rw [← hidx, Int.negOnePow_add, h1, mul_neg_one]
      exact_mod_cast congrArg (fun u : ℤˣ ↦ ((u : ℤ) : K)) heq
    rw [hp1, sub_eq_add_neg, neg_mul_eq_neg_mul, hp2]
  · have hm1 : m ≠ k + p + 1 := by omega
    have hm2 : m ≠ k + (p + 1) := by omega
    rw [DirectSum.of_eq_of_ne _ _ _ hm1, DirectSum.of_eq_of_ne _ _ _ hm,
      DirectSum.of_eq_of_ne _ _ _ hm2, add_zero]

/-- `PoincareDualization 𝒜 n` with `poincareDualizationDiff hA n` is a differential graded
`K`-algebra (`arXiv:2304.10296`, Section 3.3). -/
theorem isDGAlgebra_poincareDualization {dA : A →ₗ[K] A}
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) [TauCeti.IsGradedCommutative 𝒜] (n : ℤ) :
    TauCeti.IsDGAlgebra (poincareDualizationGrading 𝒜 n) (poincareDualizationDiff hA n) where
  map_mem {k x} hx := by
    refine ⟨hA.map_mem hx.1, fun m hm ↦ ?_⟩
    have hxdual : x.dual = DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) k (x.dual k) := by
      refine DFinsupp.ext fun r ↦ ?_
      by_cases hrk : r = k
      · subst hrk; simp
      · rw [hx.2 r hrk, DirectSum.of_eq_of_ne _ _ _ hrk]
    change shiftedDualDiff hA n x.dual m = 0
    rw [hxdual, shiftedDualDiff_of, DirectSum.of_eq_of_ne _ _ _ hm]
  leibniz {i x} hx y := by
    have hright :
        shiftedDualDiff hA n (dualActRight x.dual y.alg) =
          dualActRight (shiftedDualDiff hA n x.dual) y.alg +
            (i.negOnePow : K) • dualActRight x.dual (dA y.alg) := by
      have hxdual : x.dual = DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) i (x.dual i) := by
        refine DFinsupp.ext fun r ↦ ?_
        by_cases hri : r = i
        · subst hri; simp
        · rw [hx.2 r hri, DirectSum.of_eq_of_ne _ _ _ hri]
      rw [hxdual]
      classical
      conv_lhs => arg 2; arg 2; rw [← DirectSum.sum_support_decompose 𝒜 y.alg]
      conv_rhs => arg 1; arg 2; rw [← DirectSum.sum_support_decompose 𝒜 y.alg]
      conv_rhs => arg 2; arg 2; arg 2; rw [← DirectSum.sum_support_decompose 𝒜 y.alg]
      simp only [dualActRight_sum_right, map_sum, Finset.smul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact shiftedDualDiff_dualActRight_of hA n i p (x.dual i) (DirectSum.decompose 𝒜 y.alg p)
    have hleft_of (j : ℤ) (ψ : 𝒜 (n - j) →ₗ[K] K) :
        shiftedDualDiff hA n
            (dualActLeft x.alg (DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) j ψ)) =
          dualActLeft (dA x.alg) (DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) j ψ) +
            (i.negOnePow : K) •
              dualActLeft x.alg
                (shiftedDualDiff hA n (DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) j ψ)) := by
      let x₀ : PoincareDualization 𝒜 n := ⟨x.alg, 0⟩
      let y₀ : PoincareDualization 𝒜 n := ⟨0, DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) j ψ⟩
      have hx₀ : x₀ ∈ poincareDualizationGrading 𝒜 n i := ⟨hx.1, fun _ _ ↦ rfl⟩
      have hy₀ : y₀ ∈ poincareDualizationGrading 𝒜 n j :=
        ⟨zero_mem _, fun m hm ↦ DirectSum.of_eq_of_ne _ _ _ hm⟩
      have hcomm1 : x₀ * y₀ = ((i * j).negOnePow : ℤ) • (y₀ * x₀) :=
        TauCeti.IsGradedCommutative.mul_comm_koszul hx₀ hy₀
      have hdy₀_mem : poincareDualizationDiff hA n y₀ ∈
          poincareDualizationGrading 𝒜 n (j + 1) := by
        refine ⟨by change dA (0 : A) ∈ 𝒜 (j + 1); rw [map_zero]; exact zero_mem _, fun m hm ↦ ?_⟩
        change shiftedDualDiff hA n (DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) j ψ) m = 0
        rw [shiftedDualDiff_of, DirectSum.of_eq_of_ne _ _ _ hm]
      have hdx₀_mem : poincareDualizationDiff hA n x₀ ∈
          poincareDualizationGrading 𝒜 n (i + 1) :=
        ⟨hA.map_mem hx.1, fun _ _ ↦ by change shiftedDualDiff hA n 0 _ = 0; rw [map_zero]; rfl⟩
      have hcomm2 : poincareDualizationDiff hA n y₀ * x₀ =
          (((j + 1) * i).negOnePow : ℤ) • (x₀ * poincareDualizationDiff hA n y₀) :=
        TauCeti.IsGradedCommutative.mul_comm_koszul hdy₀_mem hx₀
      have hcomm3 : y₀ * poincareDualizationDiff hA n x₀ =
          ((j * (i + 1)).negOnePow : ℤ) • (poincareDualizationDiff hA n x₀ * y₀) :=
        TauCeti.IsGradedCommutative.mul_comm_koszul hy₀ hdx₀_mem
      have hdy₀x₀ : poincareDualizationDiff hA n (y₀ * x₀) =
          poincareDualizationDiff hA n y₀ * x₀ +
            j.negOnePow • (y₀ * poincareDualizationDiff hA n x₀) := by
        apply PoincareDualization.ext
        · change dA ((0 : A) * x.alg) =
            dA (0 : A) * x.alg + j.negOnePow • ((0 : A) * dA x.alg)
          simp
        · change shiftedDualDiff hA n
              (dualActLeft (0 : A) 0 +
                dualActRight (DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) j ψ) x.alg) =
            (dualActLeft (dA (0 : A)) 0 +
              dualActRight
                (shiftedDualDiff hA n (DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) j ψ)) x.alg) +
              j.negOnePow •
                (dualActLeft (0 : A) 0 +
                  dualActRight (DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) j ψ) (dA x.alg))
          rw [map_zero, dualActLeft_zero_left, zero_add, zero_add, zero_add, Units.smul_def,
            ← Int.cast_smul_eq_zsmul K]
          exact shiftedDualDiff_dualActRight_of hA n j i ψ ⟨x.alg, hx.1⟩
      have hd_both := congrArg (poincareDualizationDiff hA n) hcomm1
      rw [map_zsmul, hdy₀x₀, hcomm2, hcomm3, zsmul_add, Units.smul_def, ← mul_smul, ← mul_smul,
        ← mul_smul] at hd_both
      have hs1 : ((i * j).negOnePow : ℤ) * (((j + 1) * i).negOnePow : ℤ) =
          (i.negOnePow : ℤ) := by
        have heq : i * j + (j + 1) * i = i + (i * j + i * j) := by ring
        have hpow : (i * j).negOnePow * ((j + 1) * i).negOnePow = i.negOnePow := by
          rw [← Int.negOnePow_add, heq, Int.negOnePow_add,
            Int.negOnePow_even _ ⟨i * j, rfl⟩, mul_one]
        exact congrArg Units.val hpow
      have hs2 : ((i * j).negOnePow : ℤ) * (j.negOnePow : ℤ) *
          ((j * (i + 1)).negOnePow : ℤ) = 1 := by
        have heq : i * j + j + j * (i + 1) = (i * j + j) + (i * j + j) := by ring
        have hpow : (i * j).negOnePow * j.negOnePow * (j * (i + 1)).negOnePow = 1 := by
          rw [← Int.negOnePow_add, ← Int.negOnePow_add, heq]
          exact Int.negOnePow_even _ ⟨i * j + j, rfl⟩
        exact congrArg Units.val hpow
      rw [hs1, hs2, one_zsmul, add_comm] at hd_both
      have hdual := congrArg PoincareDualization.dual hd_both
      dsimp [x₀, y₀, poincareDualizationDiff] at hdual
      change shiftedDualDiff hA n
          (dualActLeft x.alg (DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) j ψ) +
            dualActRight 0 (0 : A)) =
        (dualActLeft (dA x.alg) (DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) j ψ) +
          dualActRight (shiftedDualDiff hA n 0) (0 : A)) +
        (i.negOnePow : ℤ) •
          (dualActLeft x.alg
              (shiftedDualDiff hA n (DirectSum.of (fun r ↦ 𝒜 (n - r) →ₗ[K] K) j ψ)) +
            dualActRight 0 (dA 0)) at hdual
      rw [map_zero, dualActRight_zero_left, add_zero, dualActRight_zero_left, add_zero,
        add_zero, ← Int.cast_smul_eq_zsmul K] at hdual
      exact hdual
    have hleft :
        shiftedDualDiff hA n (dualActLeft x.alg y.dual) =
          dualActLeft (dA x.alg) y.dual +
            (i.negOnePow : K) • dualActLeft x.alg (shiftedDualDiff hA n y.dual) := by
      classical
      conv_lhs => arg 2; arg 2; rw [← DirectSum.sum_support_of y.dual]
      conv_rhs => arg 1; arg 2; rw [← DirectSum.sum_support_of y.dual]
      conv_rhs => arg 2; arg 2; arg 2; rw [← DirectSum.sum_support_of y.dual]
      simp only [dualActLeft_sum_right, map_sum, Finset.smul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ hleft_of j (y.dual j)
    apply PoincareDualization.ext
    · exact hA.leibniz hx.1 y.alg
    · change shiftedDualDiff hA n (dualActLeft x.alg y.dual + dualActRight x.dual y.alg) =
        (dualActLeft (dA x.alg) y.dual + dualActRight (shiftedDualDiff hA n x.dual) y.alg) +
          i.negOnePow • (dualActLeft x.alg (shiftedDualDiff hA n y.dual) +
            dualActRight x.dual (dA y.alg))
      rw [map_add, hleft, hright, Units.smul_def, ← Int.cast_smul_eq_zsmul K, smul_add]
      abel
  sq_zero x := by
    apply PoincareDualization.ext
    · exact hA.sq_zero x.alg
    · change shiftedDualDiff hA n (shiftedDualDiff hA n x.dual) = 0
      classical
      conv_lhs => arg 2; arg 2; rw [← DirectSum.sum_support_of x.dual]
      rw [map_sum, map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [shiftedDualDiff_of, shiftedDualDiff_of,
        ← map_zero (DirectSum.of (fun m ↦ 𝒜 (n - m) →ₗ[K] K) (k + 1 + 1))]
      congr 1
      ext b
      rw [dualDiffHom_apply, dualDiffHom_apply]
      have hd2 : (⟨dA (dA b.1), by
          have h1 := hA.map_mem b.2
          have h2 := hA.map_mem h1
          have hidx : n - (k + 1 + 1) + 1 + 1 = n - k := by omega
          rwa [hidx] at h2⟩ : 𝒜 (n - k)) = 0 := by
        ext; exact hA.sq_zero b.1
      rw [hd2, map_zero, mul_zero, mul_zero, LinearMap.zero_apply]

/-- `PoincareDualization 𝒜 n` is a graded-commutative DG `K`-algebra. -/
theorem isCommDGAlgebra_poincareDualization {dA : A →ₗ[K] A}
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) [TauCeti.IsGradedCommutative 𝒜] (n : ℤ) :
    TauCeti.IsCommDGAlgebra (poincareDualizationGrading 𝒜 n) (poincareDualizationDiff hA n) :=
  ⟨isDGAlgebra_poincareDualization hA n, instIsGradedCommutativePoincareDualization n⟩

end ShiftedDual

end Papers.arxiv_2304_10296
