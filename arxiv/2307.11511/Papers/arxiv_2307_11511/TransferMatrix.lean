module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger Frahm, Sascha Gehrmann, Rafael I.
   Nepomechie, Ana L. Retore, "The $D^{(2)}_{3}$ spin chain and its finite-size spectrum",
   arXiv:2307.11511 (v1), https://arxiv.org/abs/2307.11511v1, DOI:
   https://doi.org/10.1007/JHEP11(2023)095. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11511.RMatrixDefs
public import Papers.arxiv_2307_11511.RMatrixProps
public import Papers.arxiv_2307_11511.RMatrixYBE
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Transfer Matrix and Symmetries of the $D^{(2)}_3$ Spin Chain

This module constructs the twisted transfer matrix `transferMat γ φ₁ φ₂ L u` of the closed
homogeneous $D^{(2)}_3$ spin chain of length `L` on the quantum Hilbert space `Fin L → Fin 6`,
bridged to `TauCeti.QuantumSpin` and `Matrix.partialTraceLeft`. It proves the RTT / transfer-matrix
commutativity, $U(1)$ symmetry, crossing symmetry, $i\pi$-periodicity, $Z_2$ symmetry, $W(0)$
symmetry, CPT symmetry, large-$u$ asymptotics, vacuum eigenvalue formula, and regularity relation to
the one-site translation operator `shiftOp`.

## Main declarations

* `siteOp`, `tensorPow`, `auxSiteOp`, `monodromy`, `transferMat`: local and global operators on the
  length-`L` spin chain.
* `h1Chain`, `h2Chain`, `swapSiteOp`, `parityOp`: global $U(1)$ generators, site swaps, and parity
  reflection.
* `transferMat_commute_h1`, `transferMat_commute_h2`: $U(1)$ symmetries.
* `transferMat_crossing`, `transferMat_periodicity`, `transferMat_z2`, `transferMat_w_symm`,
  `transferMat_w_symm_neg`, `transferMat_cpt`: discrete and crossing symmetries.

## Source correspondence

* `Paper.tex` (`arXiv:2307.11511v1`, Section 2.2, Section 2.4,
  Appendix A.1–A.3, and Appendix B).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_11511

open Complex Matrix
open scoped Kronecker Topology BigOperators

/-! ### Local site operators and global tensor powers -/

/-- Embedding of a single-site operator `M` on `Fin 6` at site `i : Fin L` into the spin chain
operator algebra `Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ`. -/
def siteOp (L : ℕ) (i : Fin L) (M : Matrix (Fin 6) (Fin 6) ℂ) :
    Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ :=
  Matrix.of fun σ τ ↦ if (∀ j : Fin L, j ≠ i → σ j = τ j) then M (σ i) (τ i) else 0

theorem siteOp_def (L : ℕ) (i : Fin L) (M : Matrix (Fin 6) (Fin 6) ℂ) :
    siteOp L i M = Matrix.of fun σ τ ↦
      if (∀ j : Fin L, j ≠ i → σ j = τ j) then M (σ i) (τ i) else 0 := by rfl

@[simp]
theorem siteOp_apply (L : ℕ) (i : Fin L) (M : Matrix (Fin 6) (Fin 6) ℂ) (σ τ : Fin L → Fin 6) :
    siteOp L i M σ τ = if (∀ j : Fin L, j ≠ i → σ j = τ j) then M (σ i) (τ i) else 0 := by rfl

/-- Explicit identification of `siteOp L i M` with `TauCeti.QuantumSpin.inclusion` on `{i}`. -/
theorem siteOp_eq_inclusion (L : ℕ) (i : Fin L) (M : Matrix (Fin 6) (Fin 6) ℂ) :
    siteOp L i M =
      Matrix.reindex
        (Equiv.piCongrLeft' (fun _ ↦ Fin 6)
          (Equiv.subtypeUnivEquiv (fun x : Fin L ↦ Finset.mem_univ x)))
        (Equiv.piCongrLeft' (fun _ ↦ Fin 6)
          (Equiv.subtypeUnivEquiv (fun x : Fin L ↦ Finset.mem_univ x)))
        (TauCeti.QuantumSpin.inclusion (Finset.subset_univ ({i} : Finset (Fin L)))
          (Matrix.reindex
            (Equiv.funUnique {x : Fin L // x ∈ ({i} : Finset (Fin L))} (Fin 6)).symm
            (Equiv.funUnique {x : Fin L // x ∈ ({i} : Finset (Fin L))} (Fin 6)).symm M)) := by
  ext σ τ
  simp only [siteOp_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.piCongrLeft'_symm_apply, TauCeti.QuantumSpin.inclusion_apply, Finset.restrict₂_def,
    Equiv.symm_symm, Equiv.funUnique_apply]
  have hiff : (∀ j : Fin L, j ≠ i → σ j = τ j) ↔
      ∀ k : {x : Fin L // x ∈ (Finset.univ : Finset (Fin L))},
        (k : Fin L) ∉ ({i} : Finset (Fin L)) →
          σ ((Equiv.subtypeUnivEquiv (fun x : Fin L ↦ Finset.mem_univ x)) k) =
            τ ((Equiv.subtypeUnivEquiv (fun x : Fin L ↦ Finset.mem_univ x)) k) := by
    simp only [Finset.mem_singleton, Subtype.forall, Finset.mem_univ, forall_true_left,
      Equiv.subtypeUnivEquiv_apply]
  refine if_congr hiff ?_ rfl
  congr 2

theorem commute_siteOp_of_ne {L : ℕ} {i j : Fin L} (hij : i ≠ j)
    (M N : Matrix (Fin 6) (Fin 6) ℂ) :
    Commute (siteOp L i M) (siteOp L j N) := by
  rw [siteOp_eq_inclusion, siteOp_eq_inclusion]
  have hcomm := TauCeti.QuantumSpin.commute_inclusion_inclusion
    (Finset.subset_univ ({i} : Finset (Fin L)))
    (Finset.subset_univ ({j} : Finset (Fin L)))
    (Finset.disjoint_singleton.mpr hij)
    (Matrix.reindex
      (Equiv.funUnique {x : Fin L // x ∈ ({i} : Finset (Fin L))} (Fin 6)).symm
      (Equiv.funUnique {x : Fin L // x ∈ ({i} : Finset (Fin L))} (Fin 6)).symm M)
    (Matrix.reindex
      (Equiv.funUnique {x : Fin L // x ∈ ({j} : Finset (Fin L))} (Fin 6)).symm
      (Equiv.funUnique {x : Fin L // x ∈ ({j} : Finset (Fin L))} (Fin 6)).symm N)
  simp only [Commute, SemiconjBy, Matrix.reindex_apply] at hcomm ⊢
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hcomm]

@[simp]
theorem siteOp_one (L : ℕ) (i : Fin L) :
    siteOp L i (1 : Matrix (Fin 6) (Fin 6) ℂ) = 1 := by
  rw [siteOp_eq_inclusion]
  simp only [Matrix.reindex_apply, Matrix.submatrix_one_equiv, map_one]

@[simp]
theorem siteOp_zero (L : ℕ) (i : Fin L) :
    siteOp L i (0 : Matrix (Fin 6) (Fin 6) ℂ) = 0 := by
  ext σ τ; simp

@[simp]
theorem siteOp_add (L : ℕ) (i : Fin L) (M N : Matrix (Fin 6) (Fin 6) ℂ) :
    siteOp L i (M + N) = siteOp L i M + siteOp L i N := by
  ext σ τ; simp only [siteOp_apply, Matrix.add_apply]; split_ifs <;> simp

@[simp]
theorem siteOp_neg (L : ℕ) (i : Fin L) (M : Matrix (Fin 6) (Fin 6) ℂ) :
    siteOp L i (-M) = -siteOp L i M := by
  ext σ τ; simp only [siteOp_apply, Matrix.neg_apply]; split_ifs <;> simp

@[simp]
theorem siteOp_smul (L : ℕ) (i : Fin L) (c : ℂ) (M : Matrix (Fin 6) (Fin 6) ℂ) :
    siteOp L i (c • M) = c • siteOp L i M := by
  ext σ τ; simp only [siteOp_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

@[simp]
theorem siteOp_mul (L : ℕ) (i : Fin L) (M N : Matrix (Fin 6) (Fin 6) ℂ) :
    siteOp L i (M * N) = siteOp L i M * siteOp L i N := by
  rw [siteOp_eq_inclusion, siteOp_eq_inclusion, siteOp_eq_inclusion]
  simp only [Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv, ← map_mul, Matrix.submatrix_mul_equiv]

@[simp]
theorem siteOp_transpose (L : ℕ) (i : Fin L) (M : Matrix (Fin 6) (Fin 6) ℂ) :
    (siteOp L i M)ᵀ = siteOp L i Mᵀ := by
  ext σ τ; simp only [Matrix.transpose_apply, siteOp_apply]
  refine if_congr (forall₂_congr fun j _ ↦ eq_comm) rfl rfl

/-- Global tensor power `M^{\otimes L}` on the length-`L` spin chain. -/
def tensorPow (L : ℕ) (M : Matrix (Fin 6) (Fin 6) ℂ) :
    Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ :=
  Matrix.of fun σ τ ↦ ∏ i : Fin L, M (σ i) (τ i)

theorem tensorPow_def (L : ℕ) (M : Matrix (Fin 6) (Fin 6) ℂ) :
    tensorPow L M = Matrix.of fun σ τ ↦ ∏ i : Fin L, M (σ i) (τ i) := by rfl

@[simp]
theorem tensorPow_apply (L : ℕ) (M : Matrix (Fin 6) (Fin 6) ℂ) (σ τ : Fin L → Fin 6) :
    tensorPow L M σ τ = ∏ i : Fin L, M (σ i) (τ i) := by rfl

@[simp]
theorem tensorPow_one (L : ℕ) :
    tensorPow L (1 : Matrix (Fin 6) (Fin 6) ℂ) = 1 := by
  ext σ τ
  simp only [tensorPow_apply, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem tensorPow_mul (L : ℕ) (M N : Matrix (Fin 6) (Fin 6) ℂ) :
    tensorPow L (M * N) = tensorPow L M * tensorPow L N := by
  ext σ τ
  simp only [tensorPow_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

@[simp]
theorem tensorPow_transpose (L : ℕ) (M : Matrix (Fin 6) (Fin 6) ℂ) :
    (tensorPow L M)ᵀ = tensorPow L Mᵀ := by
  ext σ τ; simp

/-! ### Auxiliary-site operators, monodromy matrix, and transfer matrix -/

/-- Two-body operator `R_{0, i}` acting on the auxiliary space `Fin 6` and spin-chain site
`i : Fin L`. -/
def auxSiteOp (L : ℕ) (i : Fin L) (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ :=
  Matrix.of fun p q ↦
    if (∀ j : Fin L, j ≠ i → p.2 j = q.2 j) then R (p.1, p.2 i) (q.1, q.2 i) else 0

theorem auxSiteOp_def (L : ℕ) (i : Fin L) (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    auxSiteOp L i R = Matrix.of fun p q ↦
      if (∀ j : Fin L, j ≠ i → p.2 j = q.2 j) then R (p.1, p.2 i) (q.1, q.2 i) else 0 := by rfl

@[simp]
theorem auxSiteOp_apply (L : ℕ) (i : Fin L) (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ)
    (a : Fin 6) (σ : Fin L → Fin 6) (c : Fin 6) (τ : Fin L → Fin 6) :
    auxSiteOp L i R (a, σ) (c, τ) =
      if (∀ j : Fin L, j ≠ i → σ j = τ j) then R (a, σ i) (c, τ i) else 0 := by rfl

@[simp]
theorem auxSiteOp_one (L : ℕ) (i : Fin L) :
    auxSiteOp L i (1 : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) = 1 := by
  ext ⟨a, σ⟩ ⟨c, τ⟩
  simp only [auxSiteOp_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : ∀ j : Fin L, j ≠ i → σ j = τ j
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn]
    by_cases ha : a = c <;> by_cases hs : σ i = τ i
    · have hst : σ = τ := funext fun j ↦ if hj : j = i then hj ▸ hs else h1 j hj
      simp [ha, hst]
    · have hne : σ ≠ τ := fun h ↦ hs (congrFun h i)
      simp [ha, hs, hne]
    · simp [ha]
    · simp [ha]
  · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h1]
    have hst : σ ≠ τ := fun h ↦ h1 fun j _ ↦ congrFun h j
    simp [hst]

@[simp]
theorem auxSiteOp_smul (L : ℕ) (i : Fin L) (c : ℂ)
    (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    auxSiteOp L i (c • R) = c • auxSiteOp L i R := by
  ext ⟨a, σ⟩ ⟨b, τ⟩; simp only [auxSiteOp_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

@[simp]
theorem auxSiteOp_transpose (L : ℕ) (i : Fin L)
    (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    (auxSiteOp L i R)ᵀ = auxSiteOp L i Rᵀ := by
  ext ⟨a, σ⟩ ⟨c, τ⟩; simp only [Matrix.transpose_apply, auxSiteOp_apply]
  refine if_congr (forall₂_congr fun j _ ↦ eq_comm) rfl rfl

@[simp]
theorem auxSiteOp_partialTranspose1 (L : ℕ) (i : Fin L)
    (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    partialTranspose1 (auxSiteOp L i R) = auxSiteOp L i (partialTranspose1 R) := by
  ext ⟨a, σ⟩ ⟨c, τ⟩; simp [partialTranspose1_apply]

private theorem kronecker_one_mul_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (Y : Matrix (m × n) (m × n) ℂ) (a : m) (σ : n) (c : m) (τ : n) :
    ((A ⊗ₖ (1 : Matrix n n ℂ)) * Y) (a, σ) (c, τ) = ∑ b : m, A a b * Y (b, σ) (c, τ) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single σ (fun η _ hη ↦ by simp [hη.symm]) (by simp)]; simp

private theorem mul_kronecker_one_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (Y : Matrix (m × n) (m × n) ℂ) (B : Matrix m m ℂ) (a : m) (σ : n) (c : m) (τ : n) :
    (Y * (B ⊗ₖ (1 : Matrix n n ℂ))) (a, σ) (c, τ) = ∑ b : m, Y (a, σ) (b, τ) * B b c := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single τ (fun η _ hη ↦ by simp [hη]) (by simp)]; simp

private def splitAuxEquiv (L : ℕ) (i : Fin L) :
    Fin 6 × (Fin L → Fin 6) ≃ (Fin 6 × Fin 6) × ({j : Fin L // j ≠ i} → Fin 6) where
  toFun p := ((p.1, p.2 i), fun j ↦ p.2 j.1)
  invFun q := (q.1.1, fun j ↦ if h : j = i then q.1.2 else q.2 ⟨j, h⟩)
  left_inv p := Prod.ext rfl (funext fun j ↦ by by_cases h : j = i <;> simp [h])
  right_inv q := Prod.ext (Prod.ext rfl (by simp)) (funext fun ⟨j, hj⟩ ↦ by simp [hj])

private def restPow (L : ℕ) (i : Fin L) (M : Matrix (Fin 6) (Fin 6) ℂ) :
    Matrix ({j : Fin L // j ≠ i} → Fin 6) ({j : Fin L // j ≠ i} → Fin 6) ℂ :=
  Matrix.of fun σ τ ↦ ∏ j : {j : Fin L // j ≠ i}, M (σ j) (τ j)

private theorem restPow_one (L : ℕ) (i : Fin L) :
    restPow L i (1 : Matrix (Fin 6) (Fin 6) ℂ) = 1 := by
  ext σ τ; simp only [restPow, Matrix.of_apply, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private theorem restPow_mul (L : ℕ) (i : Fin L) (M N : Matrix (Fin 6) (Fin 6) ℂ) :
    restPow L i (M * N) = restPow L i M * restPow L i N := by
  ext σ τ
  simp only [restPow, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

private theorem reindex_mul {α β R : Type*} [Fintype α] [Fintype β]
    [NonAssocSemiring R] (e : α ≃ β) (X Y : Matrix α α R) :
    Matrix.reindex e e (X * Y) = Matrix.reindex e e X * Matrix.reindex e e Y := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

private theorem reindex_auxSiteOp (L : ℕ) (i : Fin L)
    (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    Matrix.reindex (splitAuxEquiv L i) (splitAuxEquiv L i) (auxSiteOp L i R) =
      R ⊗ₖ (1 : Matrix ({j : Fin L // j ≠ i} → Fin 6) ({j : Fin L // j ≠ i} → Fin 6) ℂ) := by
  ext ⟨⟨a, b⟩, σ⟩ ⟨⟨c, d⟩, τ⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, splitAuxEquiv, Equiv.coe_fn_symm_mk,
    auxSiteOp_apply, ↓reduceDIte, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h
    have hp : ∀ j : Fin L, j ≠ i →
        (if h' : j = i then b else σ ⟨j, h'⟩) = (if h' : j = i then d else σ ⟨j, h'⟩) :=
      fun j hj ↦ by simp only [hj, ↓reduceDIte]
    simp only [↓reduceIte, mul_one]
    exact ite_eq_left_iff.mpr fun hn ↦ absurd hp hn
  · have hn : ¬ (∀ j : Fin L, (hj : j ≠ i) →
        (if h' : j = i then b else σ ⟨j, h'⟩) = (if h' : j = i then d else τ ⟨j, h'⟩)) :=
      fun H ↦ h (funext fun ⟨j, hj⟩ ↦ by simpa [hj] using H j hj)
    simp [h, hn]

private theorem reindex_kronecker_tensorPow (L : ℕ) (i : Fin L)
    (A M : Matrix (Fin 6) (Fin 6) ℂ) :
    Matrix.reindex (splitAuxEquiv L i) (splitAuxEquiv L i) (A ⊗ₖ tensorPow L M) =
      (A ⊗ₖ M) ⊗ₖ restPow L i M := by
  ext ⟨⟨a, b⟩, σ⟩ ⟨⟨c, d⟩, τ⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, splitAuxEquiv, Equiv.coe_fn_symm_mk,
    Matrix.kroneckerMap_apply, tensorPow_apply, restPow, Matrix.of_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_assoc]
  simp only [↓reduceDIte]
  congr 2
  refine Finset.prod_bij (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using congrArg Subtype.val h)
    (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
    (fun j hj ↦ by simp [Finset.ne_of_mem_erase hj])

private theorem auxSiteOp_conj_kronecker (L : ℕ) (i : Fin L)
    {A B M N : Matrix (Fin 6) (Fin 6) ℂ} (hMN : M * N = 1)
    (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    (A ⊗ₖ tensorPow L M) * auxSiteOp L i R * (B ⊗ₖ tensorPow L N) =
      auxSiteOp L i ((A ⊗ₖ M) * R * (B ⊗ₖ N)) := by
  apply (Matrix.reindex (splitAuxEquiv L i) (splitAuxEquiv L i)).injective
  simp only [reindex_mul, reindex_auxSiteOp, reindex_kronecker_tensorPow]
  rw [← Matrix.mul_kronecker_mul, mul_one, ← Matrix.mul_kronecker_mul, ← restPow_mul, hMN,
    restPow_one]

private theorem auxSiteOp_one_kronecker (L : ℕ) (i : Fin L) (X : Matrix (Fin 6) (Fin 6) ℂ) :
    auxSiteOp L i ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ X) =
      (1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ siteOp L i X := by
  ext ⟨a, σ⟩ ⟨c, τ⟩
  simp only [auxSiteOp_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, siteOp_apply]
  split_ifs <;> simp

/-- Conjugating a single-site operator `siteOp L i A` by `tensorPow L M` and `tensorPow L N`
with `M * N = 1` reduces to single-site conjugation `siteOp L i (M * A * N)`. -/
theorem tensorPow_conj_siteOp (L : ℕ) (i : Fin L) {M N : Matrix (Fin 6) (Fin 6) ℂ}
    (hMN : M * N = 1) (A : Matrix (Fin 6) (Fin 6) ℂ) :
    tensorPow L M * siteOp L i A * tensorPow L N = siteOp L i (M * A * N) := by
  have hconj := auxSiteOp_conj_kronecker L i (A := 1) (B := 1) hMN
    ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ A)
  rw [auxSiteOp_one_kronecker, ← Matrix.mul_kronecker_mul, one_mul, ← Matrix.mul_kronecker_mul,
    one_mul, ← Matrix.mul_kronecker_mul, one_mul, ← Matrix.mul_kronecker_mul, one_mul,
    auxSiteOp_one_kronecker] at hconj
  have htr := congrArg Matrix.partialTraceLeft hconj
  simp only [Matrix.partialTraceLeft_kronecker, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat] at htr
  exact smul_right_injective (Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ) (by norm_num) htr

/-- Monodromy matrix `T₀(u) = R_{0,L-1}(u) ⋯ R_{0,0}(u)` on `Fin 6 × (Fin L → Fin 6)`. -/
noncomputable def monodromy (γ : ℂ) (L : ℕ) (u : ℂ) :
    Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ :=
  (List.ofFn (fun k : Fin L ↦ auxSiteOp L (Fin.rev k) (rMat γ u))).foldl (· * ·) 1

theorem monodromy_def (γ : ℂ) (L : ℕ) (u : ℂ) :
    monodromy γ L u =
      (List.ofFn (fun k : Fin L ↦ auxSiteOp L (Fin.rev k) (rMat γ u))).foldl (· * ·) 1 := by
  rfl

/-- Twisted transfer matrix `t(u) = tr₀ (K₀ T₀(u))` of the closed $D^{(2)}_3$ spin chain. -/
noncomputable def transferMat (γ φ₁ φ₂ : ℂ) (L : ℕ) (u : ℂ) :
    Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ :=
  Matrix.partialTraceLeft
    ((kMat φ₁ φ₂ ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) * monodromy γ L u)

theorem transferMat_def (γ φ₁ φ₂ : ℂ) (L : ℕ) (u : ℂ) :
    transferMat γ φ₁ φ₂ L u =
      Matrix.partialTraceLeft
        ((kMat φ₁ φ₂ ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) * monodromy γ L u) := by
  rfl

@[simp]
theorem transferMat_apply (γ φ₁ φ₂ : ℂ) (L : ℕ) (u : ℂ) (σ τ : Fin L → Fin 6) :
    transferMat γ φ₁ φ₂ L u σ τ =
      ∑ a : Fin 6, kMat φ₁ φ₂ a a * monodromy γ L u (a, σ) (a, τ) := by
  simp only [transferMat, Matrix.partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, kMat_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a (fun b _ hb ↦ Finset.sum_eq_zero fun ρ _ ↦ by simp [hb.symm])
      (by simp),
    Finset.sum_eq_single σ (fun ρ _ hρ ↦ by simp [hρ.symm]) (by simp)]
  simp

/-- Global first $U(1)$ charge generator `h₁^{(L)} = ∑ i, (h₁)_i`. -/
def h1Chain (L : ℕ) : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ :=
  ∑ i : Fin L, siteOp L i h1Mat

/-- Global second $U(1)$ charge generator `h₂^{(L)} = ∑ i, (h₂)_i`. -/
def h2Chain (L : ℕ) : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ :=
  ∑ i : Fin L, siteOp L i h2Mat

theorem h1Chain_def (L : ℕ) : h1Chain L = ∑ i : Fin L, siteOp L i h1Mat := by rfl

theorem h2Chain_def (L : ℕ) : h2Chain L = ∑ i : Fin L, siteOp L i h2Mat := by rfl

private theorem sum_siteOp_diagonal (L : ℕ) (w : Fin 6 → ℂ) {M : Matrix (Fin 6) (Fin 6) ℂ}
    (hM : M = Matrix.diagonal w) :
    ∑ i : Fin L, siteOp L i M = Matrix.diagonal fun σ ↦ ∑ i : Fin L, w (σ i) := by
  ext σ τ
  simp only [Matrix.sum_apply, siteOp_apply, hM, Matrix.diagonal_apply]
  by_cases h : σ = τ
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    by_cases hji : j = i
    · subst hji; simp [hj]
    · by_cases hc : ∀ k : Fin L, k ≠ i → σ k = τ k
      · exact absurd (hc j hji) hj
      · simp [hc]

theorem h1Chain_eq_diagonal (L : ℕ) :
    h1Chain L = Matrix.diagonal fun σ ↦ ∑ i : Fin L, h1Weight (σ i) :=
  sum_siteOp_diagonal L h1Weight h1Mat_def

theorem h2Chain_eq_diagonal (L : ℕ) :
    h2Chain L = Matrix.diagonal fun σ ↦ ∑ i : Fin L, h2Weight (σ i) :=
  sum_siteOp_diagonal L h2Weight h2Mat_def

@[simp]
theorem h1Chain_apply (L : ℕ) (σ τ : Fin L → Fin 6) :
    h1Chain L σ τ = if σ = τ then ∑ i : Fin L, h1Weight (σ i) else 0 := by
  rw [h1Chain_eq_diagonal, Matrix.diagonal_apply]

@[simp]
theorem h2Chain_apply (L : ℕ) (σ τ : Fin L → Fin 6) :
    h2Chain L σ τ = if σ = τ then ∑ i : Fin L, h2Weight (σ i) else 0 := by
  rw [h2Chain_eq_diagonal, Matrix.diagonal_apply]

/-! ### Site swap and parity operators -/

/-- Two-site permutation operator `P_{i, j}` swapping spin sites `i` and `j`. -/
def swapSiteOp (L : ℕ) (i j : Fin L) : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ :=
  Matrix.of fun σ τ ↦ if σ = τ ∘ Equiv.swap i j then 1 else 0

theorem swapSiteOp_def (L : ℕ) (i j : Fin L) :
    swapSiteOp L i j = Matrix.of fun σ τ ↦ if σ = τ ∘ Equiv.swap i j then 1 else 0 := by rfl

@[simp]
theorem swapSiteOp_apply (L : ℕ) (i j : Fin L) (σ τ : Fin L → Fin 6) :
    swapSiteOp L i j σ τ = if σ = τ ∘ Equiv.swap i j then 1 else 0 := by rfl

private theorem permChain_mul (L : ℕ) (π₁ π₂ : Equiv.Perm (Fin L)) :
    (Matrix.of (fun σ τ : Fin L → Fin 6 ↦ if σ = τ ∘ (π₁ : Fin L → Fin L) then (1 : ℂ) else 0)) *
      (Matrix.of (fun σ τ : Fin L → Fin 6 ↦
        if σ = τ ∘ (π₂ : Fin L → Fin L) then (1 : ℂ) else 0)) =
      Matrix.of (fun σ τ : Fin L → Fin 6 ↦
        if σ = τ ∘ ((π₂ * π₁ : Equiv.Perm (Fin L)) : Fin L → Fin L) then 1 else 0) := by
  ext σ τ
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (τ ∘ (π₂ : Fin L → Fin L))]
  · simp only [↓reduceIte, mul_one]
    exact if_congr Iff.rfl rfl rfl
  · intro ρ _ hne; simp [hne]
  · simp

@[simp]
theorem swapSiteOp_sq (L : ℕ) (i j : Fin L) :
    swapSiteOp L i j * swapSiteOp L i j = 1 := by
  rw [swapSiteOp_def, permChain_mul]
  ext σ τ; simp [Matrix.one_apply, Equiv.swap_mul_self]

/-- Parity reflection operator `Π` reversing the order of spin sites `k ↦ L - 1 - k`. -/
def parityOp (L : ℕ) : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ :=
  Matrix.of fun σ τ ↦ if σ = τ ∘ Fin.rev then 1 else 0

theorem parityOp_def (L : ℕ) :
    parityOp L = Matrix.of fun σ τ ↦ if σ = τ ∘ Fin.rev then 1 else 0 := by rfl

@[simp]
theorem parityOp_apply (L : ℕ) (σ τ : Fin L → Fin 6) :
    parityOp L σ τ = if σ = τ ∘ Fin.rev then 1 else 0 := by rfl

@[simp]
theorem parityOp_sq (L : ℕ) :
    parityOp L * parityOp L = 1 := by
  have hsq : Fin.revPerm * Fin.revPerm = (1 : Equiv.Perm (Fin L)) := by ext k; simp
  have h := permChain_mul L Fin.revPerm Fin.revPerm
  rw [hsq] at h
  have hp : parityOp L = Matrix.of fun σ τ ↦
      if σ = τ ∘ (Fin.revPerm : Fin L → Fin L) then 1 else 0 := rfl
  rw [hp, h]; ext σ τ; simp [Matrix.one_apply]

@[simp]
theorem parityOp_transpose (L : ℕ) :
    (parityOp L)ᵀ = parityOp L := by
  ext σ τ
  simp only [Matrix.transpose_apply, parityOp_apply]
  refine if_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ rfl rfl <;> [ext k; ext k] <;> simp [h]

private theorem parityOp_conj_entry (L : ℕ) (M : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)
    (σ τ : Fin L → Fin 6) :
    (parityOp L * M * parityOp L) σ τ = M (σ ∘ Fin.rev) (τ ∘ Fin.rev) := by
  simp only [Matrix.mul_apply, parityOp_apply]
  rw [Finset.sum_eq_single (τ ∘ Fin.rev) (fun ρ _ hne ↦ by simp [hne]) (by simp),
    Finset.sum_eq_single (σ ∘ Fin.rev) (fun η _ hne ↦ by
      have hneq : σ ≠ η ∘ Fin.rev := fun h ↦ hne (by ext k; simp [h])
      simp [hneq]) (by simp)]
  have hσ : σ = (σ ∘ Fin.rev) ∘ Fin.rev := by ext k; simp
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd hσ hn]; simp

theorem parityOp_conj_siteOp (L : ℕ) (i : Fin L) (M : Matrix (Fin 6) (Fin 6) ℂ) :
    parityOp L * siteOp L i M * parityOp L = siteOp L (Fin.rev i) M := by
  ext σ τ; rw [parityOp_conj_entry]; simp only [siteOp_apply, Function.comp_apply]
  refine if_congr ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩ rfl rfl
  · simpa using h (Fin.rev j) fun heq ↦ hj (by simpa using congrArg Fin.rev heq)
  · simpa using h (Fin.rev j) fun heq ↦ hj (by simpa using heq)

theorem parityOp_conj_auxSiteOp (L : ℕ) (i : Fin L)
    (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ parityOp L) * auxSiteOp L i R *
      ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ parityOp L) =
      auxSiteOp L (Fin.rev i) R := by
  ext ⟨a, σ⟩ ⟨c, τ⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    parityOp_apply]
  rw [Finset.sum_eq_single c (fun x _ hx ↦ Finset.sum_eq_zero fun ρ _ ↦ by simp [hx]) (by simp),
    Finset.sum_eq_single (τ ∘ Fin.rev) (fun ρ _ hne ↦ by simp [hne]) (by simp),
    Finset.sum_eq_single a (fun b _ hb ↦ Finset.sum_eq_zero fun η _ ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hb, zero_mul, zero_mul]) (by simp),
    Finset.sum_eq_single (σ ∘ Fin.rev) (fun η _ hne ↦ by
      have hneq : σ ≠ η ∘ Fin.rev := fun h ↦ hne (by ext k; simp [h])
      simp [hneq]) (by simp)]
  have hσ : σ = (σ ∘ Fin.rev) ∘ Fin.rev := by ext k; simp
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd hσ hn]
  simp only [↓reduceIte, mul_one, one_mul, auxSiteOp_apply, Function.comp_apply]
  refine if_congr ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩ rfl rfl
  · simpa using h (Fin.rev j) fun heq ↦ hj (by simpa using congrArg Fin.rev heq)
  · simpa using h (Fin.rev j) fun heq ↦ hj (by simpa using heq)

theorem parityOp_eq_prod_swaps (L : ℕ) :
    parityOp L = (List.ofFn (fun i : Fin (L / 2) ↦
      swapSiteOp L (Fin.castLE (Nat.div_le_self L 2) i)
        (Fin.rev (Fin.castLE (Nat.div_le_self L 2) i)))).foldl (· * ·) 1 := by
  have hfold : ∀ m ≤ L / 2,
      ((List.range m).map (fun k ↦ if hk : k < L / 2 then
        swapSiteOp L ⟨k, by omega⟩ (Fin.rev ⟨k, by omega⟩) else 1)).foldl (· * ·) 1 =
      Matrix.of (fun σ τ : Fin L → Fin 6 ↦
        if σ = τ ∘ (fun j : Fin L ↦
          if j.val < m ∨ L - 1 - j.val < m then Fin.rev j else j) then 1 else 0) := by
    intro m hm
    induction m with
    | zero =>
      ext σ τ
      simp only [List.range_zero, List.map_nil, List.foldl_nil, Matrix.one_apply, Matrix.of_apply,
        Nat.not_lt_zero, or_self, ↓reduceIte]
      rfl
    | succ m ih =>
      have hmlt : m < L / 2 := hm
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_concat,
        ih (Nat.le_of_succ_le hm)]
      split_ifs
      let πm : Equiv.Perm (Fin L) :=
        { toFun := fun j ↦ if j.val < m ∨ L - 1 - j.val < m then Fin.rev j else j
          invFun := fun j ↦ if j.val < m ∨ L - 1 - j.val < m then Fin.rev j else j
          left_inv := fun j ↦ by
            by_cases hj : j.val < m ∨ L - 1 - j.val < m
            · simp [hj, Fin.val_rev]; omega
            · simp [hj]
          right_inv := fun j ↦ by
            by_cases hj : j.val < m ∨ L - 1 - j.val < m
            · simp [hj, Fin.val_rev]; omega
            · simp [hj] }
      have hperm := permChain_mul L πm (Equiv.swap ⟨m, by omega⟩ (Fin.rev ⟨m, by omega⟩))
      change (Matrix.of fun σ τ : Fin L → Fin 6 ↦
          if σ = τ ∘ (πm : Fin L → Fin L) then 1 else 0) *
          (Matrix.of fun σ τ : Fin L → Fin 6 ↦
            if σ = τ ∘ (Equiv.swap ⟨m, by omega⟩ (Fin.rev ⟨m, by omega⟩) : Fin L → Fin L)
            then 1 else 0) = _
      rw [hperm]; congr 1; ext σ τ
      have hfun : ((Equiv.swap ⟨m, by omega⟩ (Fin.rev ⟨m, by omega⟩) * πm :
          Equiv.Perm (Fin L)) : Fin L → Fin L) =
          fun j : Fin L ↦ if j.val < m + 1 ∨ L - 1 - j.val < m + 1 then Fin.rev j else j := by
        funext j
        simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk, πm]
        have hjlt := j.isLt
        by_cases hj : j.val < m ∨ L - 1 - j.val < m
        · have hrev_ne1 : Fin.rev j ≠ ⟨m, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; simp [Fin.val_rev] at hv; omega
          have hrev_ne2 : Fin.rev j ≠ Fin.rev ⟨m, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; simp [Fin.val_rev] at hv; omega
          have h1 : j.val < m + 1 ∨ L - 1 - j.val < m + 1 := by omega
          simp only [hj, h1, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hrev_ne1 hrev_ne2]
        · simp only [hj, ↓reduceIte]
          by_cases hjm : j = ⟨m, by omega⟩
          · have h1 : (⟨m, by omega⟩ : Fin L).val < m + 1 ∨
                L - 1 - (⟨m, by omega⟩ : Fin L).val < m + 1 := by left; simp
            rw [hjm, Equiv.swap_apply_left]; simp only [h1, ↓reduceIte]
          · by_cases hjr : j = Fin.rev ⟨m, by omega⟩
            · have h1 : (Fin.rev (⟨m, by omega⟩ : Fin L)).val < m + 1 ∨
                  L - 1 - (Fin.rev (⟨m, by omega⟩ : Fin L)).val < m + 1 := by
                right; simp only [Fin.val_rev]; omega
              rw [hjr, Equiv.swap_apply_right]; simp only [h1, ↓reduceIte, Fin.rev_rev]
            · have hr_val : (Fin.rev (⟨m, by omega⟩ : Fin L)).val = L - 1 - m := by
                simp only [Fin.val_rev]; omega
              have hne1 : j.val ≠ m := fun hv ↦ hjm (Fin.ext hv)
              have hne2 : j.val ≠ L - 1 - m := fun hv ↦ hjr (Fin.ext (hv.trans hr_val.symm))
              have h1 : ¬ (j.val < m + 1 ∨ L - 1 - j.val < m + 1) := by omega
              simp only [Equiv.swap_apply_of_ne_of_ne hjm hjr, h1, ↓reduceIte]
      rw [hfun]
  have hlist : List.ofFn (fun i : Fin (L / 2) ↦
      swapSiteOp L (Fin.castLE (Nat.div_le_self L 2) i)
        (Fin.rev (Fin.castLE (Nat.div_le_self L 2) i))) =
      (List.range (L / 2)).map (fun k ↦ if hk : k < L / 2 then
        swapSiteOp L ⟨k, by omega⟩ (Fin.rev ⟨k, by omega⟩) else 1) := by
    refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    have hk' : k < L / 2 := by simpa using hk
    split_ifs; rfl
  rw [hlist, hfold (L / 2) le_rfl]
  ext σ τ
  simp only [parityOp_apply, Matrix.of_apply]
  have hrev_eq : (fun j : Fin L ↦
      if j.val < L / 2 ∨ L - 1 - j.val < L / 2 then Fin.rev j else j) = Fin.rev := by
    ext j
    have hjlt := j.isLt
    by_cases hj : j.val < L / 2 ∨ L - 1 - j.val < L / 2
    · simp [hj]
    · simp only [ite_eq_right_iff.mpr fun hy ↦ absurd hy hj, Fin.val_rev]; omega
  rw [hrev_eq]

/-! ### Helper lemmas for partial trace, `foldl`, and `pathSum` -/

private theorem partialTraceLeft_kronecker_one_comm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m m ℂ) (Y : Matrix (m × n) (m × n) ℂ) :
    Matrix.partialTraceLeft ((A ⊗ₖ (1 : Matrix n n ℂ)) * Y) =
      Matrix.partialTraceLeft (Y * (A ⊗ₖ (1 : Matrix n n ℂ))) := by
  ext σ τ
  simp only [Matrix.partialTraceLeft_apply, kronecker_one_mul_apply, mul_kronecker_one_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

private theorem partialTraceLeft_transpose {L : ℕ}
    (Y : Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ) :
    (Matrix.partialTraceLeft Y)ᵀ = Matrix.partialTraceLeft Yᵀ := by
  ext σ τ; simp

private theorem partialTraceLeft_partialTranspose1 {L : ℕ}
    (Y : Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ) :
    Matrix.partialTraceLeft (partialTranspose1 Y) = Matrix.partialTraceLeft Y := by
  ext σ τ; simp

private theorem partialTraceLeft_conj_one_kronecker {L : ℕ}
    (M N : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)
    (Y : Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ) :
    M * Matrix.partialTraceLeft Y * N =
      Matrix.partialTraceLeft
        (((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ M) * Y *
          ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ N)) := by
  rw [Matrix.partialTraceLeft_mul_one_kronecker, Matrix.partialTraceLeft_one_kronecker_mul]

private theorem partialTraceLeft_conj_kronecker_left {L : ℕ}
    {A B K K' : Matrix (Fin 6) (Fin 6) ℂ} (hK : B * K * A = K')
    (Y : Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ) :
    Matrix.partialTraceLeft
      ((K ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) *
        ((A ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) * Y *
          (B ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)))) =
      Matrix.partialTraceLeft ((K' ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) * Y) := by
  rw [← Matrix.mul_assoc, ← partialTraceLeft_kronecker_one_comm B,
    ← Matrix.mul_assoc (B ⊗ₖ 1), ← Matrix.mul_kronecker_mul, mul_one, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, mul_one, hK]

private theorem partialTraceLeft_conj_one_kronecker_kMat {L : ℕ}
    (M N : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ) (K : Matrix (Fin 6) (Fin 6) ℂ)
    (Y : Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ) :
    M * Matrix.partialTraceLeft
      ((K ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) * Y) * N =
      Matrix.partialTraceLeft
        ((K ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) *
          (((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ M) * Y *
            ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ N))) := by
  rw [partialTraceLeft_conj_one_kronecker]
  congr 1
  calc ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ M) * ((K ⊗ₖ 1) * Y) * (1 ⊗ₖ N)
      = (((1 ⊗ₖ M) * (K ⊗ₖ 1)) * Y) * (1 ⊗ₖ N) := by simp only [Matrix.mul_assoc]
    _ = ((K ⊗ₖ M) * Y) * (1 ⊗ₖ N) := by rw [← Matrix.mul_kronecker_mul, one_mul, mul_one]
    _ = ((K ⊗ₖ 1) * (1 ⊗ₖ M)) * (Y * (1 ⊗ₖ N)) := by
        rw [← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.mul_assoc]
    _ = (K ⊗ₖ 1) * ((1 ⊗ₖ M) * Y * (1 ⊗ₖ N)) := by simp only [Matrix.mul_assoc]

private theorem conj_foldl_mul {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : Matrix α α ℂ) (hPQ : P * Q = 1) (hQP : Q * P = 1) (xs : List (Matrix α α ℂ)) :
    P * xs.foldl (· * ·) 1 * Q = (xs.map (fun X ↦ P * X * Q)).foldl (· * ·) 1 := by
  have hgen : ∀ (acc : Matrix α α ℂ),
      P * xs.foldl (· * ·) acc * Q = (xs.map (fun X ↦ P * X * Q)).foldl (· * ·) (P * acc * Q) := by
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons]
      rw [ih (acc * x)]
      have hstep : P * (acc * x) * Q = (P * acc * Q) * (P * x * Q) := by
        calc P * (acc * x) * Q = P * acc * 1 * x * Q := by simp only [Matrix.mul_assoc, mul_one]
          _ = P * acc * (Q * P) * x * Q := by rw [hQP]
          _ = (P * acc * Q) * (P * x * Q) := by simp only [Matrix.mul_assoc]
      rw [hstep]
  simpa [hPQ] using hgen 1

private theorem transpose_foldl_mul {α : Type*} [Fintype α] [DecidableEq α]
    (xs : List (Matrix α α ℂ)) :
    (xs.foldl (· * ·) 1)ᵀ = (xs.reverse.map Matrix.transpose).foldl (· * ·) 1 := by
  have hgen : ∀ (acc : Matrix α α ℂ),
      (xs.foldl (· * ·) acc)ᵀ = (xs.reverse.map Matrix.transpose).foldl (· * ·) 1 * accᵀ := by
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.reverse_cons, List.map_append, List.map_singleton,
        List.foldl_concat]
      rw [ih (acc * x), Matrix.transpose_mul, Matrix.mul_assoc]
  simpa using hgen 1

private def pathSum {L : ℕ} (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ)
    (σ τ : Fin L → Fin 6) : List (Fin L) → Fin 6 → Fin 6 → ℂ
  | [], a, c => if a = c then 1 else 0
  | x :: xs, a, c => ∑ b : Fin 6, R (a, σ x) (b, τ x) * pathSum R σ τ xs b c

private theorem pathSum_append_singleton {L : ℕ} (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ)
    (σ τ : Fin L → Fin 6) (xs : List (Fin L)) (x : Fin L) (a c : Fin 6) :
    pathSum R σ τ (xs ++ [x]) a c =
      ∑ b : Fin 6, pathSum R σ τ xs a b * R (b, σ x) (c, τ x) := by
  induction xs generalizing a with
  | nil => simp [pathSum]
  | cons y ys ih =>
    simp only [List.cons_append, pathSum, ih]
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm

private theorem pathSum_partialTranspose1_reverse {L : ℕ}
    (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ)
    (σ τ : Fin L → Fin 6) (xs : List (Fin L)) (a c : Fin 6) :
    pathSum (partialTranspose1 R) σ τ xs.reverse a c = pathSum R σ τ xs c a := by
  induction xs generalizing a c with
  | nil => simp [pathSum, eq_comm]
  | cons x xs ih =>
    simp only [List.reverse_cons, pathSum_append_singleton, pathSum, partialTranspose1_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ih, mul_comm]

private theorem foldl_mul_cons_eq {α : Type*} [Monoid α] (a : α) (xs : List α) :
    xs.foldl (· * ·) a = a * xs.foldl (· * ·) 1 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (a * x), ih x, mul_assoc]

private theorem pathSum_congr {L : ℕ} (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ)
    {σ₁ σ₂ τ₁ τ₂ : Fin L → Fin 6} {xs : List (Fin L)} (hσ : ∀ j ∈ xs, σ₁ j = σ₂ j)
    (hτ : ∀ j ∈ xs, τ₁ j = τ₂ j) (a c : Fin 6) :
    pathSum R σ₁ τ₁ xs a c = pathSum R σ₂ τ₂ xs a c := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [pathSum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hσ x List.mem_cons_self, hτ x List.mem_cons_self,
      ih (fun j hj ↦ hσ j (List.mem_cons_of_mem x hj))
        (fun j hj ↦ hτ j (List.mem_cons_of_mem x hj)) b]

private theorem foldl_auxSiteOp_apply (L : ℕ) (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ)
    (xs : List (Fin L)) (hnd : xs.Nodup) (a : Fin 6) (σ : Fin L → Fin 6) (c : Fin 6)
    (τ : Fin L → Fin 6) :
    ((xs.map (fun i ↦ auxSiteOp L i R)).foldl (· * ·)
        (1 : Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ)) (a, σ) (c, τ) =
      if ∀ j : Fin L, j ∉ xs → σ j = τ j then pathSum R σ τ xs a c else 0 := by
  induction xs generalizing a σ with
  | nil =>
    simp only [List.map_nil, List.foldl_nil, Matrix.one_apply, Prod.mk.injEq, List.not_mem_nil,
      not_false_eq_true, forall_true_left, pathSum]
    by_cases h : σ = τ
    · subst h; simp
    · rw [ite_eq_right_iff.mpr fun hy ↦ absurd (funext hy) h]; simp [h]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.foldl_cons, one_mul, foldl_mul_cons_eq]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, auxSiteOp_apply, ih hnd.2]
    let ρ₀ : Fin L → Fin 6 := Function.update σ x (τ x)
    have hρ₀_x : ∀ j : Fin L, j ≠ x → σ j = ρ₀ j := fun j hj ↦
      (Function.update_of_ne hj (τ x) σ).symm
    have hρ₀_eq : ∀ ρ : Fin L → Fin 6,
        (∀ j, j ≠ x → σ j = ρ j) → (∀ j ∉ xs, ρ j = τ j) → ρ = ρ₀ := fun ρ h1 h2 ↦
      funext fun j ↦ if hj : j = x then hj ▸ by simp [ρ₀, h2 x hnd.1]
        else by simp [ρ₀, hj, (h1 j hj).symm]
    by_cases h : ∀ j : Fin L, j ∉ x :: xs → σ j = τ j
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
      have hρ₀_xs : ∀ j, j ∉ xs → ρ₀ j = τ j := fun j hj ↦
        if hjx : j = x then hjx ▸ by simp [ρ₀] else by simp [ρ₀, hjx, h j (by simp [hj, hjx])]
      simp only [pathSum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single ρ₀]
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hρ₀_x hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd hρ₀_xs hn]
        have hp : pathSum R ρ₀ τ xs b c = pathSum R σ τ xs b c :=
          pathSum_congr R
            (fun j hj ↦ Function.update_of_ne (fun (heq : j = x) ↦ hnd.1 (heq ▸ hj)) _ _)
            (fun _ _ ↦ rfl) b c
        simp only [ρ₀, Function.update_self, hp]
      · intro ρ _ hne
        by_cases h1 : ∀ j, j ≠ x → σ j = ρ j <;> by_cases h2 : ∀ j ∉ xs, ρ j = τ j
        · exact absurd (hρ₀_eq ρ h1 h2) hne
        all_goals simp [h1, h2]
      · simp
    · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun ρ _ ↦ ?_
      by_cases h1 : ∀ j, j ≠ x → σ j = ρ j <;> by_cases h2 : ∀ j ∉ xs, ρ j = τ j
      · exact absurd (fun j hj ↦ by
          simp only [List.mem_cons, not_or] at hj; exact (h1 j hj.1).trans (h2 j hj.2)) h
      all_goals simp [h1, h2]

private theorem partialTranspose1_kronecker_one_mul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m m ℂ) (M : Matrix (m × n) (m × n) ℂ) :
    partialTranspose1 ((A ⊗ₖ (1 : Matrix n n ℂ)) * M) =
      partialTranspose1 M * (Aᵀ ⊗ₖ (1 : Matrix n n ℂ)) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [partialTranspose1_apply, kronecker_one_mul_apply, mul_kronecker_one_apply,
    Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

private theorem partialTranspose1_mul_kronecker_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix (m × n) (m × n) ℂ) (B : Matrix m m ℂ) :
    partialTranspose1 (M * (B ⊗ₖ (1 : Matrix n n ℂ))) =
      (Bᵀ ⊗ₖ (1 : Matrix n n ℂ)) * partialTranspose1 M := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [partialTranspose1_apply, kronecker_one_mul_apply, mul_kronecker_one_apply,
    Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

private theorem partialTranspose1_foldl_auxSiteOp (L : ℕ)
    (R : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) (xs : List (Fin L)) (hnd : xs.Nodup) :
    partialTranspose1 ((xs.map (fun i ↦ auxSiteOp L i R)).foldl (· * ·) 1) =
      (xs.reverse.map (fun i ↦ auxSiteOp L i (partialTranspose1 R))).foldl (· * ·) 1 := by
  ext ⟨a, σ⟩ ⟨c, τ⟩
  rw [partialTranspose1_apply, foldl_auxSiteOp_apply L R xs hnd c σ a τ,
    foldl_auxSiteOp_apply L (partialTranspose1 R) xs.reverse (List.nodup_reverse.mpr hnd) a σ c τ]
  refine if_congr ⟨fun h j hj ↦ h j (by simpa [List.mem_reverse] using hj),
    fun h j hj ↦ h j (by simpa [List.mem_reverse] using hj)⟩ ?_ rfl
  exact (pathSum_partialTranspose1_reverse R σ τ xs a c).symm

private theorem list_ofFn_rev_eq_reverse {α : Type*} (L : ℕ) (f : Fin L → α) :
    (List.ofFn (fun k : Fin L ↦ f (Fin.rev k))).reverse = List.ofFn f := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_reverse, List.length_ofFn] at hi
  simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
  congr 1; ext; simp only [Fin.val_rev]; omega

private theorem list_ofFn_eq_map_finRange {α : Type*} (L : ℕ) (f : Fin L → α) :
    List.ofFn f = (List.finRange L).map f :=
  List.ext_getElem (by simp) fun i hi _ ↦ by simp

private theorem foldl_one_kronecker {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (xs : List (Matrix n n ℂ)) :
    (xs.map (fun X ↦ (1 : Matrix m m ℂ) ⊗ₖ X)).foldl (· * ·) 1 =
      (1 : Matrix m m ℂ) ⊗ₖ xs.foldl (· * ·) 1 := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    simp only [List.map_append, List.map_singleton, List.foldl_concat, ih,
      ← Matrix.mul_kronecker_mul, one_mul]

private theorem pathSum_one_kronecker (L : ℕ) (M : Matrix (Fin 6) (Fin 6) ℂ)
    (σ τ : Fin L → Fin 6) (xs : List (Fin L)) (hnd : xs.Nodup) (a c : Fin 6) :
    pathSum ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ M) σ τ xs a c =
      (if a = c then 1 else 0) * ∏ j ∈ xs.toFinset, M (σ j) (τ j) := by
  induction xs generalizing a with
  | nil => simp [pathSum]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [pathSum, Matrix.kroneckerMap_apply, Matrix.one_apply, ih hnd.2]
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb.symm]) (by simp),
      List.toFinset_cons, Finset.prod_insert (by simp [hnd.1])]
    simp

theorem tensorPow_eq_prod_siteOp (L : ℕ) (M : Matrix (Fin 6) (Fin 6) ℂ) :
    tensorPow L M = (List.ofFn (fun i : Fin L ↦ siteOp L i M)).foldl (· * ·) 1 := by
  ext σ τ
  have h : (((List.finRange L).map (fun i ↦
        auxSiteOp L i ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ M))).foldl (· * ·)
        (1 : Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ)) (0, σ) (0, τ) =
      ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ
        ((List.finRange L).map (fun i ↦ siteOp L i M)).foldl (· * ·) 1) (0, σ) (0, τ) := by
    rw [show ((List.finRange L).map (fun i ↦
          auxSiteOp L i ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ M))) =
        ((List.finRange L).map (fun i ↦ siteOp L i M)).map
          (fun X ↦ (1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ X) by
      simp only [auxSiteOp_one_kronecker, List.map_map, Function.comp_def],
      foldl_one_kronecker]
  rw [foldl_auxSiteOp_apply L _ (List.finRange L) (List.nodup_finRange L) 0 σ 0 τ,
    pathSum_one_kronecker L M σ τ (List.finRange L) (List.nodup_finRange L) 0 0] at h
  simpa [list_ofFn_eq_map_finRange, List.toFinset_finRange] using h

/-! ### Integrability, $U(1)$ symmetries, crossing, and discrete symmetries -/

private theorem rMat_diag_conserved (γ u : ℂ) (w : Fin 6 → ℂ) {M : Matrix (Fin 6) (Fin 6) ℂ}
    (hM : M = Matrix.diagonal w)
    (hR : Commute (rMat γ u) (M ⊗ₖ (1 : Matrix (Fin 6) (Fin 6) ℂ) +
      (1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ M))
    {a b c d : Fin 6} (hne : rMat γ u (a, b) (c, d) ≠ 0) :
    w a + w b = w c + w d := by
  have hdiag2 : (M ⊗ₖ (1 : Matrix (Fin 6) (Fin 6) ℂ) +
      (1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ M) =
      Matrix.diagonal fun p : Fin 6 × Fin 6 ↦ w p.1 + w p.2 := by
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, hM, Matrix.diagonal_apply,
      Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have hE := congrFun (congrFun (hdiag2 ▸ hR).eq (a, b)) (c, d)
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hE
  have h0 : rMat γ u (a, b) (c, d) * ((w c + w d) - (w a + w b)) = 0 := by linear_combination hE
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h hne
  · linear_combination -h

private theorem commute_diag_chain_helper (γ φ₁ φ₂ u : ℂ) (L : ℕ) (w : Fin 6 → ℂ)
    {M : Matrix (Fin 6) (Fin 6) ℂ} (hM : M = Matrix.diagonal w)
    (hR : Commute (rMat γ u) (M ⊗ₖ (1 : Matrix (Fin 6) (Fin 6) ℂ) +
      (1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ M)) :
    Commute (transferMat γ φ₁ φ₂ L u) (∑ i : Fin L, siteOp L i M) := by
  let D : Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ :=
    M ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ) +
      (1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ (∑ i : Fin L, siteOp L i M)
  have hD_diag : D = Matrix.diagonal fun p : Fin 6 × (Fin L → Fin 6) ↦
      w p.1 + ∑ j : Fin L, w (p.2 j) := by
    rw [show D = M ⊗ₖ 1 + 1 ⊗ₖ ∑ i : Fin L, siteOp L i M by rfl,
      sum_siteOp_diagonal L w hM, hM]
    ext ⟨a, σ⟩ ⟨c, τ⟩
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
      Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have hCommAux : ∀ i : Fin L, Commute D (auxSiteOp L i (rMat γ u)) := fun i ↦ by
    rw [Commute, SemiconjBy, hD_diag]
    ext ⟨a, σ⟩ ⟨c, τ⟩
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, auxSiteOp_apply]
    split_ifs with hcond
    · by_cases h0 : rMat γ u (a, σ i) (c, τ i) = 0
      · simp [h0]
      · have hw := rMat_diag_conserved γ u w hM hR h0
        have hsum : (∑ j : Fin L, w (σ j)) - w (σ i) = (∑ j : Fin L, w (τ j)) - w (τ i) := by
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ w (σ j)) (Finset.mem_univ i),
            ← Finset.add_sum_erase Finset.univ (fun j ↦ w (τ j)) (Finset.mem_univ i),
            Finset.sum_congr rfl fun j hj ↦ by rw [hcond j (Finset.ne_of_mem_erase hj)]]
          ring
        rw [show w a + ∑ j, w (σ j) = w c + ∑ j, w (τ j) by linear_combination hw + hsum,
          mul_comm]
    · simp
  have hCommMon : Commute D (monodromy γ L u) := by
    rw [monodromy]
    have hgen : ∀ (xs : List (Fin L)) (acc), Commute D acc →
        Commute D ((xs.map (fun i ↦ auxSiteOp L i (rMat γ u))).foldl (· * ·) acc) := by
      intro xs; induction xs with
      | nil => intro acc h; exact h
      | cons x xs ih =>
        intro acc h; simp only [List.map_cons, List.foldl_cons]
        exact ih _ (h.mul_right (hCommAux x))
    simpa [list_ofFn_eq_map_finRange, List.map_map, Function.comp_def] using
      hgen ((List.finRange L).map Fin.rev) 1 (Commute.one_right D)
  have hCommK : Commute D (kMat φ₁ φ₂ ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) := by
    rw [Commute, SemiconjBy, hD_diag]
    ext ⟨a, σ⟩ ⟨c, τ⟩
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.kroneckerMap_apply, kMat_apply,
      Matrix.one_apply]
    split_ifs <;> simp_all [mul_comm]
  have hTr := congrArg Matrix.partialTraceLeft (hCommK.mul_right hCommMon).eq
  have hMtr := partialTraceLeft_kronecker_one_comm M
    ((kMat φ₁ φ₂ ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) * monodromy γ L u)
  simp only [D, add_mul, mul_add, Matrix.partialTraceLeft_add,
    Matrix.partialTraceLeft_one_kronecker_mul, Matrix.partialTraceLeft_mul_one_kronecker,
    ← transferMat_def] at hTr
  rw [hMtr] at hTr
  exact (add_left_cancel hTr).symm

theorem transferMat_commute_h1 (γ φ₁ φ₂ : ℂ) (L : ℕ) (u : ℂ) :
    Commute (transferMat γ φ₁ φ₂ L u) (h1Chain L) :=
  commute_diag_chain_helper γ φ₁ φ₂ u L h1Weight h1Mat_def (rMat_commute_h1 γ u)

theorem transferMat_commute_h2 (γ φ₁ φ₂ : ℂ) (L : ℕ) (u : ℂ) :
    Commute (transferMat γ φ₁ φ₂ L u) (h2Chain L) :=
  commute_diag_chain_helper γ φ₁ φ₂ u L h2Weight h2Mat_def (rMat_commute_h2 γ u)

theorem transferMat_transpose_eq (γ φ₁ φ₂ : ℂ) (L : ℕ) (u : ℂ) :
    (transferMat γ φ₁ φ₂ L u)ᵀ =
      Matrix.partialTraceLeft
        ((kMat φ₁ φ₂ ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) *
          (List.ofFn (fun k : Fin L ↦ auxSiteOp L k (swap21 (rMat γ u)))).foldl (· * ·) 1) := by
  have hkt : (kMat φ₁ φ₂ ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ))ᵀ =
      kMat φ₁ φ₂ ⊗ₖ 1 := by
    ext ⟨a, σ⟩ ⟨c, τ⟩
    simp only [Matrix.transpose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, kMat_apply]
    by_cases h1 : a = c <;> by_cases h2 : σ = τ <;> simp [h1, h2, eq_comm]
  rw [transferMat, partialTraceLeft_transpose, Matrix.transpose_mul, hkt,
    partialTraceLeft_kronecker_one_comm]
  congr 2
  rw [monodromy, transpose_foldl_mul, List.map_reverse, List.map_ofFn, Function.comp_def]
  simp only [auxSiteOp_transpose, ← rMat_pt]
  rw [list_ofFn_rev_eq_reverse L (fun k : Fin L ↦ auxSiteOp L k (swap21 (rMat γ u)))]

private theorem vMat_transpose_conj_kMat (γ φ₁ φ₂ : ℂ) :
    (vMat γ)ᵀ * kMat φ₁ φ₂ * (vMat γ)ᵀ = kMat (-φ₁) (-φ₂) := by
  have h := congrArg Matrix.transpose (vMat_mul_kMat γ φ₁ φ₂)
  simp only [Matrix.transpose_mul, kMat_transpose] at h
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, vMat_transpose_sq, one_mul]

private theorem uMat_conj_kMat (φ₁ φ₂ : ℂ) : uMat * kMat φ₁ φ₂ * uMat = kMat φ₁ φ₂ := by
  ext a b; simp only [Matrix.mul_apply, Fin.sum_univ_six, uMat_apply, kMat_apply]
  fin_cases a <;> fin_cases b <;> simp

private theorem partialTranspose1_kronecker_conj
    (A B : Matrix (Fin 6) (Fin 6) ℂ) (M : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ) :
    partialTranspose1 ((A ⊗ₖ (1 : Matrix (Fin 6) (Fin 6) ℂ)) * M *
      (B ⊗ₖ (1 : Matrix (Fin 6) (Fin 6) ℂ))) =
      (Bᵀ ⊗ₖ (1 : Matrix (Fin 6) (Fin 6) ℂ)) * partialTranspose1 M *
        (Aᵀ ⊗ₖ (1 : Matrix (Fin 6) (Fin 6) ℂ)) := by
  rw [partialTranspose1_mul_kronecker_one, partialTranspose1_kronecker_one_mul, Matrix.mul_assoc]

private theorem auxSiteOp_list_conj {L : ℕ}
    (P Q : Matrix (Fin 6 × (Fin L → Fin 6)) (Fin 6 × (Fin L → Fin 6)) ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (f g : Fin L → Fin L)
    (R₁ R₂ : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℂ)
    (hitem : ∀ k : Fin L, P * auxSiteOp L (f k) R₁ * Q = auxSiteOp L (g k) R₂) :
    P * (List.ofFn (fun k : Fin L ↦ auxSiteOp L (f k) R₁)).foldl (· * ·) 1 * Q =
      (List.ofFn (fun k : Fin L ↦ auxSiteOp L (g k) R₂)).foldl (· * ·) 1 := by
  rw [conj_foldl_mul P Q hPQ hQP]
  congr 1
  exact List.ext_getElem (by simp) fun k hk _ ↦ by
    simp only [List.getElem_map, List.getElem_ofFn, hitem]

private theorem kronecker_one_sq {L : ℕ} {A : Matrix (Fin 6) (Fin 6) ℂ} (hA : A * A = 1) :
    (A ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) *
      (A ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) = 1 := by
  rw [← Matrix.mul_kronecker_mul, hA, mul_one, Matrix.one_kronecker_one]

private theorem one_kronecker_tensorPow_sq {L : ℕ} {M : Matrix (Fin 6) (Fin 6) ℂ}
    (hM : M * M = 1) :
    ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ tensorPow L M) *
      ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ tensorPow L M) = 1 := by
  rw [← Matrix.mul_kronecker_mul, one_mul, ← tensorPow_mul, hM, tensorPow_one,
    Matrix.one_kronecker_one]

theorem transferMat_crossing (γ φ₁ φ₂ : ℂ) (L : ℕ) (u : ℂ) :
    (transferMat γ φ₁ φ₂ L u)ᵀ =
      transferMat γ (-φ₁) (-φ₂) L (4 * Complex.I * γ - u) := by
  have hstep : transferMat γ φ₁ φ₂ L u =
      (transferMat γ (-φ₁) (-φ₂) L (4 * Complex.I * γ - u))ᵀ := by
    rw [transferMat, ← partialTraceLeft_partialTranspose1, partialTranspose1_kronecker_one_mul,
      kMat_transpose]
    have hmon : partialTranspose1 (monodromy γ L u) =
        (List.ofFn (fun k : Fin L ↦
          auxSiteOp L k (partialTranspose1 (rMat γ u)))).foldl (· * ·) 1 := by
      rw [monodromy, list_ofFn_eq_map_finRange,
        show (List.finRange L).map (fun k ↦ auxSiteOp L (Fin.rev k) (rMat γ u)) =
          ((List.finRange L).map Fin.rev).map (fun k ↦ auxSiteOp L k (rMat γ u)) by
            simp [List.map_map],
        partialTranspose1_foldl_auxSiteOp L (rMat γ u) ((List.finRange L).map Fin.rev)
          ((List.nodup_finRange L).map Fin.rev_injective)]
      have hrev : ((List.finRange L).map Fin.rev).reverse = List.finRange L := by
        rw [← list_ofFn_eq_map_finRange]
        exact (list_ofFn_rev_eq_reverse L (fun k : Fin L ↦ k)).trans
          (List.ext_getElem (by simp) fun i _ _ ↦ by simp)
      rw [hrev, list_ofFn_eq_map_finRange]
    have hpt1 : partialTranspose1 (rMat γ u) =
        ((vMat γ)ᵀ ⊗ₖ 1) * swap21 (rMat γ (4 * Complex.I * γ - u)) * ((vMat γ)ᵀ ⊗ₖ 1) := by
      have hc := congrArg partialTranspose1 (rMat_crossing_t2 γ u)
      rw [partialTranspose1_kronecker_conj, partialTranspose1_partialTranspose2, ← rMat_pt] at hc
      exact hc
    have hvt := kronecker_one_sq (L := L) (vMat_transpose_sq γ)
    have hmon2 :
        ((vMat γ)ᵀ ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) *
          (List.ofFn fun k : Fin L ↦
            auxSiteOp L k (swap21 (rMat γ (4 * Complex.I * γ - u)))).foldl (· * ·) 1 *
          ((vMat γ)ᵀ ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) =
        (List.ofFn fun k : Fin L ↦
          auxSiteOp L k (partialTranspose1 (rMat γ u))).foldl (· * ·) 1 := by
      refine auxSiteOp_list_conj _ _ hvt hvt (fun k ↦ k) (fun k ↦ k) _ _ fun k ↦ ?_
      simpa only [tensorPow_one, ← hpt1] using
        auxSiteOp_conj_kronecker L k (A := (vMat γ)ᵀ) (B := (vMat γ)ᵀ) (M := 1) (N := 1)
          (mul_one 1) (swap21 (rMat γ (4 * Complex.I * γ - u)))
    rw [hmon, ← partialTraceLeft_kronecker_one_comm, ← hmon2,
      partialTraceLeft_conj_kronecker_left (vMat_transpose_conj_kMat γ φ₁ φ₂),
      transferMat_transpose_eq]
  rw [hstep, Matrix.transpose_transpose]

theorem transferMat_periodicity (γ φ₁ φ₂ : ℂ) (L : ℕ) (u : ℂ) :
    transferMat γ φ₁ φ₂ L (u + Real.pi * Complex.I) = transferMat γ φ₁ φ₂ L u := by
  have hu := kronecker_one_sq (L := L) uMat_sq
  have hmon : monodromy γ L (u + Real.pi * Complex.I) =
      (uMat ⊗ₖ (1 : Matrix (Fin L → Fin 6) (Fin L → Fin 6) ℂ)) * monodromy γ L u *
        (uMat ⊗ₖ 1) := by
    symm; rw [monodromy_def, monodromy_def]
    refine auxSiteOp_list_conj _ _ hu hu Fin.rev Fin.rev _ _ fun k ↦ ?_
    simpa only [tensorPow_one, ← rMat_quasiperiodic_left] using
      auxSiteOp_conj_kronecker L (Fin.rev k) (A := uMat) (B := uMat) (M := 1) (N := 1)
        (mul_one 1) (rMat γ u)
  rw [transferMat, hmon, partialTraceLeft_conj_kronecker_left (uMat_conj_kMat φ₁ φ₂), ← transferMat]

private theorem transferMat_symm_conj (γ φ₁ φ₂ φ₁' φ₂' u : ℂ) (L : ℕ)
    {M A : Matrix (Fin 6) (Fin 6) ℂ} (hM : M * M = 1) (hA : A * A = 1)
    (hR : (A ⊗ₖ M) * rMat γ u * (A ⊗ₖ M) = rMat γ u)
    (hK : A * kMat φ₁ φ₂ * A = kMat φ₁' φ₂') :
    tensorPow L M * transferMat γ φ₁ φ₂ L u * tensorPow L M = transferMat γ φ₁' φ₂' L u := by
  have h1M := one_kronecker_tensorPow_sq (L := L) hM
  have hA1 := kronecker_one_sq (L := L) hA
  have hconj : ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ M) * rMat γ u * (1 ⊗ₖ M) =
      (A ⊗ₖ 1) * rMat γ u * (A ⊗ₖ 1) := by
    calc (1 ⊗ₖ M) * rMat γ u * (1 ⊗ₖ M)
        = (1 ⊗ₖ M) * ((A ⊗ₖ M) * rMat γ u * (A ⊗ₖ M)) * (1 ⊗ₖ M) := by rw [hR]
      _ = ((1 ⊗ₖ M) * (A ⊗ₖ M)) * (rMat γ u * ((A ⊗ₖ M) * (1 ⊗ₖ M))) := by
          simp only [Matrix.mul_assoc]
      _ = (A ⊗ₖ 1) * (rMat γ u * (A ⊗ₖ 1)) := by
          rw [← Matrix.mul_kronecker_mul, one_mul, hM, ← Matrix.mul_kronecker_mul, mul_one, hM]
      _ = (A ⊗ₖ 1) * rMat γ u * (A ⊗ₖ 1) := (Matrix.mul_assoc _ _ _).symm
  have hmon : ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ tensorPow L M) * monodromy γ L u *
      ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ tensorPow L M) =
      (A ⊗ₖ 1) * monodromy γ L u * (A ⊗ₖ 1) := by
    rw [monodromy_def, auxSiteOp_list_conj _ _ h1M h1M Fin.rev Fin.rev _ _
      (fun k ↦ auxSiteOp_conj_kronecker L (Fin.rev k) (A := 1) (B := 1) hM (rMat γ u))]
    symm
    refine auxSiteOp_list_conj _ _ hA1 hA1 Fin.rev Fin.rev _ _ fun k ↦ ?_
    simpa only [tensorPow_one, ← hconj] using
      auxSiteOp_conj_kronecker L (Fin.rev k) (A := A) (B := A) (M := 1) (N := 1) (mul_one 1)
        (rMat γ u)
  rw [transferMat, partialTraceLeft_conj_one_kronecker_kMat, hmon,
    partialTraceLeft_conj_kronecker_left hK, ← transferMat]

theorem transferMat_z2 (γ φ₁ φ₂ : ℂ) (L : ℕ) (u : ℂ) :
    tensorPow L uMat * transferMat γ φ₁ φ₂ L u * tensorPow L uMat =
      transferMat γ φ₁ φ₂ L u :=
  transferMat_symm_conj γ φ₁ φ₂ φ₁ φ₂ u L uMat_sq uMat_sq (rMat_z2 γ u) (uMat_conj_kMat φ₁ φ₂)

theorem transferMat_w_symm (γ φ₁ φ₂ : ℂ) (L : ℕ) (u : ℂ) :
    tensorPow L (wMat 0) * transferMat γ φ₁ φ₂ L u * tensorPow L (wMat 0) =
      transferMat γ (-φ₂) (-φ₁) L u :=
  transferMat_symm_conj γ φ₁ φ₂ (-φ₂) (-φ₁) u L (wMat_sq 0) (wMat_sq u) (rMat_w_symm γ u)
    (wMat_conj_kMat u φ₁ φ₂)

theorem transferMat_w_symm_neg (γ φ : ℂ) (L : ℕ) (u : ℂ) :
    tensorPow L (wMat 0) * transferMat γ φ (-φ) L u * tensorPow L (wMat 0) =
      transferMat γ φ (-φ) L u := by
  simpa using transferMat_w_symm γ φ (-φ) L u

theorem transferMat_cpt (γ φ₁ φ₂ : ℂ) (L : ℕ) (u : ℂ) :
    tensorPow L (vMat γ) * parityOp L * (transferMat γ (-φ₁) (-φ₂) L u)ᵀ * parityOp L *
      tensorPow L (vMat γ) = transferMat γ φ₁ φ₂ L u := by
  have hp : ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ parityOp L) *
      ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ parityOp L) = 1 := by
    rw [← Matrix.mul_kronecker_mul, one_mul, parityOp_sq, Matrix.one_kronecker_one]
  have hv := one_kronecker_tensorPow_sq (L := L) (vMat_sq γ)
  have hvu := kronecker_one_sq (L := L) (vMat_sq γ)
  have hmon1 : ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ parityOp L) *
      (List.ofFn fun k : Fin L ↦ auxSiteOp L k (swap21 (rMat γ u))).foldl (· * ·) 1 *
      ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ parityOp L) =
      (List.ofFn fun k : Fin L ↦ auxSiteOp L (Fin.rev k) (swap21 (rMat γ u))).foldl (· * ·) 1 :=
    auxSiteOp_list_conj _ _ hp hp (fun k ↦ k) Fin.rev _ _ fun k ↦ parityOp_conj_auxSiteOp L k _
  have hrv : (1 ⊗ₖ vMat γ) * swap21 (rMat γ u) * (1 ⊗ₖ vMat γ) =
      (vMat γ ⊗ₖ 1) * rMat γ u * (vMat γ ⊗ₖ 1) := (rMat_vProp γ u).symm
  have hmon2 : ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ tensorPow L (vMat γ)) *
      (List.ofFn fun k : Fin L ↦
        auxSiteOp L (Fin.rev k) (swap21 (rMat γ u))).foldl (· * ·) 1 *
      ((1 : Matrix (Fin 6) (Fin 6) ℂ) ⊗ₖ tensorPow L (vMat γ)) =
      (vMat γ ⊗ₖ 1) * monodromy γ L u * (vMat γ ⊗ₖ 1) := by
    rw [auxSiteOp_list_conj _ _ hv hv Fin.rev Fin.rev _
      ((1 ⊗ₖ vMat γ) * swap21 (rMat γ u) * (1 ⊗ₖ vMat γ))
      (fun k ↦ auxSiteOp_conj_kronecker L (Fin.rev k) (A := 1) (B := 1) (vMat_sq γ)
        (swap21 (rMat γ u)))]
    symm; rw [monodromy_def]
    refine auxSiteOp_list_conj _ _ hvu hvu Fin.rev Fin.rev _ _ fun k ↦ ?_
    simpa only [tensorPow_one, ← hrv] using
      auxSiteOp_conj_kronecker L (Fin.rev k) (A := vMat γ) (B := vMat γ) (M := 1) (N := 1)
        (mul_one 1) (rMat γ u)
  have hvk : vMat γ * kMat (-φ₁) (-φ₂) * vMat γ = kMat φ₁ φ₂ := by
    rw [vMat_mul_kMat, neg_neg, neg_neg, Matrix.mul_assoc, vMat_sq, mul_one]
  calc tensorPow L (vMat γ) * parityOp L * (transferMat γ (-φ₁) (-φ₂) L u)ᵀ * parityOp L *
        tensorPow L (vMat γ)
      = tensorPow L (vMat γ) * (parityOp L * (transferMat γ (-φ₁) (-φ₂) L u)ᵀ * parityOp L) *
          tensorPow L (vMat γ) := by simp only [Matrix.mul_assoc]
    _ = transferMat γ φ₁ φ₂ L u := by
        rw [transferMat_transpose_eq, partialTraceLeft_conj_one_kronecker_kMat, hmon1,
          partialTraceLeft_conj_one_kronecker_kMat, hmon2,
          partialTraceLeft_conj_kronecker_left hvk, ← transferMat]

end Papers.arxiv_2307_11511
