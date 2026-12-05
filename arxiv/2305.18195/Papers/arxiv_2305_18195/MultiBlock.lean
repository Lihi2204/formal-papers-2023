module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Lundquist, Andrew Winters, and Jan
   Nordström, "Encapsulated generalized summation-by-parts formulations for curvilinear and
   non-conforming meshes", arXiv:2305.18195 (v1), https://arxiv.org/abs/2305.18195v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2305_18195.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Encapsulated Multi-Block Generalized Summation-by-Parts Operators

This file formalizes Section 4.0 of `arXiv:2305.18195v1` on multi-block / multi-element
encapsulated generalized summation-by-parts (SBP) theory for arbitrary non-conforming many-to-many
nodal interfaces: block restriction operators, subdomain exterior/interior boundary splits, global
block-diagonal assembly, the coupled multi-block ansatz and its necessary and sufficient
skew-symmetry criterion, pairwise inner-product-preserving (IPP) interface couplings, the main
multi-block encapsulated SBP proposition (`IsGeneralizedSBPOp`), and curvilinear IPP rescaling.

## Main declarations

* `Papers.arxiv_2305_18195.blockRestr_apply_mk_self`, `blockRestr_apply_mk_ne`,
  `blockRestr_mul_transpose_same`, `blockRestr_mul_transpose_ne`,
  `blockRestr_transpose_mul_mul_apply`, `blockRestr_transpose_mul_block_mul`,
  `blockRestr_transpose_mul_block_mul_ne`: block restriction algebra and orthogonality.
* `Papers.arxiv_2305_18195.vertStack_sbp_split`: subdomain exterior/interior boundary split.
* `Papers.arxiv_2305_18195.globalBlockDiag_apply`, `globalBoundaryOp_apply`,
  `globalBlockDiag_diagonal`, `globalBlockDiag_transpose`, `globalBlockDiag_mul`,
  `globalBlockDiag_inv_mul`, `globalBoundaryOp_bilinear`, `globalBlockDiag_sbp_split`: global
  block-diagonal assembly across variable-size subdomains.
* `Papers.arxiv_2305_18195.coupledQ_add_transpose`, `coupledQ_sbp_of_skew`, `coupledQ_sbp_iff`:
  coupled multi-block ansatz and necessary and sufficient skew-symmetry criterion.
* `Papers.arxiv_2305_18195.IsIPP.symm`, `interfaceCoupling`,
  `globalPi_mul_interfaceCoupling_skew`, `multiBlock_sbp`, `multiBlock_sbp_diff`,
  `multiBlock_isGeneralizedSBPOp`: pairwise IPP condition, many-to-many interface coupling `N^*`,
  and the multi-block encapsulated generalized SBP theorem.
* `Papers.arxiv_2305_18195.scaledInterfaceOp`, `isIPP_scaledInterfaceOp`: curvilinear
  rescaling preserving the pairwise IPP property.

## Source correspondence

Formalizes Section 4.0 (`encaps_gsbp.tex`, lines 478–627):
* `vertStack_sbp_split` ↔ `\label{eq:SBP_split}`
* `blockRestr_mul_transpose_same`, `blockRestr_mul_transpose_ne` ↔ `\label{eq:restr_ops}`
* `globalBlockDiag_sbp_split` ↔ `\label{eq:naive_SBP}`, `\label{eq:SBP_blockdiag_boun}`
* `coupledQ_add_transpose`, `coupledQ_sbp_of_skew`, `coupledQ_sbp_iff` ↔
  `\label{eq:SBP_multiblock}`, `\label{eq:SBP_multiblock_sufficient}`
* `interfaceCoupling` ↔ `\label{eq:SBP_multiblock_corr}`
* `multiBlock_sbp`, `multiBlock_sbp_diff`, `multiBlock_isGeneralizedSBPOp` ↔ Proposition in
  Section 4 (lines 584–619)
* `scaledInterfaceOp`, `isIPP_scaledInterfaceOp` ↔ `\label{eq:IPP_scaled}`
-/

public section

namespace Papers.arxiv_2305_18195

open Matrix
open scoped BigOperators

section BlockRestriction

variable {ι : Type*} [DecidableEq ι]

/-- Evaluation of `blockRestr T m` on a diagonal block entry `⟨m, j⟩`. -/
theorem blockRestr_apply_mk_self (T : ι → Type*) [∀ m, DecidableEq (T m)] (m : ι) (i j : T m) :
    blockRestr T m i ⟨m, j⟩ = if j = i then 1 else 0 := by
  simp [blockRestr_apply]

/-- Evaluation of `blockRestr T m` on an off-diagonal block entry `⟨a, j⟩` with `a ≠ m`. -/
theorem blockRestr_apply_mk_ne (T : ι → Type*) [∀ m, DecidableEq (T m)] {m a : ι}
    (h : a ≠ m) (i : T m) (j : T a) :
    blockRestr T m i ⟨a, j⟩ = 0 := by
  simp [blockRestr_apply, h]

/-- Multiplying a block restriction matrix by its transpose gives the subdomain identity matrix. -/
theorem blockRestr_mul_transpose_same [Fintype ι]
    (T : ι → Type*) [∀ m, Fintype (T m)] [∀ m, DecidableEq (T m)] (m : ι) :
    blockRestr T m * (blockRestr T m)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single i]
    · simp [Matrix.one_apply]
    · intro k _ hki; simp [blockRestr_apply, hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro a _ ham; exact Finset.sum_eq_zero fun k _ ↦ by simp [blockRestr_apply, ham]
  · intro hm; exact (hm (Finset.mem_univ m)).elim

/-- Distinct subdomain block restriction matrices have orthogonal rows. -/
theorem blockRestr_mul_transpose_ne [Fintype ι]
    (T : ι → Type*) [∀ m, Fintype (T m)] [∀ m, DecidableEq (T m)] {m n : ι} (hmn : m ≠ n) :
    blockRestr T m * (blockRestr T n)ᵀ = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : x.1 = m
  · have hxn : x.1 ≠ n := hx ▸ hmn
    simp [blockRestr_apply, hxn]
  · simp [blockRestr_apply, hx]

/-- Entry formula for an embedded block `(blockRestr S m)ᵀ * A * blockRestr T n`. -/
theorem blockRestr_transpose_mul_mul_apply
    (S T : ι → Type*) [∀ m, Fintype (S m)] [∀ m, DecidableEq (S m)]
    [∀ m, Fintype (T m)] [∀ m, DecidableEq (T m)]
    {m n : ι} (A : Matrix (S m) (T n) ℝ) (x : (a : ι) × S a) (y : (a : ι) × T a) :
    ((blockRestr S m)ᵀ * A * blockRestr T n) x y =
      if hx : x.1 = m then if hy : y.1 = n then A (hx ▸ x.2) (hy ▸ y.2) else 0 else 0 := by
  rw [Matrix.mul_apply]
  by_cases hy : y.1 = n
  · rw [Finset.sum_eq_single (hy ▸ y.2)]
    · rw [Matrix.mul_apply]
      by_cases hx : x.1 = m
      · rw [Finset.sum_eq_single (hx ▸ x.2)]
        · simp [blockRestr_apply, hx, hy]
        · intro s _ hs; simp [blockRestr_apply, hx, Ne.symm hs]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · have hzero : ∑ s : S m, (blockRestr S m)ᵀ x s * A s (hy ▸ y.2) = 0 :=
          Finset.sum_eq_zero fun s _ ↦ by simp [blockRestr_apply, hx]
        rw [hzero]; simp [hx]
    · intro t _ ht; simp [blockRestr_apply, hy, Ne.symm ht]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · have hzero : ∑ t : T n, ((blockRestr S m)ᵀ * A) x t * blockRestr T n t y = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by simp [blockRestr_apply, hy]
    rw [hzero]; simp [hy]

/-- Product of two embedded block operators sharing the inner subdomain index `n`. -/
theorem blockRestr_transpose_mul_block_mul [Fintype ι]
    (S T U : ι → Type*) [∀ m, Fintype (S m)] [∀ m, DecidableEq (S m)]
    [∀ m, Fintype (T m)] [∀ m, DecidableEq (T m)] [∀ m, Fintype (U m)] [∀ m, DecidableEq (U m)]
    {m n k : ι} (A : Matrix (S m) (T n) ℝ) (B : Matrix (T n) (U k) ℝ) :
    ((blockRestr S m)ᵀ * A * blockRestr T n) * ((blockRestr T n)ᵀ * B * blockRestr U k) =
      (blockRestr S m)ᵀ * (A * B) * blockRestr U k := by
  calc
    ((blockRestr S m)ᵀ * A * blockRestr T n) * ((blockRestr T n)ᵀ * B * blockRestr U k)
        = (blockRestr S m)ᵀ * A * (blockRestr T n * (blockRestr T n)ᵀ) * B * blockRestr U k := by
          simp only [Matrix.mul_assoc]
    _ = (blockRestr S m)ᵀ * (A * B) * blockRestr U k := by
          rw [blockRestr_mul_transpose_same]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- Product of two embedded block operators with distinct inner subdomain indices vanishes. -/
theorem blockRestr_transpose_mul_block_mul_ne [Fintype ι]
    (S T U : ι → Type*) [∀ m, Fintype (S m)] [∀ m, DecidableEq (S m)]
    [∀ m, Fintype (T m)] [∀ m, DecidableEq (T m)] [∀ m, Fintype (U m)] [∀ m, DecidableEq (U m)]
    {m n n' k : ι} (hnn' : n ≠ n') (A : Matrix (S m) (T n) ℝ) (B : Matrix (T n') (U k) ℝ) :
    ((blockRestr S m)ᵀ * A * blockRestr T n) * ((blockRestr T n')ᵀ * B * blockRestr U k) = 0 := by
  calc
    ((blockRestr S m)ᵀ * A * blockRestr T n) * ((blockRestr T n')ᵀ * B * blockRestr U k)
        = (blockRestr S m)ᵀ * A * (blockRestr T n * (blockRestr T n')ᵀ) * B * blockRestr U k := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by
          rw [blockRestr_mul_transpose_ne T hnn']; simp only [Matrix.mul_zero, Matrix.zero_mul]

end BlockRestriction

section SubdomainSplit

/-- Splitting of the single-subdomain encapsulated SBP boundary bilinear form into exterior
boundary and interior interface contributions. -/
theorem vertStack_sbp_split {Be Bi V : Type*}
    [Fintype Be] [DecidableEq Be] [Fintype Bi] [DecidableEq Bi]
    (Ee : Matrix Be V ℝ) (Ei : Matrix Bi V ℝ) (pe ne : Be → ℝ) (pi ni : Bi → ℝ) :
    (vertStack Ee Ei)ᵀ * Matrix.diagonal (Sum.elim pe pi) *
        Matrix.diagonal (Sum.elim ne ni) * vertStack Ee Ei =
      Eeᵀ * Matrix.diagonal pe * Matrix.diagonal ne * Ee +
        Eiᵀ * Matrix.diagonal pi * Matrix.diagonal ni * Ei := by
  ext u v
  simp only [Matrix.add_apply, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun b _ ↦ by simp [Matrix.diagonal_mul, vertStack_apply_inl]
  · exact Finset.sum_congr rfl fun b _ ↦ by simp [Matrix.diagonal_mul, vertStack_apply_inr]

end SubdomainSplit

section GlobalBlockDiagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entry evaluation of `globalBlockDiag A` at `(x, y)`. -/
@[simp, grind =]
theorem globalBlockDiag_apply {V : ι → Type*} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (A : ∀ m : ι, Matrix (V m) (V m) ℝ) (x y : (m : ι) × V m) :
    globalBlockDiag A x y = if h : y.1 = x.1 then A x.1 x.2 (h ▸ y.2) else 0 := by
  rw [globalBlockDiag_def, Matrix.sum_apply, Finset.sum_eq_single x.1]
  · rw [blockRestr_transpose_mul_mul_apply]; simp
  · intro m _ hmx; rw [blockRestr_transpose_mul_mul_apply]; simp [Ne.symm hmx]
  · intro hx; exact (hx (Finset.mem_univ x.1)).elim

/-- Entry evaluation of `globalBoundaryOp E` at `(x, y)`. -/
@[simp, grind =]
theorem globalBoundaryOp_apply {B V : ι → Type*} [∀ m, Fintype (B m)] [∀ m, DecidableEq (B m)]
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)] (E : ∀ m : ι, Matrix (B m) (V m) ℝ)
    (x : (m : ι) × B m) (y : (m : ι) × V m) :
    globalBoundaryOp E x y = if h : y.1 = x.1 then E x.1 x.2 (h ▸ y.2) else 0 := by
  rw [globalBoundaryOp_def, Matrix.sum_apply, Finset.sum_eq_single x.1]
  · rw [blockRestr_transpose_mul_mul_apply]; simp
  · intro m _ hmx; rw [blockRestr_transpose_mul_mul_apply]; simp [Ne.symm hmx]
  · intro hx; exact (hx (Finset.mem_univ x.1)).elim

/-- Global block-diagonal assembly of diagonal matrices equals `Matrix.diagonal (globalDiag d)`. -/
theorem globalBlockDiag_diagonal {B : ι → Type*} [∀ m, Fintype (B m)] [∀ m, DecidableEq (B m)]
    (d : ∀ m : ι, B m → ℝ) :
    globalBlockDiag (fun m ↦ Matrix.diagonal (d m)) = Matrix.diagonal (globalDiag d) := by
  ext x y
  rw [globalBlockDiag_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp [globalDiag_apply]
  · by_cases h1 : y.1 = x.1
    · have h2 : x.2 ≠ h1 ▸ y.2 := by
        intro heq; apply hxy
        cases x; cases y; dsimp at h1 heq; subst h1; subst heq; rfl
      simp [h1, hxy, h2]
    · simp [h1, hxy]

/-- Transpose commutes with global block-diagonal assembly. -/
theorem globalBlockDiag_transpose {V : ι → Type*} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (A : ∀ m : ι, Matrix (V m) (V m) ℝ) :
    (globalBlockDiag A)ᵀ = globalBlockDiag (fun m ↦ (A m)ᵀ) := by
  rw [globalBlockDiag_def, globalBlockDiag_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Multiplication of global block-diagonal matrices is performed blockwise. -/
theorem globalBlockDiag_mul {V : ι → Type*} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (A B : ∀ m : ι, Matrix (V m) (V m) ℝ) :
    globalBlockDiag A * globalBlockDiag B = globalBlockDiag (fun m ↦ A m * B m) := by
  rw [globalBlockDiag_def, globalBlockDiag_def, globalBlockDiag_def, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single m]
  · exact blockRestr_transpose_mul_block_mul V V V (A m) (B m)
  · intro n _ hnm; exact blockRestr_transpose_mul_block_mul_ne V V V (Ne.symm hnm) (A m) (B n)
  · intro hm; exact (hm (Finset.mem_univ m)).elim

/-- Blockwise assembly of the global uncoupled derivative operator `P⁻¹ Qbar = Dbar` for diagonal
volume quadrature weights `pV`. -/
theorem globalBlockDiag_inv_mul {V : ι → Type*} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (pV : ∀ m : ι, V m → ℝ) (Q : ∀ m : ι, Matrix (V m) (V m) ℝ) :
    Matrix.diagonal (fun x ↦ (globalDiag pV x)⁻¹) * globalBlockDiag Q =
      globalBlockDiag (fun m ↦ Matrix.diagonal (fun i ↦ (pV m i)⁻¹) * Q m) := by
  have hdiag : (fun x ↦ (globalDiag pV x)⁻¹) = globalDiag (fun m i ↦ (pV m i)⁻¹) := rfl
  rw [hdiag, ← globalBlockDiag_diagonal, globalBlockDiag_mul]

/-- Global boundary bilinear form assembled from per-subdomain boundary projection matrices and
diagonal weights. -/
theorem globalBoundaryOp_bilinear {B V : ι → Type*}
    [∀ m, Fintype (B m)] [∀ m, DecidableEq (B m)] [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (E : ∀ m : ι, Matrix (B m) (V m) ℝ) (p n : ∀ m : ι, B m → ℝ) :
    (globalBoundaryOp E)ᵀ * Matrix.diagonal (globalDiag p) *
        Matrix.diagonal (globalDiag n) * globalBoundaryOp E =
      globalBlockDiag
        (fun m ↦ (E m)ᵀ * Matrix.diagonal (p m) * Matrix.diagonal (n m) * E m) := by
  ext x y
  simp only [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, globalBlockDiag_apply]
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  by_cases hxy : y.1 = x.1
  · simp only [hxy, ↓reduceDIte]
    rw [Finset.sum_eq_single x.1]
    · rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [Matrix.diagonal_mul, globalBoundaryOp_apply, globalDiag_apply, hxy]
    · intro m _ hmx
      exact Finset.sum_eq_zero fun b _ ↦ by
        simp [Matrix.transpose_apply, globalBoundaryOp_apply, Ne.symm hmx]
    · intro hx; exact (hx (Finset.mem_univ x.1)).elim
  · simp only [hxy, ↓reduceDIte]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hmx : x.1 = m
    · have hym : y.1 ≠ m := fun h ↦ hxy (h.trans hmx.symm)
      simp [Matrix.diagonal_mul, globalBoundaryOp_apply, hym]
    · simp [Matrix.transpose_apply, globalBoundaryOp_apply, hmx]

/-- Global uncoupled SBP identity assembled from per-subdomain split SBP identities. -/
theorem globalBlockDiag_sbp_split {V Be Bi : ι → Type*}
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    [∀ m, Fintype (Be m)] [∀ m, DecidableEq (Be m)]
    [∀ m, Fintype (Bi m)] [∀ m, DecidableEq (Bi m)]
    (Q : ∀ m : ι, Matrix (V m) (V m) ℝ)
    (Ee : ∀ m : ι, Matrix (Be m) (V m) ℝ) (Ei : ∀ m : ι, Matrix (Bi m) (V m) ℝ)
    (pe ne : ∀ m : ι, Be m → ℝ) (pi ni : ∀ m : ι, Bi m → ℝ)
    (hsbp : ∀ m : ι,
      Q m + (Q m)ᵀ =
        (Ee m)ᵀ * Matrix.diagonal (pe m) * Matrix.diagonal (ne m) * Ee m +
          (Ei m)ᵀ * Matrix.diagonal (pi m) * Matrix.diagonal (ni m) * Ei m) :
    globalBlockDiag Q + (globalBlockDiag Q)ᵀ =
      (globalBoundaryOp Ee)ᵀ * Matrix.diagonal (globalDiag pe) *
          Matrix.diagonal (globalDiag ne) * globalBoundaryOp Ee +
        (globalBoundaryOp Ei)ᵀ * Matrix.diagonal (globalDiag pi) *
          Matrix.diagonal (globalDiag ni) * globalBoundaryOp Ei := by
  rw [globalBlockDiag_transpose, globalBoundaryOp_bilinear, globalBoundaryOp_bilinear]
  rw [globalBlockDiag_def, globalBlockDiag_def, globalBlockDiag_def, globalBlockDiag_def]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Matrix.add_mul, ← Matrix.mul_add, hsbp m, Matrix.mul_add, Matrix.add_mul]

end GlobalBlockDiagonal

section CoupledAnsatz

variable {Vtot Betot Bitot : Type*}
variable [Fintype Bitot] [DecidableEq Bitot]

/-- Symmetric part of the coupled multi-block ansatz `coupledQ`. -/
theorem coupledQ_add_transpose [Fintype Betot] [DecidableEq Betot]
    (Qbar : Matrix Vtot Vtot ℝ) (Ee : Matrix Betot Vtot ℝ) (Ei : Matrix Bitot Vtot ℝ)
    (pe ne : Betot → ℝ) (pi ni : Bitot → ℝ) (Nstar : Matrix Bitot Bitot ℝ)
    (hQbar : Qbar + Qbarᵀ =
      Eeᵀ * Matrix.diagonal pe * Matrix.diagonal ne * Ee +
        Eiᵀ * Matrix.diagonal pi * Matrix.diagonal ni * Ei) :
    coupledQ Qbar Ei pi ni Nstar + (coupledQ Qbar Ei pi ni Nstar)ᵀ =
      Eeᵀ * Matrix.diagonal pe * Matrix.diagonal ne * Ee +
        (1 / 2 : ℝ) •
          (Eiᵀ * (Matrix.diagonal pi * Nstar + (Matrix.diagonal pi * Nstar)ᵀ) * Ei) := by
  have hDcomm :
      (Matrix.diagonal pi * Matrix.diagonal ni)ᵀ = Matrix.diagonal pi * Matrix.diagonal ni := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_transpose]
  have hterm :
      (Eiᵀ * Matrix.diagonal pi * (Matrix.diagonal ni - Nstar) * Ei)ᵀ =
        Eiᵀ * (Matrix.diagonal pi * Matrix.diagonal ni - (Matrix.diagonal pi * Nstar)ᵀ) * Ei := by
    calc
      (Eiᵀ * Matrix.diagonal pi * (Matrix.diagonal ni - Nstar) * Ei)ᵀ
          = Eiᵀ * (Matrix.diagonal pi * (Matrix.diagonal ni - Nstar))ᵀ * Ei := by
            rw [Matrix.mul_assoc Eiᵀ (Matrix.diagonal pi), Matrix.transpose_mul,
              Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Eiᵀ * (Matrix.diagonal pi * Matrix.diagonal ni - (Matrix.diagonal pi * Nstar)ᵀ) * Ei := by
            rw [Matrix.mul_sub, Matrix.transpose_sub, hDcomm]
  rw [coupledQ_def, Matrix.transpose_sub, Matrix.transpose_smul, hterm]
  have hinner :
      Matrix.diagonal pi * (Matrix.diagonal ni - Nstar) +
          (Matrix.diagonal pi * Matrix.diagonal ni - (Matrix.diagonal pi * Nstar)ᵀ) =
        (2 : ℝ) • (Matrix.diagonal pi * Matrix.diagonal ni) -
          (Matrix.diagonal pi * Nstar + (Matrix.diagonal pi * Nstar)ᵀ) := by
    rw [Matrix.mul_sub, two_smul]; abel
  have hmid :
      Eiᵀ * Matrix.diagonal pi * (Matrix.diagonal ni - Nstar) * Ei +
          Eiᵀ * (Matrix.diagonal pi * Matrix.diagonal ni - (Matrix.diagonal pi * Nstar)ᵀ) * Ei =
        (2 : ℝ) • (Eiᵀ * Matrix.diagonal pi * Matrix.diagonal ni * Ei) -
          Eiᵀ * (Matrix.diagonal pi * Nstar + (Matrix.diagonal pi * Nstar)ᵀ) * Ei := by
    calc
      Eiᵀ * Matrix.diagonal pi * (Matrix.diagonal ni - Nstar) * Ei +
          Eiᵀ * (Matrix.diagonal pi * Matrix.diagonal ni - (Matrix.diagonal pi * Nstar)ᵀ) * Ei
          = Eiᵀ * (Matrix.diagonal pi * (Matrix.diagonal ni - Nstar) +
              (Matrix.diagonal pi * Matrix.diagonal ni - (Matrix.diagonal pi * Nstar)ᵀ)) * Ei := by
            simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
      _ = (2 : ℝ) • (Eiᵀ * Matrix.diagonal pi * Matrix.diagonal ni * Ei) -
            Eiᵀ * (Matrix.diagonal pi * Nstar + (Matrix.diagonal pi * Nstar)ᵀ) * Ei := by
            rw [hinner]
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_assoc]
  have hadd :
      Qbar - (1 / 2 : ℝ) • (Eiᵀ * Matrix.diagonal pi * (Matrix.diagonal ni - Nstar) * Ei) +
          (Qbarᵀ - (1 / 2 : ℝ) •
            (Eiᵀ * (Matrix.diagonal pi * Matrix.diagonal ni -
              (Matrix.diagonal pi * Nstar)ᵀ) * Ei)) =
        (Qbar + Qbarᵀ) -
          (1 / 2 : ℝ) •
            (Eiᵀ * Matrix.diagonal pi * (Matrix.diagonal ni - Nstar) * Ei +
              Eiᵀ * (Matrix.diagonal pi * Matrix.diagonal ni -
                (Matrix.diagonal pi * Nstar)ᵀ) * Ei) := by
    rw [smul_add]; abel
  rw [hadd, hQbar, hmid, smul_sub, smul_smul]; norm_num; abel

/-- If `P^i N^*` is skew-symmetric, then the coupled operator `coupledQ` satisfies the global
encapsulated SBP identity with respect to the exterior boundary alone. -/
theorem coupledQ_sbp_of_skew [Fintype Betot] [DecidableEq Betot]
    (Qbar : Matrix Vtot Vtot ℝ) (Ee : Matrix Betot Vtot ℝ) (Ei : Matrix Bitot Vtot ℝ)
    (pe ne : Betot → ℝ) (pi ni : Bitot → ℝ) (Nstar : Matrix Bitot Bitot ℝ)
    (hQbar : Qbar + Qbarᵀ =
      Eeᵀ * Matrix.diagonal pe * Matrix.diagonal ne * Ee +
        Eiᵀ * Matrix.diagonal pi * Matrix.diagonal ni * Ei)
    (hskew : Matrix.diagonal pi * Nstar + (Matrix.diagonal pi * Nstar)ᵀ = 0) :
    coupledQ Qbar Ei pi ni Nstar + (coupledQ Qbar Ei pi ni Nstar)ᵀ =
      Eeᵀ * Matrix.diagonal pe * Matrix.diagonal ne * Ee := by
  rw [coupledQ_add_transpose Qbar Ee Ei pe ne pi ni Nstar hQbar, hskew]; simp

/-- Necessary and sufficient criterion for the coupled operator `coupledQ` to satisfy the global
encapsulated SBP identity with respect to the exterior boundary alone: the symmetric part of the
projected interface coupling `(E^i)ᵀ (P^i N^* + (P^i N^*)ᵀ) E^i` must vanish. -/
theorem coupledQ_sbp_iff [Fintype Betot] [DecidableEq Betot]
    (Qbar : Matrix Vtot Vtot ℝ) (Ee : Matrix Betot Vtot ℝ) (Ei : Matrix Bitot Vtot ℝ)
    (pe ne : Betot → ℝ) (pi ni : Bitot → ℝ) (Nstar : Matrix Bitot Bitot ℝ)
    (hQbar : Qbar + Qbarᵀ =
      Eeᵀ * Matrix.diagonal pe * Matrix.diagonal ne * Ee +
        Eiᵀ * Matrix.diagonal pi * Matrix.diagonal ni * Ei) :
    coupledQ Qbar Ei pi ni Nstar + (coupledQ Qbar Ei pi ni Nstar)ᵀ =
        Eeᵀ * Matrix.diagonal pe * Matrix.diagonal ne * Ee ↔
      Eiᵀ * (Matrix.diagonal pi * Nstar + (Matrix.diagonal pi * Nstar)ᵀ) * Ei = 0 := by
  rw [coupledQ_add_transpose Qbar Ee Ei pe ne pi ni Nstar hQbar, add_eq_left, smul_eq_zero]
  simp

end CoupledAnsatz

section InterfaceCoupling

/-- Symmetry of the pairwise IPP condition under exchanging the two opposing faces. -/
theorem IsIPP.symm {B₁ B₂ : Type*} [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    {p₁ : B₁ → ℝ} {p₂ : B₂ → ℝ} {I₁₂ : Matrix B₂ B₁ ℝ} {I₂₁ : Matrix B₁ B₂ ℝ}
    (h : IsIPP p₁ p₂ I₁₂ I₂₁) : IsIPP p₂ p₁ I₂₁ I₁₂ := by
  rw [isIPP_iff] at h ⊢
  have ht := congrArg Matrix.transpose h
  rw [Matrix.transpose_transpose] at ht
  exact ht.symm

section ManyToMany

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Many-to-many interface coupling matrix `N^*` assembled from adjacent subdomain pairs
`n ∈ adj m` and interface interpolation/projection operators `Iop n m : Matrix (Bi m) (Bi n) ℝ`. -/
noncomputable def interfaceCoupling {Bi : ι → Type*}
    [∀ m, Fintype (Bi m)] [∀ m, DecidableEq (Bi m)]
    (adj : ι → Finset ι) (ni : ∀ m : ι, Bi m → ℝ)
    (Iop : ∀ n m : ι, Matrix (Bi m) (Bi n) ℝ) :
    Matrix ((m : ι) × Bi m) ((m : ι) × Bi m) ℝ :=
  ∑ m : ι, ∑ n ∈ adj m,
    (1 / 2 : ℝ) •
      ((blockRestr Bi m)ᵀ * (Matrix.diagonal (ni m) * Iop n m - Iop n m * Matrix.diagonal (ni n)) *
        blockRestr Bi n)

theorem interfaceCoupling_def {Bi : ι → Type*} [∀ m, Fintype (Bi m)] [∀ m, DecidableEq (Bi m)]
    (adj : ι → Finset ι) (ni : ∀ m : ι, Bi m → ℝ) (Iop : ∀ n m : ι, Matrix (Bi m) (Bi n) ℝ) :
    interfaceCoupling adj ni Iop =
      ∑ m : ι, ∑ n ∈ adj m,
        (1 / 2 : ℝ) •
          ((blockRestr Bi m)ᵀ *
            (Matrix.diagonal (ni m) * Iop n m - Iop n m * Matrix.diagonal (ni n)) *
            blockRestr Bi n) := by rfl

@[simp, grind =]
theorem interfaceCoupling_apply {Bi : ι → Type*} [∀ m, Fintype (Bi m)] [∀ m, DecidableEq (Bi m)]
    (adj : ι → Finset ι) (ni : ∀ m : ι, Bi m → ℝ) (Iop : ∀ n m : ι, Matrix (Bi m) (Bi n) ℝ)
    (x y : (m : ι) × Bi m) :
    interfaceCoupling adj ni Iop x y =
      if y.1 ∈ adj x.1 then
        (1 / 2 : ℝ) * (ni x.1 x.2 * Iop y.1 x.1 x.2 y.2 - Iop y.1 x.1 x.2 y.2 * ni y.1 y.2)
      else 0 := by
  rw [interfaceCoupling_def, Matrix.sum_apply, Finset.sum_eq_single x.1]
  · rw [Matrix.sum_apply]
    by_cases hmem : y.1 ∈ adj x.1
    · rw [Finset.sum_eq_single y.1]
      · simp [blockRestr_transpose_mul_mul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, hmem]
      · intro n _ hny; simp [blockRestr_transpose_mul_mul_apply, Ne.symm hny]
      · intro hy; exact (hy hmem).elim
    · simp only [hmem, ↓reduceIte]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hyn : y.1 ≠ n := fun h ↦ hmem (h ▸ hn)
      simp [blockRestr_transpose_mul_mul_apply, hyn]
  · intro m _ hmx
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun n _ ↦ by simp [blockRestr_transpose_mul_mul_apply, Ne.symm hmx]
  · intro hx; exact (hx (Finset.mem_univ x.1)).elim

/-- Under symmetric adjacency and the pairwise IPP condition, `P^i N^*` is skew-symmetric. -/
theorem globalPi_mul_interfaceCoupling_skew {Bi : ι → Type*}
    [∀ m, Fintype (Bi m)] [∀ m, DecidableEq (Bi m)]
    (adj : ι → Finset ι) (pi ni : ∀ m : ι, Bi m → ℝ)
    (Iop : ∀ n m : ι, Matrix (Bi m) (Bi n) ℝ)
    (hadj : ∀ m n, n ∈ adj m ↔ m ∈ adj n)
    (hipp : ∀ m, ∀ n ∈ adj m, IsIPP (pi m) (pi n) (Iop m n) (Iop n m)) :
    Matrix.diagonal (globalDiag pi) * interfaceCoupling adj ni Iop +
        (Matrix.diagonal (globalDiag pi) * interfaceCoupling adj ni Iop)ᵀ = 0 := by
  ext x y
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.zero_apply,
    globalDiag_apply, interfaceCoupling_apply]
  by_cases hmem : y.1 ∈ adj x.1
  · have hmem' : x.1 ∈ adj y.1 := (hadj x.1 y.1).mp hmem
    have hip := (isIPP_iff _ _ _ _).mp (hipp x.1 y.1 hmem).symm
    have hentry : pi x.1 x.2 * Iop y.1 x.1 x.2 y.2 = pi y.1 y.2 * Iop x.1 y.1 y.2 x.2 := by
      have h := congrFun (congrFun hip x.2) y.2
      simpa only [Matrix.transpose_apply, Matrix.diagonal_mul] using h
    simp only [hmem, hmem', ↓reduceIte]
    calc
      pi x.1 x.2 * ((1 / 2 : ℝ) * (ni x.1 x.2 * Iop y.1 x.1 x.2 y.2 -
          Iop y.1 x.1 x.2 y.2 * ni y.1 y.2)) +
        pi y.1 y.2 * ((1 / 2 : ℝ) * (ni y.1 y.2 * Iop x.1 y.1 y.2 x.2 -
          Iop x.1 y.1 y.2 x.2 * ni x.1 x.2))
          = (1 / 2 : ℝ) * (ni x.1 x.2 - ni y.1 y.2) *
              (pi x.1 x.2 * Iop y.1 x.1 x.2 y.2 - pi y.1 y.2 * Iop x.1 y.1 y.2 x.2) := by ring
      _ = 0 := by rw [hentry]; ring
  · have hmem' : x.1 ∉ adj y.1 := fun h ↦ hmem ((hadj x.1 y.1).mpr h)
    simp [hmem, hmem']

/-- Main multi-block encapsulated generalized SBP theorem: assembling per-subdomain split SBP
operators with a symmetric adjacency graph and pairwise IPP interface coupling operators produces
a global undivided difference matrix satisfying the encapsulated SBP identity on the exterior
boundary alone. -/
theorem multiBlock_sbp {V Be Bi : ι → Type*}
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    [∀ m, Fintype (Be m)] [∀ m, DecidableEq (Be m)]
    [∀ m, Fintype (Bi m)] [∀ m, DecidableEq (Bi m)]
    (Q : ∀ m : ι, Matrix (V m) (V m) ℝ)
    (Ee : ∀ m : ι, Matrix (Be m) (V m) ℝ) (Ei : ∀ m : ι, Matrix (Bi m) (V m) ℝ)
    (pe ne : ∀ m : ι, Be m → ℝ) (pi ni : ∀ m : ι, Bi m → ℝ)
    (adj : ι → Finset ι) (Iop : ∀ n m : ι, Matrix (Bi m) (Bi n) ℝ)
    (hsbp : ∀ m : ι,
      Q m + (Q m)ᵀ =
        (Ee m)ᵀ * Matrix.diagonal (pe m) * Matrix.diagonal (ne m) * Ee m +
          (Ei m)ᵀ * Matrix.diagonal (pi m) * Matrix.diagonal (ni m) * Ei m)
    (hadj : ∀ m n, n ∈ adj m ↔ m ∈ adj n)
    (hipp : ∀ m, ∀ n ∈ adj m, IsIPP (pi m) (pi n) (Iop m n) (Iop n m)) :
    coupledQ (globalBlockDiag Q) (globalBoundaryOp Ei) (globalDiag pi) (globalDiag ni)
        (interfaceCoupling adj ni Iop) +
      (coupledQ (globalBlockDiag Q) (globalBoundaryOp Ei) (globalDiag pi) (globalDiag ni)
        (interfaceCoupling adj ni Iop))ᵀ =
      (globalBoundaryOp Ee)ᵀ * Matrix.diagonal (globalDiag pe) *
        Matrix.diagonal (globalDiag ne) * globalBoundaryOp Ee :=
  coupledQ_sbp_of_skew
    (globalBlockDiag Q) (globalBoundaryOp Ee) (globalBoundaryOp Ei)
    (globalDiag pe) (globalDiag ne) (globalDiag pi) (globalDiag ni)
    (interfaceCoupling adj ni Iop)
    (globalBlockDiag_sbp_split Q Ee Ei pe ne pi ni hsbp)
    (globalPi_mul_interfaceCoupling_skew adj pi ni Iop hadj hipp)

/-- Positivity of the assembled global volume quadrature norm and the encapsulated SBP identity
for the global multi-block derivative operator `D = P⁻¹ Q`. -/
theorem multiBlock_sbp_diff {V Be Bi : ι → Type*}
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    [∀ m, Fintype (Be m)] [∀ m, DecidableEq (Be m)]
    [∀ m, Fintype (Bi m)] [∀ m, DecidableEq (Bi m)]
    (pV : ∀ m : ι, V m → ℝ) (Q : ∀ m : ι, Matrix (V m) (V m) ℝ)
    (Ee : ∀ m : ι, Matrix (Be m) (V m) ℝ) (Ei : ∀ m : ι, Matrix (Bi m) (V m) ℝ)
    (pe ne : ∀ m : ι, Be m → ℝ) (pi ni : ∀ m : ι, Bi m → ℝ)
    (adj : ι → Finset ι) (Iop : ∀ n m : ι, Matrix (Bi m) (Bi n) ℝ)
    (hpV : ∀ m i, 0 < pV m i)
    (hsbp : ∀ m : ι,
      Q m + (Q m)ᵀ =
        (Ee m)ᵀ * Matrix.diagonal (pe m) * Matrix.diagonal (ne m) * Ee m +
          (Ei m)ᵀ * Matrix.diagonal (pi m) * Matrix.diagonal (ni m) * Ei m)
    (hadj : ∀ m n, n ∈ adj m ↔ m ∈ adj n)
    (hipp : ∀ m, ∀ n ∈ adj m, IsIPP (pi m) (pi n) (Iop m n) (Iop n m)) :
    (∀ x, 0 < globalDiag pV x) ∧
      let P : Matrix ((m : ι) × V m) ((m : ι) × V m) ℝ := Matrix.diagonal (globalDiag pV)
      let Qglob := coupledQ (globalBlockDiag Q) (globalBoundaryOp Ei) (globalDiag pi)
        (globalDiag ni) (interfaceCoupling adj ni Iop)
      let D := Matrix.diagonal (fun x ↦ (globalDiag pV x)⁻¹) * Qglob
      P * D + (P * D)ᵀ =
        (globalBoundaryOp Ee)ᵀ * Matrix.diagonal (globalDiag pe) *
          Matrix.diagonal (globalDiag ne) * globalBoundaryOp Ee := by
  refine ⟨fun x ↦ hpV x.1 x.2, ?_⟩
  dsimp only
  have hPD :
      Matrix.diagonal (globalDiag pV) *
          (Matrix.diagonal (fun x ↦ (globalDiag pV x)⁻¹) *
            coupledQ (globalBlockDiag Q) (globalBoundaryOp Ei) (globalDiag pi) (globalDiag ni)
              (interfaceCoupling adj ni Iop)) =
        coupledQ (globalBlockDiag Q) (globalBoundaryOp Ei) (globalDiag pi) (globalDiag ni)
          (interfaceCoupling adj ni Iop) := by
    rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have h1 : (fun x ↦ globalDiag pV x * (globalDiag pV x)⁻¹) = fun _ ↦ (1 : ℝ) := by
      funext x; exact mul_inv_cancel₀ (ne_of_gt (hpV x.1 x.2))
    rw [h1, Matrix.diagonal_one, Matrix.one_mul]
  rw [hPD]
  exact multiBlock_sbp Q Ee Ei pe ne pi ni adj Iop hsbp hadj hipp

/-- Assembled multi-block derivative operator `D = P⁻¹ Q` satisfies the full diagonal-norm
generalized SBP operator predicate `IsGeneralizedSBPOp` on the global exterior boundary. -/
theorem multiBlock_isGeneralizedSBPOp {V Be Bi : ι → Type*}
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    [∀ m, Fintype (Be m)] [∀ m, DecidableEq (Be m)]
    [∀ m, Fintype (Bi m)] [∀ m, DecidableEq (Bi m)]
    (pV : ∀ m : ι, V m → ℝ) (Q : ∀ m : ι, Matrix (V m) (V m) ℝ)
    (Ee : ∀ m : ι, Matrix (Be m) (V m) ℝ) (Ei : ∀ m : ι, Matrix (Bi m) (V m) ℝ)
    (pe ne : ∀ m : ι, Be m → ℝ) (pi ni : ∀ m : ι, Bi m → ℝ)
    (adj : ι → Finset ι) (Iop : ∀ n m : ι, Matrix (Bi m) (Bi n) ℝ)
    (hpV : ∀ m i, 0 < pV m i)
    (hpe : ∀ m b, 0 < pe m b)
    (hsbp : ∀ m : ι,
      Q m + (Q m)ᵀ =
        (Ee m)ᵀ * Matrix.diagonal (pe m) * Matrix.diagonal (ne m) * Ee m +
          (Ei m)ᵀ * Matrix.diagonal (pi m) * Matrix.diagonal (ni m) * Ei m)
    (hadj : ∀ m n, n ∈ adj m ↔ m ∈ adj n)
    (hipp : ∀ m, ∀ n ∈ adj m, IsIPP (pi m) (pi n) (Iop m n) (Iop n m)) :
    IsGeneralizedSBPOp (globalDiag pV)
      (Matrix.diagonal (fun x ↦ (globalDiag pV x)⁻¹) *
        coupledQ (globalBlockDiag Q) (globalBoundaryOp Ei) (globalDiag pi)
          (globalDiag ni) (interfaceCoupling adj ni Iop))
      (globalBoundaryOp Ee) (globalDiag pe) (globalDiag ne) := by
  obtain ⟨hpV', hQ⟩ := multiBlock_sbp_diff pV Q Ee Ei pe ne pi ni adj Iop hpV hsbp hadj hipp
  exact ⟨hpV', fun x ↦ hpe x.1 x.2, hQ⟩

end ManyToMany

end InterfaceCoupling

section CurvilinearIPP

/-- Curvilinear rescaling of a reference-domain interface operator `Ihat : Matrix B₂ B₁ ℝ`
by surface stretching factors `jFrom` on `B₁` and `jTo` on `B₂`. -/
noncomputable def scaledInterfaceOp {B₁ B₂ : Type*}
    [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    (jFrom : B₁ → ℝ) (jTo : B₂ → ℝ) (Ihat : Matrix B₂ B₁ ℝ) : Matrix B₂ B₁ ℝ :=
  Matrix.diagonal (fun k ↦ (Real.sqrt (jTo k))⁻¹) * Ihat *
    Matrix.diagonal (fun l ↦ Real.sqrt (jFrom l))

theorem scaledInterfaceOp_def {B₁ B₂ : Type*}
    [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    (jFrom : B₁ → ℝ) (jTo : B₂ → ℝ) (Ihat : Matrix B₂ B₁ ℝ) :
    scaledInterfaceOp jFrom jTo Ihat =
      Matrix.diagonal (fun k ↦ (Real.sqrt (jTo k))⁻¹) * Ihat *
        Matrix.diagonal (fun l ↦ Real.sqrt (jFrom l)) := by rfl

@[simp, grind =]
theorem scaledInterfaceOp_apply {B₁ B₂ : Type*}
    [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    (jFrom : B₁ → ℝ) (jTo : B₂ → ℝ) (Ihat : Matrix B₂ B₁ ℝ) (k : B₂) (l : B₁) :
    scaledInterfaceOp jFrom jTo Ihat k l =
      (Real.sqrt (jTo k))⁻¹ * Ihat k l * Real.sqrt (jFrom l) := by
  simp [scaledInterfaceOp_def, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Curvilinear rescaling preserves the pairwise IPP property when the stretching factors are
strictly positive. -/
theorem isIPP_scaledInterfaceOp {B₁ B₂ : Type*}
    [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    (j₁ pHat₁ : B₁ → ℝ) (j₂ pHat₂ : B₂ → ℝ)
    (Ihat₁₂ : Matrix B₂ B₁ ℝ) (Ihat₂₁ : Matrix B₁ B₂ ℝ)
    (hj₁ : ∀ k, 0 < j₁ k) (hj₂ : ∀ l, 0 < j₂ l)
    (hIPP : IsIPP pHat₁ pHat₂ Ihat₁₂ Ihat₂₁) :
    IsIPP (fun k ↦ j₁ k * pHat₁ k) (fun l ↦ j₂ l * pHat₂ l)
      (scaledInterfaceOp j₁ j₂ Ihat₁₂) (scaledInterfaceOp j₂ j₁ Ihat₂₁) := by
  rw [isIPP_iff] at hIPP ⊢
  ext l k
  have hentry : pHat₂ l * Ihat₁₂ l k = pHat₁ k * Ihat₂₁ k l := by
    have h := congrFun (congrFun hIPP l) k
    simpa only [Matrix.transpose_apply, Matrix.diagonal_mul] using h
  simp only [Matrix.transpose_apply, Matrix.diagonal_mul, scaledInterfaceOp_apply]
  have hs₁ : Real.sqrt (j₁ k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hj₁ k))
  have hs₂ : Real.sqrt (j₂ l) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hj₂ l))
  have hmul₁ : j₁ k * (Real.sqrt (j₁ k))⁻¹ = Real.sqrt (j₁ k) := by
    calc
      j₁ k * (Real.sqrt (j₁ k))⁻¹ = Real.sqrt (j₁ k) * Real.sqrt (j₁ k) * (Real.sqrt (j₁ k))⁻¹ := by
        rw [Real.mul_self_sqrt (le_of_lt (hj₁ k))]
      _ = Real.sqrt (j₁ k) := by rw [mul_assoc, mul_inv_cancel₀ hs₁, mul_one]
  have hmul₂ : j₂ l * (Real.sqrt (j₂ l))⁻¹ = Real.sqrt (j₂ l) := by
    calc
      j₂ l * (Real.sqrt (j₂ l))⁻¹ = Real.sqrt (j₂ l) * Real.sqrt (j₂ l) * (Real.sqrt (j₂ l))⁻¹ := by
        rw [Real.mul_self_sqrt (le_of_lt (hj₂ l))]
      _ = Real.sqrt (j₂ l) := by rw [mul_assoc, mul_inv_cancel₀ hs₂, mul_one]
  calc
    j₂ l * pHat₂ l * ((Real.sqrt (j₂ l))⁻¹ * Ihat₁₂ l k * Real.sqrt (j₁ k))
        = (j₂ l * (Real.sqrt (j₂ l))⁻¹) * (pHat₂ l * Ihat₁₂ l k) * Real.sqrt (j₁ k) := by ring
    _ = Real.sqrt (j₂ l) * (pHat₁ k * Ihat₂₁ k l) * Real.sqrt (j₁ k) := by rw [hmul₂, hentry]
    _ = (j₁ k * (Real.sqrt (j₁ k))⁻¹) * (pHat₁ k * Ihat₂₁ k l) * Real.sqrt (j₂ l) := by
          rw [hmul₁]; ring
    _ = j₁ k * pHat₁ k * ((Real.sqrt (j₁ k))⁻¹ * Ihat₂₁ k l * Real.sqrt (j₂ l)) := by ring

end CurvilinearIPP

end Papers.arxiv_2305_18195
