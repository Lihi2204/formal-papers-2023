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

public import Papers.arxiv_2305_18195.MultiBlock
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matrix-Free Multi-Block Implementation and Non-Conforming Witness

This file formalizes Section 4.1 (`encaps_gsbp.tex`, lines 628–671) of `arXiv:2305.18195v1` on
matrix-free implementations of encapsulated multi-block generalized summation-by-parts (SBP)
operators, together with a concrete variable-size two-block non-conforming witness.

## Main declarations

* `Papers.arxiv_2305_18195.blockDiagCoupledPart`, `coupledQ_eq_matrixFree`: splitting of
  `coupledQ` into its block-diagonal part `Qbarbar` and skew-symmetric off-diagonal outer product.
* `Papers.arxiv_2305_18195.globalInterfaceInterp`, `interfaceCoupling_eq_commutator`: compact
  commutator form `N^* = 1/2 (N^i I^i - I^i N^i)` of the interface coupling matrix.
* `Papers.arxiv_2305_18195.blockDiagCoupledPart_curvi_x`, `blockDiagCoupledPart_curvi_y`,
  `globalBlockDiag_curvi_x`, `globalBlockDiag_curvi_y`: curvilinear rewrite of `Qbarbar_x` and
  `Qbarbar_y` cancelling interior interface surface metric terms both per subdomain and across
  the assembled multi-block mesh.
* `Papers.arxiv_2305_18195.twoBlockNonConforming_sbp`,
  `Papers.arxiv_2305_18195.twoBlockNonConforming_isGeneralizedSBPOp`: concrete variable-size
  two-block non-conforming witness (`Fin 2` / `Fin 3` volume grids, `Fin 1` / `Fin 2` interface
  grids) jointly inhabiting all hypotheses of `multiBlock_sbp_diff` and
  `multiBlock_isGeneralizedSBPOp`.

## Source correspondence

Formalizes Section 4.1 (`encaps_gsbp.tex`, lines 628–671):
* `blockDiagCoupledPart`, `coupledQ_eq_matrixFree` ↔ `\label{eq:SBP_multiblock_alt}`,
  `\label{eq:Q_bar_bar}`
* `globalInterfaceInterp`, `interfaceCoupling_eq_commutator` ↔ `\label{eq:SBP_multiblock_corr_alt}`
* `blockDiagCoupledPart_curvi_x`, `blockDiagCoupledPart_curvi_y`, `globalBlockDiag_curvi_x`,
  `globalBlockDiag_curvi_y` ↔ `\label{eq:Q_bar_bar_curvi}`
-/

public section

namespace Papers.arxiv_2305_18195

open Matrix
open scoped BigOperators

section MatrixFree

/-- Block-diagonal part `Qbarbar = Qbar - 1/2 * Eiᵀ * P^i * N^i * Ei` of the coupled multi-block
operator. -/
noncomputable def blockDiagCoupledPart {Vtot Bitot : Type*} [Fintype Bitot] [DecidableEq Bitot]
    (Qbar : Matrix Vtot Vtot ℝ) (Ei : Matrix Bitot Vtot ℝ)
    (pi ni : Bitot → ℝ) : Matrix Vtot Vtot ℝ :=
  Qbar - (1 / 2 : ℝ) • (Eiᵀ * Matrix.diagonal pi * Matrix.diagonal ni * Ei)

theorem blockDiagCoupledPart_def {Vtot Bitot : Type*} [Fintype Bitot] [DecidableEq Bitot]
    (Qbar : Matrix Vtot Vtot ℝ) (Ei : Matrix Bitot Vtot ℝ) (pi ni : Bitot → ℝ) :
    blockDiagCoupledPart Qbar Ei pi ni =
      Qbar - (1 / 2 : ℝ) • (Eiᵀ * Matrix.diagonal pi * Matrix.diagonal ni * Ei) := by rfl

@[simp, grind =]
theorem blockDiagCoupledPart_apply {Vtot Bitot : Type*} [Fintype Bitot] [DecidableEq Bitot]
    (Qbar : Matrix Vtot Vtot ℝ) (Ei : Matrix Bitot Vtot ℝ) (pi ni : Bitot → ℝ) (u v : Vtot) :
    blockDiagCoupledPart Qbar Ei pi ni u v =
      Qbar u v - (1 / 2 : ℝ) * (Eiᵀ * Matrix.diagonal pi * Matrix.diagonal ni * Ei) u v := by rfl

/-- Matrix-free splitting of `coupledQ` into its block-diagonal part `blockDiagCoupledPart` and
its skew-symmetric off-diagonal interface outer product. -/
theorem coupledQ_eq_matrixFree {Vtot Bitot : Type*} [Fintype Bitot] [DecidableEq Bitot]
    (Qbar : Matrix Vtot Vtot ℝ) (Ei : Matrix Bitot Vtot ℝ)
    (pi ni : Bitot → ℝ) (Nstar : Matrix Bitot Bitot ℝ) :
    coupledQ Qbar Ei pi ni Nstar =
      blockDiagCoupledPart Qbar Ei pi ni +
        (1 / 2 : ℝ) • (Eiᵀ * Matrix.diagonal pi * Nstar * Ei) := by
  rw [coupledQ_def, blockDiagCoupledPart_def]
  have hsplit :
      Eiᵀ * Matrix.diagonal pi * (Matrix.diagonal ni - Nstar) * Ei =
        Eiᵀ * Matrix.diagonal pi * Matrix.diagonal ni * Ei -
          Eiᵀ * Matrix.diagonal pi * Nstar * Ei := by rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsplit, smul_sub]; abel

/-- Global off-diagonal interface interpolation/projection operator `I^i` assembled over all
adjacent subdomain pairs. -/
def globalInterfaceInterp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Bi : ι → Type*} [∀ m, Fintype (Bi m)] [∀ m, DecidableEq (Bi m)]
    (adj : ι → Finset ι) (Iop : ∀ n m : ι, Matrix (Bi m) (Bi n) ℝ) :
    Matrix ((m : ι) × Bi m) ((m : ι) × Bi m) ℝ :=
  ∑ m : ι, ∑ n ∈ adj m, (blockRestr Bi m)ᵀ * Iop n m * blockRestr Bi n

theorem globalInterfaceInterp_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Bi : ι → Type*} [∀ m, Fintype (Bi m)] [∀ m, DecidableEq (Bi m)]
    (adj : ι → Finset ι) (Iop : ∀ n m : ι, Matrix (Bi m) (Bi n) ℝ) :
    globalInterfaceInterp adj Iop =
      ∑ m : ι, ∑ n ∈ adj m, (blockRestr Bi m)ᵀ * Iop n m * blockRestr Bi n := by rfl

@[simp, grind =]
theorem globalInterfaceInterp_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Bi : ι → Type*} [∀ m, Fintype (Bi m)] [∀ m, DecidableEq (Bi m)]
    (adj : ι → Finset ι) (Iop : ∀ n m : ι, Matrix (Bi m) (Bi n) ℝ)
    (x y : (m : ι) × Bi m) :
    globalInterfaceInterp adj Iop x y =
      if y.1 ∈ adj x.1 then Iop y.1 x.1 x.2 y.2 else 0 := by
  rw [globalInterfaceInterp_def, Matrix.sum_apply, Finset.sum_eq_single x.1]
  · rw [Matrix.sum_apply]
    by_cases hmem : y.1 ∈ adj x.1
    · rw [Finset.sum_eq_single y.1]
      · simp [blockRestr_transpose_mul_mul_apply, hmem]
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

/-- Compact commutator representation `N^* = 1/2 * (N^i I^i - I^i N^i)` of the interface coupling
matrix. -/
theorem interfaceCoupling_eq_commutator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Bi : ι → Type*} [∀ m, Fintype (Bi m)] [∀ m, DecidableEq (Bi m)]
    (adj : ι → Finset ι) (ni : ∀ m : ι, Bi m → ℝ)
    (Iop : ∀ n m : ι, Matrix (Bi m) (Bi n) ℝ) :
    interfaceCoupling adj ni Iop =
      (1 / 2 : ℝ) •
        (Matrix.diagonal (globalDiag ni) * globalInterfaceInterp adj Iop -
          globalInterfaceInterp adj Iop * Matrix.diagonal (globalDiag ni)) := by
  ext x y
  simp only [interfaceCoupling_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, globalDiag_apply, globalInterfaceInterp_apply, smul_eq_mul]
  by_cases h : y.1 ∈ adj x.1 <;> simp [h]

private lemma blockDiagCoupledPart_curvi_aux {V Be Bi : Type*}
    [Fintype V] [DecidableEq V] [Fintype Be] [DecidableEq Be] [Fintype Bi] [DecidableEq Bi]
    (Qtilde : Matrix V V ℝ) (Ee : Matrix Be V ℝ) (Ei : Matrix Bi V ℝ)
    (pHatE : Be → ℝ) (pHatI : Bi → ℝ) (nAE nBE : Be → ℝ) (nAI nBI : Bi → ℝ)
    (CA CB : V → ℝ) (cAE cBE : Be → ℝ) (cAI cBI : Bi → ℝ) (pI nI : Bi → ℝ)
    (hPN : ∀ b, pI b * nI b = pHatI b * (nAI b * cAI b - nBI b * cBI b)) :
    blockDiagCoupledPart
        (Qtilde + (1 / 2 : ℝ) •
          ((vertStack Ee Ei)ᵀ * Matrix.diagonal (Sum.elim pHatE pHatI) *
            (Matrix.diagonal (Sum.elim nAE nAI) *
                (Matrix.diagonal (Sum.elim cAE cAI) * vertStack Ee Ei -
                  vertStack Ee Ei * Matrix.diagonal CA) -
              Matrix.diagonal (Sum.elim nBE nBI) *
                (Matrix.diagonal (Sum.elim cBE cBI) * vertStack Ee Ei -
                  vertStack Ee Ei * Matrix.diagonal CB))))
        Ei pI nI =
      (Qtilde + (1 / 2 : ℝ) •
        (Eeᵀ * Matrix.diagonal pHatE *
          (Matrix.diagonal nAE * (Matrix.diagonal cAE * Ee - Ee * Matrix.diagonal CA) -
            Matrix.diagonal nBE * (Matrix.diagonal cBE * Ee - Ee * Matrix.diagonal CB)))) -
        (1 / 2 : ℝ) •
          (Eiᵀ * Matrix.diagonal pHatI *
            (Matrix.diagonal nAI * Ei * Matrix.diagonal CA -
              Matrix.diagonal nBI * Ei * Matrix.diagonal CB)) := by
  ext u v
  simp only [blockDiagCoupledPart_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_assoc]
  rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  have hE :
      ∑ b : Be,
        (vertStack Ee Ei)ᵀ u (Sum.inl b) *
          (Matrix.diagonal (Sum.elim pHatE pHatI) *
            (Matrix.diagonal (Sum.elim nAE nAI) *
                (Matrix.diagonal (Sum.elim cAE cAI) * vertStack Ee Ei -
                  vertStack Ee Ei * Matrix.diagonal CA) -
              Matrix.diagonal (Sum.elim nBE nBI) *
                (Matrix.diagonal (Sum.elim cBE cBI) * vertStack Ee Ei -
                  vertStack Ee Ei * Matrix.diagonal CB))) (Sum.inl b) v =
      ∑ b : Be,
        Eeᵀ u b *
          (Matrix.diagonal pHatE *
            (Matrix.diagonal nAE * (Matrix.diagonal cAE * Ee - Ee * Matrix.diagonal CA) -
              Matrix.diagonal nBE * (Matrix.diagonal cBE * Ee - Ee * Matrix.diagonal CB))) b v :=
    Finset.sum_congr rfl fun b _ ↦ by
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply, vertStack_apply_inl]
  have hI :
      ∑ b : Bi,
        (vertStack Ee Ei)ᵀ u (Sum.inr b) *
          (Matrix.diagonal (Sum.elim pHatE pHatI) *
            (Matrix.diagonal (Sum.elim nAE nAI) *
                (Matrix.diagonal (Sum.elim cAE cAI) * vertStack Ee Ei -
                  vertStack Ee Ei * Matrix.diagonal CA) -
              Matrix.diagonal (Sum.elim nBE nBI) *
                (Matrix.diagonal (Sum.elim cBE cBI) * vertStack Ee Ei -
                  vertStack Ee Ei * Matrix.diagonal CB))) (Sum.inr b) v -
      ∑ b : Bi, Eiᵀ u b * (Matrix.diagonal pI * (Matrix.diagonal nI * Ei)) b v =
      -(∑ b : Bi,
        Eiᵀ u b *
          (Matrix.diagonal pHatI *
            (Matrix.diagonal nAI * (Ei * Matrix.diagonal CA) -
              Matrix.diagonal nBI * (Ei * Matrix.diagonal CB))) b v) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply,
      Sum.elim_inr, vertStack_apply_inr]
    have hb := hPN b
    calc
      Ei b u * (pHatI b * (nAI b * (cAI b * Ei b v - Ei b v * CA v) -
          nBI b * (cBI b * Ei b v - Ei b v * CB v))) -
        Ei b u * (pI b * (nI b * Ei b v))
          = Ei b u * Ei b v * (pHatI b * (nAI b * cAI b - nBI b * cBI b) - pI b * nI b) -
              Ei b u * (pHatI b * (nAI b * (Ei b v * CA v) - nBI b * (Ei b v * CB v))) := by ring
      _ = -(Ei b u * (pHatI b * (nAI b * (Ei b v * CA v) - nBI b * (Ei b v * CB v)))) := by
            rw [hb]; ring
  rw [hE]
  have hcomb : ∀ q a b c d : ℝ, b - c = -d →
      q + (1 / 2 : ℝ) * (a + b) - (1 / 2 : ℝ) * c = q + (1 / 2 : ℝ) * a - (1 / 2 : ℝ) * d :=
    fun q a b c d h ↦ by
      calc
        q + (1 / 2 : ℝ) * (a + b) - (1 / 2 : ℝ) * c
            = q + (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * (b - c) := by ring
        _ = q + (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * (-d) := by rw [h]
        _ = q + (1 / 2 : ℝ) * a - (1 / 2 : ℝ) * d := by ring
  exact hcomb _ _ _ _ _ hI

/-- Curvilinear rewrite of the block-diagonal part `Qbarbar_x` for the `x`-derivative, cancelling
the surface metric terms on the interior interface `Ei`. -/
theorem blockDiagCoupledPart_curvi_x {V Be Bi : Type*}
    [Fintype V] [DecidableEq V] [Fintype Be] [DecidableEq Be] [Fintype Bi] [DecidableEq Bi]
    (QtildeX : Matrix V V ℝ) (Ee : Matrix Be V ℝ) (Ei : Matrix Bi V ℝ)
    (pHatE : Be → ℝ) (pHatI : Bi → ℝ) (nXiE nEtaE : Be → ℝ) (nXiI nEtaI : Bi → ℝ)
    (Yη Yξ : V → ℝ) (yηE yξE : Be → ℝ) (yηI yξI : Bi → ℝ) (pI nXI : Bi → ℝ)
    (hPN : ∀ b, pI b * nXI b = pHatI b * (nXiI b * yηI b - nEtaI b * yξI b)) :
    blockDiagCoupledPart
        (QtildeX + (1 / 2 : ℝ) •
          ((vertStack Ee Ei)ᵀ * Matrix.diagonal (Sum.elim pHatE pHatI) *
            (Matrix.diagonal (Sum.elim nXiE nXiI) *
                (Matrix.diagonal (Sum.elim yηE yηI) * vertStack Ee Ei -
                  vertStack Ee Ei * Matrix.diagonal Yη) -
              Matrix.diagonal (Sum.elim nEtaE nEtaI) *
                (Matrix.diagonal (Sum.elim yξE yξI) * vertStack Ee Ei -
                  vertStack Ee Ei * Matrix.diagonal Yξ))))
        Ei pI nXI =
      (QtildeX + (1 / 2 : ℝ) •
        (Eeᵀ * Matrix.diagonal pHatE *
          (Matrix.diagonal nXiE * (Matrix.diagonal yηE * Ee - Ee * Matrix.diagonal Yη) -
            Matrix.diagonal nEtaE * (Matrix.diagonal yξE * Ee - Ee * Matrix.diagonal Yξ)))) -
        (1 / 2 : ℝ) •
          (Eiᵀ * Matrix.diagonal pHatI *
            (Matrix.diagonal nXiI * Ei * Matrix.diagonal Yη -
              Matrix.diagonal nEtaI * Ei * Matrix.diagonal Yξ)) :=
  blockDiagCoupledPart_curvi_aux QtildeX Ee Ei pHatE pHatI nXiE nEtaE nXiI nEtaI
    Yη Yξ yηE yξE yηI yξI pI nXI hPN

/-- Curvilinear rewrite of the block-diagonal part `Qbarbar_y` for the `y`-derivative, cancelling
the surface metric terms on the interior interface `Ei`. -/
theorem blockDiagCoupledPart_curvi_y {V Be Bi : Type*}
    [Fintype V] [DecidableEq V] [Fintype Be] [DecidableEq Be] [Fintype Bi] [DecidableEq Bi]
    (QtildeY : Matrix V V ℝ) (Ee : Matrix Be V ℝ) (Ei : Matrix Bi V ℝ)
    (pHatE : Be → ℝ) (pHatI : Bi → ℝ) (nXiE nEtaE : Be → ℝ) (nXiI nEtaI : Bi → ℝ)
    (Xξ Xη : V → ℝ) (xξE xηE : Be → ℝ) (xξI xηI : Bi → ℝ) (pI nYI : Bi → ℝ)
    (hPN : ∀ b, pI b * nYI b = pHatI b * (nEtaI b * xξI b - nXiI b * xηI b)) :
    blockDiagCoupledPart
        (QtildeY + (1 / 2 : ℝ) •
          ((vertStack Ee Ei)ᵀ * Matrix.diagonal (Sum.elim pHatE pHatI) *
            (Matrix.diagonal (Sum.elim nEtaE nEtaI) *
                (Matrix.diagonal (Sum.elim xξE xξI) * vertStack Ee Ei -
                  vertStack Ee Ei * Matrix.diagonal Xξ) -
              Matrix.diagonal (Sum.elim nXiE nXiI) *
                (Matrix.diagonal (Sum.elim xηE xηI) * vertStack Ee Ei -
                  vertStack Ee Ei * Matrix.diagonal Xη))))
        Ei pI nYI =
      (QtildeY + (1 / 2 : ℝ) •
        (Eeᵀ * Matrix.diagonal pHatE *
          (Matrix.diagonal nEtaE * (Matrix.diagonal xξE * Ee - Ee * Matrix.diagonal Xξ) -
            Matrix.diagonal nXiE * (Matrix.diagonal xηE * Ee - Ee * Matrix.diagonal Xη)))) -
        (1 / 2 : ℝ) •
          (Eiᵀ * Matrix.diagonal pHatI *
            (Matrix.diagonal nEtaI * Ei * Matrix.diagonal Xξ -
              Matrix.diagonal nXiI * Ei * Matrix.diagonal Xη)) :=
  blockDiagCoupledPart_curvi_aux QtildeY Ee Ei pHatE pHatI nEtaE nXiE nEtaI nXiI
    Xξ Xη xξE xηE xξI xηI pI nYI hPN

private lemma globalBoundaryOp_commutator_bilinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B V : ι → Type*}
    [∀ m, Fintype (B m)] [∀ m, DecidableEq (B m)] [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (E : ∀ m : ι, Matrix (B m) (V m) ℝ)
    (p nA nB cA cB : ∀ m : ι, B m → ℝ) (CA CB : ∀ m : ι, V m → ℝ) :
    (globalBoundaryOp E)ᵀ * Matrix.diagonal (globalDiag p) *
        (Matrix.diagonal (globalDiag nA) *
            (Matrix.diagonal (globalDiag cA) * globalBoundaryOp E -
              globalBoundaryOp E * Matrix.diagonal (globalDiag CA)) -
          Matrix.diagonal (globalDiag nB) *
            (Matrix.diagonal (globalDiag cB) * globalBoundaryOp E -
              globalBoundaryOp E * Matrix.diagonal (globalDiag CB))) =
      globalBlockDiag
        (fun m ↦ (E m)ᵀ * Matrix.diagonal (p m) *
          (Matrix.diagonal (nA m) * (Matrix.diagonal (cA m) * E m - E m * Matrix.diagonal (CA m)) -
            Matrix.diagonal (nB m) *
              (Matrix.diagonal (cB m) * E m - E m * Matrix.diagonal (CB m)))) := by
  ext x y
  simp only [Matrix.mul_assoc, globalBlockDiag_apply]
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  by_cases hxy : y.1 = x.1
  · simp only [hxy, ↓reduceDIte]
    rw [Finset.sum_eq_single x.1]
    · rw [Matrix.mul_apply]
      have hCA : CA y.1 y.2 = CA x.1 (hxy ▸ y.2) := by
        cases x; cases y; dsimp at hxy; subst hxy; rfl
      have hCB : CB y.1 y.2 = CB x.1 (hxy ▸ y.2) := by
        cases x; cases y; dsimp at hxy; subst hxy; rfl
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply, globalBoundaryOp_apply,
        globalDiag_apply, hxy, hCA, hCB]
    · intro m _ hmx
      exact Finset.sum_eq_zero fun b _ ↦ by
        simp [Matrix.transpose_apply, globalBoundaryOp_apply, Ne.symm hmx]
    · intro hx; exact (hx (Finset.mem_univ x.1)).elim
  · simp only [hxy, ↓reduceDIte]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hmx : x.1 = m
    · have hym : y.1 ≠ m := fun h ↦ hxy (h.trans hmx.symm)
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply, globalBoundaryOp_apply, hym]
    · simp [Matrix.transpose_apply, globalBoundaryOp_apply, hmx]

private lemma globalBoundaryOp_metric_bilinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B V : ι → Type*}
    [∀ m, Fintype (B m)] [∀ m, DecidableEq (B m)] [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (E : ∀ m : ι, Matrix (B m) (V m) ℝ)
    (p nA nB : ∀ m : ι, B m → ℝ) (CA CB : ∀ m : ι, V m → ℝ) :
    (globalBoundaryOp E)ᵀ * Matrix.diagonal (globalDiag p) *
        (Matrix.diagonal (globalDiag nA) * globalBoundaryOp E * Matrix.diagonal (globalDiag CA) -
          Matrix.diagonal (globalDiag nB) * globalBoundaryOp E * Matrix.diagonal (globalDiag CB)) =
      globalBlockDiag
        (fun m ↦ (E m)ᵀ * Matrix.diagonal (p m) *
          (Matrix.diagonal (nA m) * E m * Matrix.diagonal (CA m) -
            Matrix.diagonal (nB m) * E m * Matrix.diagonal (CB m))) := by
  have h := globalBoundaryOp_commutator_bilinear E p nA nB (fun _ _ ↦ 0) (fun _ _ ↦ 0) CA CB
  have hzero : @globalDiag ι B (fun _ _ ↦ 0) = 0 := by
    ext x; simp [globalDiag_apply]
  have hdiag0 : Matrix.diagonal (0 : ((m : ι) × B m) → ℝ) = 0 := Matrix.diagonal_zero
  rw [hzero, hdiag0] at h
  simp only [Matrix.diagonal_zero, Matrix.zero_mul, zero_sub, Matrix.mul_neg, ← neg_sub',
    Matrix.mul_assoc] at h
  rw [globalBlockDiag_def] at h
  rw [globalBlockDiag_def]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Finset.sum_neg_distrib, Matrix.mul_assoc] at h
  simp only [Matrix.mul_assoc]
  exact neg_inj.mp h

private lemma globalBlockDiag_blockDiagCoupledPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V Bi : ι → Type*}
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)] [∀ m, Fintype (Bi m)] [∀ m, DecidableEq (Bi m)]
    (Q : ∀ m : ι, Matrix (V m) (V m) ℝ) (Ei : ∀ m : ι, Matrix (Bi m) (V m) ℝ)
    (pi ni : ∀ m : ι, Bi m → ℝ) :
    blockDiagCoupledPart (globalBlockDiag Q) (globalBoundaryOp Ei)
        (globalDiag pi) (globalDiag ni) =
      globalBlockDiag (fun m ↦ blockDiagCoupledPart (Q m) (Ei m) (pi m) (ni m)) := by
  rw [blockDiagCoupledPart_def, globalBoundaryOp_bilinear]
  rw [globalBlockDiag_def, globalBlockDiag_def, globalBlockDiag_def]
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [blockDiagCoupledPart_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Assembled multi-block curvilinear rewrite of the block-diagonal part `Qbarbar_x` for the
`x`-derivative across all subdomains. -/
theorem globalBlockDiag_curvi_x {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V Be Bi : ι → Type*}
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    [∀ m, Fintype (Be m)] [∀ m, DecidableEq (Be m)]
    [∀ m, Fintype (Bi m)] [∀ m, DecidableEq (Bi m)]
    (QtildeX : ∀ m : ι, Matrix (V m) (V m) ℝ)
    (Ee : ∀ m : ι, Matrix (Be m) (V m) ℝ) (Ei : ∀ m : ι, Matrix (Bi m) (V m) ℝ)
    (pHatE : ∀ m : ι, Be m → ℝ) (pHatI : ∀ m : ι, Bi m → ℝ)
    (nXiE nEtaE : ∀ m : ι, Be m → ℝ) (nXiI nEtaI : ∀ m : ι, Bi m → ℝ)
    (Yη Yξ : ∀ m : ι, V m → ℝ) (yηE yξE : ∀ m : ι, Be m → ℝ) (yηI yξI : ∀ m : ι, Bi m → ℝ)
    (pI nXI : ∀ m : ι, Bi m → ℝ)
    (hPN : ∀ m b, pI m b * nXI m b = pHatI m b * (nXiI m b * yηI m b - nEtaI m b * yξI m b)) :
    blockDiagCoupledPart
        (globalBlockDiag fun m ↦ QtildeX m + (1 / 2 : ℝ) •
          ((vertStack (Ee m) (Ei m))ᵀ * Matrix.diagonal (Sum.elim (pHatE m) (pHatI m)) *
            (Matrix.diagonal (Sum.elim (nXiE m) (nXiI m)) *
                (Matrix.diagonal (Sum.elim (yηE m) (yηI m)) * vertStack (Ee m) (Ei m) -
                  vertStack (Ee m) (Ei m) * Matrix.diagonal (Yη m)) -
              Matrix.diagonal (Sum.elim (nEtaE m) (nEtaI m)) *
                (Matrix.diagonal (Sum.elim (yξE m) (yξI m)) * vertStack (Ee m) (Ei m) -
                  vertStack (Ee m) (Ei m) * Matrix.diagonal (Yξ m)))))
        (globalBoundaryOp Ei) (globalDiag pI) (globalDiag nXI) =
      (globalBlockDiag QtildeX + (1 / 2 : ℝ) •
        ((globalBoundaryOp Ee)ᵀ * Matrix.diagonal (globalDiag pHatE) *
          (Matrix.diagonal (globalDiag nXiE) *
              (Matrix.diagonal (globalDiag yηE) * globalBoundaryOp Ee -
                globalBoundaryOp Ee * Matrix.diagonal (globalDiag Yη)) -
            Matrix.diagonal (globalDiag nEtaE) *
              (Matrix.diagonal (globalDiag yξE) * globalBoundaryOp Ee -
                globalBoundaryOp Ee * Matrix.diagonal (globalDiag Yξ))))) -
        (1 / 2 : ℝ) •
          ((globalBoundaryOp Ei)ᵀ * Matrix.diagonal (globalDiag pHatI) *
            (Matrix.diagonal (globalDiag nXiI) * globalBoundaryOp Ei *
                Matrix.diagonal (globalDiag Yη) -
              Matrix.diagonal (globalDiag nEtaI) * globalBoundaryOp Ei *
                Matrix.diagonal (globalDiag Yξ))) := by
  rw [globalBlockDiag_blockDiagCoupledPart]
  rw [globalBoundaryOp_commutator_bilinear Ee pHatE nXiE nEtaE yηE yξE Yη Yξ]
  rw [globalBoundaryOp_metric_bilinear Ei pHatI nXiI nEtaI Yη Yξ]
  rw [globalBlockDiag_def, globalBlockDiag_def, globalBlockDiag_def, globalBlockDiag_def]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsmul : ∀ M : Matrix (V m) (V m) ℝ,
      (1 / 2 : ℝ) • ((blockRestr V m)ᵀ * M * blockRestr V m) =
        (blockRestr V m)ᵀ * ((1 / 2 : ℝ) • M) * blockRestr V m :=
    fun M ↦ by rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  rw [hsmul, hsmul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  exact blockDiagCoupledPart_curvi_x (QtildeX m) (Ee m) (Ei m) (pHatE m) (pHatI m)
    (nXiE m) (nEtaE m) (nXiI m) (nEtaI m) (Yη m) (Yξ m) (yηE m) (yξE m) (yηI m) (yξI m)
    (pI m) (nXI m) (hPN m)

/-- Assembled multi-block curvilinear rewrite of the block-diagonal part `Qbarbar_y` for the
`y`-derivative across all subdomains. -/
theorem globalBlockDiag_curvi_y {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V Be Bi : ι → Type*}
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    [∀ m, Fintype (Be m)] [∀ m, DecidableEq (Be m)]
    [∀ m, Fintype (Bi m)] [∀ m, DecidableEq (Bi m)]
    (QtildeY : ∀ m : ι, Matrix (V m) (V m) ℝ)
    (Ee : ∀ m : ι, Matrix (Be m) (V m) ℝ) (Ei : ∀ m : ι, Matrix (Bi m) (V m) ℝ)
    (pHatE : ∀ m : ι, Be m → ℝ) (pHatI : ∀ m : ι, Bi m → ℝ)
    (nXiE nEtaE : ∀ m : ι, Be m → ℝ) (nXiI nEtaI : ∀ m : ι, Bi m → ℝ)
    (Xξ Xη : ∀ m : ι, V m → ℝ) (xξE xηE : ∀ m : ι, Be m → ℝ) (xξI xηI : ∀ m : ι, Bi m → ℝ)
    (pI nYI : ∀ m : ι, Bi m → ℝ)
    (hPN : ∀ m b, pI m b * nYI m b = pHatI m b * (nEtaI m b * xξI m b - nXiI m b * xηI m b)) :
    blockDiagCoupledPart
        (globalBlockDiag fun m ↦ QtildeY m + (1 / 2 : ℝ) •
          ((vertStack (Ee m) (Ei m))ᵀ * Matrix.diagonal (Sum.elim (pHatE m) (pHatI m)) *
            (Matrix.diagonal (Sum.elim (nEtaE m) (nEtaI m)) *
                (Matrix.diagonal (Sum.elim (xξE m) (xξI m)) * vertStack (Ee m) (Ei m) -
                  vertStack (Ee m) (Ei m) * Matrix.diagonal (Xξ m)) -
              Matrix.diagonal (Sum.elim (nXiE m) (nXiI m)) *
                (Matrix.diagonal (Sum.elim (xηE m) (xηI m)) * vertStack (Ee m) (Ei m) -
                  vertStack (Ee m) (Ei m) * Matrix.diagonal (Xη m)))))
        (globalBoundaryOp Ei) (globalDiag pI) (globalDiag nYI) =
      (globalBlockDiag QtildeY + (1 / 2 : ℝ) •
        ((globalBoundaryOp Ee)ᵀ * Matrix.diagonal (globalDiag pHatE) *
          (Matrix.diagonal (globalDiag nEtaE) *
              (Matrix.diagonal (globalDiag xξE) * globalBoundaryOp Ee -
                globalBoundaryOp Ee * Matrix.diagonal (globalDiag Xξ)) -
            Matrix.diagonal (globalDiag nXiE) *
              (Matrix.diagonal (globalDiag xηE) * globalBoundaryOp Ee -
                globalBoundaryOp Ee * Matrix.diagonal (globalDiag Xη))))) -
        (1 / 2 : ℝ) •
          ((globalBoundaryOp Ei)ᵀ * Matrix.diagonal (globalDiag pHatI) *
            (Matrix.diagonal (globalDiag nEtaI) * globalBoundaryOp Ei *
                Matrix.diagonal (globalDiag Xξ) -
              Matrix.diagonal (globalDiag nXiI) * globalBoundaryOp Ei *
                Matrix.diagonal (globalDiag Xη))) := by
  rw [globalBlockDiag_blockDiagCoupledPart]
  rw [globalBoundaryOp_commutator_bilinear Ee pHatE nEtaE nXiE xξE xηE Xξ Xη]
  rw [globalBoundaryOp_metric_bilinear Ei pHatI nEtaI nXiI Xξ Xη]
  rw [globalBlockDiag_def, globalBlockDiag_def, globalBlockDiag_def, globalBlockDiag_def]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsmul : ∀ M : Matrix (V m) (V m) ℝ,
      (1 / 2 : ℝ) • ((blockRestr V m)ᵀ * M * blockRestr V m) =
        (blockRestr V m)ᵀ * ((1 / 2 : ℝ) • M) * blockRestr V m :=
    fun M ↦ by rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  rw [hsmul, hsmul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  exact blockDiagCoupledPart_curvi_y (QtildeY m) (Ee m) (Ei m) (pHatE m) (pHatI m)
    (nXiE m) (nEtaE m) (nXiI m) (nEtaI m) (Xξ m) (Xη m) (xξE m) (xηE m) (xξI m) (xηI m)
    (pI m) (nYI m) (hPN m)

end MatrixFree

section NonVacuityWitness

/-- Volume node counts for a concrete two-block non-conforming mesh (`2` on block `0`, `3` on
block `1`). -/
@[expose] def twoBlockVolSize : Fin 2 → ℕ | 0 => 2 | 1 => 3

/-- Exterior boundary node counts for the two-block mesh (`1` per block). -/
@[expose] def twoBlockExtSize : Fin 2 → ℕ | 0 => 1 | 1 => 1

/-- Interior interface node counts for the two-block mesh (`1` on block `0`, `2` on block `1`). -/
@[expose] def twoBlockIntSize : Fin 2 → ℕ | 0 => 1 | 1 => 2

/-- Volume node index family `Fin (twoBlockVolSize m)` for the two-block non-conforming mesh. -/
abbrev twoBlockVol (m : Fin 2) : Type := Fin (twoBlockVolSize m)

/-- Exterior boundary node index family `Fin (twoBlockExtSize m)` for the two-block mesh. -/
abbrev twoBlockExt (m : Fin 2) : Type := Fin (twoBlockExtSize m)

/-- Interior interface node index family `Fin (twoBlockIntSize m)` for the two-block mesh. -/
abbrev twoBlockInt (m : Fin 2) : Type := Fin (twoBlockIntSize m)

/-- Positive volume quadrature weights for the two-block non-conforming witness. -/
noncomputable def twoBlockVolWeights : ∀ m : Fin 2, twoBlockVol m → ℝ
  | 0 => fun _ ↦ (1 / 2 : ℝ)
  | 1 => fun (i : Fin 3) ↦ if i.val = 1 then (1 / 2 : ℝ) else (1 / 4 : ℝ)

/-- Exterior boundary quadrature weights for the two-block witness. -/
def twoBlockExtWeights : ∀ m : Fin 2, twoBlockExt m → ℝ | 0 => fun _ ↦ 1 | 1 => fun _ ↦ 1

/-- Exterior unit normals for the two-block witness (`-1` on block `0`, `+1` on block `1`). -/
def twoBlockExtNormals : ∀ m : Fin 2, twoBlockExt m → ℝ | 0 => fun _ ↦ -1 | 1 => fun _ ↦ 1

/-- Interior interface quadrature weights (`1` on block `0`, `(1/2, 1/2)` on block `1`). -/
noncomputable def twoBlockIntWeights : ∀ m : Fin 2, twoBlockInt m → ℝ
  | 0 => fun _ ↦ 1
  | 1 => fun _ ↦ (1 / 2 : ℝ)

/-- Interior interface outward normals (`+1` on block `0`, `-1` on block `1`). -/
def twoBlockIntNormals : ∀ m : Fin 2, twoBlockInt m → ℝ | 0 => fun _ ↦ 1 | 1 => fun _ ↦ -1

/-- Exterior boundary projection operators for the two-block witness. -/
def twoBlockEe : ∀ m : Fin 2, Matrix (twoBlockExt m) (twoBlockVol m) ℝ
  | 0 => fun _ (j : Fin 2) ↦ if j.val = 0 then (1 : ℝ) else 0
  | 1 => fun _ (j : Fin 3) ↦ if j.val = 2 then (1 : ℝ) else 0

/-- Interior interface projection operators for the two-block witness. -/
def twoBlockEi : ∀ m : Fin 2, Matrix (twoBlockInt m) (twoBlockVol m) ℝ
  | 0 => fun _ (j : Fin 2) ↦ if j.val = 1 then (1 : ℝ) else 0
  | 1 => fun (i : Fin 2) (j : Fin 3) ↦
      if i.val = 0 then (if j.val = 0 then (1 : ℝ) else 0)
      else (if j.val = 1 then (1 : ℝ) else 0)

/-- Undivided SBP difference matrices on each block of the two-block non-conforming witness. -/
noncomputable def twoBlockQ : ∀ m : Fin 2, Matrix (twoBlockVol m) (twoBlockVol m) ℝ
  | 0 => fun (i j : Fin 2) ↦
      if i.val = 0 then (if j.val = 0 then (-1 / 2 : ℝ) else (1 / 2 : ℝ))
      else (if j.val = 0 then (-1 / 2 : ℝ) else (1 / 2 : ℝ))
  | 1 => fun (i j : Fin 3) ↦
      if i.val = 0 then
        if j.val = 0 then (-1 / 4 : ℝ) else if j.val = 1 then (1 / 4 : ℝ) else 0
      else if i.val = 1 then
        if j.val = 0 then (-1 / 4 : ℝ) else if j.val = 1 then (-1 / 4 : ℝ) else (1 / 2 : ℝ)
      else
        if j.val = 1 then (-1 / 2 : ℝ) else if j.val = 2 then (1 / 2 : ℝ) else 0

/-- Adjacency relation for the two-block witness (`0` is adjacent to `1` and vice versa). -/
def twoBlockAdj : Fin 2 → Finset (Fin 2) | 0 => {1} | 1 => {0}

/-- Non-square IPP interface interpolation/projection operators for the two-block witness:
`twoBlockIop 0 1 : Matrix (Fin 2) (Fin 1) ℝ` duplicates the single value on block `0`, while
`twoBlockIop 1 0 : Matrix (Fin 1) (Fin 2) ℝ` averages the two values on block `1`. -/
noncomputable def twoBlockIop : ∀ n m : Fin 2, Matrix (twoBlockInt m) (twoBlockInt n) ℝ
  | 0, 1 => fun _ _ ↦ (1 : ℝ)
  | 1, 0 => fun _ _ ↦ (1 / 2 : ℝ)
  | 0, 0 => 0
  | 1, 1 => 0

private lemma twoBlock_block0_sbp (i j : Fin 2) :
    twoBlockQ 0 i j + twoBlockQ 0 j i =
      (∑ b : Fin 1, twoBlockEe 0 b i * ((twoBlockExtWeights 0 b * twoBlockExtNormals 0 b) *
        twoBlockEe 0 b j)) +
      (∑ b : Fin 1, twoBlockEi 0 b i * ((twoBlockIntWeights 0 b * twoBlockIntNormals 0 b) *
        twoBlockEi 0 b j)) := by
  fin_cases i <;> fin_cases j <;>
    simp [twoBlockQ, twoBlockEe, twoBlockEi, twoBlockExtWeights, twoBlockExtNormals,
      twoBlockIntWeights, twoBlockIntNormals] <;>
    norm_num

private lemma twoBlock_block1_sbp (i j : Fin 3) :
    twoBlockQ 1 i j + twoBlockQ 1 j i =
      (∑ b : Fin 1, twoBlockEe 1 b i * ((twoBlockExtWeights 1 b * twoBlockExtNormals 1 b) *
        twoBlockEe 1 b j)) +
      (∑ b : Fin 2, twoBlockEi 1 b i * ((twoBlockIntWeights 1 b * twoBlockIntNormals 1 b) *
        twoBlockEi 1 b j)) := by
  fin_cases i <;> fin_cases j <;>
    simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, twoBlockQ, twoBlockEe, twoBlockEi,
      twoBlockExtWeights, twoBlockExtNormals, twoBlockIntWeights, twoBlockIntNormals] <;>
    norm_num

private lemma twoBlock_hpV (m : Fin 2) (i : twoBlockVol m) : 0 < twoBlockVolWeights m i := by
  match m with
  | 0 => fin_cases i <;> norm_num [twoBlockVolWeights]
  | 1 => fin_cases i <;> norm_num [twoBlockVolWeights]

private lemma twoBlock_hpe (m : Fin 2) (b : twoBlockExt m) : 0 < twoBlockExtWeights m b := by
  match m with
  | 0 => fin_cases b; norm_num [twoBlockExtWeights]
  | 1 => fin_cases b; norm_num [twoBlockExtWeights]

private lemma twoBlock_hsbp (m : Fin 2) :
    twoBlockQ m + (twoBlockQ m)ᵀ =
      (twoBlockEe m)ᵀ * Matrix.diagonal (twoBlockExtWeights m) *
          Matrix.diagonal (twoBlockExtNormals m) * twoBlockEe m +
        (twoBlockEi m)ᵀ * Matrix.diagonal (twoBlockIntWeights m) *
          Matrix.diagonal (twoBlockIntNormals m) * twoBlockEi m := by
  match m with
  | 0 =>
    ext i j
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.diagonal_mul, Matrix.transpose_apply]
    exact twoBlock_block0_sbp i j
  | 1 =>
    ext i j
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.diagonal_mul, Matrix.transpose_apply]
    exact twoBlock_block1_sbp i j

private lemma twoBlock_hadj (m n : Fin 2) : n ∈ twoBlockAdj m ↔ m ∈ twoBlockAdj n := by
  fin_cases m <;> fin_cases n <;> simp [twoBlockAdj]

private lemma twoBlock_hipp (m : Fin 2) (n : Fin 2) (hn : n ∈ twoBlockAdj m) :
    IsIPP (twoBlockIntWeights m) (twoBlockIntWeights n) (twoBlockIop m n) (twoBlockIop n m) := by
  match m, n with
  | 0, 0 => simp [twoBlockAdj] at hn
  | 0, 1 =>
    rw [isIPP_iff]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp [twoBlockIntWeights, twoBlockIop]
  | 1, 0 =>
    rw [isIPP_iff]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.diagonal_mul]
    fin_cases i; fin_cases j <;> simp [twoBlockIntWeights, twoBlockIop]
  | 1, 1 => simp [twoBlockAdj] at hn

/-- Concrete non-vacuity witness showing that all hypotheses of `multiBlock_sbp` and
`multiBlock_sbp_diff` are jointly satisfied on a genuine variable-size two-block non-conforming
mesh with non-square IPP interface operators. -/
theorem twoBlockNonConforming_sbp :
    (∀ x, 0 < globalDiag twoBlockVolWeights x) ∧
      let P : Matrix ((m : Fin 2) × twoBlockVol m) ((m : Fin 2) × twoBlockVol m) ℝ :=
        Matrix.diagonal (globalDiag twoBlockVolWeights)
      let Qglob := coupledQ (globalBlockDiag twoBlockQ) (globalBoundaryOp twoBlockEi)
        (globalDiag twoBlockIntWeights) (globalDiag twoBlockIntNormals)
        (interfaceCoupling twoBlockAdj twoBlockIntNormals twoBlockIop)
      let D := Matrix.diagonal (fun x ↦ (globalDiag twoBlockVolWeights x)⁻¹) * Qglob
      P * D + (P * D)ᵀ =
        (globalBoundaryOp twoBlockEe)ᵀ * Matrix.diagonal (globalDiag twoBlockExtWeights) *
          Matrix.diagonal (globalDiag twoBlockExtNormals) * globalBoundaryOp twoBlockEe :=
  multiBlock_sbp_diff twoBlockVolWeights twoBlockQ twoBlockEe twoBlockEi
    twoBlockExtWeights twoBlockExtNormals twoBlockIntWeights twoBlockIntNormals
    twoBlockAdj twoBlockIop twoBlock_hpV twoBlock_hsbp twoBlock_hadj twoBlock_hipp

/-- Concrete non-vacuity witness showing that the assembled global derivative operator `D` on
the variable-size two-block non-conforming mesh satisfies `IsGeneralizedSBPOp`. -/
theorem twoBlockNonConforming_isGeneralizedSBPOp :
    IsGeneralizedSBPOp (globalDiag twoBlockVolWeights)
      (Matrix.diagonal (fun x ↦ (globalDiag twoBlockVolWeights x)⁻¹) *
        coupledQ (globalBlockDiag twoBlockQ) (globalBoundaryOp twoBlockEi)
          (globalDiag twoBlockIntWeights) (globalDiag twoBlockIntNormals)
          (interfaceCoupling twoBlockAdj twoBlockIntNormals twoBlockIop))
      (globalBoundaryOp twoBlockEe) (globalDiag twoBlockExtWeights)
      (globalDiag twoBlockExtNormals) :=
  multiBlock_isGeneralizedSBPOp twoBlockVolWeights twoBlockQ twoBlockEe twoBlockEi
    twoBlockExtWeights twoBlockExtNormals twoBlockIntWeights twoBlockIntNormals
    twoBlockAdj twoBlockIop twoBlock_hpV twoBlock_hpe twoBlock_hsbp twoBlock_hadj twoBlock_hipp

end NonVacuityWitness

end Papers.arxiv_2305_18195
