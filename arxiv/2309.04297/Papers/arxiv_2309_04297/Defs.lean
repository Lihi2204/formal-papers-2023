module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Vidal Alegría, Fredrik Rusek,
   "Trade-Offs in Decentralized Multi-Antenna Architectures: Sparse Combining Modules for WAX
   Decomposition", arXiv:2309.04297 (v1), https://arxiv.org/abs/2309.04297v1, DOI:
   https://doi.org/10.1109/TSP.2023.3302939. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# WAX Decomposition System Model, Random Channel Carrier, Trade-Offs, and Sparse Combining Modules

This module formalizes the decentralized multi-antenna uplink receiver model, the WAX matrix
decomposition, the canonical IID proper complex Gaussian random channel measure and module validity
predicate, the fundamental and achievable trade-off relations, and the shared sparse combining
module definitions from `arXiv:2309.04297v1` under standard Lean axioms.

## Main declarations

* System model (`Section II`): `uplinkSignal`, `panelDiag`, `panelBlock`, `fromPanelBlocks`,
  `horizConcat`, `combinedSignal`, `postProcessedSignal`, `IsWAXDecomp`, `HasWAXDecomp`,
  `HasFullRankWAXDecomp`, `isUnit_of_isWAXDecomp_of_rank_panelBlock`,
  `hasWAXDecomp_iff_hasFullRankWAXDecomp_of_rank_panelBlock`,
  `hasFullRankWAXDecomp_kronecker_arbitrary_panel`.
* Random channel carrier and combining module validity (`Section II`): `entryToMatrix`,
  `stdComplexGaussianMeasure`, `stdComplexGaussianMeasure_absolutelyContinuous_volume`,
  `volume_absolutelyContinuous_stdComplexGaussianMeasure`, `ae_mvPolynomial_eval_ne_zero`,
  `ae_submatrix_rank_eq_min`, `IsValidWAXCombining`, `isValidWAXCombining_iff_ae_volume`,
  `isValidWAXCombining_of_mvPolynomial`.
* Fundamental and achievable trade-off predicates (`Section II` and `Section IV`):
  `waxTradeoffT`, `waxTradeoffL`, `waxTradeoffPanel`, `achievableTradeoff`,
  `waxTradeoffT_iff_nat`, `waxTradeoffL_iff_nat`, `waxTradeoffT_iff_waxTradeoffL`,
  `waxTradeoffL_iff_waxTradeoffPanel`, `achievableTradeoff_implies_waxTradeoffPanel`.
* Shared sparse combining definitions (`Section IV`): `waxPhi`, `waxQ1`, `waxJ`, `waxQ2`, `waxPi`,
  `waxQ2FromJ`, `topPanelBlock`, `botPanelBlock`, `fromBotPanelBlock`, `tildeAB1`, `tildeA1`,
  `combiningA1`, `tildeAB2`, `tildeA2`, `combiningA2`, `tildeAB3`, `tildeA3`, `combiningA3`.

## Source correspondence

* `\label{section:model}`, `\eqref{eq:ul_model}`, `\eqref{eq:z_proc}`, `\eqref{eq:w}`,
  `\eqref{WAX}`: `uplinkSignal`, `panelDiag`, `panelBlock`, `fromPanelBlocks`, `combinedSignal`,
  `postProcessedSignal`, `postProcessedSignal_uplinkSignal_of_wax`, `IsWAXDecomp`,
  `HasWAXDecomp`, `HasFullRankWAXDecomp`, `isUnit_of_isWAXDecomp_of_rank_panelBlock`,
  `hasWAXDecomp_iff_hasFullRankWAXDecomp_of_rank_panelBlock`.
* Notation (`main.tex` line 149) and validity (`main.tex` line 206): `entryToMatrix`,
  `stdComplexGaussianMeasure`, `ae_submatrix_rank_eq_min`, `IsValidWAXCombining`,
  `isValidWAXCombining_iff_ae_volume`, `isValidWAXCombining_of_mvPolynomial`.
* `\eqref{eq:cond_wax}`, `(6)`, `\eqref{eq:cond_wax_L}`, `\eqref{eq:new_tradeoff}`:
  `waxTradeoffT`, `waxTradeoffL`, `waxTradeoffPanel`, `achievableTradeoff`,
  `waxTradeoffT_iff_waxTradeoffL`, `waxTradeoffL_iff_waxTradeoffPanel`,
  `achievableTradeoff_implies_waxTradeoffPanel`.
* `\eqref{eq:At_Id}`, `\eqref{Ab1}`, `\eqref{def_of_Q1}`, `\eqref{eq:Ab2}`, `\eqref{eq:Q2}`,
  `\eqref{eq:Ab3}`, `\eqref{eq:Q3}`: `waxPhi`, `waxQ1`, `waxJ`, `waxQ2`, `waxPi`, `waxQ2FromJ`,
  `topPanelBlock`, `botPanelBlock`, `fromBotPanelBlock`, `tildeAB1`, `tildeA1`, `combiningA1`,
  `tildeAB2`, `tildeA2`, `combiningA2`, `tildeAB3`, `tildeA3`, `combiningA3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_04297

open Matrix MeasureTheory
open scoped Kronecker

/-! ### 1. System model, panel block algebra, and WAX decomposition -/

section SystemModel

/-- Uplink narrowband received vector `H *ᵥ s + n` for channel `H`, symbols `s`, and noise `n`. -/
def uplinkSignal {m k R : Type*} [Fintype k] [NonUnitalNonAssocSemiring R]
    (H : Matrix m k R) (s : k → R) (n : m → R) : m → R := H *ᵥ s + n

/-- Definitional expansion of `uplinkSignal`. -/
theorem uplinkSignal_def {m k R : Type*} [Fintype k] [NonUnitalNonAssocSemiring R]
    (H : Matrix m k R) (s : k → R) (n : m → R) : uplinkSignal H s n = H *ᵥ s + n := by rfl

@[simp, grind =]
theorem uplinkSignal_apply {m k R : Type*} [Fintype k] [NonUnitalNonAssocSemiring R]
    (H : Matrix m k R) (s : k → R) (n : m → R) (i : m) :
    uplinkSignal H s n i = (H *ᵥ s) i + n i := by rfl

@[simp]
theorem uplinkSignal_zero_noise {m k R : Type*} [Fintype k] [NonUnitalNonAssocSemiring R]
    (H : Matrix m k R) (s : k → R) : uplinkSignal H s 0 = H *ᵥ s := add_zero _

/-- Block-diagonal decentralized panel filter matrix `diag(W_1, ..., W_{M_P})`. -/
def panelDiag {p l R : Type*} [DecidableEq p] [Zero R] (W : p → Matrix l l R) :
    Matrix (p × l) (p × l) R :=
  Matrix.of fun (m₁, i₁) (m₂, i₂) ↦ if m₁ = m₂ then W m₁ i₁ i₂ else 0

/-- Definitional expansion of `panelDiag`. -/
theorem panelDiag_def {p l R : Type*} [DecidableEq p] [Zero R] (W : p → Matrix l l R) :
    panelDiag W = Matrix.of fun (m₁, i₁) (m₂, i₂) ↦ if m₁ = m₂ then W m₁ i₁ i₂ else 0 := by rfl

@[grind =]
theorem panelDiag_apply {p l R : Type*} [DecidableEq p] [Zero R]
    (W : p → Matrix l l R) (x y : p × l) :
    panelDiag W x y = if x.1 = y.1 then W x.1 x.2 y.2 else 0 := by rfl

@[simp, grind =]
theorem panelDiag_apply_same {p l R : Type*} [DecidableEq p] [Zero R]
    (W : p → Matrix l l R) (m : p) (i₁ i₂ : l) :
    panelDiag W (m, i₁) (m, i₂) = W m i₁ i₂ := by
  simp [panelDiag_apply]

/-- Off-diagonal entries between distinct panels `m₁ ≠ m₂` in `panelDiag W` vanish. -/
theorem panelDiag_apply_ne {p l R : Type*} [DecidableEq p] [Zero R]
    (W : p → Matrix l l R) {m₁ m₂ : p} (i₁ i₂ : l) (h : m₁ ≠ m₂) :
    panelDiag W (m₁, i₁) (m₂, i₂) = 0 := by
  simp [panelDiag_apply, h]

/-- Relationship between `panelDiag` and Mathlib's `Matrix.blockDiagonal`. -/
theorem panelDiag_eq_submatrix_blockDiagonal {p l R : Type*} [DecidableEq p] [Zero R]
    (W : p → Matrix l l R) :
    panelDiag W = (Matrix.blockDiagonal W).submatrix Prod.swap Prod.swap := by
  ext ⟨m₁, i₁⟩ ⟨m₂, i₂⟩; rfl

@[simp]
theorem panelDiag_zero {p l R : Type*} [DecidableEq p] [Zero R] :
    panelDiag (0 : p → Matrix l l R) = 0 := by
  ext ⟨m₁, i₁⟩ ⟨m₂, i₂⟩; simp [panelDiag_apply]

@[simp]
theorem panelDiag_one {p l R : Type*} [DecidableEq p] [DecidableEq l] [Zero R] [One R] :
    panelDiag (1 : p → Matrix l l R) = 1 := by
  ext ⟨m₁, i₁⟩ ⟨m₂, i₂⟩; by_cases hm : m₁ = m₂ <;> simp [panelDiag_apply, hm, Matrix.one_apply]

/-- A constant panel family `fun _ ↦ U` gives the Kronecker product `1_p ⊗ₖ U`. -/
theorem panelDiag_const_eq_one_kronecker {p l R : Type*} [DecidableEq p]
    [MulZeroOneClass R] (U : Matrix l l R) :
    panelDiag (fun _ : p ↦ U) = (1 : Matrix p p R) ⊗ₖ U := by
  ext ⟨m₁, i₁⟩ ⟨m₂, i₂⟩
  by_cases hm : m₁ = m₂ <;> simp [panelDiag_apply, hm]

@[simp]
theorem panelDiag_add {p l R : Type*} [DecidableEq p] [AddZeroClass R]
    (W₁ W₂ : p → Matrix l l R) : panelDiag (W₁ + W₂) = panelDiag W₁ + panelDiag W₂ := by
  ext ⟨m₁, i₁⟩ ⟨m₂, i₂⟩; by_cases hm : m₁ = m₂ <;> simp [panelDiag_apply, hm]

@[simp]
theorem panelDiag_mul {p l R : Type*} [Fintype p] [Fintype l] [DecidableEq p]
    [NonUnitalNonAssocSemiring R] (W₁ W₂ : p → Matrix l l R) :
    panelDiag (fun m ↦ W₁ m * W₂ m) = panelDiag W₁ * panelDiag W₂ := by
  ext ⟨m₁, i₁⟩ ⟨m₂, i₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hm : m₁ = m₂
  · subst hm
    rw [panelDiag_apply_same, Finset.sum_eq_single m₁]
    · simp [Matrix.mul_apply]
    · intro m' _ hm'
      refine Finset.sum_eq_zero fun i' _ ↦ ?_
      rw [panelDiag_apply_ne W₁ i₁ i' (Ne.symm hm'), zero_mul]
    · simp
  · rw [panelDiag_apply_ne _ i₁ i₂ hm]; symm
    apply Finset.sum_eq_zero; intro m' _
    apply Finset.sum_eq_zero; intro i' _
    by_cases hm1 : m₁ = m'
    · subst hm1; rw [panelDiag_apply_ne W₂ i' i₂ hm, mul_zero]
    · rw [panelDiag_apply_ne W₁ i₁ i' hm1, zero_mul]

@[simp]
theorem panelDiag_transpose {p l R : Type*} [DecidableEq p] [Zero R] (W : p → Matrix l l R) :
    (panelDiag W)ᵀ = panelDiag fun m ↦ (W m)ᵀ := by
  ext ⟨m₁, i₁⟩ ⟨m₂, i₂⟩; by_cases hm : m₁ = m₂ <;> simp [panelDiag_apply, hm, eq_comm]

@[simp]
theorem panelDiag_conjTranspose {p l R : Type*} [DecidableEq p] [AddMonoid R] [StarAddMonoid R]
    (W : p → Matrix l l R) : (panelDiag W)ᴴ = panelDiag fun m ↦ (W m)ᴴ := by
  ext ⟨m₁, i₁⟩ ⟨m₂, i₂⟩; by_cases hm : m₁ = m₂ <;> simp [panelDiag_apply, hm, eq_comm]

/-- Right inverse identity for `panelDiag W` when every panel filter `W m` is invertible. -/
theorem panelDiag_mul_inv {p l R : Type*} [Fintype p] [Fintype l] [DecidableEq p]
    [DecidableEq l] [CommRing R] {W : p → Matrix l l R} (hW : ∀ m, IsUnit (W m)) :
    panelDiag W * panelDiag (fun m ↦ (W m)⁻¹) = 1 := by
  rw [← panelDiag_mul]
  have hfun : (fun m ↦ W m * (W m)⁻¹) = (1 : p → Matrix l l R) := by
    ext m i j; rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hW m))]; rfl
  rw [hfun, panelDiag_one]

/-- Left inverse identity for `panelDiag W` when every panel filter `W m` is invertible. -/
theorem inv_mul_panelDiag {p l R : Type*} [Fintype p] [Fintype l] [DecidableEq p]
    [DecidableEq l] [CommRing R] {W : p → Matrix l l R} (hW : ∀ m, IsUnit (W m)) :
    panelDiag (fun m ↦ (W m)⁻¹) * panelDiag W = 1 := by
  rw [← panelDiag_mul]
  have hfun : (fun m ↦ (W m)⁻¹ * W m) = (1 : p → Matrix l l R) := by
    ext m i j; rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hW m))]; rfl
  rw [hfun, panelDiag_one]

/-- The matrix inverse of `panelDiag W` is `panelDiag (fun m ↦ (W m)⁻¹)` when invertible. -/
theorem panelDiag_inv {p l R : Type*} [Fintype p] [Fintype l] [DecidableEq p] [DecidableEq l]
    [CommRing R] {W : p → Matrix l l R} (hW : ∀ m, IsUnit (W m)) :
    (panelDiag W)⁻¹ = panelDiag fun m ↦ (W m)⁻¹ :=
  Matrix.inv_eq_right_inv (panelDiag_mul_inv hW)

/-- `panelDiag W` is invertible if and only if every panel filter `W m` is invertible. -/
theorem isUnit_panelDiag_iff {p l R : Type*} [Fintype p] [Fintype l] [DecidableEq p]
    [DecidableEq l] [CommRing R] (W : p → Matrix l l R) :
    IsUnit (panelDiag W) ↔ ∀ m, IsUnit (W m) := by
  refine ⟨fun h m ↦ ?_, fun hW ↦ isUnit_iff_exists_inv.mpr
    ⟨panelDiag fun m ↦ (W m)⁻¹, panelDiag_mul_inv hW⟩⟩
  rcases h with ⟨U, hU⟩
  let Uinv : Matrix (p × l) (p × l) R := ↑U⁻¹
  refine isUnit_iff_exists_inv'.mpr ⟨Matrix.of fun i j ↦ Uinv (m, i) (m, j), ?_⟩
  ext i j
  have hmul := congr_fun (congr_fun (show Uinv * panelDiag W = 1 from by
    rw [← hU]; exact Units.inv_mul U) (m, i)) (m, j)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq,
    true_and] at hmul ⊢
  rw [← hmul]; symm; rw [Finset.sum_eq_single m]
  · simp
  · intro m' _ hm'
    apply Finset.sum_eq_zero; intro i' _
    rw [panelDiag_apply_ne W i' j hm', mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ m))

/-- Extract the `l × k` local channel block for panel `m` from a stacked `Matrix (p × l) k R`. -/
def panelBlock {p l k R : Type*} (H : Matrix (p × l) k R) (m : p) : Matrix l k R :=
  Matrix.of fun i j ↦ H (m, i) j

/-- Definitional expansion of `panelBlock`. -/
theorem panelBlock_def {p l k R : Type*} (H : Matrix (p × l) k R) (m : p) :
    panelBlock H m = Matrix.of fun i j ↦ H (m, i) j := by rfl

@[simp, grind =]
theorem panelBlock_apply {p l k R : Type*} (H : Matrix (p × l) k R) (m : p) (i : l) (j : k) :
    panelBlock H m i j = H (m, i) j := by rfl

/-- Stack a family `B : p → Matrix l k R` of per-panel blocks into `Matrix (p × l) k R`. -/
def fromPanelBlocks {p l k R : Type*} (B : p → Matrix l k R) : Matrix (p × l) k R :=
  Matrix.of fun (m, i) j ↦ B m i j

/-- Definitional expansion of `fromPanelBlocks`. -/
theorem fromPanelBlocks_def {p l k R : Type*} (B : p → Matrix l k R) :
    fromPanelBlocks B = Matrix.of fun (m, i) j ↦ B m i j := by rfl

@[simp, grind =]
theorem fromPanelBlocks_apply {p l k R : Type*} (B : p → Matrix l k R) (x : p × l) (j : k) :
    fromPanelBlocks B x j = B x.1 x.2 j := by rfl

@[simp]
theorem panelBlock_fromPanelBlocks {p l k R : Type*} (B : p → Matrix l k R) (m : p) :
    panelBlock (fromPanelBlocks B) m = B m := by
  ext i j; simp

@[simp]
theorem fromPanelBlocks_panelBlock {p l k R : Type*} (H : Matrix (p × l) k R) :
    fromPanelBlocks (panelBlock H) = H := by
  ext ⟨m, i⟩ j; simp

/-- `panelBlock` commutes with right matrix multiplication. -/
theorem panelBlock_mul {p l t k R : Type*} [Fintype t] [NonUnitalNonAssocSemiring R]
    (A : Matrix (p × l) t R) (B : Matrix t k R) (m : p) :
    panelBlock (A * B) m = panelBlock A m * B := by ext i j; simp [Matrix.mul_apply]

@[simp]
theorem panelBlock_panelDiag_mul {p l k R : Type*} [Fintype p] [Fintype l] [DecidableEq p]
    [NonUnitalNonAssocSemiring R] (W : p → Matrix l l R) (H : Matrix (p × l) k R) (m : p) :
    panelBlock (panelDiag W * H) m = W m * panelBlock H m := by
  ext i j
  simp only [panelBlock_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single m]
  · simp
  · intro m' _ hm'
    exact Finset.sum_eq_zero fun i' _ ↦ by rw [panelDiag_apply_ne W i i' hm'.symm, zero_mul]
  · simp

/-- Horizontal concatenation `[B_1 ... B_q]` of a family `B : ι → Matrix l c R`. -/
def horizConcat {l ι c R : Type*} (B : ι → Matrix l c R) : Matrix l (ι × c) R :=
  Matrix.of fun a (i, b) ↦ B i a b

/-- Definitional expansion of `horizConcat`. -/
theorem horizConcat_def {l ι c R : Type*} (B : ι → Matrix l c R) :
    horizConcat B = Matrix.of fun a (i, b) ↦ B i a b := by rfl

@[simp, grind =]
theorem horizConcat_apply {l ι c R : Type*} (B : ι → Matrix l c R) (a : l) (i : ι) (b : c) :
    horizConcat B a (i, b) = B i a b := by rfl

/-- Combined signal `(Aᴴ * Wᴴ) *ᵥ y` arriving at the CPU before CPU processing. -/
def combinedSignal {m t R : Type*} [Fintype m] [Semiring R] [StarRing R]
    (W : Matrix m m R) (A : Matrix m t R) (y : m → R) : t → R := (Aᴴ * Wᴴ) *ᵥ y

/-- Definitional expansion of `combinedSignal`. -/
theorem combinedSignal_def {m t R : Type*} [Fintype m] [Semiring R] [StarRing R]
    (W : Matrix m m R) (A : Matrix m t R) (y : m → R) :
    combinedSignal W A y = (Aᴴ * Wᴴ) *ᵥ y := by rfl

@[simp, grind =]
theorem combinedSignal_apply {m t R : Type*} [Fintype m] [Semiring R] [StarRing R]
    (W : Matrix m m R) (A : Matrix m t R) (y : m → R) (j : t) :
    combinedSignal W A y j = ((Aᴴ * Wᴴ) *ᵥ y) j := by rfl

/-- Post-processed vector `(Xᴴ * Aᴴ * Wᴴ) *ᵥ y` produced at the CPU. -/
def postProcessedSignal {m t k R : Type*} [Fintype m] [Fintype t] [Semiring R] [StarRing R]
    (W : Matrix m m R) (A : Matrix m t R) (X : Matrix t k R) (y : m → R) : k → R :=
  (Xᴴ * Aᴴ * Wᴴ) *ᵥ y

/-- Definitional expansion of `postProcessedSignal`. -/
theorem postProcessedSignal_def {m t k R : Type*} [Fintype m] [Fintype t] [Semiring R]
    [StarRing R] (W : Matrix m m R) (A : Matrix m t R) (X : Matrix t k R) (y : m → R) :
    postProcessedSignal W A X y = (Xᴴ * Aᴴ * Wᴴ) *ᵥ y := by rfl

@[simp, grind =]
theorem postProcessedSignal_apply {m t k R : Type*} [Fintype m] [Fintype t] [Semiring R]
    [StarRing R] (W : Matrix m m R) (A : Matrix m t R) (X : Matrix t k R) (y : m → R) (i : k) :
    postProcessedSignal W A X y i = ((Xᴴ * Aᴴ * Wᴴ) *ᵥ y) i := by rfl

/-- Factoring `postProcessedSignal` through `combinedSignal` via CPU processing `Xᴴ`. -/
theorem postProcessedSignal_eq_mulVec_combinedSignal {m t k R : Type*} [Fintype m] [Fintype t]
    [Semiring R] [StarRing R] (W : Matrix m m R) (A : Matrix m t R) (X : Matrix t k R)
    (y : m → R) : postProcessedSignal W A X y = Xᴴ *ᵥ combinedSignal W A y := by
  rw [postProcessedSignal_def, combinedSignal_def, Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- Under a WAX factorization `H = W * A * X`, post-processing an uplink signal produces
`(Hᴴ * H) *ᵥ s + Hᴴ *ᵥ n`. -/
theorem postProcessedSignal_uplinkSignal_of_wax {m t k R : Type*} [Fintype m] [Fintype t]
    [Fintype k] [Semiring R] [StarRing R] {W : Matrix m m R} {A : Matrix m t R}
    {X : Matrix t k R} {H : Matrix m k R} (hH : H = W * A * X) (s : k → R) (n : m → R) :
    postProcessedSignal W A X (uplinkSignal H s n) = (Hᴴ * H) *ᵥ s + Hᴴ *ᵥ n := by
  have hHconj : Hᴴ = Xᴴ * Aᴴ * Wᴴ := by
    rw [hH, conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc]
  rw [postProcessedSignal_def, ← hHconj, uplinkSignal_def, Matrix.mulVec_add, Matrix.mulVec_mulVec]

/-- Explicit WAX decomposition predicate `H = panelDiag W * A * X`. -/
def IsWAXDecomp {p l t k R : Type*} [Fintype p] [Fintype l] [Fintype t] [DecidableEq p]
    [Semiring R] (A : Matrix (p × l) t R) (H : Matrix (p × l) k R)
    (W : p → Matrix l l R) (X : Matrix t k R) : Prop := H = panelDiag W * A * X

@[simp, grind =]
theorem isWAXDecomp_iff {p l t k R : Type*} [Fintype p] [Fintype l] [Fintype t] [DecidableEq p]
    [Semiring R] (A : Matrix (p × l) t R) (H : Matrix (p × l) k R)
    (W : p → Matrix l l R) (X : Matrix t k R) :
    IsWAXDecomp A H W X ↔ H = panelDiag W * A * X := by rfl

/-- Existence of a WAX decomposition `H = panelDiag W * A * X` for combining module `A`. -/
def HasWAXDecomp {p l t k R : Type*} [Fintype p] [Fintype l] [Fintype t] [DecidableEq p]
    [Semiring R] (A : Matrix (p × l) t R) (H : Matrix (p × l) k R) : Prop :=
  ∃ W X, IsWAXDecomp A H W X

/-- Definitional expansion of `HasWAXDecomp`. -/
theorem hasWAXDecomp_def {p l t k R : Type*} [Fintype p] [Fintype l] [Fintype t] [DecidableEq p]
    [Semiring R] (A : Matrix (p × l) t R) (H : Matrix (p × l) k R) :
    HasWAXDecomp A H ↔ ∃ W X, IsWAXDecomp A H W X := by rfl

/-- Existence of a WAX decomposition with every decentralized panel filter `W m` invertible. -/
def HasFullRankWAXDecomp {p l t k R : Type*} [Fintype p] [Fintype l] [Fintype t] [DecidableEq p]
    [DecidableEq l] [Semiring R] (A : Matrix (p × l) t R) (H : Matrix (p × l) k R) : Prop :=
  ∃ W X, (∀ m, IsUnit (W m)) ∧ IsWAXDecomp A H W X

/-- Definitional expansion of `HasFullRankWAXDecomp`. -/
theorem hasFullRankWAXDecomp_def {p l t k R : Type*} [Fintype p] [Fintype l] [Fintype t]
    [DecidableEq p] [DecidableEq l] [Semiring R] (A : Matrix (p × l) t R)
    (H : Matrix (p × l) k R) :
    HasFullRankWAXDecomp A H ↔ ∃ W X, (∀ m, IsUnit (W m)) ∧ IsWAXDecomp A H W X := by rfl

/-- A full-rank WAX decomposition in particular yields a WAX decomposition. -/
theorem HasFullRankWAXDecomp.hasWAXDecomp {p l t k R : Type*} [Fintype p] [Fintype l]
    [Fintype t] [DecidableEq p] [DecidableEq l] [Semiring R]
    {A : Matrix (p × l) t R} {H : Matrix (p × l) k R} (h : HasFullRankWAXDecomp A H) :
    HasWAXDecomp A H := by
  rw [hasFullRankWAXDecomp_def] at h
  rw [hasWAXDecomp_def]
  rcases h with ⟨W, X, _, hWAX⟩
  exact ⟨W, X, hWAX⟩

private lemma isUnit_iff_rank_eq_card {l F : Type*} [Fintype l] [DecidableEq l] [Field F]
    (M : Matrix l l F) : IsUnit M ↔ M.rank = Fintype.card l := by
  rw [← Matrix.mulVec_injective_iff_isUnit, Matrix.rank_eq_card_iff_mulVec_injective]

/-- If `IsWAXDecomp A H W X` holds over a field `F` and panel `m`'s local channel block has full
row rank `Fintype.card l`, then the panel filter `W m` is invertible. -/
theorem isUnit_of_isWAXDecomp_of_rank_panelBlock {p l t k F : Type*} [Fintype p] [Fintype l]
    [Fintype t] [Fintype k] [DecidableEq p] [DecidableEq l] [Field F]
    {A : Matrix (p × l) t F} {H : Matrix (p × l) k F} {W : p → Matrix l l F} {X : Matrix t k F}
    (hWAX : IsWAXDecomp A H W X) {m : p} (hrank : (panelBlock H m).rank = Fintype.card l) :
    IsUnit (W m) := by
  rw [isUnit_iff_rank_eq_card]
  have hblk : panelBlock H m = W m * panelBlock (A * X) m := by
    rw [isWAXDecomp_iff, Matrix.mul_assoc] at hWAX
    rw [hWAX, panelBlock_panelDiag_mul]
  have hle₁ : (panelBlock H m).rank ≤ (W m).rank := by
    rw [hblk]; exact Matrix.rank_mul_le_left _ _
  have hle₂ : (W m).rank ≤ Fintype.card l := Matrix.rank_le_card_width _
  omega

/-- Over a field `F`, when every local channel block `panelBlock H m` has full row rank
`Fintype.card l`, existence of a WAX decomposition is equivalent to existence of a full-rank WAX
decomposition. -/
theorem hasWAXDecomp_iff_hasFullRankWAXDecomp_of_rank_panelBlock {p l t k F : Type*}
    [Fintype p] [Fintype l] [Fintype t] [Fintype k] [DecidableEq p] [DecidableEq l] [Field F]
    {A : Matrix (p × l) t F} {H : Matrix (p × l) k F}
    (hrank : ∀ m, (panelBlock H m).rank = Fintype.card l) :
    HasWAXDecomp A H ↔ HasFullRankWAXDecomp A H := by
  refine ⟨fun h ↦ ?_, HasFullRankWAXDecomp.hasWAXDecomp⟩
  rw [hasWAXDecomp_def] at h
  rw [hasFullRankWAXDecomp_def]
  rcases h with ⟨W, X, hWAX⟩
  exact ⟨W, X, fun m ↦ isUnit_of_isWAXDecomp_of_rank_panelBlock hWAX (hrank m), hWAX⟩

/-- For any Kronecker combining module `Atil ⊗ₖ 1_l` over a commutative ring `R`, full-rank WAX
decomposability is unaffected by fixing any chosen panel filter `W m₀` to an arbitrary invertible
matrix `W₁`. -/
theorem hasFullRankWAXDecomp_kronecker_arbitrary_panel {p t l k R : Type*} [Fintype p]
    [Fintype t] [Fintype l] [DecidableEq p] [DecidableEq l] [CommRing R]
    {Atil : Matrix p t R} {H : Matrix (p × l) k R}
    (h : HasFullRankWAXDecomp (Atil ⊗ₖ (1 : Matrix l l R)) H)
    (m₀ : p) {W₁ : Matrix l l R} (hW₁ : IsUnit W₁) :
    ∃ W X, W m₀ = W₁ ∧ (∀ m, IsUnit (W m)) ∧
      IsWAXDecomp (Atil ⊗ₖ (1 : Matrix l l R)) H W X := by
  classical
  rw [hasFullRankWAXDecomp_def] at h
  rcases h with ⟨W₀, X₀, hW₀, hWAX₀⟩
  have hdet₀ : IsUnit (W₀ m₀).det := (Matrix.isUnit_iff_isUnit_det _).mp (hW₀ m₀)
  let U : Matrix l l R := (W₀ m₀)⁻¹ * W₁
  have hU : IsUnit U := ((Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_nonsing_inv_det _ hdet₀)).mul hW₁
  have hdetU : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  refine ⟨fun m ↦ W₀ m * U, ((1 : Matrix t t R) ⊗ₖ U⁻¹) * X₀, ?_, fun m ↦ (hW₀ m).mul hU, ?_⟩
  · dsimp only [U]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet₀, Matrix.one_mul]
  · rw [isWAXDecomp_iff] at hWAX₀ ⊢
    have hdiag : panelDiag (fun m ↦ W₀ m * U) = panelDiag W₀ * ((1 : Matrix p p R) ⊗ₖ U) := by
      rw [panelDiag_mul, panelDiag_const_eq_one_kronecker]
    have hkron : ((1 : Matrix p p R) ⊗ₖ U) * (Atil ⊗ₖ (1 : Matrix l l R)) *
        ((1 : Matrix t t R) ⊗ₖ U⁻¹) = Atil ⊗ₖ (1 : Matrix l l R) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_one, Matrix.mul_nonsing_inv _ hdetU]
    calc H = panelDiag W₀ * (Atil ⊗ₖ (1 : Matrix l l R)) * X₀ := hWAX₀
      _ = panelDiag W₀ * (((1 : Matrix p p R) ⊗ₖ U) * (Atil ⊗ₖ (1 : Matrix l l R)) *
            ((1 : Matrix t t R) ⊗ₖ U⁻¹)) * X₀ := by rw [hkron]
      _ = panelDiag (fun m ↦ W₀ m * U) * (Atil ⊗ₖ (1 : Matrix l l R)) *
            (((1 : Matrix t t R) ⊗ₖ U⁻¹) * X₀) := by
          rw [hdiag]; simp only [Matrix.mul_assoc]

end SystemModel

/-! ### 2. Canonical IID proper complex Gaussian random channel carrier and validity -/

section RandomChannel

open scoped ComplexOrder

/-- Assemble an entry vector `ω : m × k → R` into its `m × k` channel matrix `Matrix m k R`. -/
def entryToMatrix {m k R : Type*} (ω : m × k → R) : Matrix m k R :=
  Matrix.of fun i j ↦ ω (i, j)

/-- Definitional expansion of `entryToMatrix`. -/
theorem entryToMatrix_def {m k R : Type*} (ω : m × k → R) :
    entryToMatrix ω = Matrix.of fun i j ↦ ω (i, j) := by rfl

@[simp, grind =]
theorem entryToMatrix_apply {m k R : Type*} (ω : m × k → R) (i : m) (j : k) :
    entryToMatrix ω i j = ω (i, j) := by rfl

/-- Standard IID proper complex Gaussian distribution `𝒞𝒩(0, I)` on `m × k → ℂ`. -/
noncomputable def stdComplexGaussianMeasure (m k : Type*) [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] : Measure (m × k → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (m × k) (m × k) ℂ)

/-- Definitional expansion of `stdComplexGaussianMeasure`. -/
theorem stdComplexGaussianMeasure_def (m k : Type*) [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] :
    stdComplexGaussianMeasure m k =
      TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (m × k) (m × k) ℂ) := by rfl

/-- `stdComplexGaussianMeasure m k` is a probability measure. -/
instance instIsProbabilityMeasureStdComplexGaussian (m k : Type*) [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] : IsProbabilityMeasure (stdComplexGaussianMeasure m k) := by
  rw [stdComplexGaussianMeasure_def]; infer_instance

/-- `stdComplexGaussianMeasure m k` is absolutely continuous with respect to Lebesgue `volume`. -/
theorem stdComplexGaussianMeasure_absolutelyContinuous_volume (m k : Type*) [Fintype m]
    [Fintype k] [DecidableEq m] [DecidableEq k] :
    stdComplexGaussianMeasure m k ≪ (volume : Measure (m × k → ℂ)) := by
  rw [stdComplexGaussianMeasure_def,
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 Matrix.PosDef.one]
  exact withDensity_absolutelyContinuous _ _

/-- Lebesgue `volume` is absolutely continuous with respect to `stdComplexGaussianMeasure m k`. -/
theorem volume_absolutelyContinuous_stdComplexGaussianMeasure (m k : Type*) [Fintype m]
    [Fintype k] [DecidableEq m] [DecidableEq k] :
    (volume : Measure (m × k → ℂ)) ≪ stdComplexGaussianMeasure m k := by
  rw [stdComplexGaussianMeasure_def,
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 Matrix.PosDef.one,
    TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
  exact MeasureTheory.absolutelyContinuous_withDensity_ofReal
    (TauCeti.Probability.measurable_properComplexGaussianPDFReal 0 _).aemeasurable
    (Filter.Eventually.of_forall fun z ↦
      TauCeti.Probability.properComplexGaussianPDFReal_pos 0 z Matrix.PosDef.one)

/-- Equivalence of almost-everywhere predicates under `stdComplexGaussianMeasure` and `volume`. -/
theorem ae_stdComplexGaussianMeasure_iff_ae_volume {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] {P : (m × k → ℂ) → Prop} :
    (∀ᵐ ω ∂stdComplexGaussianMeasure m k, P ω) ↔
      ∀ᵐ ω : m × k → ℂ ∂volume, P ω :=
  ⟨fun h ↦ (volume_absolutelyContinuous_stdComplexGaussianMeasure m k).ae_le h,
   fun h ↦ (stdComplexGaussianMeasure_absolutelyContinuous_volume m k).ae_le h⟩

private lemma measurable_mvPolynomial_eval {σ : Type*} (P : MvPolynomial σ ℂ) :
    Measurable (fun ω : σ → ℂ ↦ MvPolynomial.eval ω P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using measurable_const
  | add p q hp hq =>
      have h := hp.add hq
      simpa only [Pi.add_def, map_add] using h
  | mul_X p i hp =>
      have h := hp.mul (measurable_pi_apply i)
      simpa only [Pi.mul_def, map_mul, MvPolynomial.eval_X] using h

private lemma ae_mvPolynomial_eval_ne_zero_fin :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ), P ≠ 0 →
      ∀ᵐ ω : Fin n → ℂ ∂volume, MvPolynomial.eval ω P ≠ 0
  | 0, P, hP => by
      have hC : MvPolynomial.constantCoeff P ≠ 0 := by
        intro hc
        apply hP
        ext d
        have hd : d = 0 := Subsingleton.elim _ _
        subst hd
        rw [← MvPolynomial.constantCoeff_eq]
        exact hc
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      have hω : P = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
        ext d
        have hd : d = 0 := Subsingleton.elim _ _
        subst hd
        simp [MvPolynomial.constantCoeff_eq]
      rw [hω, MvPolynomial.eval_C]
      exact hC
  | n + 1, P, hP => by
      let Q : Polynomial (MvPolynomial (Fin n) ℂ) := MvPolynomial.finSuccEquiv ℂ n P
      have hQ : Q ≠ 0 :=
        fun h0 ↦ hP ((MvPolynomial.finSuccEquiv ℂ n).injective (by simp [Q, h0]))
      have hex : ∃ d, Q.coeff d ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hQ (AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ by simpa using hall d))
      rcases hex with ⟨d, hd⟩
      have ih := ae_mvPolynomial_eval_ne_zero_fin n (Q.coeff d) hd
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0
      have hmp : MeasurePreserving e (volume : Measure (Fin (n + 1) → ℂ))
          ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))) := by
        rw [MeasureTheory.volume_pi, MeasureTheory.volume_pi]
        exact MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (n + 1) ↦ (volume : Measure ℂ)) 0
      have hmeas : MeasurableSet {p : ℂ × (Fin n → ℂ) | MvPolynomial.eval (e.symm p) P ≠ 0} :=
        ((measurable_mvPolynomial_eval P).comp e.symm.measurable) (measurableSet_singleton 0).compl
      have hswap : MeasurePreserving Prod.swap
          (volume.prod volume : Measure ((Fin n → ℂ) × ℂ)) (volume.prod volume) :=
        MeasureTheory.Measure.measurePreserving_swap
      have hmeas' : MeasurableSet {q : (Fin n → ℂ) × ℂ |
          MvPolynomial.eval (e.symm q.swap) P ≠ 0} :=
        hmeas.preimage measurable_swap
      have h1 : ∀ᵐ q : (Fin n → ℂ) × ℂ ∂volume.prod volume,
          MvPolynomial.eval (e.symm q.swap) P ≠ 0 := by
        rw [MeasureTheory.Measure.ae_prod_iff_ae_ae hmeas']
        filter_upwards [ih] with w hw
        let qw : Polynomial ℂ := Q.map (MvPolynomial.eval w)
        have hqw_ne : qw ≠ 0 := by
          intro h0
          have hcd : qw.coeff d = 0 := by rw [h0, Polynomial.coeff_zero]
          rw [Polynomial.coeff_map] at hcd
          exact hw hcd
        have hfin : Set.Finite {z : ℂ | Polynomial.eval z qw = 0} := by
          refine (qw.roots.toFinset.finite_toSet).subset fun z hz ↦ ?_
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hqw_ne]
          exact hz
        have hnull : (volume : Measure ℂ) {z : ℂ | Polynomial.eval z qw = 0} = 0 :=
          hfin.measure_zero volume
        have hae_z : ∀ᵐ z : ℂ ∂volume, Polynomial.eval z qw ≠ 0 :=
          compl_mem_ae_iff.mpr hnull
        filter_upwards [hae_z] with z hz
        have heval : MvPolynomial.eval (e.symm (z, w)) P = Polynomial.eval z qw := by
          have hsymm : e.symm (z, w) = Fin.cons z w :=
            MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons z w
          rw [hsymm, MvPolynomial.eval_eq_eval_mv_eval']
        dsimp only [Prod.swap]
        rw [heval]
        exact hz
      have hprod : ∀ᵐ p : ℂ × (Fin n → ℂ) ∂volume.prod volume,
          MvPolynomial.eval (e.symm p) P ≠ 0 := by
        rw [← hswap.map_eq, ae_map_iff hswap.measurable.aemeasurable hmeas]
        exact h1
      have hpull : ∀ᵐ ω : Fin (n + 1) → ℂ ∂volume, MvPolynomial.eval (e.symm (e ω)) P ≠ 0 := by
        rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable hmeas] at hprod
        exact hprod
      filter_upwards [hpull] with ω hω
      simpa only [e.symm_apply_apply] using hω

/-- Any nonzero multivariate polynomial `P : MvPolynomial σ ℂ` on a finite index set `σ` is
non-vanishing almost everywhere with respect to Lebesgue `volume`. -/
theorem ae_mvPolynomial_eval_ne_zero {σ : Type*} [Fintype σ] {P : MvPolynomial σ ℂ} (hP : P ≠ 0) :
    ∀ᵐ ω : σ → ℂ ∂volume, MvPolynomial.eval ω P ≠ 0 := by
  let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  let P' : MvPolynomial (Fin (Fintype.card σ)) ℂ := MvPolynomial.rename e.symm P
  have hP' : P' ≠ 0 := by
    intro h0
    apply hP
    exact (MvPolynomial.renameEquiv ℂ e.symm).injective (by simpa [P'] using h0)
  have hae' := ae_mvPolynomial_eval_ne_zero_fin (Fintype.card σ) P' hP'
  let me := MeasurableEquiv.piCongrLeft (fun _ : σ ↦ ℂ) e
  have hmp : MeasurePreserving me volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : σ ↦ ℂ) e
  have hmeas : MeasurableSet {ω : σ → ℂ | MvPolynomial.eval ω P ≠ 0} :=
    (measurable_mvPolynomial_eval P) (measurableSet_singleton 0).compl
  rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable hmeas]
  filter_upwards [hae'] with x hx
  have hfun : x ∘ e.symm = me x := by
    ext s
    change x (e.symm s) = Equiv.piCongrLeft (fun _ : σ ↦ ℂ) e x s
    simp [Equiv.piCongrLeft_apply]
  have heval : MvPolynomial.eval x P' = MvPolynomial.eval (me x) P := by
    dsimp only [P']
    rw [MvPolynomial.eval_rename, hfun]
  exact heval ▸ hx

private lemma rank_submatrix_le_of_equiv {a b a' b' F : Type*} [Finite a] [Fintype b]
    [Fintype b'] [Field F] (N : Matrix a b F) (fa : a' ≃ a) (fb : b' ≃ b) :
    (N.submatrix fa fb).rank ≤ N.rank := by
  classical
  let _ : Fintype a := Fintype.ofFinite a
  let L : Matrix a' a F := (1 : Matrix a a F).submatrix fa id
  let R : Matrix b b' F := (1 : Matrix b b F).submatrix id fb
  have hfac : N.submatrix fa fb = L * N * R := by
    ext i j
    simp only [Matrix.mul_apply, L, R, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    rw [Finset.sum_eq_single (fb j)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (fa i)]
      · simp
      · intro x _ hx; simp [hx.symm]
      · simp
    · intro y _ hy; simp [hy]
    · simp
  rw [hfac]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

private lemma rank_submatrix_equiv {r c r' c' F : Type*} [Finite r] [Fintype c] [Finite r']
    [Fintype c'] [Field F] (M : Matrix r c F) (er : r' ≃ r) (ec : c' ≃ c) :
    (M.submatrix er ec).rank = M.rank := by
  refine le_antisymm (rank_submatrix_le_of_equiv M er ec) ?_
  have hsymm : M = (M.submatrix er ec).submatrix er.symm ec.symm := by
    ext i j; simp
  calc M.rank = ((M.submatrix er ec).submatrix er.symm ec.symm).rank := by rw [← hsymm]
    _ ≤ (M.submatrix er ec).rank := rank_submatrix_le_of_equiv (M.submatrix er ec) er.symm ec.symm

/-- Under `stdComplexGaussianMeasure m k`, every submatrix obtained by injective row and column
embeddings `f : Fin r ↪ m` and `g : Fin c ↪ k` has full rank `min r c` with probability `1`. -/
theorem ae_submatrix_rank_eq_min (m k : Type*) [Fintype m] [Fintype k]
    [DecidableEq m] [DecidableEq k] :
    ∀ᵐ ω ∂stdComplexGaussianMeasure m k,
      ∀ {r c : ℕ} (f : Fin r ↪ m) (g : Fin c ↪ k),
        ((entryToMatrix ω).submatrix f g).rank = min r c := by
  rw [ae_stdComplexGaussianMeasure_iff_ae_volume]
  let Pair := {rc : ℕ × ℕ // rc.1 ≤ Fintype.card m ∧ rc.2 ≤ Fintype.card k}
  have hpair : ∀ p : Pair, ∀ f : Fin p.1.1 ↪ m, ∀ g : Fin p.1.2 ↪ k,
      ∀ᵐ ω : m × k → ℂ ∂volume,
        ((entryToMatrix ω).submatrix f g).rank = min p.1.1 p.1.2 := by
    intro ⟨⟨r, c⟩, hr, hc⟩ f g
    let s := min r c
    let fr : Fin s ↪ m := (Fin.castLEEmb (Nat.min_le_left r c)).trans f
    let gc : Fin s ↪ k := (Fin.castLEEmb (Nat.min_le_right r c)).trans g
    let Mpoly : Matrix (Fin s) (Fin s) (MvPolynomial (m × k) ℂ) :=
      Matrix.of fun i j ↦ MvPolynomial.X (fr i, gc j)
    let P : MvPolynomial (m × k) ℂ := Mpoly.det
    have hP : P ≠ 0 := by
      classical
      let ω₀ : m × k → ℂ := fun x ↦
        if ∃ i : Fin s, x = (fr i, gc i) then 1 else 0
      have heval : MvPolynomial.eval ω₀ P = 1 := by
        dsimp only [P]
        rw [RingHom.map_det (MvPolynomial.eval ω₀) Mpoly]
        have hmat : (MvPolynomial.eval ω₀).mapMatrix Mpoly = 1 := by
          ext i j
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Mpoly, Matrix.of_apply,
            MvPolynomial.eval_X, ω₀, Prod.mk.injEq, fr.injective.eq_iff, gc.injective.eq_iff]
          by_cases hij : i = j
          · subst hij; simp
          · have hji : j ≠ i := Ne.symm hij
            simp [hij, hji]
        rw [hmat, Matrix.det_one]
      intro h0; rw [h0, map_zero] at heval; exact zero_ne_one heval
    filter_upwards [ae_mvPolynomial_eval_ne_zero hP] with ω hω
    have hle : ((entryToMatrix ω).submatrix f g).rank ≤ s := by
      dsimp only [s]
      exact le_min (by simpa using Matrix.rank_le_card_height ((entryToMatrix ω).submatrix f g))
        (by simpa using Matrix.rank_le_card_width ((entryToMatrix ω).submatrix f g))
    let Sub : Matrix (Fin s) (Fin s) ℂ :=
      ((entryToMatrix ω).submatrix f g).submatrix
        (Fin.castLE (Nat.min_le_left r c)) (Fin.castLE (Nat.min_le_right r c))
    have hdet : Sub.det ≠ 0 := by
      have heq : Sub = (MvPolynomial.eval ω).mapMatrix Mpoly := by
        ext i j
        simp only [Sub, Matrix.submatrix_apply, entryToMatrix_apply, RingHom.mapMatrix_apply,
          Matrix.map_apply, Mpoly, Matrix.of_apply, MvPolynomial.eval_X, fr, gc,
          Function.Embedding.trans_apply, Fin.castLEEmb_apply]
      rw [heq, ← RingHom.map_det (MvPolynomial.eval ω) Mpoly]
      exact hω
    have hSub_rank : Sub.rank = s := by
      have hu : IsUnit Sub := (Matrix.isUnit_iff_isUnit_det Sub).mpr (isUnit_iff_ne_zero.mpr hdet)
      simpa using (isUnit_iff_rank_eq_card Sub).mp hu
    have hge : s ≤ ((entryToMatrix ω).submatrix f g).rank := by
      rw [← hSub_rank]
      let E₁ : Matrix (Fin s) (Fin r) ℂ :=
        (1 : Matrix (Fin r) (Fin r) ℂ).submatrix (Fin.castLE (Nat.min_le_left r c)) id
      let E₂ : Matrix (Fin c) (Fin s) ℂ :=
        (1 : Matrix (Fin c) (Fin c) ℂ).submatrix id (Fin.castLE (Nat.min_le_right r c))
      have hfac : Sub = E₁ * ((entryToMatrix ω).submatrix f g) * E₂ := by
        ext i j
        simp only [Matrix.mul_apply, E₁, E₂, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
        rw [Finset.sum_eq_single (Fin.castLE (Nat.min_le_right r c) j)]
        · simp only [↓reduceIte, mul_one]
          rw [Finset.sum_eq_single (Fin.castLE (Nat.min_le_left r c) i)]
          · simp [Sub]
          · intro x _ hx; simp [hx.symm]
          · simp
        · intro y _ hy; simp [hy]
        · simp
      rw [hfac]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    exact le_antisymm hle hge
  have hae_all : ∀ᵐ ω : m × k → ℂ ∂volume, ∀ (p : Pair) (f : Fin p.1.1 ↪ m) (g : Fin p.1.2 ↪ k),
      ((entryToMatrix ω).submatrix f g).rank = min p.1.1 p.1.2 := by
    rw [MeasureTheory.ae_all_iff]
    intro p
    rw [MeasureTheory.ae_all_iff]
    intro f
    rw [MeasureTheory.ae_all_iff]
    exact hpair p f
  filter_upwards [hae_all] with ω hω r c f g
  exact hω ⟨(r, c), Fintype.card_fin r ▸ Fintype.card_le_of_injective f f.injective,
    Fintype.card_fin c ▸ Fintype.card_le_of_injective g g.injective⟩ f g

/-- Under `stdComplexGaussianMeasure (p × l) k` with `Fintype.card l ≤ Fintype.card k`, every
panel block `panelBlock (entryToMatrix ω) m` has full row rank `Fintype.card l` with probability
`1`. -/
theorem ae_rank_panelBlock_eq_card {p l k : Type*} [Fintype p] [Fintype l] [Fintype k]
    [DecidableEq p] [DecidableEq l] [DecidableEq k] (hlk : Fintype.card l ≤ Fintype.card k) :
    ∀ᵐ ω ∂stdComplexGaussianMeasure (p × l) k,
      ∀ m : p, (panelBlock (entryToMatrix ω) m).rank = Fintype.card l := by
  filter_upwards [ae_submatrix_rank_eq_min (p × l) k] with ω hω m
  let el : Fin (Fintype.card l) ≃ l := (Fintype.equivFin l).symm
  let ek : Fin (Fintype.card k) ≃ k := (Fintype.equivFin k).symm
  let fm : Fin (Fintype.card l) ↪ p × l :=
    ⟨fun i ↦ (m, el i), fun i j hij ↦ el.injective (Prod.mk.inj hij).2⟩
  have hsub := hω fm ek.toEmbedding
  rw [min_eq_left hlk] at hsub
  have heq : (entryToMatrix ω).submatrix fm ek.toEmbedding =
      (panelBlock (entryToMatrix ω) m).submatrix el ek := by
    ext i j; rfl
  rw [heq, rank_submatrix_equiv _ el ek] at hsub
  exact hsub

/-- Validity of a combining module `A : Matrix (p × l) t ℂ` for WAX decomposition with user index
type `k`: a standard IID proper complex Gaussian channel matrix admits WAX decomposition with
probability `1`. -/
def IsValidWAXCombining {p l t : Type*} [Fintype p] [Fintype l] [Fintype t]
    [DecidableEq p] [DecidableEq l] (k : Type*) [Fintype k] [DecidableEq k]
    (A : Matrix (p × l) t ℂ) : Prop :=
  ∀ᵐ ω ∂stdComplexGaussianMeasure (p × l) k, HasWAXDecomp A (entryToMatrix ω)

/-- Definitional expansion of `IsValidWAXCombining`. -/
theorem isValidWAXCombining_def {p l t : Type*} [Fintype p] [Fintype l] [Fintype t]
    [DecidableEq p] [DecidableEq l] (k : Type*) [Fintype k] [DecidableEq k]
    (A : Matrix (p × l) t ℂ) :
    IsValidWAXCombining k A ↔
      ∀ᵐ ω ∂stdComplexGaussianMeasure (p × l) k, HasWAXDecomp A (entryToMatrix ω) := by rfl

/-- `IsValidWAXCombining k A` is equivalent to Lebesgue almost-everywhere WAX decomposability. -/
theorem isValidWAXCombining_iff_ae_volume {p l t : Type*} [Fintype p] [Fintype l] [Fintype t]
    [DecidableEq p] [DecidableEq l] (k : Type*) [Fintype k] [DecidableEq k]
    (A : Matrix (p × l) t ℂ) :
    IsValidWAXCombining k A ↔
      ∀ᵐ ω : (p × l) × k → ℂ ∂volume, HasWAXDecomp A (entryToMatrix ω) := by
  rw [isValidWAXCombining_def]
  exact ae_stdComplexGaussianMeasure_iff_ae_volume

/-- When `Fintype.card l ≤ Fintype.card k`, `IsValidWAXCombining k A` is equivalent to
almost-everywhere full-rank WAX decomposability. -/
theorem isValidWAXCombining_iff_ae_fullRank {p l t : Type*} [Fintype p] [Fintype l] [Fintype t]
    [DecidableEq p] [DecidableEq l] (k : Type*) [Fintype k] [DecidableEq k]
    (hlk : Fintype.card l ≤ Fintype.card k) (A : Matrix (p × l) t ℂ) :
    IsValidWAXCombining k A ↔
      ∀ᵐ ω ∂stdComplexGaussianMeasure (p × l) k, HasFullRankWAXDecomp A (entryToMatrix ω) := by
  rw [isValidWAXCombining_def]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ hfull ↦ hfull.hasWAXDecomp⟩
  filter_upwards [h, ae_rank_panelBlock_eq_card hlk] with ω hw hrank
  exact (hasWAXDecomp_iff_hasFullRankWAXDecomp_of_rank_panelBlock hrank).mp hw

/-- Zariski-open criterion for `IsValidWAXCombining`: if a nonzero polynomial `P` in the channel
entries certifies `HasWAXDecomp A H` whenever `eval P ≠ 0`, then `IsValidWAXCombining k A` holds. -/
theorem isValidWAXCombining_of_mvPolynomial {p l t k : Type*} [Fintype p] [Fintype l] [Fintype t]
    [Fintype k] [DecidableEq p] [DecidableEq l] [DecidableEq k] {A : Matrix (p × l) t ℂ}
    {P : MvPolynomial ((p × l) × k) ℂ} (hP : P ≠ 0)
    (hsol : ∀ H : Matrix (p × l) k ℂ,
      MvPolynomial.eval (fun idx ↦ H idx.1 idx.2) P ≠ 0 → HasWAXDecomp A H) :
    IsValidWAXCombining k A := by
  rw [isValidWAXCombining_iff_ae_volume]
  filter_upwards [ae_mvPolynomial_eval_ne_zero hP] with ω hω
  exact hsol (entryToMatrix ω) hω

end RandomChannel

/-! ### 3. Fundamental and achievable WAX trade-off conditions -/

section TradeOff

/-- Fundamental lower bound on CPU inputs `T`: `max (M * (K - L) / K) (K - 1) < T`. -/
def waxTradeoffT (M K L T : ℕ) : Prop :=
  max ((M : ℝ) * ((K : ℝ) - L) / K) ((K : ℝ) - 1) < T

/-- Definitional expansion of `waxTradeoffT`. -/
theorem waxTradeoffT_def (M K L T : ℕ) :
    waxTradeoffT M K L T ↔ max ((M : ℝ) * ((K : ℝ) - L) / K) ((K : ℝ) - 1) < T := by rfl

/-- Equivalent lower bound on multiplications per antenna `L`: `K * (M - T) / M < L`. -/
def waxTradeoffL (M K L T : ℕ) : Prop := (K : ℝ) * ((M : ℝ) - T) / M < L

/-- Definitional expansion of `waxTradeoffL`. -/
theorem waxTradeoffL_def (M K L T : ℕ) :
    waxTradeoffL M K L T ↔ (K : ℝ) * ((M : ℝ) - T) / M < L := by rfl

/-- Panel-count formulation of the fundamental trade-off: `K * (Mp - Tp) / Mp < L`. -/
def waxTradeoffPanel (Mp Tp K L : ℕ) : Prop := (K : ℝ) * ((Mp : ℝ) - Tp) / Mp < L

/-- Definitional expansion of `waxTradeoffPanel`. -/
theorem waxTradeoffPanel_def (Mp Tp K L : ℕ) :
    waxTradeoffPanel Mp Tp K L ↔ (K : ℝ) * ((Mp : ℝ) - Tp) / Mp < L := by rfl

/-- Achievable trade-off with one fixed `L × L` panel filter: `K * (Mp - Tp) / (Mp - 1) ≤ L`. -/
def achievableTradeoff (Mp Tp K L : ℕ) : Prop :=
  (K : ℝ) * ((Mp : ℝ) - Tp) / ((Mp : ℝ) - 1) ≤ L

/-- Definitional expansion of `achievableTradeoff`. -/
theorem achievableTradeoff_def (Mp Tp K L : ℕ) :
    achievableTradeoff Mp Tp K L ↔ (K : ℝ) * ((Mp : ℝ) - Tp) / ((Mp : ℝ) - 1) ≤ L := by rfl

/-- Natural-number characterization of `waxTradeoffT` for positive user count `K > 0`. -/
theorem waxTradeoffT_iff_nat (M K L T : ℕ) (hK : 0 < K) :
    waxTradeoffT M K L T ↔ M * K < T * K + M * L ∧ K ≤ T := by
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [waxTradeoffT_def, max_lt_iff, div_lt_iff₀ hKr]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have h1' : (M : ℝ) * K < T * K + M * L := by linarith
    have h2' : (K : ℝ) < T + 1 := by linarith
    exact ⟨by exact_mod_cast h1', Nat.lt_succ_iff.mp (by exact_mod_cast h2')⟩
  · have h1' : (M : ℝ) * K < T * K + M * L := by exact_mod_cast h1
    have h2' : (K : ℝ) ≤ T := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩

/-- Natural-number characterization of `waxTradeoffL` for positive antenna count `M > 0`. -/
theorem waxTradeoffL_iff_nat (M K L T : ℕ) (hM : 0 < M) :
    waxTradeoffL M K L T ↔ K * M < L * M + K * T := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [waxTradeoffL_def, div_lt_iff₀ hMr]
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · have h1' : (K : ℝ) * M < L * M + K * T := by linarith
    exact_mod_cast h1'
  · have h1' : (K : ℝ) * M < L * M + K * T := by exact_mod_cast h1
    linarith

/-- Equivalence between `waxTradeoffT` and `waxTradeoffL` when `K ≤ T`, `0 < M`, and `0 < K`. -/
theorem waxTradeoffT_iff_waxTradeoffL (M K L T : ℕ) (hM : 0 < M) (hK : 0 < K) (hKT : K ≤ T) :
    waxTradeoffT M K L T ↔ waxTradeoffL M K L T := by
  rw [waxTradeoffT_iff_nat M K L T hK, waxTradeoffL_iff_nat M K L T hM]
  exact ⟨fun ⟨h, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, hKT⟩⟩

/-- Equivalence between `waxTradeoffL (Mp * L) K L (Tp * L)` and `waxTradeoffPanel Mp Tp K L`. -/
theorem waxTradeoffL_iff_waxTradeoffPanel (Mp Tp K L : ℕ) (hL : 0 < L) :
    waxTradeoffL (Mp * L) K L (Tp * L) ↔ waxTradeoffPanel Mp Tp K L := by
  have hLr : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [waxTradeoffL_def, waxTradeoffPanel_def]
  have heq : (K : ℝ) * (↑(Mp * L) - ↑(Tp * L)) / ↑(Mp * L) =
      (K : ℝ) * ((Mp : ℝ) - Tp) / Mp := by
    push_cast
    calc (K : ℝ) * ((Mp : ℝ) * L - (Tp : ℝ) * L) / ((Mp : ℝ) * L)
        = ((K : ℝ) * ((Mp : ℝ) - Tp) * L) / ((Mp : ℝ) * L) := by ring
      _ = (K : ℝ) * ((Mp : ℝ) - Tp) / Mp := mul_div_mul_right _ _ hLr
  rw [heq]

/-- The achievable trade-off strictly implies `waxTradeoffPanel` when `1 < Mp`, `Tp < Mp`, `0 < K`.
-/
theorem achievableTradeoff_implies_waxTradeoffPanel {Mp Tp K L : ℕ}
    (hMp : 1 < Mp) (hTp : Tp < Mp) (hK : 0 < K) (h : achievableTradeoff Mp Tp K L) :
    waxTradeoffPanel Mp Tp K L := by
  rw [achievableTradeoff_def] at h; rw [waxTradeoffPanel_def]
  have hnum : 0 < (K : ℝ) * ((Mp : ℝ) - Tp) := by
    have : (Tp : ℝ) < Mp := Nat.cast_lt.mpr hTp
    exact mul_pos (Nat.cast_pos.mpr hK) (by linarith)
  have hden1 : (0 : ℝ) < (Mp : ℝ) - 1 := by
    have : (1 : ℝ) < Mp := by exact_mod_cast hMp
    linarith
  exact lt_of_lt_of_le (div_lt_div_of_pos_left hnum hden1 (by linarith)) h

end TradeOff

/-! ### 4. Shared panel-block and sparse combining definitions -/

section SparseDefinitions

/-- Difference `Φ = Mp - Tp` between panel count `Mp` and normalized CPU inputs `Tp`. -/
def waxPhi (Mp Tp : ℕ) : ℕ := Mp - Tp

/-- Definitional expansion of `waxPhi`. -/
theorem waxPhi_def (Mp Tp : ℕ) : waxPhi Mp Tp = Mp - Tp := by rfl

/-- Integer quotient `Q₁ = ⌊(Tp - 1) / Φ⌋`. -/
def waxQ1 (Tp Φ : ℕ) : ℕ := (Tp - 1) / Φ

/-- Definitional expansion of `waxQ1`. -/
theorem waxQ1_def (Tp Φ : ℕ) : waxQ1 Tp Φ = (Tp - 1) / Φ := by rfl

/-- Remainder `J = (Tp - 1) - Q₁ * Φ` in the Euclidean division of `Tp - 1` by `Φ`. -/
def waxJ (Tp Φ : ℕ) : ℕ := (Tp - 1) - waxQ1 Tp Φ * Φ

/-- Definitional expansion of `waxJ`. -/
theorem waxJ_def (Tp Φ : ℕ) : waxJ Tp Φ = (Tp - 1) - waxQ1 Tp Φ * Φ := by rfl

@[simp]
theorem waxJ_eq_mod (Tp Φ : ℕ) : waxJ Tp Φ = (Tp - 1) % Φ := by
  rw [waxJ_def, waxQ1_def, Nat.mod_def, mul_comm]

/-- Decomposition `1 + waxJ Tp Φ + waxQ1 Tp Φ * Φ = Tp` for `0 < Tp`. -/
theorem one_add_waxJ_add_waxQ1_mul {Tp Φ : ℕ} (hTp : 0 < Tp) :
    1 + waxJ Tp Φ + waxQ1 Tp Φ * Φ = Tp := by
  rw [waxJ_eq_mod, waxQ1_def, mul_comm ((Tp - 1) / Φ) Φ]
  have hdiv := Nat.div_add_mod (Tp - 1) Φ
  omega

/-- Ceiling quotient `Q₂ = ⌈Φ / (Tp - 1)⌉ = (Φ + (Tp - 1) - 1) / (Tp - 1)`. -/
def waxQ2 (Tp Φ : ℕ) : ℕ := (Φ + (Tp - 1) - 1) / (Tp - 1)

/-- Definitional expansion of `waxQ2`. -/
theorem waxQ2_def (Tp Φ : ℕ) : waxQ2 Tp Φ = (Φ + (Tp - 1) - 1) / (Tp - 1) := by rfl

/-- Height `Π = Φ - (Q₂ - 1) * (Tp - 1)` of the final cropped identity block. -/
def waxPi (Tp Φ : ℕ) : ℕ := Φ - (waxQ2 Tp Φ - 1) * (Tp - 1)

/-- Definitional expansion of `waxPi`. -/
theorem waxPi_def (Tp Φ : ℕ) : waxPi Tp Φ = Φ - (waxQ2 Tp Φ - 1) * (Tp - 1) := by rfl

/-- When `1 < Tp` and `0 < Φ`, the ceiling quotient `waxQ2 Tp Φ` is positive. -/
theorem waxQ2_pos {Tp Φ : ℕ} (hTp : 1 < Tp) (hPhi : 0 < Φ) : 0 < waxQ2 Tp Φ := by
  rw [waxQ2_def, Nat.div_pos_iff]
  refine ⟨by omega, by omega⟩

/-- When `1 < Tp` and `0 < Φ`, `(waxQ2 Tp Φ - 1) * (Tp - 1) < Φ`. -/
theorem waxQ2_sub_one_mul_lt {Tp Φ : ℕ} (hTp : 1 < Tp) (hPhi : 0 < Φ) :
    (waxQ2 Tp Φ - 1) * (Tp - 1) < Φ := by
  have hq : 1 ≤ waxQ2 Tp Φ := waxQ2_pos hTp hPhi
  have hmul : waxQ2 Tp Φ * (Tp - 1) ≤ Φ + (Tp - 1) - 1 := by
    rw [waxQ2_def]; exact Nat.div_mul_le_self _ _
  have hexp : waxQ2 Tp Φ * (Tp - 1) = (waxQ2 Tp Φ - 1) * (Tp - 1) + (Tp - 1) := by
    calc waxQ2 Tp Φ * (Tp - 1) = (waxQ2 Tp Φ - 1 + 1) * (Tp - 1) := by rw [Nat.sub_add_cancel hq]
      _ = (waxQ2 Tp Φ - 1) * (Tp - 1) + (Tp - 1) := by ring
  omega

/-- Decomposition `(waxQ2 Tp Φ - 1) * (Tp - 1) + waxPi Tp Φ = Φ` when `1 < Tp` and `0 < Φ`. -/
theorem waxQ2_sub_one_mul_add_waxPi {Tp Φ : ℕ} (hTp : 1 < Tp) (hPhi : 0 < Φ) :
    (waxQ2 Tp Φ - 1) * (Tp - 1) + waxPi Tp Φ = Φ := by
  have hlt := waxQ2_sub_one_mul_lt hTp hPhi
  rw [waxPi_def]; omega

/-- Positivity and upper bound `0 < waxPi Tp Φ ∧ waxPi Tp Φ ≤ Tp - 1` for `1 < Tp`, `0 < Φ`. -/
theorem waxPi_pos_and_le {Tp Φ : ℕ} (hTp : 1 < Tp) (hPhi : 0 < Φ) :
    0 < waxPi Tp Φ ∧ waxPi Tp Φ ≤ Tp - 1 := by
  have hd : 0 < Tp - 1 := by omega
  have hlt := waxQ2_sub_one_mul_lt hTp hPhi
  have hq : 1 ≤ waxQ2 Tp Φ := waxQ2_pos hTp hPhi
  have hdiv : Φ + (Tp - 1) - 1 < waxQ2 Tp Φ * (Tp - 1) + (Tp - 1) := by
    rw [waxQ2_def]; exact Nat.lt_div_mul_add hd
  have hexp : waxQ2 Tp Φ * (Tp - 1) = (waxQ2 Tp Φ - 1) * (Tp - 1) + (Tp - 1) := by
    calc waxQ2 Tp Φ * (Tp - 1) = (waxQ2 Tp Φ - 1 + 1) * (Tp - 1) := by rw [Nat.sub_add_cancel hq]
      _ = (waxQ2 Tp Φ - 1) * (Tp - 1) + (Tp - 1) := by ring
  rw [waxPi_def]; omega

/-- Ceiling quotient `Q₂ = ⌈Φ / J⌉ = (Φ + J - 1) / J` with `J = waxJ Tp Φ`. -/
def waxQ2FromJ (Tp Φ : ℕ) : ℕ := (Φ + waxJ Tp Φ - 1) / waxJ Tp Φ

/-- Definitional expansion of `waxQ2FromJ`. -/
theorem waxQ2FromJ_def (Tp Φ : ℕ) : waxQ2FromJ Tp Φ = (Φ + waxJ Tp Φ - 1) / waxJ Tp Φ := by rfl

/-- When `0 < waxJ Tp Φ` and `0 < Φ`, `waxQ2FromJ Tp Φ` is positive. -/
theorem waxQ2FromJ_pos {Tp Φ : ℕ} (hJ : 0 < waxJ Tp Φ) (hPhi : 0 < Φ) :
    0 < waxQ2FromJ Tp Φ := by
  rw [waxQ2FromJ_def, Nat.div_pos_iff]
  exact ⟨hJ, by omega⟩

/-- Top `T_P × T_P` panel-level block of `Atil : Matrix (p₁ ⊕ p₂) t R`. -/
def topPanelBlock {p₁ p₂ t R : Type*} (Atil : Matrix (p₁ ⊕ p₂) t R) : Matrix p₁ t R :=
  Atil.submatrix Sum.inl id

/-- Definitional expansion of `topPanelBlock`. -/
theorem topPanelBlock_def {p₁ p₂ t R : Type*} (Atil : Matrix (p₁ ⊕ p₂) t R) :
    topPanelBlock Atil = Atil.submatrix Sum.inl id := by rfl

@[simp, grind =]
theorem topPanelBlock_apply {p₁ p₂ t R : Type*} (Atil : Matrix (p₁ ⊕ p₂) t R) (m : p₁) (j : t) :
    topPanelBlock Atil m j = Atil (Sum.inl m) j := by rfl

/-- Bottom `Φ × T_P` panel-level block of `Atil : Matrix (p₁ ⊕ p₂) t R`. -/
def botPanelBlock {p₁ p₂ t R : Type*} (Atil : Matrix (p₁ ⊕ p₂) t R) : Matrix p₂ t R :=
  Atil.submatrix Sum.inr id

/-- Definitional expansion of `botPanelBlock`. -/
theorem botPanelBlock_def {p₁ p₂ t R : Type*} (Atil : Matrix (p₁ ⊕ p₂) t R) :
    botPanelBlock Atil = Atil.submatrix Sum.inr id := by rfl

@[simp, grind =]
theorem botPanelBlock_apply {p₁ p₂ t R : Type*} (Atil : Matrix (p₁ ⊕ p₂) t R) (m : p₂) (j : t) :
    botPanelBlock Atil m j = Atil (Sum.inr m) j := by rfl

/-- Assemble a reduced combining matrix with identity top block `1` and bottom block `AtilB`. -/
def fromBotPanelBlock {p₁ p₂ R : Type*} [DecidableEq p₁] [Zero R] [One R]
    (AtilB : Matrix p₂ p₁ R) : Matrix (p₁ ⊕ p₂) p₁ R :=
  Matrix.fromRows (1 : Matrix p₁ p₁ R) AtilB

/-- Definitional expansion of `fromBotPanelBlock`. -/
theorem fromBotPanelBlock_def {p₁ p₂ R : Type*} [DecidableEq p₁] [Zero R] [One R]
    (AtilB : Matrix p₂ p₁ R) :
    fromBotPanelBlock AtilB = Matrix.fromRows (1 : Matrix p₁ p₁ R) AtilB := by rfl

@[simp, grind =]
theorem fromBotPanelBlock_apply_inl {p₁ p₂ R : Type*} [DecidableEq p₁] [Zero R] [One R]
    (AtilB : Matrix p₂ p₁ R) (m₁ j : p₁) :
    fromBotPanelBlock AtilB (Sum.inl m₁) j = (1 : Matrix p₁ p₁ R) m₁ j := by rfl

@[simp, grind =]
theorem fromBotPanelBlock_apply_inr {p₁ p₂ R : Type*} [DecidableEq p₁] [Zero R] [One R]
    (AtilB : Matrix p₂ p₁ R) (m₂ : p₂) (j : p₁) :
    fromBotPanelBlock AtilB (Sum.inr m₂) j = AtilB m₂ j := by rfl

@[simp]
theorem topPanelBlock_fromBotPanelBlock {p₁ p₂ R : Type*} [DecidableEq p₁] [Zero R] [One R]
    (AtilB : Matrix p₂ p₁ R) : topPanelBlock (fromBotPanelBlock AtilB) = 1 := by
  ext m₁ j; simp

@[simp]
theorem botPanelBlock_fromBotPanelBlock {p₁ p₂ R : Type*} [DecidableEq p₁] [Zero R] [One R]
    (AtilB : Matrix p₂ p₁ R) : botPanelBlock (fromBotPanelBlock AtilB) = AtilB := by
  ext m₂ j; simp

/-- First sparse bottom-block construction `[1_{Φ × 1}  0_{Φ × J}  I_Φ  ...  I_Φ]`. -/
def tildeAB1 (R : Type*) [Zero R] [One R] (Tp Φ : ℕ) : Matrix (Fin Φ) (Fin Tp) R :=
  Matrix.of fun r c ↦
    if c.1 = 0 ∨ (1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1) then 1 else 0

/-- Definitional expansion of `tildeAB1`. -/
theorem tildeAB1_def (R : Type*) [Zero R] [One R] (Tp Φ : ℕ) : tildeAB1 R Tp Φ =
    Matrix.of fun r c ↦ if c.1 = 0 ∨ (1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1)
      then 1 else 0 := by rfl

@[simp, grind =]
theorem tildeAB1_apply (R : Type*) [Zero R] [One R] (Tp Φ : ℕ) (r : Fin Φ) (c : Fin Tp) :
    tildeAB1 R Tp Φ r c = if c.1 = 0 ∨
      (1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1) then 1 else 0 := by rfl

/-- Reduced panel combining matrix associated to `tildeAB1`. -/
def tildeA1 (R : Type*) [Zero R] [One R] (Tp Φ : ℕ) : Matrix (Fin Tp ⊕ Fin Φ) (Fin Tp) R :=
  fromBotPanelBlock (tildeAB1 R Tp Φ)

/-- Definitional expansion of `tildeA1`. -/
theorem tildeA1_def (R : Type*) [Zero R] [One R] (Tp Φ : ℕ) :
    tildeA1 R Tp Φ = fromBotPanelBlock (tildeAB1 R Tp Φ) := by rfl

/-- Full Kronecker combining matrix `tildeA1 ⊗ₖ 1_L` for the first sparse construction. -/
def combiningA1 (R : Type*) [Mul R] [Zero R] [One R] (Tp Φ L : ℕ) :
    Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin Tp × Fin L) R :=
  tildeA1 R Tp Φ ⊗ₖ (1 : Matrix (Fin L) (Fin L) R)

/-- Definitional expansion of `combiningA1`. -/
theorem combiningA1_def (R : Type*) [Mul R] [Zero R] [One R] (Tp Φ L : ℕ) :
    combiningA1 R Tp Φ L = tildeA1 R Tp Φ ⊗ₖ (1 : Matrix (Fin L) (Fin L) R) := by rfl

/-- Second sparse bottom-block construction stacking `Q₂` scaled `[α_q 1, I_{Tp - 1}]` blocks
(cropped at row `Φ`, with block index `q = r / (Tp - 1)`). -/
def tildeAB2 {R : Type*} [Zero R] [One R] (Tp Φ : ℕ) (α : ℕ → R) :
    Matrix (Fin Φ) (Fin Tp) R :=
  Matrix.of fun r c ↦
    if c.1 = 0 then α (r.1 / (Tp - 1)) else if r.1 % (Tp - 1) = c.1 - 1 then 1 else 0

/-- Definitional expansion of `tildeAB2`. -/
theorem tildeAB2_def {R : Type*} [Zero R] [One R] (Tp Φ : ℕ) (α : ℕ → R) : tildeAB2 Tp Φ α =
    Matrix.of fun r c ↦
      if c.1 = 0 then α (r.1 / (Tp - 1)) else if r.1 % (Tp - 1) = c.1 - 1 then 1 else 0 := by rfl

@[simp, grind =]
theorem tildeAB2_apply {R : Type*} [Zero R] [One R] (Tp Φ : ℕ) (α : ℕ → R)
    (r : Fin Φ) (c : Fin Tp) : tildeAB2 Tp Φ α r c =
      if c.1 = 0 then α (r.1 / (Tp - 1)) else if r.1 % (Tp - 1) = c.1 - 1 then 1 else 0 := by rfl

/-- Reduced panel combining matrix associated to `tildeAB2`. -/
def tildeA2 {R : Type*} [Zero R] [One R] (Tp Φ : ℕ) (α : ℕ → R) :
    Matrix (Fin Tp ⊕ Fin Φ) (Fin Tp) R :=
  fromBotPanelBlock (tildeAB2 Tp Φ α)

/-- Definitional expansion of `tildeA2`. -/
theorem tildeA2_def {R : Type*} [Zero R] [One R] (Tp Φ : ℕ) (α : ℕ → R) :
    tildeA2 Tp Φ α = fromBotPanelBlock (tildeAB2 Tp Φ α) := by rfl

/-- Full Kronecker combining matrix `tildeA2 ⊗ₖ 1_L` for the second sparse construction. -/
def combiningA2 {R : Type*} [Mul R] [Zero R] [One R] (Tp Φ L : ℕ) (α : ℕ → R) :
    Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin Tp × Fin L) R :=
  tildeA2 Tp Φ α ⊗ₖ (1 : Matrix (Fin L) (Fin L) R)

/-- Definitional expansion of `combiningA2`. -/
theorem combiningA2_def {R : Type*} [Mul R] [Zero R] [One R] (Tp Φ L : ℕ) (α : ℕ → R) :
    combiningA2 Tp Φ L α = tildeA2 Tp Φ α ⊗ₖ (1 : Matrix (Fin L) (Fin L) R) := by rfl

/-- Third sparse bottom-block construction `[1_{Φ × 1}  [1_{Q₂ × 1} ⊗ I_J]_{1:Φ, :}  I_Φ ... I_Φ]`
combining the first and second constructions. -/
def tildeAB3 (R : Type*) [Zero R] [One R] (Tp Φ : ℕ) : Matrix (Fin Φ) (Fin Tp) R :=
  Matrix.of fun r c ↦
    if c.1 = 0 ∨ (1 ≤ c.1 ∧ c.1 < 1 + waxJ Tp Φ ∧ r.1 % waxJ Tp Φ = c.1 - 1) ∨
        (1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1) then 1 else 0

/-- Definitional expansion of `tildeAB3`. -/
theorem tildeAB3_def (R : Type*) [Zero R] [One R] (Tp Φ : ℕ) : tildeAB3 R Tp Φ =
    Matrix.of fun r c ↦
      if c.1 = 0 ∨ (1 ≤ c.1 ∧ c.1 < 1 + waxJ Tp Φ ∧ r.1 % waxJ Tp Φ = c.1 - 1) ∨
          (1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1) then 1 else 0 := by rfl

@[simp, grind =]
theorem tildeAB3_apply (R : Type*) [Zero R] [One R] (Tp Φ : ℕ) (r : Fin Φ) (c : Fin Tp) :
    tildeAB3 R Tp Φ r c =
      if c.1 = 0 ∨ (1 ≤ c.1 ∧ c.1 < 1 + waxJ Tp Φ ∧ r.1 % waxJ Tp Φ = c.1 - 1) ∨
          (1 + waxJ Tp Φ ≤ c.1 ∧ (c.1 - (1 + waxJ Tp Φ)) % Φ = r.1) then 1 else 0 := by rfl

/-- Reduced panel combining matrix associated to `tildeAB3`. -/
def tildeA3 (R : Type*) [Zero R] [One R] (Tp Φ : ℕ) : Matrix (Fin Tp ⊕ Fin Φ) (Fin Tp) R :=
  fromBotPanelBlock (tildeAB3 R Tp Φ)

/-- Definitional expansion of `tildeA3`. -/
theorem tildeA3_def (R : Type*) [Zero R] [One R] (Tp Φ : ℕ) :
    tildeA3 R Tp Φ = fromBotPanelBlock (tildeAB3 R Tp Φ) := by rfl

/-- Full Kronecker combining matrix `tildeA3 ⊗ₖ 1_L` for the third sparse construction. -/
def combiningA3 (R : Type*) [Mul R] [Zero R] [One R] (Tp Φ L : ℕ) :
    Matrix ((Fin Tp ⊕ Fin Φ) × Fin L) (Fin Tp × Fin L) R :=
  tildeA3 R Tp Φ ⊗ₖ (1 : Matrix (Fin L) (Fin L) R)

/-- Definitional expansion of `combiningA3`. -/
theorem combiningA3_def (R : Type*) [Mul R] [Zero R] [One R] (Tp Φ L : ℕ) :
    combiningA3 R Tp Φ L = tildeA3 R Tp Φ ⊗ₖ (1 : Matrix (Fin L) (Fin L) R) := by rfl

/-- When `waxJ Tp Φ = 0`, `tildeAB3` reduces to `tildeAB1`. -/
theorem tildeAB3_eq_tildeAB1_of_waxJ_eq_zero (R : Type*) [Zero R] [One R] {Tp Φ : ℕ}
    (hJ : waxJ Tp Φ = 0) : tildeAB3 R Tp Φ = tildeAB1 R Tp Φ := by
  ext r c
  rw [tildeAB3_apply, tildeAB1_apply, hJ]
  have hcond : (c.1 = 0 ∨ (1 ≤ c.1 ∧ c.1 < 1 + 0 ∧ r.1 % 0 = c.1 - 1) ∨
      (1 + 0 ≤ c.1 ∧ (c.1 - (1 + 0)) % Φ = r.1)) ↔
      (c.1 = 0 ∨ (1 + 0 ≤ c.1 ∧ (c.1 - (1 + 0)) % Φ = r.1)) := by omega
  simp only [hcond]

/-- When `waxQ1 Tp Φ = 0` and `0 < Tp`, `tildeAB3` coincides with `tildeAB2` with unit first-column
weights `fun _ ↦ 1`. -/
theorem tildeAB3_eq_tildeAB2_of_waxQ1_eq_zero (R : Type*) [Zero R] [One R] {Tp Φ : ℕ}
    (hTp : 0 < Tp) (hQ1 : waxQ1 Tp Φ = 0) :
    tildeAB3 R Tp Φ = tildeAB2 Tp Φ (fun _ ↦ (1 : R)) := by
  have hJ : waxJ Tp Φ = Tp - 1 := by rw [waxJ_def, hQ1, zero_mul, Nat.sub_zero]
  ext r c
  rw [tildeAB3_apply, tildeAB2_apply, hJ]
  by_cases hc0 : c.1 = 0
  · simp [hc0]
  · have hc1 : 1 ≤ c.1 := by omega
    have hlt : c.1 < 1 + (Tp - 1) := by have := c.2; omega
    have hnot : ¬ (1 + (Tp - 1) ≤ c.1) := by omega
    by_cases hmod : r.1 % (Tp - 1) = c.1 - 1 <;> simp [hc0, hc1, hlt, hnot, hmod]

end SparseDefinitions

end Papers.arxiv_2309_04297
