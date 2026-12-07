/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malong Ke, Zhen Gao, Mingyu Zhou, Dezhi
   Zheng, Derrick Wing Kwan Ng, H. Vincent Poor, "Next-Generation URLLC with Massive Devices: A
   Unified Semi-Blind Detection Framework for Sourced and Unsourced Random Access",
   arXiv:2303.04414 (v2), https://arxiv.org/abs/2303.04414. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Complex.Norm
import Mathlib.Basic.Complex.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# System Model, Angular-Domain DFT, and Ambiguity Invariance

Canonical formalization of the uplink massive random access (MRA) system model, spatial channel
model, unitary angular-domain discrete Fourier transform, active submatrix reduction, unsourced
common-codebook reformulation, coherent pseudoinverse data detection, and phase/permutation
ambiguity invariance from Sections II–IV of arXiv:2303.04414v2.

## Main declarations

* Signal & channel: `activeMask`, `mraChannelMatrix`, `rxSlotSignal`, `rxFrameSignal`,
  `rxFrameSignal_col_eq_rxSlotSignal`, `arrayResponse`, `angularDirection`, `spatialChannel`,
  `norm_toLp_arrayResponse`.
* Angular-domain DFT & active reduction: `dftMatrix`, `dftMatrix_apply`, `dftMatrix_apply_exp`,
  `dftMatrix_conjTranspose_mulVec_arrayResponse_grid`, `dftMatrix_mulVec_arrayResponse_grid`,
  `angularChannel_row_support_card_le`, `angularSpatialChannel_col_support_card_le`,
  `dftMatrix_mem_unitaryGroup`, `frobenius_norm_sq_unitary_mul`, `frobenius_norm_unitary_mul`,
  `angular_rxFrameSignal_eq`, `frobenius_angular_eq_spatial`, `activeSubCols`, `activeSubRows`,
  `mul_eq_activeSubCols_mul_activeSubRows`.
* Unsourced codebook & coherent pseudoinverse: `codewordSelectionMatrix`,
  `codewordSelectionMatrix_row_support_card_le`,
  `unsourced_effectiveChannel_row_support_card_le`, `unsourced_rxFrame_eq`, `matrixPinv`,
  `matrixPinv_penrose_one`, `matrixPinv_penrose_two`, `matrixPinv_isHermitian_mul_right`,
  `matrixPinv_isHermitian_mul_left`, `matrixPinv_mul_self_of_linearIndependent`,
  `coherentDataEstimate`, `coherentDataEstimate_eq_add_noise`.
* Transmitter parameters & ambiguity invariance: `idBitLength`, `frameSymbolLength`,
  `le_two_pow_idBitLength`, `pskSymbol`, `norm_pskSymbol`, `diagonal_phase_mem_unitaryGroup`,
  `ambiguity_product_invariant`, `ambiguity_frobenius_invariant`.

## Source correspondence

`Eq_rxSlot`, `Eq_rxFrame`, `Eq_chModel`, `Eq_chSupp`, `Eq_dataDet`, `Eq_rxFrameAng`,
`Eq_rxUnsourced`, `Eq_rxAngAct`, and phase/permutation invariance in `manuscript.tex`
(`arXiv:2303.04414v2`). Source discrepancies: none for the declarations in this module.
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_04414

/-! ### Uplink Massive Random Access Signal Model -/

/-- Binary activity indicator `α_k ∈ {0, 1}` embedded into `ℂ` for an active device subset `A`. -/
def activeMask {K : ℕ} (A : Finset (Fin K)) (k : Fin K) : ℂ :=
  by classical exact if k ∈ A then 1 else 0

/-- Defining equation for `activeMask`. -/
theorem activeMask_def {K : ℕ} (A : Finset (Fin K)) (k : Fin K) :
    activeMask A k = by classical exact if k ∈ A then 1 else 0 := (rfl)

/-- Value of `activeMask` on active devices. -/
@[simp] theorem activeMask_of_mem {K : ℕ} {A : Finset (Fin K)} {k : Fin K} (hk : k ∈ A) :
    activeMask A k = 1 := by classical simp [activeMask, hk]

/-- Value of `activeMask` on inactive devices. -/
@[simp] theorem activeMask_of_notMem {K : ℕ} {A : Finset (Fin K)} {k : Fin K} (hk : k ∉ A) :
    activeMask A k = 0 := by classical simp [activeMask, hk]

/-- MRA spatial channel matrix `G = [α₁ g₁, ..., α_K g_K] ∈ ℂ^{N × K}` combining device activity
and individual channel vectors. -/
def mraChannelMatrix {N K : ℕ} (A : Finset (Fin K)) (g : Fin K → Fin N → ℂ) :
    Matrix (Fin N) (Fin K) ℂ := Matrix.of fun n k ↦ activeMask A k * g k n

/-- Defining equation for `mraChannelMatrix`. -/
theorem mraChannelMatrix_def {N K : ℕ} (A : Finset (Fin K)) (g : Fin K → Fin N → ℂ) :
    mraChannelMatrix A g = Matrix.of fun n k ↦ activeMask A k * g k n := (rfl)

/-- Entrywise evaluation of `mraChannelMatrix`. -/
@[simp] theorem mraChannelMatrix_apply {N K : ℕ} (A : Finset (Fin K)) (g : Fin K → Fin N → ℂ)
    (n : Fin N) (k : Fin K) : mraChannelMatrix A g n k = activeMask A k * g k n := (rfl)

/-- Inactive columns of `mraChannelMatrix` vanish identically. -/
theorem mraChannelMatrix_eq_zero_of_notMem {N K : ℕ} {A : Finset (Fin K)}
    (g : Fin K → Fin N → ℂ) {k : Fin K} (hk : k ∉ A) (n : Fin N) :
    mraChannelMatrix A g n k = 0 := by simp [hk]

/-- Received signal vector `r_l = ∑ k, g_k α_k x_{k,l} + w_l` in the `l`-th symbol slot. -/
def rxSlotSignal {N K L : ℕ} (G : Matrix (Fin N) (Fin K) ℂ)
    (X : Matrix (Fin K) (Fin L) ℂ) (W : Matrix (Fin N) (Fin L) ℂ) (l : Fin L) : Fin N → ℂ :=
  G *ᵥ (fun k ↦ X k l) + fun n ↦ W n l

/-- Defining equation for `rxSlotSignal`. -/
theorem rxSlotSignal_def {N K L : ℕ} (G : Matrix (Fin N) (Fin K) ℂ)
    (X : Matrix (Fin K) (Fin L) ℂ) (W : Matrix (Fin N) (Fin L) ℂ) (l : Fin L) :
    rxSlotSignal G X W l = G *ᵥ (fun k ↦ X k l) + fun n ↦ W n l := (rfl)

/-- Entrywise evaluation of `rxSlotSignal`. -/
@[simp] theorem rxSlotSignal_apply {N K L : ℕ} (G : Matrix (Fin N) (Fin K) ℂ)
    (X : Matrix (Fin K) (Fin L) ℂ) (W : Matrix (Fin N) (Fin L) ℂ) (l : Fin L) (n : Fin N) :
    rxSlotSignal G X W l n = (∑ k : Fin K, G n k * X k l) + W n l := by
  simp [rxSlotSignal, Matrix.mulVec, dotProduct]

/-- Frame-level received signal matrix `R = G X + W ∈ ℂ^{N × L}` over `L` symbol durations. -/
def rxFrameSignal {N K L : ℕ} (G : Matrix (Fin N) (Fin K) ℂ)
    (X : Matrix (Fin K) (Fin L) ℂ) (W : Matrix (Fin N) (Fin L) ℂ) :
    Matrix (Fin N) (Fin L) ℂ := G * X + W

/-- Defining equation for `rxFrameSignal`. -/
theorem rxFrameSignal_def {N K L : ℕ} (G : Matrix (Fin N) (Fin K) ℂ)
    (X : Matrix (Fin K) (Fin L) ℂ) (W : Matrix (Fin N) (Fin L) ℂ) :
    rxFrameSignal G X W = G * X + W := (rfl)

/-- Entrywise evaluation of `rxFrameSignal`. -/
@[simp] theorem rxFrameSignal_apply {N K L : ℕ} (G : Matrix (Fin N) (Fin K) ℂ)
    (X : Matrix (Fin K) (Fin L) ℂ) (W : Matrix (Fin N) (Fin L) ℂ) (n : Fin N) (l : Fin L) :
    rxFrameSignal G X W n l = (G * X) n l + W n l := (rfl)

/-- The `l`-th column of `rxFrameSignal (mraChannelMatrix A g) X W` equals the slot signal
`∑ k, g_k α_k x_{k,l} + w_l` (`Eq_rxSlot` and `Eq_rxFrame`). -/
theorem rxFrameSignal_col_eq_rxSlotSignal {N K L : ℕ} (A : Finset (Fin K))
    (g : Fin K → Fin N → ℂ) (X : Matrix (Fin K) (Fin L) ℂ) (W : Matrix (Fin N) (Fin L) ℂ)
    (l : Fin L) (n : Fin N) :
    rxFrameSignal (mraChannelMatrix A g) X W n l =
      (∑ k : Fin K, g k n * activeMask A k * X k l) + W n l := by
  simp only [rxFrameSignal_apply, Matrix.mul_apply, mraChannelMatrix_apply]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### Spatial Multi-Path Channel and Array Steering Vector -/

/-- Normalized ULA steering vector `a_R(φ)_n = N^{-1/2} exp(-i 2π n φ)` for `0 ≤ n < N`. -/
def arrayResponse (N : ℕ) (φ : ℝ) (n : Fin N) : ℂ :=
  ((Real.sqrt N : ℂ)⁻¹) * Complex.exp (-Complex.I * (2 * Real.pi * (n : ℝ) * φ))

/-- Defining equation for `arrayResponse`. -/
theorem arrayResponse_def (N : ℕ) (φ : ℝ) :
    arrayResponse N φ = fun n : Fin N ↦ ((Real.sqrt N : ℂ)⁻¹) *
      Complex.exp (-Complex.I * (2 * Real.pi * (n : ℝ) * φ)) := (rfl)

/-- Entrywise evaluation of `arrayResponse`. -/
@[simp] theorem arrayResponse_apply (N : ℕ) (φ : ℝ) (n : Fin N) :
    arrayResponse N φ n =
      ((Real.sqrt N : ℂ)⁻¹) * Complex.exp (-Complex.I * (2 * Real.pi * (n : ℝ) * φ)) := (rfl)

/-- Normalized directional parameter `φ = (d / λ) sin ψ` for antenna spacing `d`, wavelength `λ`,
and physical angle-of-arrival `ψ`. -/
def angularDirection (d lam ψ : ℝ) : ℝ := (d / lam) * Real.sin ψ

/-- Defining equation for `angularDirection`. -/
theorem angularDirection_def (d lam ψ : ℝ) :
    angularDirection d lam ψ = (d / lam) * Real.sin ψ := (rfl)

/-- Multi-path spatial channel vector `g_k = ρ_k ∑_{p=1}^P β_{k,p} a_R(φ_{k,p})` (`Eq_chModel`). -/
def spatialChannel (N P : ℕ) (ρ : ℂ) (β : Fin P → ℂ) (φ : Fin P → ℝ) : Fin N → ℂ :=
  fun n ↦ ρ * ∑ p : Fin P, β p * arrayResponse N (φ p) n

/-- Defining equation for `spatialChannel`. -/
theorem spatialChannel_def (N P : ℕ) (ρ : ℂ) (β : Fin P → ℂ) (φ : Fin P → ℝ) :
    spatialChannel N P ρ β φ = fun n ↦ ρ * ∑ p : Fin P, β p * arrayResponse N (φ p) n := (rfl)

/-- Entrywise evaluation of `spatialChannel`. -/
@[simp] theorem spatialChannel_apply (N P : ℕ) (ρ : ℂ) (β : Fin P → ℂ) (φ : Fin P → ℝ) (n : Fin N) :
    spatialChannel N P ρ β φ n = ρ * ∑ p : Fin P, β p * arrayResponse N (φ p) n := (rfl)

/-- Every ULA array steering vector `arrayResponse N φ` has unit Euclidean norm when `0 < N`. -/
theorem norm_toLp_arrayResponse (N : ℕ) (hN : 0 < N) (φ : ℝ) :
    ‖WithLp.toLp 2 (arrayResponse N φ)‖ = 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [PiLp.norm_eq_of_L2]
  have hterm : ∀ n : Fin N, ‖arrayResponse N φ n‖ ^ 2 = (N : ℝ)⁻¹ := by
    intro n
    rw [arrayResponse_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg N)]
    have harg : -Complex.I * (2 * Real.pi * (n : ℝ) * φ) =
        (-(2 * Real.pi * (n : ℝ) * φ) : ℝ) * Complex.I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one, inv_pow, Real.sq_sqrt hNpos.le]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ hNpos.ne', Real.sqrt_one]

/-! ### Unitary Angular-Domain DFT and Active Submatrix Reduction -/

private def finZModEquiv (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun i := (i : ZMod N)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv i := Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])
  right_inv x := ZMod.natCast_zmod_val x

private def zmodFinBasis (N : ℕ) [NeZero N] :
    OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (ZMod N)) :=
  (EuclideanSpace.basisFun (ZMod N) ℂ).reindex (finZModEquiv N).symm

/-- Unitary `N × N` discrete Fourier transform matrix `A_R` on `Fin N` obtained from
`ZMod.unitaryDFT N` in the reindexed standard orthonormal basis. -/
def dftMatrix (N : ℕ) [NeZero N] : Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.toMatrix (zmodFinBasis N).toBasis (zmodFinBasis N).toBasis
    ((ZMod.unitaryDFT N : EuclideanSpace ℂ (ZMod N) →ₗ[ℂ] EuclideanSpace ℂ (ZMod N)))

/-- The normalized DFT transformation matrix `dftMatrix N` belongs to `Matrix.unitaryGroup`. -/
theorem dftMatrix_mem_unitaryGroup (N : ℕ) [NeZero N] :
    dftMatrix N ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  (ZMod.unitaryDFT N).toMatrix_mem_unitaryGroup (zmodFinBasis N) (zmodFinBasis N)

/-- Entrywise evaluation of `dftMatrix N` matching `N^{-1/2} exp(-i 2π n k / N)`. -/
theorem dftMatrix_apply (N : ℕ) [NeZero N] (n k : Fin N) :
    dftMatrix N n k =
      ((Real.sqrt N : ℂ)⁻¹) * ZMod.stdAddChar (-((k : ZMod N) * (n : ZMod N))) := by
  change (LinearMap.toMatrix (zmodFinBasis N).toBasis (zmodFinBasis N).toBasis
    (ZMod.unitaryDFT N : EuclideanSpace ℂ (ZMod N) →ₗ[ℂ] EuclideanSpace ℂ (ZMod N))) n k = _
  have hb : (zmodFinBasis N).toBasis k = EuclideanSpace.single (finZModEquiv N k) (1 : ℂ) := by
    simp [zmodFinBasis, EuclideanSpace.basisFun_apply]
  rw [LinearMap.toMatrix_apply, hb]
  change (zmodFinBasis N).repr (ZMod.unitaryDFT N (EuclideanSpace.single (finZModEquiv N k) 1)) n =
    _
  simp only [zmodFinBasis, OrthonormalBasis.repr_reindex, Equiv.symm_symm,
    EuclideanSpace.basisFun_repr, ZMod.unitaryDFT_apply, ZMod.dft_apply]
  congr 1
  exact ((Finset.sum_eq_single (finZModEquiv N k) (fun j _ hj ↦ by simp [EuclideanSpace.single, hj])
    (by simp))).trans (by simp [finZModEquiv, EuclideanSpace.single])

/-- Explicit complex exponential entry formula for `dftMatrix N`:
`[A_R]_{n,k} = N^{-1/2} exp(-i 2π n k / N)` (`Eq_rxFrameAng`, `Eq_chSupp`). -/
theorem dftMatrix_apply_exp (N : ℕ) [NeZero N] (n k : Fin N) :
    dftMatrix N n k =
      ((Real.sqrt N : ℂ)⁻¹) *
        Complex.exp (-Complex.I * (2 * Real.pi * (n : ℝ) * (k : ℝ) / (N : ℝ))) := by
  rw [dftMatrix_apply]
  congr 1
  have hcast : -((k : ZMod N) * (n : ZMod N)) = (((-((n : ℤ) * (k : ℤ)) : ℤ) : ZMod N)) := by
    push_cast; ring
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1; push_cast; ring

/-- On-grid ULA steering vectors `a_R(m / N)` (`m : Fin N`) are columns of `dftMatrix N`, so
conjugate-transpose DFT maps `a_R(m / N)` to `Pi.single m 1` (`Eq_chSupp`). -/
theorem dftMatrix_conjTranspose_mulVec_arrayResponse_grid (N : ℕ) [NeZero N] (m : Fin N) :
    (dftMatrix N)ᴴ *ᵥ arrayResponse N ((m : ℝ) / (N : ℝ)) = Pi.single m 1 := by
  have hcol : arrayResponse N ((m : ℝ) / (N : ℝ)) = dftMatrix N *ᵥ Pi.single m 1 := by
    ext n
    rw [arrayResponse_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply, dftMatrix_apply_exp]
    congr 2; push_cast; ring
  have hunit : (dftMatrix N)ᴴ * dftMatrix N = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (dftMatrix_mem_unitaryGroup N)
  rw [hcol, Matrix.mulVec_mulVec, hunit, Matrix.one_mulVec]

private theorem conj_stdAddChar {N : ℕ} [NeZero N] (z : ZMod N) :
    conj (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective z
  rw [← Int.cast_neg, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_conj]
  congr 1; simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_ofNat, Complex.conj_I,
    map_intCast, Complex.conj_natCast, Int.cast_neg]; ring

/-- Forward DFT maps an on-grid ULA steering vector `a_R(m / N)` (`m : Fin N`) to the single
nonzero entry `1` at index `(-m : ZMod N)` (`Eq_chSupp`). -/
theorem dftMatrix_mulVec_arrayResponse_grid (N : ℕ) [NeZero N] (m : Fin N) :
    dftMatrix N *ᵥ arrayResponse N ((m : ℝ) / (N : ℝ)) =
      Pi.single ⟨(-(m : ZMod N)).val, ZMod.val_lt _⟩ 1 := by
  let negIdx : Fin N → Fin N := fun i ↦ (finZModEquiv N).symm (-(finZModEquiv N i))
  change dftMatrix N *ᵥ arrayResponse N ((m : ℝ) / (N : ℝ)) = Pi.single (negIdx m) 1
  ext k
  have hrow : ∀ n : Fin N, dftMatrix N k n = (dftMatrix N)ᴴ (negIdx k) n := fun n ↦ by
    have hkNeg : (negIdx k : ZMod N) = -(k : ZMod N) := ZMod.natCast_zmod_val _
    simp only [Matrix.conjTranspose_apply, dftMatrix_apply, RCLike.star_def, map_mul,
      map_inv₀, Complex.conj_ofReal, conj_stdAddChar, hkNeg]
    congr 2; ring
  have hmul : (dftMatrix N *ᵥ arrayResponse N ((m : ℝ) / (N : ℝ))) k =
      ((dftMatrix N)ᴴ *ᵥ arrayResponse N ((m : ℝ) / (N : ℝ))) (negIdx k) := by
    simp only [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun n _ ↦ by rw [hrow n]
  rw [hmul, dftMatrix_conjTranspose_mulVec_arrayResponse_grid]
  have hiff : negIdx k = m ↔ k = negIdx m :=
    ⟨fun h ↦ by rw [← h]; simp [negIdx], fun h ↦ by rw [h]; simp [negIdx]⟩
  by_cases hkm : k = negIdx m
  · subst hkm; simp [negIdx]
  · have hkm' : negIdx k ≠ m := fun h ↦ hkm (hiff.mp h); simp [hkm, hkm']

/-- Row sparsity of the angular-domain MRA channel matrix `H = A_R G` (`Eq_chSupp2`): every
row of `dftMatrix N * mraChannelMatrix A g` has at most `A.card` (`= K_a`) nonzero entries. -/
theorem angularChannel_row_support_card_le {N K : ℕ} [NeZero N]
    (A : Finset (Fin K)) (g : Fin K → Fin N → ℂ) (n : Fin N) :
    (Finset.univ.filter fun k : Fin K ↦
      (dftMatrix N * mraChannelMatrix A g) n k ≠ 0).card ≤ A.card := by
  classical
  refine Finset.card_le_card fun k hk ↦ ?_
  have hne : (dftMatrix N * mraChannelMatrix A g) n k ≠ 0 := (Finset.mem_filter.mp hk).2
  by_contra hnot
  apply hne
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun m _ ↦ by
    rw [mraChannelMatrix_eq_zero_of_notMem g hnot m, mul_zero]

/-- Column sparsity of an on-grid `P`-path spatial channel (`Eq_chSupp`): when each path `p`
has on-grid normalized angle `φ p = (m p : ℝ) / N`, the angular-domain channel vector
`dftMatrix N *ᵥ spatialChannel N P ρ β φ` has at most `P` nonzero entries. -/
theorem angularSpatialChannel_col_support_card_le {N P : ℕ} [NeZero N]
    (ρ : ℂ) (β : Fin P → ℂ) (m : Fin P → Fin N) :
    (Finset.univ.filter fun n : Fin N ↦
      (dftMatrix N *ᵥ spatialChannel N P ρ β (fun p ↦ (m p : ℝ) / (N : ℝ))) n ≠ 0).card ≤ P := by
  classical
  let idxOf : Fin P → Fin N := fun p ↦ ⟨(-(m p : ZMod N)).val, ZMod.val_lt _⟩
  refine (Finset.card_le_card (t := Finset.univ.image idxOf) fun n hn ↦ ?_).trans
    ((Finset.card_image_le).trans (by simp))
  have hne : (dftMatrix N *ᵥ spatialChannel N P ρ β (fun p ↦ (m p : ℝ) / (N : ℝ))) n ≠ 0 :=
    (Finset.mem_filter.mp hn).2
  have hdecomp : spatialChannel N P ρ β (fun p ↦ (m p : ℝ) / (N : ℝ)) =
      ∑ p : Fin P, (ρ * β p) • arrayResponse N ((m p : ℝ) / (N : ℝ)) := by
    ext r
    simp only [spatialChannel_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hdecomp, Matrix.mulVec_sum] at hne
  simp only [Finset.sum_apply] at hne
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, dftMatrix_mulVec_arrayResponse_grid] at hp
  have hn_eq : n = idxOf p := by
    by_contra hneq
    simp [idxOf, hneq] at hp
  exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hn_eq.symm⟩

/-- Left multiplication by a unitary matrix preserves the squared Frobenius norm of any
rectangular complex matrix `A : Matrix (Fin N) (Fin L) ℂ`. -/
theorem frobenius_norm_sq_unitary_mul {N L : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (A : Matrix (Fin N) (Fin L) ℂ) :
    ‖U * A‖ ^ 2 = ‖A‖ ^ 2 := by
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hnorm (B : Matrix (Fin N) (Fin L) ℂ) : ((‖B‖ ^ 2 : ℝ) : ℂ) = (Bᴴ * B).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  apply Complex.ofReal_injective; rw [hnorm, hnorm]
  have hprod : (U * A)ᴴ * (U * A) = Aᴴ * A := by
    calc (U * A)ᴴ * (U * A) = Aᴴ * (Uᴴ * U) * A := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [hUhU, Matrix.mul_one]
  rw [hprod]

/-- Left multiplication by a unitary matrix preserves the Frobenius norm of any rectangular
complex matrix `A : Matrix (Fin N) (Fin L) ℂ`. -/
theorem frobenius_norm_unitary_mul {N L : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (A : Matrix (Fin N) (Fin L) ℂ) : ‖U * A‖ = ‖A‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (frobenius_norm_sq_unitary_mul hU A)

/-- Angular-domain transformation `Y = A_R R = H X + N` (`Eq_rxFrameAng`) for
`H = A_R G` and `N = A_R W`. -/
theorem angular_rxFrameSignal_eq {N K L : ℕ} [NeZero N] (G : Matrix (Fin N) (Fin K) ℂ)
    (X : Matrix (Fin K) (Fin L) ℂ) (W : Matrix (Fin N) (Fin L) ℂ) :
    dftMatrix N * rxFrameSignal G X W = (dftMatrix N * G) * X + dftMatrix N * W := by
  rw [rxFrameSignal_def, Matrix.mul_add, Matrix.mul_assoc]

/-- The angular-domain Frobenius approximation error equals the spatial-domain Frobenius
approximation error because `dftMatrix N` is unitary. -/
theorem frobenius_angular_eq_spatial {N K L : ℕ} [NeZero N] (R : Matrix (Fin N) (Fin L) ℂ)
    (Ghat : Matrix (Fin N) (Fin K) ℂ) (Xhat : Matrix (Fin K) (Fin L) ℂ) :
    ‖dftMatrix N * R - (dftMatrix N * Ghat) * Xhat‖ = ‖R - Ghat * Xhat‖ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_sub]
  exact frobenius_norm_unitary_mul (dftMatrix_mem_unitaryGroup N) (R - Ghat * Xhat)

/-- Active-device channel submatrix `H_act = [H]_{:, A} ∈ ℂ^{N × K_a}` indexed by `e`. -/
def activeSubCols {N K Ka : ℕ} (H : Matrix (Fin N) (Fin K) ℂ)
    {A : Finset (Fin K)} (e : Fin Ka ≃ A) : Matrix (Fin N) (Fin Ka) ℂ :=
  Matrix.of fun n j ↦ H n (e j).1

/-- Defining equation for `activeSubCols`. -/
theorem activeSubCols_def {N K Ka : ℕ} (H : Matrix (Fin N) (Fin K) ℂ)
    {A : Finset (Fin K)} (e : Fin Ka ≃ A) :
    activeSubCols H e = Matrix.of fun n j ↦ H n (e j).1 := (rfl)

/-- Entrywise evaluation of `activeSubCols`. -/
@[simp] theorem activeSubCols_apply {N K Ka : ℕ} (H : Matrix (Fin N) (Fin K) ℂ)
    {A : Finset (Fin K)} (e : Fin Ka ≃ A) (n : Fin N) (j : Fin Ka) :
    activeSubCols H e n j = H n (e j).1 := (rfl)

/-- Active-device signal submatrix `X_act = [X]_{A, :} ∈ ℂ^{K_a × L}` indexed by `e`. -/
def activeSubRows {K Ka L : ℕ} (X : Matrix (Fin K) (Fin L) ℂ)
    {A : Finset (Fin K)} (e : Fin Ka ≃ A) : Matrix (Fin Ka) (Fin L) ℂ :=
  Matrix.of fun j l ↦ X (e j).1 l

/-- Defining equation for `activeSubRows`. -/
theorem activeSubRows_def {K Ka L : ℕ} (X : Matrix (Fin K) (Fin L) ℂ)
    {A : Finset (Fin K)} (e : Fin Ka ≃ A) :
    activeSubRows X e = Matrix.of fun j l ↦ X (e j).1 l := (rfl)

/-- Entrywise evaluation of `activeSubRows`. -/
@[simp] theorem activeSubRows_apply {K Ka L : ℕ} (X : Matrix (Fin K) (Fin L) ℂ)
    {A : Finset (Fin K)} (e : Fin Ka ≃ A) (j : Fin Ka) (l : Fin L) :
    activeSubRows X e j l = X (e j).1 l := (rfl)

/-- Active-submatrix product equivalence `H X = H_act X_act` (`Eq_rxAngAct`) whenever all
inactive columns of `H` outside `A` vanish. -/
theorem mul_eq_activeSubCols_mul_activeSubRows {N K Ka L : ℕ}
    (H : Matrix (Fin N) (Fin K) ℂ) (X : Matrix (Fin K) (Fin L) ℂ)
    {A : Finset (Fin K)} (e : Fin Ka ≃ A) (hsupp : ∀ k ∉ A, ∀ n, H n k = 0) :
    H * X = activeSubCols H e * activeSubRows X e := by
  classical
  ext n l
  simp only [Matrix.mul_apply, activeSubCols_apply, activeSubRows_apply]
  have hsum : ∑ k : Fin K, H n k * X k l = ∑ k ∈ A, H n k * X k l := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    intro k _ hk; simp [hsupp k hk n]
  rw [hsum]; symm
  exact (Fintype.sum_equiv e (fun j ↦ H n (e j).1 * X (e j).1 l)
    (fun a ↦ H n a.1 * X a.1 l) (fun _ ↦ rfl)).trans
    (Finset.sum_coe_sort A (fun k ↦ H n k * X k l))

/-! ### Unsourced Common-Codebook Model -/

/-- Bernoulli codeword selection matrix `Δ ∈ {0, 1}^{K × 2^B}` (`Eq_rxUnsourced`) having a single
`1` in row `k` at column `msg k` when `active k = true`, and an all-zero row otherwise. -/
def codewordSelectionMatrix (K B : ℕ) (active : Fin K → Bool) (msg : Fin K → Fin (2 ^ B)) :
    Matrix (Fin K) (Fin (2 ^ B)) ℂ :=
  by classical exact Matrix.of fun k b ↦ if active k ∧ msg k = b then 1 else 0

/-- Defining equation for `codewordSelectionMatrix`. -/
theorem codewordSelectionMatrix_def (K B : ℕ) (active : Fin K → Bool)
    (msg : Fin K → Fin (2 ^ B)) : codewordSelectionMatrix K B active msg =
      by classical exact Matrix.of fun k b ↦ if active k ∧ msg k = b then 1 else 0 := (rfl)

/-- Entrywise evaluation of `codewordSelectionMatrix`. -/
@[simp] theorem codewordSelectionMatrix_apply (K B : ℕ) (active : Fin K → Bool)
    (msg : Fin K → Fin (2 ^ B)) (k : Fin K) (b : Fin (2 ^ B)) :
    codewordSelectionMatrix K B active msg k b =
      by classical exact if active k ∧ msg k = b then 1 else 0 := (rfl)

/-- Unsourced common-codebook identity `G X + W = (G Δ) C + W` (`Eq_rxUnsourced`) when each
active device transmits row `msg k` of the common codebook `C` and inactive columns of `G`
vanish. -/
theorem unsourced_rxFrame_eq {N K B L : ℕ} (G : Matrix (Fin N) (Fin K) ℂ)
    (C : Matrix (Fin (2 ^ B)) (Fin L) ℂ) (X : Matrix (Fin K) (Fin L) ℂ)
    (W : Matrix (Fin N) (Fin L) ℂ) (active : Fin K → Bool) (msg : Fin K → Fin (2 ^ B))
    (hX : ∀ k l, X k l = if active k then C (msg k) l else 0)
    (hG : ∀ k, active k = false → ∀ n, G n k = 0) :
    rxFrameSignal G X W = (G * codewordSelectionMatrix K B active msg) * C + W := by
  classical
  rw [rxFrameSignal_def, Matrix.mul_assoc]
  congr 1; ext n l
  simp only [Matrix.mul_apply, codewordSelectionMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hX k l]
  by_cases hact : active k
  · simp only [hact, ↓reduceIte]
    rw [Finset.sum_eq_single (msg k) (fun b _ hb ↦ by simp [hb.symm]) (by simp)]; simp
  · have hfalse : active k = false := Bool.eq_false_iff.mpr hact
    simp [hact, hG k hfalse n]

/-- Each row of the Bernoulli codeword selection matrix `Δ` has at most one nonzero entry
(`Eq_rxUnsourced`). -/
theorem codewordSelectionMatrix_row_support_card_le (K B : ℕ) (active : Fin K → Bool)
    (msg : Fin K → Fin (2 ^ B)) (k : Fin K) :
    (Finset.univ.filter fun b : Fin (2 ^ B) ↦
      codewordSelectionMatrix K B active msg k b ≠ 0).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro b₁ hb₁ b₂ hb₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, codewordSelectionMatrix_apply,
    ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hb₁ hb₂
  exact hb₁.2.symm.trans hb₂.2

/-- Each row of the effective unsourced channel `G̃ = G Δ` has support cardinality at most the
number of active devices (`Eq_rxUnsourced`). -/
theorem unsourced_effectiveChannel_row_support_card_le {N K B : ℕ}
    (G : Matrix (Fin N) (Fin K) ℂ) (active : Fin K → Bool) (msg : Fin K → Fin (2 ^ B))
    (n : Fin N) :
    (Finset.univ.filter fun b : Fin (2 ^ B) ↦
      (G * codewordSelectionMatrix K B active msg) n b ≠ 0).card ≤
      (Finset.univ.filter fun k : Fin K ↦ active k = true).card := by
  classical
  refine (Finset.card_le_card (t := (Finset.univ.filter fun k : Fin K ↦ active k = true).image msg)
    ?_).trans Finset.card_image_le
  intro b hb
  obtain ⟨_, hb'⟩ := Finset.mem_filter.mp hb
  rw [Matrix.mul_apply] at hb'
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb'
  have hne : codewordSelectionMatrix K B active msg k b ≠ 0 := right_ne_zero_of_mul hk
  rw [codewordSelectionMatrix_apply] at hne
  split_ifs at hne with hcond
  · exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hcond.1⟩, hcond.2⟩
  · exact absurd rfl hne

/-! ### Coherent Pseudoinverse Data Detection (`Eq_dataDet`) -/

section
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Moore–Penrose pseudoinverse `A† ∈ ℂ^{n × m}` of a complex matrix `A ∈ ℂ^{m × n}`. -/
def matrixPinv (A : Matrix m n ℂ) : Matrix n m ℂ :=
  Matrix.toEuclideanLin.symm (Matrix.toEuclideanLin A).moorePenroseInverse

/-- Defining equation for `matrixPinv`. -/
theorem matrixPinv_def (A : Matrix m n ℂ) :
    matrixPinv A = Matrix.toEuclideanLin.symm (Matrix.toEuclideanLin A).moorePenroseInverse := (rfl)

/-- First Penrose identity `A * A† * A = A` for `matrixPinv`. -/
theorem matrixPinv_penrose_one (A : Matrix m n ℂ) : A * matrixPinv A * A = A :=
  Matrix.toEuclideanLin.injective (by
    simpa only [matrixPinv_def, Matrix.toLpLin_mul_same, LinearEquiv.apply_symm_apply,
      LinearMap.comp_assoc] using
      (Matrix.toEuclideanLin A).isMoorePenroseInverse_moorePenroseInverse.comp_comp_self)

/-- Second Penrose identity `A† * A * A† = A†` for `matrixPinv`. -/
theorem matrixPinv_penrose_two (A : Matrix m n ℂ) : matrixPinv A * A * matrixPinv A =
    matrixPinv A :=
  Matrix.toEuclideanLin.injective (by
    simpa only [matrixPinv_def, Matrix.toLpLin_mul_same, LinearEquiv.apply_symm_apply,
      LinearMap.comp_assoc] using
      (Matrix.toEuclideanLin A).isMoorePenroseInverse_moorePenroseInverse.comp_comp_self')

/-- Third Penrose identity: `A * A†` is Hermitian. -/
theorem matrixPinv_isHermitian_mul_right (A : Matrix m n ℂ) : (A * matrixPinv A).IsHermitian :=
  Matrix.isSymmetric_toEuclideanLin_iff.mp (by
    simpa only [Matrix.toLpLin_mul_same, matrixPinv_def, LinearEquiv.apply_symm_apply] using
      (Matrix.toEuclideanLin A).isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp)

/-- Fourth Penrose identity: `A† * A` is Hermitian. -/
theorem matrixPinv_isHermitian_mul_left (A : Matrix m n ℂ) : (matrixPinv A * A).IsHermitian :=
  Matrix.isSymmetric_toEuclideanLin_iff.mp (by
    simpa only [Matrix.toLpLin_mul_same, matrixPinv_def, LinearEquiv.apply_symm_apply] using
      (Matrix.toEuclideanLin A).isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp')

/-- Left-inverse identity `A† * A = 1` when `A` has linearly independent columns. -/
theorem matrixPinv_mul_self_of_linearIndependent {A : Matrix m n ℂ}
    (hA : LinearIndependent ℂ A.col) : matrixPinv A * A = 1 := by
  have hinj : Function.Injective (Matrix.toEuclideanLin A) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hsum : ∑ j : n, x.ofLp j • A.col j = 0 := by
      ext i
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congr_fun (congrArg WithLp.ofLp hx) i
    ext j; exact Fintype.linearIndependent_iff.mp hA x.ofLp hsum j
  apply Matrix.toEuclideanLin.injective
  simpa only [matrixPinv_def, Matrix.toLpLin_mul_same, LinearEquiv.apply_symm_apply,
    Matrix.toLpLin_one] using (Matrix.toEuclideanLin A).moorePenroseInverse_comp_of_injective hinj

end

/-- Coherent payload data detector `X̂_d = [Ĝ]_{:, Â}† R_d` (`Eq_dataDet`). -/
def coherentDataEstimate {N Ka Ld : ℕ}
    (Ghat_act : Matrix (Fin N) (Fin Ka) ℂ) (Rd : Matrix (Fin N) (Fin Ld) ℂ) :
    Matrix (Fin Ka) (Fin Ld) ℂ := matrixPinv Ghat_act * Rd

/-- Defining equation for `coherentDataEstimate`. -/
theorem coherentDataEstimate_def {N Ka Ld : ℕ}
    (Ghat_act : Matrix (Fin N) (Fin Ka) ℂ) (Rd : Matrix (Fin N) (Fin Ld) ℂ) :
    coherentDataEstimate Ghat_act Rd = matrixPinv Ghat_act * Rd := (rfl)

/-- Under exact active-channel knowledge `G_act` with linearly independent columns, coherent
pseudoinverse detection recovers `X_d + G_act† W_d` (`Eq_dataDet`). -/
theorem coherentDataEstimate_eq_add_noise {N Ka Ld : ℕ}
    {G_act : Matrix (Fin N) (Fin Ka) ℂ} (hG : LinearIndependent ℂ G_act.col)
    (X_d : Matrix (Fin Ka) (Fin Ld) ℂ) (W_d : Matrix (Fin N) (Fin Ld) ℂ) :
    coherentDataEstimate G_act (G_act * X_d + W_d) = X_d + matrixPinv G_act * W_d := by
  rw [coherentDataEstimate_def, Matrix.mul_add, ← Matrix.mul_assoc,
    matrixPinv_mul_self_of_linearIndependent hG, Matrix.one_mul]

/-! ### Transmitter Parameters and Phase/Permutation Ambiguity Invariance -/

/-- Device ID bit length `B_i = ⌈log₂ K⌉` required to index `K` devices (`Sec_txDesign` Step 1). -/
def idBitLength (K : ℕ) : ℕ := Nat.clog 2 K

/-- Defining equation for `idBitLength`. -/
theorem idBitLength_def (K : ℕ) : idBitLength K = Nat.clog 2 K := (rfl)

/-- Frame length `L = ⌈B / log₂ M⌉ + 1` in symbol durations (`Sec_txDesign` Step 3), including one
scalar pilot symbol. -/
def frameSymbolLength (B M : ℕ) : ℕ := Nat.ceil ((B : ℝ) / Real.logb 2 M) + 1

/-- Defining equation for `frameSymbolLength`. -/
theorem frameSymbolLength_def (B M : ℕ) :
    frameSymbolLength B M = Nat.ceil ((B : ℝ) / Real.logb 2 M) + 1 := (rfl)

/-- Every `K ≤ 2 ^ idBitLength K` (`B_i` bits suffice to represent all `K` device IDs). -/
theorem le_two_pow_idBitLength (K : ℕ) : K ≤ 2 ^ idBitLength K := Nat.le_pow_clog (by decide) K

/-- Standard `M`-PSK constellation symbol `exp(i 2π m / M)` for `m : Fin M`. -/
def pskSymbol (M : ℕ) (m : Fin M) : ℂ :=
  Complex.exp (2 * Real.pi * (m : ℝ) / (M : ℝ) * Complex.I)

/-- Defining equation for `pskSymbol`. -/
theorem pskSymbol_def (M : ℕ) (m : Fin M) :
    pskSymbol M m = Complex.exp (2 * Real.pi * (m : ℝ) / (M : ℝ) * Complex.I) := (rfl)

/-- Every `M`-PSK constellation symbol lies on the unit circle. -/
@[simp] theorem norm_pskSymbol (M : ℕ) (m : Fin M) : ‖pskSymbol M m‖ = 1 := by
  rw [pskSymbol_def]
  have harg : (2 * Real.pi * (m : ℝ) / (M : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * (m : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Any diagonal matrix `Σ = diag(d)` whose entries lie on the unit circle is unitary. -/
theorem diagonal_phase_mem_unitaryGroup {Ka : ℕ} {d : Fin Ka → ℂ} (hd : ∀ k, ‖d k‖ = 1) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin Ka) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change Matrix.diagonal d * (Matrix.diagonal d)ᴴ = 1
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply, RCLike.star_def]
  split_ifs with h
  · subst h
    have hns : (Complex.normSq (d i) : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hd i, one_pow, Complex.ofReal_one]
    rw [Complex.mul_conj, hns]
  · rfl

/-- Exact algebraic cancellation of phase and permutation ambiguities (`Sec_txDesign`):
`(Ĥ Σ⁻¹ Π⁻¹)(Π Σ X̂) = Ĥ X̂` for every invertible diagonal matrix `Σ = diag(d)` and permutation
`Π = σ.permMatrix ℂ`. -/
theorem ambiguity_product_invariant {N Ka L : ℕ}
    (Hhat : Matrix (Fin N) (Fin Ka) ℂ) (Xhat : Matrix (Fin Ka) (Fin L) ℂ)
    (d : Fin Ka → ℂ) (hd : ∀ k, d k ≠ 0) (σ : Equiv.Perm (Fin Ka)) :
    (Hhat * Matrix.diagonal (fun k ↦ (d k)⁻¹) * (σ⁻¹).permMatrix ℂ) *
        (σ.permMatrix ℂ * Matrix.diagonal d * Xhat) =
      Hhat * Xhat := by
  have hperm : (σ⁻¹).permMatrix ℂ * σ.permMatrix ℂ = 1 := by
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  have hdiag : Matrix.diagonal (fun k ↦ (d k)⁻¹) * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact inv_mul_cancel₀ (hd i)
    · rfl
  calc (Hhat * Matrix.diagonal (fun k ↦ (d k)⁻¹) * (σ⁻¹).permMatrix ℂ) *
        (σ.permMatrix ℂ * Matrix.diagonal d * Xhat)
    _ = Hhat * Matrix.diagonal (fun k ↦ (d k)⁻¹) *
          ((σ⁻¹).permMatrix ℂ * σ.permMatrix ℂ) * Matrix.diagonal d * Xhat := by
      simp only [Matrix.mul_assoc]
    _ = Hhat * (Matrix.diagonal (fun k ↦ (d k)⁻¹) * Matrix.diagonal d) * Xhat := by
      rw [hperm, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Hhat * Xhat := by rw [hdiag, Matrix.mul_one]

/-- Invariance of the JCSE Frobenius cost `‖Y - Ĥ X̂‖` under arbitrary invertible diagonal phase
shifts `Σ` and row permutations `Π` (`Sec_txDesign`). -/
theorem ambiguity_frobenius_invariant {N Ka L : ℕ}
    (Y : Matrix (Fin N) (Fin L) ℂ) (Hhat : Matrix (Fin N) (Fin Ka) ℂ)
    (Xhat : Matrix (Fin Ka) (Fin L) ℂ) (d : Fin Ka → ℂ) (hd : ∀ k, d k ≠ 0)
    (σ : Equiv.Perm (Fin Ka)) :
    ‖Y - (Hhat * Matrix.diagonal (fun k ↦ (d k)⁻¹) * (σ⁻¹).permMatrix ℂ) *
        (σ.permMatrix ℂ * Matrix.diagonal d * Xhat)‖ =
      ‖Y - Hhat * Xhat‖ := by
  rw [ambiguity_product_invariant Hhat Xhat d hd σ]

end Papers.arxiv_2303_04414
