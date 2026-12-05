module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadil Oufkir, "Sample-Optimal Quantum
   Process Tomography with Non-Adaptive Incoherent Measurements", arXiv:2301.12925,
   https://arxiv.org/abs/2301.12925, DOI: https://doi.org/10.1109/ISIT54713.2023.10206538.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Probability.Entropy.Fano
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.MutualInformation.DataProcessing
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Core Definitions for Quantum Process Tomography (`arXiv:2301.12925`)

This module defines the mathematical objects from Section 1 (Preliminaries) of
Aadil Oufkir, *"Sample-Optimal Quantum Process Tomography with Non-Adaptive Incoherent
Measurements"* (`arXiv:2301.12925`):

- `QuantumChannel`: completely positive trace-preserving (CPTP) linear maps
  `Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ`, together with the
  Choi–Jamiołkowski bijection (`choiState`, `IsChoiState`, `QuantumChannel.ofChoiState`)
  and Kraus representations (`krausMap`, `QuantumChannel.ofKraus`,
  `QuantumChannel.exists_kraus`).
- `idChannel`, `depolarizingChannel`: identity and completely depolarizing channels.
- `frobNorm`, `diamondDist`, `choiTwoDist`: Hilbert–Schmidt norm, diamond distance
  `d_◇(N₁, N₂) = max_ρ ‖(id ⊗ (N₁ - N₂))(ρ)‖₁`, and normalized Choi 2-distance
  `d₂(N₁, N₂) = d_in ‖J_{N₁} - J_{N₂}‖₂`.
- `NonAdaptiveAncillaAlg`, `RandomizedNonAdaptiveAncillaAlg`:
  non-adaptive incoherent process tomography strategies and `1/3`-correctness.
- `mutualInfoNats`, `condMutualInfoNats`: mutual information and conditional mutual
  information in nats, together with Fano's inequality (`fano_mutualInfoNats_lower_bound`)
  and the data-processing inequality.
-/

public section

namespace Papers.arxiv_2301_12925

open Matrix Finset Cslib.Quantum MeasureTheory
open scoped Kronecker ComplexOrder MatrixOrder BigOperators

/-! ### Tensoring linear maps with the identity -/

/-- Block extraction `(a, b)` of a bipartite matrix `ρ : Matrix (ι × m) (ι × m) ℂ`. -/
private def blockOf {ι m : Type*} (ρ : Matrix (ι × m) (ι × m) ℂ) (a b : ι) : Matrix m m ℂ :=
  Matrix.of fun i j ↦ ρ (a, i) (b, j)

private theorem blockOf_add {ι m : Type*} (ρ σ : Matrix (ι × m) (ι × m) ℂ) (a b : ι) :
    blockOf (ρ + σ) a b = blockOf ρ a b + blockOf σ a b := rfl

private theorem blockOf_smul {ι m : Type*} (c : ℂ) (ρ : Matrix (ι × m) (ι × m) ℂ) (a b : ι) :
    blockOf (c • ρ) a b = c • blockOf ρ a b := rfl

/-- The superoperator `id_ι ⊗ Φ` acting on bipartite matrices indexed by `ι × Fin din`. -/
noncomputable def tensorIdMap (ι : Type*) {din dout : ℕ}
    (Φ : Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ) :
    Matrix (ι × Fin din) (ι × Fin din) ℂ →ₗ[ℂ]
      Matrix (ι × Fin dout) (ι × Fin dout) ℂ where
  toFun ρ := Matrix.of fun p q ↦ Φ (blockOf ρ p.1 q.1) p.2 q.2
  map_add' ρ σ := by
    ext ⟨a, y⟩ ⟨b, y'⟩
    change Φ (blockOf (ρ + σ) a b) y y' = Φ (blockOf ρ a b) y y' + Φ (blockOf σ a b) y y'
    rw [blockOf_add, map_add, Matrix.add_apply]
  map_smul' c ρ := by
    ext ⟨a, y⟩ ⟨b, y'⟩
    change Φ (blockOf (c • ρ) a b) y y' = c * Φ (blockOf ρ a b) y y'
    rw [blockOf_smul, map_smul, Matrix.smul_apply, smul_eq_mul]

@[simp]
theorem tensorIdMap_apply {ι : Type*} {din dout : ℕ}
    (Φ : Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ)
    (ρ : Matrix (ι × Fin din) (ι × Fin din) ℂ) (a b : ι) (y y' : Fin dout) :
    tensorIdMap ι Φ ρ (a, y) (b, y') = Φ (Matrix.of fun i j ↦ ρ (a, i) (b, j)) y y' := by
  rfl

theorem tensorIdMap_add {ι : Type*} {din dout : ℕ}
    (Φ Ψ : Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ)
    (ρ : Matrix (ι × Fin din) (ι × Fin din) ℂ) :
    tensorIdMap ι (Φ + Ψ) ρ = tensorIdMap ι Φ ρ + tensorIdMap ι Ψ ρ := by
  ext ⟨a, y⟩ ⟨b, y'⟩; rfl

theorem tensorIdMap_sub {ι : Type*} {din dout : ℕ}
    (Φ Ψ : Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ)
    (ρ : Matrix (ι × Fin din) (ι × Fin din) ℂ) :
    tensorIdMap ι (Φ - Ψ) ρ = tensorIdMap ι Φ ρ - tensorIdMap ι Ψ ρ := by
  ext ⟨a, y⟩ ⟨b, y'⟩; rfl

theorem tensorIdMap_smul {ι : Type*} {din dout : ℕ} (c : ℂ)
    (Φ : Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ)
    (ρ : Matrix (ι × Fin din) (ι × Fin din) ℂ) :
    tensorIdMap ι (c • Φ) ρ = c • tensorIdMap ι Φ ρ := by
  ext ⟨a, y⟩ ⟨b, y'⟩; rfl

theorem tensorIdMap_zero {ι : Type*} {din dout : ℕ}
    (ρ : Matrix (ι × Fin din) (ι × Fin din) ℂ) :
    tensorIdMap ι (0 : Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ) ρ =
      0 := by
  ext ⟨a, y⟩ ⟨b, y'⟩; rfl

theorem tensorIdMap_kronecker {ι : Type*} {din dout : ℕ}
    (Φ : Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ)
    (A : Matrix ι ι ℂ) (B : Matrix (Fin din) (Fin din) ℂ) :
    tensorIdMap ι Φ (A ⊗ₖ B) = A ⊗ₖ Φ B := by
  ext ⟨a, y⟩ ⟨b, y'⟩
  have hfun : (Matrix.of fun i j ↦ (A ⊗ₖ B) (a, i) (b, j)) = A a b • B := by
    ext i j; simp [kroneckerMap_apply]
  rw [tensorIdMap_apply, hfun, map_smul, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]

/-- Local operators on the ancilla commute past `id ⊗ Φ`:
`(id ⊗ Φ)((A ⊗ I) ρ (B ⊗ I)) = (A ⊗ I) ((id ⊗ Φ)(ρ)) (B ⊗ I)`. -/
theorem tensorIdMap_left_mul_right_mul {ι κ : Type*} [Fintype ι] {din dout : ℕ}
    (Φ : Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ)
    (A : Matrix κ ι ℂ) (ρ : Matrix (ι × Fin din) (ι × Fin din) ℂ) (B : Matrix ι κ ℂ) :
    tensorIdMap κ Φ
      ((A ⊗ₖ (1 : Matrix (Fin din) (Fin din) ℂ)) * ρ *
        (B ⊗ₖ (1 : Matrix (Fin din) (Fin din) ℂ))) =
      (A ⊗ₖ (1 : Matrix (Fin dout) (Fin dout) ℂ)) * tensorIdMap ι Φ ρ *
        (B ⊗ₖ (1 : Matrix (Fin dout) (Fin dout) ℂ)) := by
  ext ⟨a, y⟩ ⟨b, y'⟩
  have hblock :
      (Matrix.of fun i j ↦ ((A ⊗ₖ (1 : Matrix (Fin din) (Fin din) ℂ)) * ρ *
          (B ⊗ₖ (1 : Matrix (Fin din) (Fin din) ℂ))) (a, i) (b, j)) =
        ∑ r : ι, ∑ s : ι, (A a r * B s b) • blockOf ρ r s := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, blockOf]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, sum_ite_eq',
      mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [tensorIdMap_apply, hblock, map_sum]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [tensorIdMap_apply]
  dsimp only [blockOf]
  ring

theorem tensorIdMap_partialTraceRight {ι : Type*} {din dout : ℕ}
    (Φ : Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ)
    (htr : ∀ X, (Φ X).trace = X.trace) (ρ : Matrix (ι × Fin din) (ι × Fin din) ℂ) :
    partialTraceRight (tensorIdMap ι Φ ρ) = partialTraceRight ρ := by
  ext a b
  have h := htr (blockOf ρ a b)
  simpa [partialTraceRight_apply, Matrix.trace, Matrix.diag_apply, blockOf] using h

theorem tensorIdMap_trace {ι : Type*} [Fintype ι] {din dout : ℕ}
    (Φ : Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ)
    (htr : ∀ X, (Φ X).trace = X.trace) (ρ : Matrix (ι × Fin din) (ι × Fin din) ℂ) :
    (tensorIdMap ι Φ ρ).trace = ρ.trace := by
  rw [← trace_partialTraceRight, tensorIdMap_partialTraceRight Φ htr ρ, trace_partialTraceRight]

/-- Linear map defined by a finite Kraus family `K : κ → Matrix (Fin dout) (Fin din) ℂ`:
`ρ ↦ ∑ k, K k * ρ * (K k)ᴴ`. -/
noncomputable def krausMap {κ : Type*} [Fintype κ] {din dout : ℕ}
    (K : κ → Matrix (Fin dout) (Fin din) ℂ) :
    Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ where
  toFun ρ := ∑ k, K k * ρ * (K k)ᴴ
  map_add' ρ σ := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

@[simp]
theorem krausMap_apply {κ : Type*} [Fintype κ] {din dout : ℕ}
    (K : κ → Matrix (Fin dout) (Fin din) ℂ) (ρ : Matrix (Fin din) (Fin din) ℂ) :
    krausMap K ρ = ∑ k, K k * ρ * (K k)ᴴ := by
  rfl

theorem tensorIdMap_krausMap {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {din dout : ℕ}
    (K : κ → Matrix (Fin dout) (Fin din) ℂ) (ρ : Matrix (ι × Fin din) (ι × Fin din) ℂ) :
    tensorIdMap ι (krausMap K) ρ =
      ∑ k, ((1 : Matrix ι ι ℂ) ⊗ₖ K k) * ρ * ((1 : Matrix ι ι ℂ) ⊗ₖ K k)ᴴ := by
  ext ⟨a, y⟩ ⟨b, y'⟩
  rw [tensorIdMap_apply, krausMap_apply]
  simp only [Matrix.sum_apply, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single b (fun x _ hxb ↦ by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [ite_eq_right hxb]) (by simp)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ite_true, one_mul]
  congr 1
  rw [Finset.sum_eq_single a (fun x _ hxa ↦ by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [ite_eq_right (Ne.symm hxa)]) (by simp)]
  simp

theorem trace_krausMap {κ : Type*} [Fintype κ] {din dout : ℕ}
    (K : κ → Matrix (Fin dout) (Fin din) ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1)
    (ρ : Matrix (Fin din) (Fin din) ℂ) :
    (krausMap K ρ).trace = ρ.trace := by
  rw [krausMap_apply, trace_sum]
  have h1 : ∑ k, (K k * ρ * (K k)ᴴ).trace = ∑ k, (((K k)ᴴ * K k) * ρ).trace := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
  rw [h1, ← trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

/-! ### Quantum channels and the Choi–Jamiołkowski isomorphism -/

/-- A `(din, dout)`-dimensional **quantum channel**: a completely positive, trace-preserving
linear map `ℂ^{din × din} → ℂ^{dout × dout}`. -/
@[ext]
structure QuantumChannel (din dout : ℕ) where
  /-- The underlying linear map on matrices. -/
  toLinearMap : Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ
  /-- Complete positivity: `(id_d ⊗ N)(ρ) ≽ 0` whenever `ρ ≽ 0`, for every ancilla dimension `d`. -/
  isCP : ∀ (d : ℕ) (ρ : Matrix (Fin d × Fin din) (Fin d × Fin din) ℂ),
    ρ.PosSemidef → (tensorIdMap (Fin d) toLinearMap ρ).PosSemidef
  /-- Trace preservation: `Tr(N(ρ)) = Tr(ρ)` for all matrices `ρ`. -/
  trace_preserving : ∀ ρ : Matrix (Fin din) (Fin din) ℂ, (toLinearMap ρ).trace = ρ.trace

instance (din dout : ℕ) :
    FunLike (QuantumChannel din dout)
      (Matrix (Fin din) (Fin din) ℂ) (Matrix (Fin dout) (Fin dout) ℂ) where
  coe N := N.toLinearMap
  coe_injective N₁ N₂ h := by
    cases N₁; cases N₂
    congr 1
    exact LinearMap.ext (congrFun h)

@[simp]
theorem QuantumChannel.coe_toLinearMap {din dout : ℕ} (N : QuantumChannel din dout)
    (ρ : Matrix (Fin din) (Fin din) ℂ) : N.toLinearMap ρ = N ρ := by
  rfl

theorem QuantumChannel.map_add {din dout : ℕ} (N : QuantumChannel din dout)
    (ρ σ : Matrix (Fin din) (Fin din) ℂ) : N (ρ + σ) = N ρ + N σ :=
  N.toLinearMap.map_add ρ σ

theorem QuantumChannel.map_smul {din dout : ℕ} (N : QuantumChannel din dout)
    (c : ℂ) (ρ : Matrix (Fin din) (Fin din) ℂ) : N (c • ρ) = c • N ρ :=
  N.toLinearMap.map_smul c ρ

theorem QuantumChannel.map_sum {din dout : ℕ} {α : Type*} (N : QuantumChannel din dout)
    (s : Finset α) (f : α → Matrix (Fin din) (Fin din) ℂ) :
    N (∑ a ∈ s, f a) = ∑ a ∈ s, N (f a) :=
  _root_.map_sum N.toLinearMap f s

/-- Construct a quantum channel from any finite Kraus family `{A_k}` satisfying `∑ A_kᴴ A_k = I`. -/
noncomputable def QuantumChannel.ofKraus {κ : Type*} [Fintype κ] {din dout : ℕ}
    (K : κ → Matrix (Fin dout) (Fin din) ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1) :
    QuantumChannel din dout where
  toLinearMap := krausMap K
  isCP d ρ hρ := by
    rw [tensorIdMap_krausMap]
    exact posSemidef_sum univ fun k _ ↦ hρ.mul_mul_conjTranspose_same _
  trace_preserving := trace_krausMap K hK

/-- The identity channel `id(ρ) = ρ`. -/
noncomputable def idChannel (d : ℕ) : QuantumChannel d d :=
  QuantumChannel.ofKraus (fun _ : Unit ↦ (1 : Matrix (Fin d) (Fin d) ℂ)) (by simp)

@[simp]
theorem idChannel_apply {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : idChannel d ρ = ρ := by
  change krausMap (fun _ : Unit ↦ (1 : Matrix (Fin d) (Fin d) ℂ)) ρ = ρ
  simp [krausMap_apply]

private theorem ofReal_inv_sqrt_mul_self (n : ℕ) :
    (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * (((Real.sqrt n)⁻¹ : ℝ) : ℂ) = (n : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_inv, Complex.ofReal_natCast]

/-- The completely depolarizing channel `D(ρ) = Tr(ρ) · I / d_out`. -/
noncomputable def depolarizingChannel (din dout : ℕ) (hdout : 0 < dout) :
    QuantumChannel din dout :=
  QuantumChannel.ofKraus
    (fun ij : Fin dout × Fin din ↦
      (((Real.sqrt dout)⁻¹ : ℝ) : ℂ) • Matrix.single ij.1 ij.2 (1 : ℂ)) <| by
    have hdout_ne : (dout : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdout.ne'
    have hsq := ofReal_inv_sqrt_mul_self dout
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.sum_apply, Fintype.sum_prod_type]
      simp only [Matrix.one_apply_eq, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, hsq, conjTranspose_single, star_one,
        Matrix.single_mul_single_same, mul_one, Matrix.smul_apply, Matrix.single_apply,
        smul_eq_mul, and_self, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hdout_ne]
    · rw [Matrix.sum_apply, Fintype.sum_prod_type, Matrix.one_apply_ne hab]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      simp only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        Matrix.mul_smul, conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one,
        Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases hya : y = a
      · subst hya; simp [hab]
      · simp [hya]

theorem depolarizingChannel_apply {din dout : ℕ} (hdout : 0 < dout)
    (ρ : Matrix (Fin din) (Fin din) ℂ) :
    depolarizingChannel din dout hdout ρ = (ρ.trace * (dout : ℂ)⁻¹) • 1 := by
  have hsq := ofReal_inv_sqrt_mul_self dout
  change krausMap _ ρ = _
  ext y y'
  rw [krausMap_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  have hterm : ∀ (x : Fin dout) (j : Fin din),
      ((((Real.sqrt dout)⁻¹ : ℝ) : ℂ) • Matrix.single x j (1 : ℂ) * ρ *
        ((((Real.sqrt dout)⁻¹ : ℝ) : ℂ) • Matrix.single x j (1 : ℂ))ᴴ) y y' =
      if x = y ∧ x = y' then (dout : ℂ)⁻¹ * ρ j j else 0 := fun x j ↦ by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq, Matrix.smul_apply, smul_eq_mul,
      conjTranspose_single, star_one, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.single_apply]
    by_cases hxy : x = y <;> by_cases hxy' : x = y'
    · subst hxy; subst hxy'
      simp
    · subst hxy
      simp [hxy']
    · simp [hxy]
    · simp [hxy]
  simp_rw [hterm]
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hy : y = y'
  · subst hy
    rw [ite_eq_left rfl, mul_one,
      Finset.sum_eq_single y (fun x _ hxy ↦
        Finset.sum_eq_zero fun j _ ↦ by simp [hxy]) (by simp)]
    simp only [and_self, ite_true]
    rw [← Finset.mul_sum, mul_comm]
    rfl
  · rw [ite_eq_right hy, mul_zero]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp [hy]
    · simp [hxy]

theorem tensorIdMap_depolarizingChannel {ι : Type*} {din dout : ℕ} (hdout : 0 < dout)
    (ρ : Matrix (ι × Fin din) (ι × Fin din) ℂ) :
    tensorIdMap ι (depolarizingChannel din dout hdout).toLinearMap ρ =
      partialTraceRight ρ ⊗ₖ ((dout : ℂ)⁻¹ • (1 : Matrix (Fin dout) (Fin dout) ℂ)) := by
  ext ⟨a, y⟩ ⟨b, y'⟩
  rw [tensorIdMap_apply, QuantumChannel.coe_toLinearMap, depolarizingChannel_apply hdout,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, kroneckerMap_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, partialTraceRight_apply]
  have htr : (Matrix.of fun i j ↦ ρ (a, i) (b, j)).trace = ∑ k : Fin din, ρ (a, k) (b, k) := rfl
  rw [htr]
  ring

/-- The Choi matrix `(id ⊗ Φ)(|Ψ⟩⟨Ψ|)` of any linear map `Φ : ℂ^{din×din} → ℂ^{dout×dout}`. -/
noncomputable def choiMatrix {din dout : ℕ}
    (Φ : Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ) :
    Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
  tensorIdMap (Fin din) Φ (pureState (maxEntangled (Fin din)))

/-- The Choi state `J_N = (id ⊗ N)(|Ψ⟩⟨Ψ|)` of a quantum channel `N`. -/
noncomputable def choiState {din dout : ℕ} (N : QuantumChannel din dout) :
    Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
  choiMatrix N.toLinearMap

/-- `choiState N` equals `choiMatrix N.toLinearMap`. -/
theorem choiState_eq_choiMatrix {din dout : ℕ} (N : QuantumChannel din dout) :
    choiState N = choiMatrix N.toLinearMap := by rfl

theorem choiMatrix_apply {din dout : ℕ}
    (Φ : Matrix (Fin din) (Fin din) ℂ →ₗ[ℂ] Matrix (Fin dout) (Fin dout) ℂ)
    (i j : Fin din) (y y' : Fin dout) :
    choiMatrix Φ (i, y) (j, y') =
      (din : ℂ)⁻¹ * Φ (Matrix.single i j (1 : ℂ)) y y' := by
  have hsq : (((Real.sqrt din)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt din)⁻¹ : ℝ) : ℂ) =
      (din : ℂ)⁻¹ := by
    rw [Complex.star_def, Complex.conj_ofReal]
    exact ofReal_inv_sqrt_mul_self din
  have hfun : (Matrix.of fun a b : Fin din ↦
      (pureState (maxEntangled (Fin din))) (i, a) (j, b)) =
      (din : ℂ)⁻¹ • Matrix.single i j (1 : ℂ) := by
    ext a b
    simp only [Matrix.of_apply, pureState_apply, maxEntangled_apply, Fintype.card_fin,
      Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases hia : i = a <;> by_cases hjb : j = b
    · subst hia; subst hjb
      simp only [ite_true, and_self, mul_one]
      exact hsq
    · simp [hia, hjb]
    · simp [hia]
    · simp [hia]
  rw [choiMatrix, tensorIdMap_apply, hfun, map_smul, Matrix.smul_apply, smul_eq_mul]

/-- A bipartite matrix `J` is a valid **Choi state** iff `J ≽ 0` and `Tr₂(J) = I / d_in`. -/
structure IsChoiState (din dout : ℕ)
    (J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) : Prop where
  /-- Positive semidefiniteness of the Choi state. -/
  posSemidef : J.PosSemidef
  /-- Partial trace over the output system equals the maximally mixed state `I / d_in`. -/
  partialTraceRight_eq :
    partialTraceRight J = ((din : ℂ)⁻¹) • (1 : Matrix (Fin din) (Fin din) ℂ)

theorem IsChoiState.isDensityMatrix {din dout : ℕ} (hdin : 0 < din)
    {J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ} (hJ : IsChoiState din dout J) :
    IsDensityMatrix J where
  posSemidef := hJ.posSemidef
  trace_eq_one := by
    rw [← trace_partialTraceRight, hJ.partialTraceRight_eq, trace_smul, trace_one,
      Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hdin.ne')]

theorem isChoiState_choiState {din dout : ℕ} (N : QuantumChannel din dout) :
    IsChoiState din dout (choiState N) where
  posSemidef := N.isCP din _ (posSemidef_pureState _)
  partialTraceRight_eq := by
    rw [choiState, choiMatrix, tensorIdMap_partialTraceRight _ N.trace_preserving,
      partialTraceRight_pureState_maxEntangled, Fintype.card_fin]

theorem isDensityMatrix_choiState {din dout : ℕ} (hdin : 0 < din) (N : QuantumChannel din dout) :
    IsDensityMatrix (choiState N) :=
  (isChoiState_choiState N).isDensityMatrix hdin

theorem choiState_depolarizingChannel {din dout : ℕ} (hdout : 0 < dout) :
    choiState (depolarizingChannel din dout hdout) =
      (((din : ℂ) * (dout : ℂ))⁻¹) • (1 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) := by
  rw [choiState, choiMatrix, tensorIdMap_depolarizingChannel hdout,
    partialTraceRight_pureState_maxEntangled, Fintype.card_fin, smul_kronecker,
    kronecker_smul, smul_smul, one_kronecker_one, mul_inv]

theorem choiMatrix_injective {din dout : ℕ} (hdin : 0 < din) :
    Function.Injective (choiMatrix (din := din) (dout := dout)) := by
  intro Φ Ψ h
  have hdin_ne : (din : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hdin.ne')
  ext ρ y y'
  have hρ : ρ = ∑ i : Fin din, ∑ j : Fin din, ρ i j • Matrix.single i j (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a (fun i _ hia ↦
      Finset.sum_eq_zero fun j _ ↦ by simp [hia]) (by simp)]
    simp [Finset.sum_ite_eq']
  rw [hρ, map_sum, map_sum]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hij := congrFun (congrFun h (i, y)) (j, y')
  rw [choiMatrix_apply, choiMatrix_apply] at hij
  exact mul_left_cancel₀ hdin_ne hij

theorem choiState_injective {din dout : ℕ} (hdin : 0 < din) :
    Function.Injective (choiState (din := din) (dout := dout)) := fun N₁ N₂ h ↦ by
  ext ρ y y'
  have hlin := choiMatrix_injective hdin h
  exact congrFun (congrFun (congrArg (fun f ↦ f ρ) hlin) y) y'

private noncomputable def choiKrausFamily {din dout : ℕ}
    (J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) (hJ : IsChoiState din dout J) :
    Fin din × Fin dout → Matrix (Fin dout) (Fin din) ℂ :=
  let hH := hJ.posSemidef.isHermitian
  fun k ↦ Matrix.of fun y i ↦
    ((Real.sqrt ((din : ℝ) * hH.eigenvalues k) : ℝ) : ℂ) *
      (hH.eigenvectorUnitary : Matrix _ _ ℂ) (i, y) k

private theorem choiKrausFamily_sum_conjTranspose_mul {din dout : ℕ} (hdin : 0 < din)
    (J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) (hJ : IsChoiState din dout J) :
    ∑ k, (choiKrausFamily J hJ k)ᴴ * choiKrausFamily J hJ k = 1 := by
  let hH := hJ.posSemidef.isHermitian
  let U : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ := hH.eigenvectorUnitary
  ext i j
  rw [Matrix.sum_apply]
  have hterm : ∀ k : Fin din × Fin dout,
      ((choiKrausFamily J hJ k)ᴴ * choiKrausFamily J hJ k) i j =
      ∑ y : Fin dout, (din : ℂ) * (U (j, y) k * ((hH.eigenvalues k : ℂ) * star (U (i, y) k))) := by
    intro k
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    change star (((Real.sqrt ((din : ℝ) * hH.eigenvalues k) : ℝ) : ℂ) * U (i, y) k) *
      (((Real.sqrt ((din : ℝ) * hH.eigenvalues k) : ℝ) : ℂ) * U (j, y) k) = _
    have hnn : 0 ≤ (din : ℝ) * hH.eigenvalues k :=
      mul_nonneg (Nat.cast_nonneg _) (hJ.posSemidef.eigenvalues_nonneg k)
    have hsq : (((Real.sqrt ((din : ℝ) * hH.eigenvalues k) : ℝ) : ℂ) *
        ((Real.sqrt ((din : ℝ) * hH.eigenvalues k) : ℝ) : ℂ)) =
        (din : ℂ) * (hH.eigenvalues k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn, Complex.ofReal_mul,
        Complex.ofReal_natCast]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    calc ((Real.sqrt ((din : ℝ) * hH.eigenvalues k) : ℝ) : ℂ) *
          (starRingEnd ℂ) (U (i, y) k) *
          (((Real.sqrt ((din : ℝ) * hH.eigenvalues k) : ℝ) : ℂ) * U (j, y) k)
        = (((Real.sqrt ((din : ℝ) * hH.eigenvalues k) : ℝ) : ℂ) *
            ((Real.sqrt ((din : ℝ) * hH.eigenvalues k) : ℝ) : ℂ)) *
            (U (j, y) k * star (U (i, y) k)) := by
          rw [Complex.star_def]; ring
      _ = (din : ℂ) * (U (j, y) k * ((hH.eigenvalues k : ℂ) * star (U (i, y) k))) := by
          rw [hsq]; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hspec : ∀ y : Fin dout,
      ∑ k : Fin din × Fin dout, U (j, y) k * ((hH.eigenvalues k : ℂ) * star (U (i, y) k)) =
        J (j, y) (i, y) := fun y ↦ by
    have hs := congrFun (congrFun hH.spectral_theorem (j, y)) (i, y)
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, mul_assoc] using hs.symm
  have hsum1 : ∑ y : Fin dout, ∑ k : Fin din × Fin dout,
        (din : ℂ) * (U (j, y) k * ((hH.eigenvalues k : ℂ) * star (U (i, y) k))) =
      (din : ℂ) * ∑ y : Fin dout, J (j, y) (i, y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.mul_sum, hspec y]
  rw [hsum1]
  have hpt := congrFun (congrFun hJ.partialTraceRight_eq j) i
  simp only [partialTraceRight_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hpt
  rw [hpt, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hdin.ne'), one_mul,
    Matrix.one_apply]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, Ne.symm hji]

/-- Construct a quantum channel from any valid Choi state `J` (Choi–Jamiołkowski isomorphism). -/
noncomputable def QuantumChannel.ofChoiState {din dout : ℕ} (hdin : 0 < din)
    (J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) (hJ : IsChoiState din dout J) :
    QuantumChannel din dout :=
  QuantumChannel.ofKraus (choiKrausFamily J hJ) (choiKrausFamily_sum_conjTranspose_mul hdin J hJ)

theorem choiState_ofChoiState {din dout : ℕ} (hdin : 0 < din)
    (J : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) (hJ : IsChoiState din dout J) :
    choiState (QuantumChannel.ofChoiState hdin J hJ) = J := by
  let hH := hJ.posSemidef.isHermitian
  let U : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ := hH.eigenvectorUnitary
  ext ⟨i, y⟩ ⟨j, y'⟩
  rw [choiState, choiMatrix_apply]
  change (din : ℂ)⁻¹ * (krausMap (choiKrausFamily J hJ) (Matrix.single i j (1 : ℂ))) y y' = _
  rw [krausMap_apply, Matrix.sum_apply]
  have hterm : ∀ k : Fin din × Fin dout,
      (choiKrausFamily J hJ k * Matrix.single i j (1 : ℂ) * (choiKrausFamily J hJ k)ᴴ) y y' =
      (din : ℂ) * (U (i, y) k * ((hH.eigenvalues k : ℂ) * star (U (j, y') k))) := fun k ↦ by
    have hnn : 0 ≤ (din : ℝ) * hH.eigenvalues k :=
      mul_nonneg (Nat.cast_nonneg _) (hJ.posSemidef.eigenvalues_nonneg k)
    have hsq : (((Real.sqrt ((din : ℝ) * hH.eigenvalues k) : ℝ) : ℂ) *
        ((Real.sqrt ((din : ℝ) * hH.eigenvalues k) : ℝ) : ℂ)) =
        (din : ℂ) * (hH.eigenvalues k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn, Complex.ofReal_mul,
        Complex.ofReal_natCast]
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single j (fun x _ hxj ↦ by
      rw [Matrix.mul_apply]
      have h0 : ∑ z : Fin din,
          choiKrausFamily J hJ k y z * Matrix.single i j (1 : ℂ) z x = 0 :=
        Finset.sum_eq_zero fun z _ ↦ by simp [Ne.symm hxj]
      rw [h0, zero_mul]) (by simp)]
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i (fun z _ hzi ↦ by
      simp [Ne.symm hzi]) (by simp)]
    simp only [Matrix.single_apply_same, mul_one]
    change (((Real.sqrt ((din : ℝ) * hH.eigenvalues k) : ℝ) : ℂ) * U (i, y) k) *
      star (((Real.sqrt ((din : ℝ) * hH.eigenvalues k) : ℝ) : ℂ) * U (j, y') k) = _
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    calc (((Real.sqrt ((din : ℝ) * hH.eigenvalues k) : ℝ) : ℂ) * U (i, y) k) *
          (((Real.sqrt ((din : ℝ) * hH.eigenvalues k) : ℝ) : ℂ) *
            (starRingEnd ℂ) (U (j, y') k))
        = (((Real.sqrt ((din : ℝ) * hH.eigenvalues k) : ℝ) : ℂ) *
            ((Real.sqrt ((din : ℝ) * hH.eigenvalues k) : ℝ) : ℂ)) *
            (U (i, y) k * star (U (j, y') k)) := by
          rw [Complex.star_def]; ring
      _ = (din : ℂ) * (U (i, y) k * ((hH.eigenvalues k : ℂ) * star (U (j, y') k))) := by
          rw [hsq]; ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← mul_assoc,
    inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℂ)).mpr hdin.ne'), one_mul]
  have hs := congrFun (congrFun hH.spectral_theorem (i, y)) (j, y')
  rw [Unitary.conjStarAlgAut_apply] at hs
  simpa [U, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, mul_assoc] using hs.symm

theorem ofChoiState_choiState {din dout : ℕ} (hdin : 0 < din) (N : QuantumChannel din dout) :
    QuantumChannel.ofChoiState hdin (choiState N) (isChoiState_choiState N) = N :=
  choiState_injective hdin (choiState_ofChoiState hdin _ _)

/-- Every quantum channel admits a finite Kraus representation `N(ρ) = ∑_k A_k ρ A_kᴴ`
with `∑_k A_kᴴ A_k = I`. -/
theorem QuantumChannel.exists_kraus {din dout : ℕ} (hdin : 0 < din)
    (N : QuantumChannel din dout) :
    ∃ K : Fin din × Fin dout → Matrix (Fin dout) (Fin din) ℂ,
      (∑ k, (K k)ᴴ * K k = 1) ∧ ∀ ρ, N ρ = ∑ k, K k * ρ * (K k)ᴴ :=
  ⟨choiKrausFamily (choiState N) (isChoiState_choiState N),
    choiKrausFamily_sum_conjTranspose_mul hdin _ _,
    fun ρ ↦ by
      have heq := congrArg (fun M : QuantumChannel din dout ↦ M ρ) (ofChoiState_choiState hdin N)
      exact heq.symm⟩

theorem QuantumChannel.isDensityMatrix_tensorIdMap {din dout d : ℕ}
    (N : QuantumChannel din dout) {ρ : Matrix (Fin d × Fin din) (Fin d × Fin din) ℂ}
    (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (tensorIdMap (Fin d) N.toLinearMap ρ) where
  posSemidef := N.isCP d ρ hρ.posSemidef
  trace_eq_one := by
    rw [tensorIdMap_trace _ N.trace_preserving, hρ.trace_eq_one]

theorem QuantumChannel.isDensityMatrix_map {din dout : ℕ} (N : QuantumChannel din dout)
    {ρ : Matrix (Fin din) (Fin din) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (N ρ) where
  posSemidef := by
    let ρ' : Matrix (Fin 1 × Fin din) (Fin 1 × Fin din) ℂ :=
      (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ ρ
    have hρ' : ρ'.PosSemidef := PosSemidef.one.kronecker hρ.posSemidef
    have hcp := N.isCP 1 ρ' hρ'
    rw [tensorIdMap_kronecker] at hcp
    have hsub : N ρ = ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ N ρ).submatrix
        (fun y ↦ ((0 : Fin 1), y)) (fun y ↦ ((0 : Fin 1), y)) := by
      ext y y'; simp [kroneckerMap_apply]
    rw [hsub]
    exact hcp.submatrix _
  trace_eq_one := by rw [← N.coe_toLinearMap, N.trace_preserving, hρ.trace_eq_one]

theorem QuantumChannel.isHermitian_tensorIdMap {din dout d : ℕ} (hdin : 0 < din)
    (N : QuantumChannel din dout) {H : Matrix (Fin d × Fin din) (Fin d × Fin din) ℂ}
    (hH : H.IsHermitian) :
    (tensorIdMap (Fin d) N.toLinearMap H).IsHermitian := by
  obtain ⟨K, _, hK⟩ := N.exists_kraus hdin
  have hlin : N.toLinearMap = krausMap K := LinearMap.ext hK
  rw [hlin, tensorIdMap_krausMap, Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]

/-! ### Schatten / Frobenius norms and distances between quantum channels -/

/-- The Hilbert–Schmidt (Frobenius / Schatten-2) norm `‖A‖₂ = √(Tr(Aᴴ A))`. -/
noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (Aᴴ * A).trace.re

theorem frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

theorem re_trace_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    (Aᴴ * A).trace.re = ∑ i : m, ∑ j : n, Complex.normSq (A i j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem frobNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm A ^ 2 = (Aᴴ * A).trace.re := by
  refine Real.sq_sqrt ?_
  rw [re_trace_conjTranspose_mul_self]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

theorem frobNorm_eq_sqrt_sum_normSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm A = Real.sqrt (∑ i : m, ∑ j : n, Complex.normSq (A i j)) := by
  rw [frobNorm, re_trace_conjTranspose_mul_self]

theorem frobNorm_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm Aᴴ = frobNorm A := by
  rw [frobNorm_eq_sqrt_sum_normSq, frobNorm_eq_sqrt_sum_normSq, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [conjTranspose_apply]

theorem frobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  let vA : EuclideanSpace ℂ (m × n) := WithLp.toLp 2 (fun p ↦ A p.1 p.2)
  let vB : EuclideanSpace ℂ (m × n) := WithLp.toLp 2 (fun p ↦ B p.1 p.2)
  have hnorm : ∀ M : Matrix m n ℂ,
      frobNorm M = ‖(WithLp.toLp 2 (fun p : m × n ↦ M p.1 p.2) : EuclideanSpace ℂ (m × n))‖ := by
    intro M
    rw [frobNorm_eq_sqrt_sum_normSq, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact Complex.normSq_eq_norm_sq (M i j)
  rw [hnorm, hnorm, hnorm]
  exact norm_add_le vA vB

theorem frobNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (A : Matrix m n ℂ) :
    frobNorm (c • A) = ‖c‖ * frobNorm A := by
  rw [frobNorm_eq_sqrt_sum_normSq, frobNorm_eq_sqrt_sum_normSq]
  have h : ∑ i : m, ∑ j : n, Complex.normSq ((c • A) i j) =
      ‖c‖ ^ 2 * ∑ i : m, ∑ j : n, Complex.normSq (A i j) := by
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum,
      Complex.normSq_eq_norm_sq c]
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem frobNorm_kronecker {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    frobNorm (A ⊗ₖ B) = frobNorm A * frobNorm B := by
  rw [frobNorm_eq_sqrt_sum_normSq, frobNorm_eq_sqrt_sum_normSq, frobNorm_eq_sqrt_sum_normSq]
  have hnn : 0 ≤ ∑ i : m, ∑ j : n, Complex.normSq (A i j) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  rw [← Real.sqrt_mul hnn]
  congr 1
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, map_mul]
  calc ∑ i : m, ∑ k : p, ∑ j : n, ∑ l : q, Complex.normSq (A i j) * Complex.normSq (B k l)
      = ∑ i : m, ∑ k : p, (∑ j : n, Complex.normSq (A i j)) *
          (∑ l : q, Complex.normSq (B k l)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ i : m, ∑ j : n, Complex.normSq (A i j)) *
          (∑ k : p, ∑ l : q, Complex.normSq (B k l)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

theorem frobNorm_one {n : Type*} [Fintype n] [DecidableEq n] :
    frobNorm (1 : Matrix n n ℂ) = Real.sqrt (Fintype.card n) := by
  rw [frobNorm, conjTranspose_one, Matrix.mul_one, trace_one, Complex.natCast_re]

/-- Partial trace inequality in Hilbert–Schmidt norm:
`‖Tr₂(X)‖₂ ≤ √(|κ|) · ‖X‖₂` (Lidar et al. 2008). -/
theorem frobNorm_partialTraceRight_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix (ι × κ) (ι × κ) ℂ) :
    frobNorm (partialTraceRight X) ≤ Real.sqrt (Fintype.card κ) * frobNorm X := by
  rw [frobNorm_eq_sqrt_sum_normSq, frobNorm_eq_sqrt_sum_normSq,
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  have h1 : ∀ j : ι, Complex.normSq (partialTraceRight X i j) ≤
      (Fintype.card κ : ℝ) * ∑ k : κ, Complex.normSq (X (i, k) (j, k)) := fun j ↦ by
    rw [partialTraceRight_apply, Complex.normSq_eq_norm_sq]
    have hcs : ∑ k : κ, ‖X (i, k) (j, k)‖ ≤
        Real.sqrt (Fintype.card κ) * Real.sqrt (∑ k : κ, ‖X (i, k) (j, k)‖ ^ 2) := by
      simpa [Finset.sum_const, Finset.card_univ] using
        Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset κ)
          (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖X (i, k) (j, k)‖)
    have htri : ‖∑ k : κ, X (i, k) (j, k)‖ ≤ ∑ k : κ, ‖X (i, k) (j, k)‖ := norm_sum_le _ _
    have htri' := htri.trans hcs
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri'
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    simpa [Complex.normSq_eq_norm_sq] using hsq
  calc ∑ j : ι, Complex.normSq (partialTraceRight X i j)
      ≤ ∑ j : ι, (Fintype.card κ : ℝ) * ∑ k : κ, Complex.normSq (X (i, k) (j, k)) :=
        Finset.sum_le_sum fun j _ ↦ h1 j
    _ ≤ ∑ k : κ, (Fintype.card κ : ℝ) * ∑ p : ι × κ, Complex.normSq (X (i, k) p) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact Finset.single_le_sum (f := fun l ↦ Complex.normSq (X (i, k) (j, l)))
          (fun l _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ k)

/-- Cauchy–Schwarz between trace norm and Hilbert–Schmidt norm:
`‖A‖₁ ≤ √(|n|) · ‖A‖₂`. -/
theorem traceNorm_le_sqrt_card_mul_frobNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) :
    A.traceNorm ≤ Real.sqrt (Fintype.card n) * frobNorm A := by
  let H := CFC.sqrt (Aᴴ * A)
  have hH : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
  have hHsq : H * H = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg
  have htr1 : A.traceNorm = ∑ i : n, hH.isHermitian.eigenvalues i := by
    change H.trace.re = _
    rw [hH.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  have htr2 : (Aᴴ * A).trace.re = ∑ i : n, hH.isHermitian.eigenvalues i ^ 2 := by
    rw [← hHsq, ← sq, hH.isHermitian.trace_pow_eq_sum_eigenvalues_pow, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq, Complex.mul_re]
    simp [sq]
  rw [htr1, frobNorm, htr2]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset n)
    (fun _ ↦ (1 : ℝ)) (fun i ↦ hH.isHermitian.eigenvalues i)
  simpa [Finset.sum_const, Finset.card_univ] using hcs

open scoped Matrix.Norms.L2Operator in
/-- Hilbert–Schmidt norm is bounded by `√(|m|) · ‖A‖_∞`. -/
theorem frobNorm_le_sqrt_card_mul_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) :
    frobNorm A ≤ Real.sqrt (Fintype.card m) * ‖A‖ := by
  rw [frobNorm_eq_sqrt_sum_normSq]
  have h := Matrix.sum_sum_norm_sq_le_card_mul_l2_opNorm_sq A
  have hsq : ∑ i : m, ∑ j : n, Complex.normSq (A i j) ≤ (Fintype.card m : ℝ) * ‖A‖ ^ 2 := by
    simpa only [Complex.normSq_eq_norm_sq] using h
  calc Real.sqrt (∑ i : m, ∑ j : n, Complex.normSq (A i j))
      ≤ Real.sqrt ((Fintype.card m : ℝ) * ‖A‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (Fintype.card m) * ‖A‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

open scoped Matrix.Norms.L2Operator in
/-- Operator norm is bounded by Hilbert–Schmidt norm: `‖A‖_∞ ≤ ‖A‖₂`. -/
theorem opNorm_le_frobNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) :
    ‖A‖ ≤ frobNorm A := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg A) fun v ↦ ?_
  have hsq : ‖(Matrix.toEuclideanLin A) v‖ ^ 2 ≤ frobNorm A ^ 2 * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, frobNorm_sq, re_trace_conjTranspose_mul_self,
      EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrow : ‖∑ j : n, A i j * v.ofLp j‖ ≤
        Real.sqrt (∑ j : n, ‖A i j‖ ^ 2) * Real.sqrt (∑ j : n, ‖v.ofLp j‖ ^ 2) := by
      have htri : ‖∑ j : n, A i j * v.ofLp j‖ ≤ ∑ j : n, ‖A i j‖ * ‖v.ofLp j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_mul])
      exact htri.trans (Real.sum_mul_le_sqrt_mul_sqrt univ _ _)
    have hrow2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hrow
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hrow2
    have hcoord : (Matrix.toEuclideanLin A v).ofLp i = ∑ j : n, A i j * v.ofLp j := rfl
    rw [hcoord]
    simpa [Complex.normSq_eq_norm_sq] using hrow2
  have hmul : ‖(Matrix.toEuclideanLin A) v‖ ^ 2 ≤ (frobNorm A * ‖v‖) ^ 2 := by
    rw [mul_pow]; exact hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobNorm_nonneg _) (norm_nonneg _))).mp hmul

open scoped Matrix.Norms.L2Operator in
/-- Every eigenvalue of a Hermitian matrix has absolute value at most its operator norm. -/
theorem isHermitian_abs_eigenvalues_le_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (i : n) :
    |hH.eigenvalues i| ≤ ‖H‖ := by
  let v := hH.eigenvectorBasis i
  have hv : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have heig : Matrix.toEuclideanLin H v = (hH.eigenvalues i : ℂ) • v :=
    hH.toEuclideanLin_eigenvectorBasis i
  have hle := Matrix.l2_opNorm_mulVec H v
  change ‖Matrix.toEuclideanLin H v‖ ≤ ‖H‖ * ‖v‖ at hle
  rw [heig, norm_smul, Complex.norm_real, Real.norm_eq_abs, hv, mul_one, mul_one] at hle
  exact hle

open scoped Matrix.Norms.L2Operator in
/-- A Hermitian matrix whose eigenvalues all lie in `[-C, C]` (with `0 ≤ C`) has operator norm
at most `C`. -/
theorem isHermitian_opNorm_le_of_abs_eigenvalues_le {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (heig : ∀ i, |hH.eigenvalues i| ≤ C) :
    ‖H‖ ≤ C := by
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  have hU : U ∈ unitaryGroup n ℂ := hH.eigenvectorUnitary.prop
  let D : Matrix n n ℂ := Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ))
  have hspec : H = U * D * Uᴴ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have hU_norm : ‖U‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    have h := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU v
    exact h.le
  have hUh_norm : ‖Uᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact hU_norm
  have hdiag : ‖D‖ ≤ C := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hC).mpr fun i ↦ by
      simpa [Complex.norm_real, Real.norm_eq_abs] using heig i
  calc ‖H‖ = ‖U * D * Uᴴ‖ := congrArg norm hspec
    _ ≤ ‖U * D‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖U‖ * ‖D‖) * ‖Uᴴ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * C) * 1 :=
        mul_le_mul (mul_le_mul hU_norm hdiag (norm_nonneg _) zero_le_one) hUh_norm
          (norm_nonneg _) (by positivity)
    _ = C := by ring

open scoped Matrix.Norms.L2Operator in
/-- The operator norm of a positive semidefinite matrix is bounded by its real trace. -/
theorem posSemidef_opNorm_le_re_trace {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ‖A‖ ≤ A.trace.re := by
  have htr : A.trace.re = ∑ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  have htr_nn : 0 ≤ A.trace.re := (Complex.nonneg_iff.mp hA.trace_nonneg).1
  refine isHermitian_opNorm_le_of_abs_eigenvalues_le hA.isHermitian htr_nn fun i ↦ ?_
  rw [abs_of_nonneg (hA.eigenvalues_nonneg i), htr]
  exact Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- The trace norm of a positive semidefinite matrix equals its real trace. -/
theorem posSemidef_traceNorm_eq_re_trace {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    A.traceNorm = A.trace.re := by
  rw [hA.isHermitian.traceNorm_eq_sum_abs_eigenvalues, hA.isHermitian.trace_eq_sum_eigenvalues,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [abs_of_nonneg (hA.eigenvalues_nonneg i)]
  exact (Complex.ofReal_re _).symm

/-- The **diamond distance** `d_◇(N₁, N₂) = sup_ρ ‖(id ⊗ (N₁ - N₂))(ρ)‖₁` over quantum states `ρ`
on `ℂ^{d_in} ⊗ ℂ^{d_in}` (`main.tex:185`). -/
noncomputable def diamondDist {din dout : ℕ} (N₁ N₂ : QuantumChannel din dout) : ℝ :=
  sSup ((fun ρ : Matrix (Fin din × Fin din) (Fin din × Fin din) ℂ ↦
    (tensorIdMap (Fin din) (N₁.toLinearMap - N₂.toLinearMap) ρ).traceNorm) ''
      {ρ | IsDensityMatrix ρ})

/-- The normalized **Choi 2-distance** `d₂(N₁, N₂) = d_in · ‖J_{N₁} - J_{N₂}‖₂`
(`main.tex:190`). -/
@[expose] noncomputable def choiTwoDist {din dout : ℕ} (N₁ N₂ : QuantumChannel din dout) : ℝ :=
  (din : ℝ) * frobNorm (choiState N₁ - choiState N₂)

/-- `choiTwoDist N N = 0`. -/
theorem choiTwoDist_self {din dout : ℕ} (N : QuantumChannel din dout) :
    choiTwoDist N N = 0 := by
  have hf0 : frobNorm (0 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ) = 0 := by
    have hsq := frobNorm_sq (0 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ)
    simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero,
      Complex.zero_re] at hsq
    nlinarith [frobNorm_nonneg (0 : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ)]
  rw [choiTwoDist, sub_self, hf0, mul_zero]

/-- Any two quantum channels satisfy `d₂(N₁, N₂) ≤ 2 · d_in`. -/
theorem choiTwoDist_le_two_mul_din {din dout : ℕ} (hdin : 0 < din)
    (N₁ N₂ : QuantumChannel din dout) :
    choiTwoDist N₁ N₂ ≤ 2 * (din : ℝ) := by
  have hfn : ∀ M : QuantumChannel din dout, frobNorm (choiState M) ≤ 1 := fun M ↦ by
    have hD := isDensityMatrix_choiState hdin M
    have hH := hD.posSemidef.isHermitian
    have htr : ∑ k : Fin din × Fin dout, hH.eigenvalues k = 1 := by
      have h := congrArg Complex.re hD.trace_eq_one
      rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum, Complex.one_re] at h
      simpa using h
    have hsq : frobNorm (choiState M) ^ 2 ≤ 1 := by
      rw [frobNorm_sq, hH.eq]
      let W := hH.eigenvectorUnitary
      have hW : choiState M =
          W.1 * Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ)) * W.1ᴴ := by
        simpa [W, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Function.comp_def] using hH.spectral_theorem
      have hWW : W.1ᴴ * W.1 = 1 := by
        rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp W.2]
      have hmul : choiState M * choiState M =
          W.1 * Matrix.diagonal (fun k ↦ ((hH.eigenvalues k ^ 2 : ℝ) : ℂ)) * W.1ᴴ := by
        conv_lhs => rw [hW]
        calc (W.1 * Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ)) * W.1ᴴ) *
              (W.1 * Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ)) * W.1ᴴ)
            = W.1 * (Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ)) * (W.1ᴴ * W.1) *
                Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ))) * W.1ᴴ := by
              simp only [Matrix.mul_assoc]
          _ = W.1 * (Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ)) *
                Matrix.diagonal (fun k ↦ (hH.eigenvalues k : ℂ))) * W.1ᴴ := by
              rw [hWW, Matrix.mul_one]
          _ = _ := by
              simp only [Matrix.diagonal_mul_diagonal]
              have hfun : (fun k ↦ (hH.eigenvalues k : ℂ) * (hH.eigenvalues k : ℂ)) =
                  fun k ↦ ((hH.eigenvalues k ^ 2 : ℝ) : ℂ) :=
                funext fun k ↦ by push_cast; ring
              rw [hfun]
      rw [hmul, Matrix.trace_mul_cycle, hWW, Matrix.one_mul, Matrix.trace_diagonal,
        Complex.re_sum]
      calc ∑ k : Fin din × Fin dout, (((hH.eigenvalues k ^ 2 : ℝ) : ℂ)).re
          = ∑ k : Fin din × Fin dout, hH.eigenvalues k ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ Complex.ofReal_re _
        _ ≤ ∑ k : Fin din × Fin dout, hH.eigenvalues k := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk0 := hD.posSemidef.eigenvalues_nonneg k
            have hk1 : hH.eigenvalues k ≤ 1 := by
              rw [← htr]
              exact Finset.single_le_sum (fun j _ ↦ hD.posSemidef.eigenvalues_nonneg j)
                (Finset.mem_univ k)
            nlinarith
        _ = 1 := htr
    nlinarith [frobNorm_nonneg (choiState M)]
  rw [choiTwoDist]
  have hsub : choiState N₁ - choiState N₂ = choiState N₁ + (-1 : ℂ) • choiState N₂ := by
    simp [sub_eq_add_neg]
  have htri : frobNorm (choiState N₁ - choiState N₂) ≤ 2 := by
    rw [hsub]
    have h1 := frobNorm_add_le (choiState N₁) ((-1 : ℂ) • choiState N₂)
    rw [frobNorm_smul, norm_neg, norm_one, one_mul] at h1
    linarith [hfn N₁, hfn N₂]
  have hdin_nn : (0 : ℝ) ≤ (din : ℝ) := Nat.cast_nonneg din
  nlinarith

private theorem traceNorm_tensorIdMap_sub_le_two {din dout : ℕ}
    (N₁ N₂ : QuantumChannel din dout)
    {ρ : Matrix (Fin din × Fin din) (Fin din × Fin din) ℂ} (hρ : IsDensityMatrix ρ) :
    (tensorIdMap (Fin din) (N₁.toLinearMap - N₂.toLinearMap) ρ).traceNorm ≤ 2 := by
  rw [tensorIdMap_sub]
  have h1 := N₁.isDensityMatrix_tensorIdMap hρ
  have h2 := N₂.isDensityMatrix_tensorIdMap hρ
  calc (tensorIdMap (Fin din) N₁.toLinearMap ρ - tensorIdMap (Fin din) N₂.toLinearMap ρ).traceNorm
      = (tensorIdMap (Fin din) N₁.toLinearMap ρ +
          -(tensorIdMap (Fin din) N₂.toLinearMap ρ)).traceNorm := by rw [sub_eq_add_neg]
    _ ≤ (tensorIdMap (Fin din) N₁.toLinearMap ρ).traceNorm +
          (-(tensorIdMap (Fin din) N₂.toLinearMap ρ)).traceNorm := Matrix.traceNorm_add_le _ _
    _ = (tensorIdMap (Fin din) N₁.toLinearMap ρ).trace.re +
          (tensorIdMap (Fin din) N₂.toLinearMap ρ).trace.re := by
        rw [Matrix.traceNorm_neg, posSemidef_traceNorm_eq_re_trace h1.posSemidef,
          posSemidef_traceNorm_eq_re_trace h2.posSemidef]
    _ = 2 := by rw [h1.trace_eq_one, h2.trace_eq_one]; norm_num

private theorem densityMatrix_fin0_empty :
    {ρ : Matrix (Fin 0 × Fin 0) (Fin 0 × Fin 0) ℂ | IsDensityMatrix ρ} = ∅ := by
  ext ρ
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  have h0 : ρ.trace = 0 := by simp [Matrix.trace]
  exact zero_ne_one (h0.symm.trans h.trace_eq_one)

theorem diamondDist_image_bddAbove {din dout : ℕ} (N₁ N₂ : QuantumChannel din dout) :
    BddAbove ((fun ρ : Matrix (Fin din × Fin din) (Fin din × Fin din) ℂ ↦
      (tensorIdMap (Fin din) (N₁.toLinearMap - N₂.toLinearMap) ρ).traceNorm) ''
        {ρ | IsDensityMatrix ρ}) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  exact traceNorm_tensorIdMap_sub_le_two N₁ N₂ hρ

theorem traceNorm_tensorIdMap_sub_le_diamondDist {din dout : ℕ}
    (N₁ N₂ : QuantumChannel din dout)
    {ρ : Matrix (Fin din × Fin din) (Fin din × Fin din) ℂ} (hρ : IsDensityMatrix ρ) :
    (tensorIdMap (Fin din) (N₁.toLinearMap - N₂.toLinearMap) ρ).traceNorm ≤
      diamondDist N₁ N₂ :=
  le_csSup (diamondDist_image_bddAbove N₁ N₂) ⟨ρ, hρ, rfl⟩

theorem diamondDist_nonneg {din dout : ℕ} (N₁ N₂ : QuantumChannel din dout) :
    0 ≤ diamondDist N₁ N₂ := by
  rcases Nat.eq_zero_or_pos din with rfl | hdin
  · simp [diamondDist, densityMatrix_fin0_empty]
  · have : Nonempty (Fin din) := ⟨⟨0, hdin⟩⟩
    exact (Matrix.traceNorm_nonneg _).trans
      (traceNorm_tensorIdMap_sub_le_diamondDist N₁ N₂ (isDensityMatrix_pureState norm_maxEntangled))

theorem diamondDist_le_two {din dout : ℕ} (N₁ N₂ : QuantumChannel din dout) :
    diamondDist N₁ N₂ ≤ 2 := by
  rcases Nat.eq_zero_or_pos din with rfl | hdin
  · simp [diamondDist, densityMatrix_fin0_empty]
  · have : Nonempty (Fin din) := ⟨⟨0, hdin⟩⟩
    refine csSup_le ⟨_, ⟨pureState (maxEntangled (Fin din)),
      isDensityMatrix_pureState norm_maxEntangled, rfl⟩⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    exact traceNorm_tensorIdMap_sub_le_two N₁ N₂ hρ

@[simp]
theorem diamondDist_self {din dout : ℕ} (N : QuantumChannel din dout) :
    diamondDist N N = 0 := by
  refine le_antisymm ?_ (diamondDist_nonneg N N)
  rcases Nat.eq_zero_or_pos din with rfl | hdin
  · simp [diamondDist, densityMatrix_fin0_empty]
  · have : Nonempty (Fin din) := ⟨⟨0, hdin⟩⟩
    refine csSup_le ⟨_, ⟨pureState (maxEntangled (Fin din)),
      isDensityMatrix_pureState norm_maxEntangled, rfl⟩⟩ ?_
    rintro _ ⟨ρ, _, rfl⟩
    simp [sub_self, tensorIdMap_zero]

theorem diamondDist_comm {din dout : ℕ} (N₁ N₂ : QuantumChannel din dout) :
    diamondDist N₁ N₂ = diamondDist N₂ N₁ := by
  unfold diamondDist
  congr 1
  ext x
  constructor <;> rintro ⟨ρ, hρ, rfl⟩ <;> refine ⟨ρ, hρ, ?_⟩
  · dsimp only; rw [tensorIdMap_sub, tensorIdMap_sub, ← neg_sub, Matrix.traceNorm_neg]
  · dsimp only; rw [tensorIdMap_sub, tensorIdMap_sub, ← neg_sub, Matrix.traceNorm_neg]

theorem diamondDist_triangle {din dout : ℕ} (N₁ N₂ N₃ : QuantumChannel din dout) :
    diamondDist N₁ N₃ ≤ diamondDist N₁ N₂ + diamondDist N₂ N₃ := by
  rcases Nat.eq_zero_or_pos din with rfl | hdin
  · simp [diamondDist, densityMatrix_fin0_empty]
  · have : Nonempty (Fin din) := ⟨⟨0, hdin⟩⟩
    refine csSup_le ⟨_, ⟨pureState (maxEntangled (Fin din)),
      isDensityMatrix_pureState norm_maxEntangled, rfl⟩⟩ ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    dsimp only
    have hsplit : tensorIdMap (Fin din) (N₁.toLinearMap - N₃.toLinearMap) ρ =
        tensorIdMap (Fin din) (N₁.toLinearMap - N₂.toLinearMap) ρ +
          tensorIdMap (Fin din) (N₂.toLinearMap - N₃.toLinearMap) ρ := by
      simp only [tensorIdMap_sub]; abel
    rw [hsplit]
    exact (Matrix.traceNorm_add_le _ _).trans
      (add_le_add (traceNorm_tensorIdMap_sub_le_diamondDist N₁ N₂ hρ)
        (traceNorm_tensorIdMap_sub_le_diamondDist N₂ N₃ hρ))

/-- Lower bound on diamond distance by the trace norm of the difference of Choi states:
`‖J_{N₁} - J_{N₂}‖₁ ≤ d_◇(N₁, N₂)` (`main.tex:280`). -/
theorem choiState_traceNorm_le_diamondDist {din dout : ℕ} (hdin : 0 < din)
    (N₁ N₂ : QuantumChannel din dout) :
    (choiState N₁ - choiState N₂).traceNorm ≤ diamondDist N₁ N₂ := by
  have : Nonempty (Fin din) := ⟨⟨0, hdin⟩⟩
  have h := traceNorm_tensorIdMap_sub_le_diamondDist N₁ N₂
    (isDensityMatrix_pureState norm_maxEntangled)
  simpa only [tensorIdMap_sub, choiState, choiMatrix] using h

/-- Pure-state convexity reduction: the diamond distance is bounded by any upper bound `B`
that holds on all pure states `|φ⟩⟨φ|` with `‖φ‖ = 1`. -/
theorem diamondDist_le_of_forall_pureState {din dout : ℕ} (hdin : 0 < din)
    (N₁ N₂ : QuantumChannel din dout) {B : ℝ}
    (hB : ∀ φ : EuclideanSpace ℂ (Fin din × Fin din), ‖φ‖ = 1 →
      (tensorIdMap (Fin din) (N₁.toLinearMap - N₂.toLinearMap) (pureState φ)).traceNorm ≤ B) :
    diamondDist N₁ N₂ ≤ B := by
  have : Nonempty (Fin din) := ⟨⟨0, hdin⟩⟩
  refine csSup_le ⟨_, ⟨pureState (maxEntangled (Fin din)),
    isDensityMatrix_pureState norm_maxEntangled, rfl⟩⟩ ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  dsimp only
  let hH := hρ.posSemidef.isHermitian
  have hdecomp : ρ = ∑ k : Fin din × Fin din,
      (hH.eigenvalues k : ℂ) • pureState (hH.eigenvectorBasis k) := by
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    ext p q
    have hpq := congrFun (congrFun hspec p) q
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, Matrix.sum_apply,
      Matrix.smul_apply, pureState_apply, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hpq ⊢
    rw [hpq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.IsHermitian.eigenvectorUnitary_apply]
    change (hH.eigenvectorBasis k).ofLp p * (hH.eigenvalues k : ℂ) *
        star ((hH.eigenvectorBasis k).ofLp q) =
      (hH.eigenvalues k : ℂ) * ((hH.eigenvectorBasis k).ofLp p *
        star ((hH.eigenvectorBasis k).ofLp q))
    ring
  have hsum_eig : ∑ k : Fin din × Fin din, hH.eigenvalues k = 1 := by
    have htr := congrArg Complex.re hρ.trace_eq_one
    rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum, Complex.one_re] at htr
    simpa using htr
  rw [hdecomp, map_sum]
  have htri : ∀ s : Finset (Fin din × Fin din),
      (∑ k ∈ s, tensorIdMap (Fin din) (N₁.toLinearMap - N₂.toLinearMap)
        ((hH.eigenvalues k : ℂ) • pureState (hH.eigenvectorBasis k))).traceNorm ≤
      ∑ k ∈ s, hH.eigenvalues k *
        (tensorIdMap (Fin din) (N₁.toLinearMap - N₂.toLinearMap)
          (pureState (hH.eigenvectorBasis k))).traceNorm := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine (Matrix.traceNorm_add_le _ _).trans (add_le_add ?_ ih)
      rw [map_smul, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hρ.posSemidef.eigenvalues_nonneg a)]
  calc (∑ k : Fin din × Fin din, tensorIdMap (Fin din) (N₁.toLinearMap - N₂.toLinearMap)
          ((hH.eigenvalues k : ℂ) • pureState (hH.eigenvectorBasis k))).traceNorm
      ≤ ∑ k : Fin din × Fin din, hH.eigenvalues k *
          (tensorIdMap (Fin din) (N₁.toLinearMap - N₂.toLinearMap)
            (pureState (hH.eigenvectorBasis k))).traceNorm := htri univ
    _ ≤ ∑ k : Fin din × Fin din, hH.eigenvalues k * B :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (hB (hH.eigenvectorBasis k) (hH.eigenvectorBasis.orthonormal.1 k))
          (hρ.posSemidef.eigenvalues_nonneg k)
    _ = B := by rw [← Finset.sum_mul, hsum_eig, one_mul]

/-! ### Mutual information in nats and Fano's inequality (`Lemma lem:fano`) -/

/-- Mutual information `I(A : B)` in nats (`main.tex:249-251`). -/
@[expose] noncomputable def mutualInfoNats {α β : Type*} [Finite α] [Finite β]
    (joint : PMF (α × β)) : ℝ :=
  Cslib.Probability.PMF.mutualInfo joint * Real.log 2

/-- Conditional mutual information `I(A : B | C)` in nats (`main.tex:338`), with conditioning
variable `C` first. -/
@[expose] noncomputable def condMutualInfoNats {γ α β : Type*} [Finite γ] [Finite α] [Finite β]
    (joint : PMF (γ × α × β)) : ℝ :=
  Cslib.Probability.PMF.condMutualInfo joint * Real.log 2

theorem mutualInfoNats_nonneg {α β : Type*} [Finite α] [Finite β] (joint : PMF (α × β)) :
    0 ≤ mutualInfoNats joint :=
  mul_nonneg (Cslib.Probability.PMF.mutualInfo_nonneg joint) (Real.log_nonneg one_le_two)

theorem condMutualInfoNats_nonneg {γ α β : Type*} [Finite γ] [Finite α] [Finite β]
    (joint : PMF (γ × α × β)) :
    0 ≤ condMutualInfoNats joint :=
  mul_nonneg (Cslib.Probability.PMF.condMutualInfo_nonneg joint) (Real.log_nonneg one_le_two)

/-- Mutual information in nats equals `(H(X) + H(Y) - H(X, Y)) · log 2`. -/
theorem mutualInfoNats_map_eq_entropy {Ω α β : Type*} [Finite α] [Finite β]
    (ν : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    mutualInfoNats (ν.map fun ω ↦ (X ω, Y ω)) =
      (Cslib.Probability.PMF.entropy (ν.map X) + Cslib.Probability.PMF.entropy (ν.map Y) -
        Cslib.Probability.PMF.entropy (ν.map fun ω ↦ (X ω, Y ω))) * Real.log 2 := by
  rw [mutualInfoNats, Cslib.Probability.PMF.mutualInfo_map]

/-- Conditional mutual information in nats equals
`(H(Z, X) + H(Z, Y) - H(Z, X, Y) - H(Z)) · log 2`. -/
theorem condMutualInfoNats_map_eq_entropy {Ω γ α β : Type*} [Finite γ] [Finite α] [Finite β]
    (ν : PMF Ω) (Z : Ω → γ) (X : Ω → α) (Y : Ω → β) :
    condMutualInfoNats (ν.map fun ω ↦ (Z ω, X ω, Y ω)) =
      (Cslib.Probability.PMF.entropy (ν.map fun ω ↦ (Z ω, X ω)) +
        Cslib.Probability.PMF.entropy (ν.map fun ω ↦ (Z ω, Y ω)) -
        Cslib.Probability.PMF.entropy (ν.map fun ω ↦ (Z ω, X ω, Y ω)) -
        Cslib.Probability.PMF.entropy (ν.map Z)) * Real.log 2 := by
  rw [condMutualInfoNats, Cslib.Probability.PMF.condMutualInfo_map]

/-- Mutual information in nats vanishes whenever the second marginal has subsingleton support. -/
theorem mutualInfoNats_eq_zero_of_subsingleton_snd {α β : Type*} [Finite α] [Finite β]
    (joint : PMF (α × β)) (hsub : (joint.map Prod.snd).support.Subsingleton) :
    mutualInfoNats joint = 0 := by
  rw [mutualInfoNats]
  have h0 : Cslib.Probability.PMF.mutualInfo joint = 0 := by
    refine le_antisymm ?_ (Cslib.Probability.PMF.mutualInfo_nonneg joint)
    have hle := Cslib.Probability.PMF.mutualInfo_le_entropy_map_snd joint
    rwa [Cslib.Probability.PMF.entropy_eq_zero_of_subsingleton_support _ hsub] at hle
  rw [h0, zero_mul]

private theorem condMutualInfo_unit_eq_mutualInfo {Ω α γ : Type*} [Finite α] [Finite γ]
    (ν : PMF Ω) (X : Ω → α) (Z : Ω → γ) :
    Cslib.Probability.PMF.condMutualInfo (ν.map fun ω ↦ ((), X ω, Z ω)) =
      Cslib.Probability.PMF.mutualInfo (ν.map fun ω ↦ (X ω, Z ω)) := by
  rw [Cslib.Probability.PMF.condMutualInfo_map, Cslib.Probability.PMF.mutualInfo_map]
  have h0 : Cslib.Probability.PMF.entropy (ν.map fun _ : Ω ↦ ()) = 0 := by
    have : (ν.map fun _ : Ω ↦ ()) = PMF.pure () := by
      ext ⟨⟩; simp [PMF.map_apply]
    rw [this, Cslib.Probability.PMF.entropy_pure]
  have h1 : Cslib.Probability.PMF.entropy (ν.map fun ω ↦ ((), X ω)) =
      Cslib.Probability.PMF.entropy (ν.map X) :=
    Cslib.Probability.PMF.entropy_map_eq_of_comp ν (e := fun x ↦ ((), x))
      (fun _ _ h ↦ congrArg Prod.snd h) (fun _ _ ↦ rfl)
  have h2 : Cslib.Probability.PMF.entropy (ν.map fun ω ↦ ((), Z ω)) =
      Cslib.Probability.PMF.entropy (ν.map Z) :=
    Cslib.Probability.PMF.entropy_map_eq_of_comp ν (e := fun z ↦ ((), z))
      (fun _ _ h ↦ congrArg Prod.snd h) (fun _ _ ↦ rfl)
  have h3 : Cslib.Probability.PMF.entropy (ν.map fun ω ↦ ((), X ω, Z ω)) =
      Cslib.Probability.PMF.entropy (ν.map fun ω ↦ (X ω, Z ω)) :=
    Cslib.Probability.PMF.entropy_map_eq_of_comp ν (e := fun xz ↦ ((), xz))
      (fun _ _ h ↦ congrArg Prod.snd h) (fun _ _ ↦ rfl)
  rw [h0, h1, h2, h3, sub_zero]

/-- Data processing inequality in nats: `I(X : g(Y)) ≤ I(X : Y)` (`main.tex:334`). -/
theorem mutualInfoNats_comp_right_le {Ω α β β' : Type*} [Finite α] [Finite β] [Finite β']
    (ν : PMF Ω) (X : Ω → α) (Y : Ω → β) (g : β → β') :
    mutualInfoNats (ν.map fun ω ↦ (X ω, g (Y ω))) ≤
      mutualInfoNats (ν.map fun ω ↦ (X ω, Y ω)) := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  refine mul_le_mul_of_nonneg_right ?_ hlog
  have hcond := Cslib.Probability.PMF.condMutualInfo_map_le_of_comp ν
    (fun _ ↦ ()) X X Y (fun ω ↦ g (Y ω)) id (fun _ _ ↦ rfl) g (fun _ _ ↦ rfl)
  have h1 := condMutualInfo_unit_eq_mutualInfo ν X (fun ω ↦ g (Y ω))
  have h2 := condMutualInfo_unit_eq_mutualInfo ν X Y
  linarith

/-- **Fano's inequality in nats** (`Lemma lem:fano`, `main.tex:326-330`):
if `X` is uniformly distributed on `[M]` and an estimator `g(Y)` errs with probability `Pe`,
then `I(X : Y) ≥ (1 - Pe) log M - log 2`. -/
theorem fano_mutualInfoNats_lower_bound {M : ℕ} (hM : 0 < M) {β : Type*} [Finite β]
    (joint : PMF (Fin M × β))
    (hunif : joint.map Prod.fst =
      @Cslib.Probability.PMF.uniformOfFintype (Fin M) _ ⟨⟨0, hM⟩⟩)
    (g : β → Fin M) :
    (1 - (joint.toOuterMeasure {z | g z.2 ≠ z.1}).toReal) * Real.log M - Real.log 2 ≤
      mutualInfoNats joint := by
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hfano := Cslib.Probability.PMF.conditionalEntropy_le_one_add_mul_logb
    (joint.map Prod.swap) g
  have hpe : (joint.map Prod.swap).toOuterMeasure {z | g z.1 ≠ z.2} =
      joint.toOuterMeasure {z | g z.2 ≠ z.1} := by
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [hpe, Fintype.card_fin] at hfano
  have hmi : Cslib.Probability.PMF.mutualInfo joint =
      Cslib.Probability.PMF.entropy (joint.map Prod.fst) -
        Cslib.Probability.PMF.conditionalEntropy (joint.map Prod.swap) := by
    rw [← Cslib.Probability.PMF.mutualInfo_map_swap,
      Cslib.Probability.PMF.mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy,
      PMF.map_comp]
    rfl
  have hent : Cslib.Probability.PMF.entropy (joint.map Prod.fst) = Real.logb 2 M := by
    rw [hunif, Cslib.Probability.PMF.entropy_uniform, Fintype.card_fin]
  have hmul := mul_le_mul_of_nonneg_right hfano hlog2.le
  rw [add_mul, one_mul, mul_assoc, Real.logb, div_mul_cancel₀ _ hlog2.ne'] at hmul
  rw [mutualInfoNats, hmi, hent, Real.logb, sub_mul (Real.log M / Real.log 2),
    div_mul_cancel₀ _ hlog2.ne']
  linarith

/-- Specialization of Fano's inequality to error probability at most `1/3` (`main.tex:328`). -/
theorem fano_mutualInfoNats_one_third {M : ℕ} (hM : 0 < M) {β : Type*} [Finite β]
    (joint : PMF (Fin M × β))
    (hunif : joint.map Prod.fst =
      @Cslib.Probability.PMF.uniformOfFintype (Fin M) _ ⟨⟨0, hM⟩⟩)
    (g : β → Fin M)
    (herr : (joint.toOuterMeasure {z | g z.2 ≠ z.1}).toReal ≤ 1 / 3) :
    (2 / 3 : ℝ) * Real.log M - Real.log 2 ≤ mutualInfoNats joint := by
  have hf := fano_mutualInfoNats_lower_bound hM joint hunif g
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  nlinarith

/-! ### Non-adaptive incoherent process tomography algorithms -/

/-- A single non-adaptive ancilla-assisted measurement step on a `(din, dout)` quantum channel:
an ancilla dimension `ancillaDim`, an input density matrix `ρ` on `ℂ^{d} ⊗ ℂ^{din}`, and a
finite-outcome POVM `M` on `ℂ^{d} ⊗ ℂ^{dout}` (`main.tex:219`). -/
structure AncillaMeasurementStep (din dout : ℕ) where
  /-- Dimension of the auxiliary (ancilla) system. -/
  ancillaDim : ℕ
  /-- Finite outcome type of the measurement device. -/
  Outcome : Type
  /-- Fintype instance on outcomes. -/
  [fintypeOutcome : Fintype Outcome]
  /-- Input state on `ancilla ⊗ input`. -/
  inputState : Matrix (Fin ancillaDim × Fin din) (Fin ancillaDim × Fin din) ℂ
  /-- Proof that `inputState` is a valid quantum state. -/
  isDensityMatrix_input : IsDensityMatrix inputState
  /-- Measurement POVM on `ancilla ⊗ output`. -/
  povm : POVM Outcome (Fin ancillaDim × Fin dout)

instance AncillaMeasurementStep.instFintypeOutcome {din dout : ℕ}
    (s : AncillaMeasurementStep din dout) : Fintype s.Outcome :=
  s.fintypeOutcome

/-- Outcome distribution of a single ancilla-assisted measurement step on channel `N`
via Born's rule (`main.tex:219`): `P(x) = Tr((id ⊗ N)(ρ) M_x)`. -/
@[expose] noncomputable def AncillaMeasurementStep.outcomePMF {din dout : ℕ}
    (step : AncillaMeasurementStep din dout) (N : QuantumChannel din dout) :
    PMF step.Outcome :=
  step.povm.measureDensity
    (tensorIdMap (Fin step.ancillaDim) N.toLinearMap step.inputState)
    (N.isDensityMatrix_tensorIdMap step.isDensityMatrix_input)

/-- Pointwise Born-rule evaluation of `outcomePMF` in `ℝ≥0∞`. -/
theorem AncillaMeasurementStep.outcomePMF_apply {din dout : ℕ}
    (step : AncillaMeasurementStep din dout) (N : QuantumChannel din dout) (x : step.Outcome) :
    step.outcomePMF N x =
      ENNReal.ofReal (step.povm.densityProb
        (tensorIdMap (Fin step.ancillaDim) N.toLinearMap step.inputState) x) :=
  POVM.measureDensity_apply _ _ _ x

/-- Real-valued Born-rule evaluation of `outcomePMF`. -/
theorem AncillaMeasurementStep.outcomePMF_apply_toReal {din dout : ℕ}
    (step : AncillaMeasurementStep din dout) (N : QuantumChannel din dout) (x : step.Outcome) :
    (step.outcomePMF N x).toReal =
      step.povm.densityProb
        (tensorIdMap (Fin step.ancillaDim) N.toLinearMap step.inputState) x := by
  rw [step.outcomePMF_apply, ENNReal.toReal_ofReal (POVM.densityProb_nonneg _
    (N.isDensityMatrix_tensorIdMap step.isDensityMatrix_input).posSemidef x)]

/-- A deterministic **non-adaptive ancilla-assisted** incoherent process tomography algorithm
making `numMeasurements` channel queries (`main.tex:219, 257`). -/
structure NonAdaptiveAncillaAlg (din dout : ℕ) where
  /-- Number of non-adaptive incoherent measurements `N`. -/
  numMeasurements : ℕ
  /-- Fixed input state and POVM at each step `t ∈ Fin numMeasurements`. -/
  step : Fin numMeasurements → AncillaMeasurementStep din dout
  /-- Classical post-processing map producing a quantum channel estimate. -/
  estimate : (∀ t : Fin numMeasurements, (step t).Outcome) → QuantumChannel din dout

/-- Joint product distribution over the `N` independent measurement outcomes of a non-adaptive
algorithm when run on quantum channel `N`. -/
@[expose] noncomputable def NonAdaptiveAncillaAlg.transcriptPMF {din dout : ℕ}
    (alg : NonAdaptiveAncillaAlg din dout) (N : QuantumChannel din dout) :
    PMF (∀ t : Fin alg.numMeasurements, (alg.step t).Outcome) :=
  Cslib.Probability.PMF.pi (fun t ↦ (alg.step t).outcomePMF N)

/-- Pointwise product formula for `transcriptPMF`. -/
theorem NonAdaptiveAncillaAlg.transcriptPMF_apply {din dout : ℕ}
    (alg : NonAdaptiveAncillaAlg din dout) (N : QuantumChannel din dout)
    (I : ∀ t : Fin alg.numMeasurements, (alg.step t).Outcome) :
    alg.transcriptPMF N I = ∏ t : Fin alg.numMeasurements, (alg.step t).outcomePMF N (I t) :=
  Cslib.Probability.PMF.pi_apply _ I

/-- Coordinatewise pushforward of `transcriptPMF` factors as a product of marginal pushforwards. -/
theorem NonAdaptiveAncillaAlg.transcriptPMF_map_coord {din dout : ℕ}
    (alg : NonAdaptiveAncillaAlg din dout) (N : QuantumChannel din dout)
    {β : Fin alg.numMeasurements → Type*} [∀ t, Finite (β t)]
    (f : ∀ t : Fin alg.numMeasurements, (alg.step t).Outcome → β t) :
    (alg.transcriptPMF N).map (fun I t ↦ f t (I t)) =
      Cslib.Probability.PMF.pi (fun t ↦ ((alg.step t).outcomePMF N).map (f t)) :=
  (Cslib.Probability.PMF.pi_map (fun t ↦ (alg.step t).outcomePMF N) f).symm

/-- A deterministic non-adaptive algorithm is **`1/3`-correct** at precision `ε` in diamond
distance (`main.tex:194-199`) iff for every channel `N`, the estimate satisfies
`d_◇(N, estimate(I)) ≤ ε` with probability at least `2/3`. -/
@[expose] def NonAdaptiveAncillaAlg.IsCorrect {din dout : ℕ}
    (alg : NonAdaptiveAncillaAlg din dout) (ε : ℝ) : Prop :=
  ∀ N : QuantumChannel din dout,
    ((alg.transcriptPMF N).toOuterMeasure {I | diamondDist N (alg.estimate I) ≤ ε}).toReal ≥
      2 / 3

/-- A **randomized non-adaptive ancilla-assisted** incoherent process tomography algorithm:
it samples a random seed `ω` from a probability space `(Ω, ν)` independently of the unknown
channel `N`, executes `alg ω` (of fixed query count `numMeasurements`), and outputs an estimate
(`main.tex:219, 628`). -/
structure RandomizedNonAdaptiveAncillaAlg (din dout : ℕ) where
  /-- Probability space of classical randomness used to pick input states and POVMs. -/
  Seed : Type
  /-- Measurable space on seeds. -/
  [instMeas : MeasurableSpace Seed]
  /-- Probability distribution on seeds. -/
  seedLaw : Measure Seed
  /-- The seed distribution is a probability measure. -/
  [instProb : IsProbabilityMeasure seedLaw]
  /-- Fixed number of incoherent measurements per run. -/
  numMeasurements : ℕ
  /-- Non-adaptive measurement strategy selected by seed `ω`. -/
  strategy : Seed → NonAdaptiveAncillaAlg din dout
  /-- Every seed uses `numMeasurements` queries. -/
  numMeasurements_eq : ∀ ω, (strategy ω).numMeasurements = numMeasurements

instance RandomizedNonAdaptiveAncillaAlg.instMeasurableSpaceSeed {din dout : ℕ}
    (alg : RandomizedNonAdaptiveAncillaAlg din dout) : MeasurableSpace alg.Seed :=
  alg.instMeas

instance RandomizedNonAdaptiveAncillaAlg.instIsProbabilityMeasureSeedLaw {din dout : ℕ}
    (alg : RandomizedNonAdaptiveAncillaAlg din dout) : IsProbabilityMeasure alg.seedLaw :=
  alg.instProb

/-- Average success probability (under `seedLaw`) of a randomized non-adaptive algorithm on
channel `N` at precision `ε` in diamond distance. -/
@[expose] noncomputable def RandomizedNonAdaptiveAncillaAlg.successProb {din dout : ℕ}
    (alg : RandomizedNonAdaptiveAncillaAlg din dout) (N : QuantumChannel din dout)
    (ε : ℝ) : ℝ :=
  ∫ ω, (((alg.strategy ω).transcriptPMF N).toOuterMeasure
    {I | diamondDist N ((alg.strategy ω).estimate I) ≤ ε}).toReal ∂alg.seedLaw

/-- If every seed and transcript satisfies `diamondDist N (estimate I) ≤ ε`, then
`alg.successProb N ε = 1`. -/
theorem RandomizedNonAdaptiveAncillaAlg.successProb_eq_one_of_forall {din dout : ℕ}
    (alg : RandomizedNonAdaptiveAncillaAlg din dout) (N : QuantumChannel din dout) {ε : ℝ}
    (hdist : ∀ ω I, diamondDist N ((alg.strategy ω).estimate I) ≤ ε) :
    alg.successProb N ε = 1 := by
  have hprob1 : ∀ ω, (((alg.strategy ω).transcriptPMF N).toOuterMeasure
      {I | diamondDist N ((alg.strategy ω).estimate I) ≤ ε}).toReal = 1 := fun ω ↦ by
    have huniv : {I | diamondDist N ((alg.strategy ω).estimate I) ≤ ε} = Set.univ :=
      Set.eq_univ_of_forall (hdist ω)
    rw [huniv, PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
  simp_rw [RandomizedNonAdaptiveAncillaAlg.successProb, hprob1]
  rw [integral_const, probReal_univ, one_smul]

/-- Monotonicity lower bound for `successProb` from a pointwise integrable lower bound on seeds. -/
theorem RandomizedNonAdaptiveAncillaAlg.le_successProb_of_integral_le {din dout : ℕ}
    (alg : RandomizedNonAdaptiveAncillaAlg din dout) (N : QuantumChannel din dout) {ε c : ℝ}
    {g : alg.Seed → ℝ} (hg : Integrable g alg.seedLaw)
    (hs : Integrable (fun ω ↦ (((alg.strategy ω).transcriptPMF N).toOuterMeasure
      {I | diamondDist N ((alg.strategy ω).estimate I) ≤ ε}).toReal) alg.seedLaw)
    (hc : c ≤ ∫ ω, g ω ∂alg.seedLaw)
    (hle : ∀ ω, g ω ≤ (((alg.strategy ω).transcriptPMF N).toOuterMeasure
      {I | diamondDist N ((alg.strategy ω).estimate I) ≤ ε}).toReal) :
    c ≤ alg.successProb N ε :=
  hc.trans (integral_mono hg hs hle)

/-- A randomized non-adaptive algorithm is **`1/3`-correct** at precision `ε` iff for every
quantum channel `N`, its success probability is at least `2/3` (with measurable per-seed
success probability). -/
@[expose] def RandomizedNonAdaptiveAncillaAlg.IsCorrect {din dout : ℕ}
    (alg : RandomizedNonAdaptiveAncillaAlg din dout) (ε : ℝ) : Prop :=
  ∀ N : QuantumChannel din dout,
    Integrable (fun ω ↦ (((alg.strategy ω).transcriptPMF N).toOuterMeasure
      {I | diamondDist N ((alg.strategy ω).estimate I) ≤ ε}).toReal) alg.seedLaw ∧
    alg.successProb N ε ≥ 2 / 3

/-- Every deterministic non-adaptive algorithm embeds as a randomized one with Dirac seed law. -/
@[expose] noncomputable def NonAdaptiveAncillaAlg.toRandomized {din dout : ℕ}
    (alg : NonAdaptiveAncillaAlg din dout) : RandomizedNonAdaptiveAncillaAlg din dout where
  Seed := Unit
  instMeas := ⊤
  seedLaw := Measure.dirac ()
  instProb := Measure.dirac.isProbabilityMeasure
  numMeasurements := alg.numMeasurements
  strategy _ := alg
  numMeasurements_eq _ := rfl

theorem NonAdaptiveAncillaAlg.isCorrect_toRandomized {din dout : ℕ}
    (alg : NonAdaptiveAncillaAlg din dout) {ε : ℝ} (h : alg.IsCorrect ε) :
    alg.toRandomized.IsCorrect ε := fun N ↦ by
  refine ⟨?_, ?_⟩
  · change Integrable (fun _ : Unit ↦
      ((alg.transcriptPMF N).toOuterMeasure {I | diamondDist N (alg.estimate I) ≤ ε}).toReal)
      (Measure.dirac ())
    exact integrable_const _
  · change ∫ _ : Unit,
      ((alg.transcriptPMF N).toOuterMeasure {I | diamondDist N (alg.estimate I) ≤ ε}).toReal
      ∂Measure.dirac () ≥ 2 / 3
    rw [MeasureTheory.integral_dirac]
    exact h N

/-- A randomized non-adaptive **ancilla-free** algorithm is one whose ancilla dimension at
every step and every seed is `1` (`main.tex:217, 256`). -/
@[expose] def RandomizedNonAdaptiveAncillaAlg.IsAncillaFree {din dout : ℕ}
    (alg : RandomizedNonAdaptiveAncillaAlg din dout) : Prop :=
  ∀ ω t, ((alg.strategy ω).step t).ancillaDim = 1

end Papers.arxiv_2301_12925
