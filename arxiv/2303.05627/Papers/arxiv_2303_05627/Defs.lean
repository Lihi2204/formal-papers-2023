module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheikh Tidiane Seck, Salha Mamane, "Strong
   uniform convergence rates of the linear wavelet estimator of a multivariate copula density",
   arXiv:2303.05627, https://arxiv.org/abs/2303.05627. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Core Definitions and Wavelet Projection Kernels for Multivariate Copula Estimation

This module provides the foundational definitions and properties for unit cubes, dyadically scaled
father wavelets, `ℤ`-sum and finite-sum wavelet projection kernels, kernel support and continuity/
measurability bounds, and Fubini product factorizations of squared kernel integrals.

All declarations are constructed in Lean 4 under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set

namespace Papers.arxiv_2303_05627

/-! ### 1. Unit Cube and Wavelet Scaling -/

/-- The open unit `d`-cube `(0, 1)ᵈ ⊆ ℝᵈ`. -/
def unitOpenCube (d : ℕ) : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1

/-- Definitional unfolding of `unitOpenCube`. -/
theorem unitOpenCube_def (d : ℕ) :
    unitOpenCube d = Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1 := (rfl)

/-- Membership characterization for `unitOpenCube d`. -/
@[simp] theorem mem_unitOpenCube {d : ℕ} {u : Fin d → ℝ} :
    u ∈ unitOpenCube d ↔ ∀ m : Fin d, 0 < u m ∧ u m < 1 := by simp [unitOpenCube_def]

/-- The open unit `d`-cube is Borel measurable. -/
theorem measurableSet_unitOpenCube (d : ℕ) : MeasurableSet (unitOpenCube d) :=
  unitOpenCube_def d ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

/-- The open unit `d`-cube has `d`-dimensional Lebesgue measure `1`. -/
theorem volume_unitOpenCube (d : ℕ) : volume (unitOpenCube d) = 1 := by
  rw [unitOpenCube_def, volume_pi_pi]; simp

/-- The closed unit `d`-cube `[0, 1]ᵈ ⊆ ℝᵈ`. -/
def unitClosedCube (d : ℕ) : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `unitClosedCube`. -/
theorem unitClosedCube_def (d : ℕ) :
    unitClosedCube d = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := (rfl)

/-- Membership characterization for `unitClosedCube d`. -/
@[simp] theorem mem_unitClosedCube {d : ℕ} {u : Fin d → ℝ} :
    u ∈ unitClosedCube d ↔ ∀ m : Fin d, 0 ≤ u m ∧ u m ≤ 1 := by
  simp [unitClosedCube_def, Pi.le_def, forall_and]

/-- The closed unit `d`-cube is Borel measurable. -/
theorem measurableSet_unitClosedCube (d : ℕ) : MeasurableSet (unitClosedCube d) :=
  unitClosedCube_def d ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- The closed unit `d`-cube is compact. -/
theorem isCompact_unitClosedCube (d : ℕ) : IsCompact (unitClosedCube d) :=
  unitClosedCube_def d ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- The open unit `d`-cube is contained in the closed unit `d`-cube. -/
theorem unitOpenCube_subset_unitClosedCube (d : ℕ) : unitOpenCube d ⊆ unitClosedCube d :=
  fun _ hu ↦ mem_unitClosedCube.mpr fun m ↦
    ⟨(mem_unitOpenCube.mp hu m).1.le, (mem_unitOpenCube.mp hu m).2.le⟩

/-- The compact interior cube `[δ, 1 - δ]ᵈ ⊆ ℝᵈ`. -/
def interiorCube (d : ℕ) (δ : ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc δ (1 - δ)

/-- Definitional unfolding of `interiorCube`. -/
theorem interiorCube_def (d : ℕ) (δ : ℝ) :
    interiorCube d δ = Set.pi Set.univ fun _ ↦ Set.Icc δ (1 - δ) := (rfl)

/-- Membership characterization for `interiorCube d δ`. -/
@[simp] theorem mem_interiorCube {d : ℕ} {δ : ℝ} {u : Fin d → ℝ} :
    u ∈ interiorCube d δ ↔ ∀ m : Fin d, δ ≤ u m ∧ u m ≤ 1 - δ := by
  simp [interiorCube_def, Pi.le_def, forall_and]

/-- Every interior cube `interiorCube d δ` is Borel measurable. -/
theorem measurableSet_interiorCube (d : ℕ) (δ : ℝ) : MeasurableSet (interiorCube d δ) :=
  interiorCube_def d δ ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Every interior cube `interiorCube d δ` is compact. -/
theorem isCompact_interiorCube (d : ℕ) (δ : ℝ) : IsCompact (interiorCube d δ) :=
  interiorCube_def d δ ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- For `0 < δ`, the interior cube `[δ, 1 - δ]ᵈ` lies inside `(0, 1)ᵈ`. -/
theorem interiorCube_subset_unitOpenCube {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    interiorCube d δ ⊆ unitOpenCube d := fun _ hu ↦ mem_unitOpenCube.mpr fun m ↦
  ⟨hδ.trans_le (mem_interiorCube.mp hu m).1,
    (mem_interiorCube.mp hu m).2.trans_lt (sub_lt_self 1 hδ)⟩

/-- For `δ ≤ 1 / 2`, the interior cube `[δ, 1 - δ]ᵈ` is nonempty. -/
theorem interiorCube_nonempty {d : ℕ} {δ : ℝ} (hδ : δ ≤ 1 / 2) : (interiorCube d δ).Nonempty :=
  ⟨fun _ ↦ (1 / 2 : ℝ), mem_interiorCube.mpr fun _ ↦ ⟨hδ, by linarith⟩⟩

/-- Dyadically scaled and translated 1D father wavelet `φ_{j,l}(u) = 2^{j/2} φ(2^j u - l)`. -/
def phiScaled (φ : ℝ → ℝ) (j : ℕ) (l : ℤ) (u : ℝ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ j) * φ ((2 : ℝ) ^ j * u - (l : ℝ))

/-- Definitional unfolding of `phiScaled`. -/
theorem phiScaled_def (φ : ℝ → ℝ) (j : ℕ) (l : ℤ) :
    phiScaled φ j l = fun u ↦ Real.sqrt ((2 : ℝ) ^ j) * φ ((2 : ℝ) ^ j * u - (l : ℝ)) := (rfl)

/-- Pointwise evaluation of `phiScaled`. -/
@[simp] theorem phiScaled_apply (φ : ℝ → ℝ) (j : ℕ) (l : ℤ) (u : ℝ) :
    phiScaled φ j l u = Real.sqrt ((2 : ℝ) ^ j) * φ ((2 : ℝ) ^ j * u - (l : ℝ)) := (rfl)

/-- Tensor-product dyadic scaling function `φ_{j,k}(u) = ∏_{m=1}^d φ_{j,k_m}(u_m)`. -/
def phiTensorScaled (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) (k : Fin d → ℤ) (u : Fin d → ℝ) : ℝ :=
  ∏ m : Fin d, phiScaled φ j (k m) (u m)

/-- Definitional unfolding of `phiTensorScaled`. -/
theorem phiTensorScaled_def (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) (k : Fin d → ℤ) :
    phiTensorScaled d φ j k = fun u ↦ ∏ m : Fin d, phiScaled φ j (k m) (u m) := (rfl)

/-- Product form of `phiTensorScaled` in terms of `phiScaled`. -/
theorem phiTensorScaled_eq_prod (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) (k : Fin d → ℤ) (u : Fin d → ℝ) :
    phiTensorScaled d φ j k u = ∏ m : Fin d, phiScaled φ j (k m) (u m) := (rfl)

/-- Expanded pointwise evaluation of `phiTensorScaled`. -/
@[simp] theorem phiTensorScaled_apply (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) (k : Fin d → ℤ)
    (u : Fin d → ℝ) : phiTensorScaled d φ j k u =
      ∏ m : Fin d, Real.sqrt ((2 : ℝ) ^ j) * φ ((2 : ℝ) ^ j * u m - (k m : ℝ)) := by
  simp [phiTensorScaled_eq_prod]

/-! ### 2. Wavelet Projection Kernels -/

/-- Translation-invariant 1D wavelet projection kernel `∑_{l ∈ ℤ} φ(x - l) φ(y - l)`. -/
def waveletKernelZ (φ : ℝ → ℝ) (x y : ℝ) : ℝ := ∑' l : ℤ, φ (x - (l : ℝ)) * φ (y - (l : ℝ))

/-- Definitional unfolding of `waveletKernelZ`. -/
theorem waveletKernelZ_def (φ : ℝ → ℝ) :
    waveletKernelZ φ = fun x y ↦ ∑' l : ℤ, φ (x - (l : ℝ)) * φ (y - (l : ℝ)) := (rfl)

/-- Pointwise evaluation of `waveletKernelZ`. -/
theorem waveletKernelZ_apply (φ : ℝ → ℝ) (x y : ℝ) :
    waveletKernelZ φ x y = ∑' l : ℤ, φ (x - (l : ℝ)) * φ (y - (l : ℝ)) := (rfl)

/-- Truncated finite-sum 1D wavelet kernel `∑_{l=1}^{2^j} φ(x - l) φ(y - l)`. -/
def waveletKernelFin (φ : ℝ → ℝ) (j : ℕ) (x y : ℝ) : ℝ :=
  ∑ l ∈ Finset.Icc (1 : ℤ) ((2 : ℤ) ^ j), φ (x - (l : ℝ)) * φ (y - (l : ℝ))

/-- Definitional unfolding of `waveletKernelFin`. -/
theorem waveletKernelFin_def (φ : ℝ → ℝ) (j : ℕ) : waveletKernelFin φ j = fun x y ↦
    ∑ l ∈ Finset.Icc (1 : ℤ) ((2 : ℤ) ^ j), φ (x - (l : ℝ)) * φ (y - (l : ℝ)) := (rfl)

/-- Pointwise evaluation of `waveletKernelFin`. -/
theorem waveletKernelFin_apply (φ : ℝ → ℝ) (j : ℕ) (x y : ℝ) : waveletKernelFin φ j x y =
    ∑ l ∈ Finset.Icc (1 : ℤ) ((2 : ℤ) ^ j), φ (x - (l : ℝ)) * φ (y - (l : ℝ)) := (rfl)

/-- Rescaled 1D `ℤ`-sum wavelet projection kernel `2^j K(2^j x, 2^j y)`. -/
def waveletKernelZRescaled (φ : ℝ → ℝ) (j : ℕ) (x y : ℝ) : ℝ :=
  (2 : ℝ) ^ j * waveletKernelZ φ ((2 : ℝ) ^ j * x) ((2 : ℝ) ^ j * y)

/-- Definitional unfolding of `waveletKernelZRescaled`. -/
theorem waveletKernelZRescaled_def (φ : ℝ → ℝ) (j : ℕ) : waveletKernelZRescaled φ j = fun x y ↦
    (2 : ℝ) ^ j * waveletKernelZ φ ((2 : ℝ) ^ j * x) ((2 : ℝ) ^ j * y) := (rfl)

/-- Pointwise evaluation of `waveletKernelZRescaled`. -/
theorem waveletKernelZRescaled_apply (φ : ℝ → ℝ) (j : ℕ) (x y : ℝ) :
    waveletKernelZRescaled φ j x y =
      (2 : ℝ) ^ j * waveletKernelZ φ ((2 : ℝ) ^ j * x) ((2 : ℝ) ^ j * y) := (rfl)

/-- Rescaled 1D finite-sum wavelet projection kernel `2^j K_j(2^j x, 2^j y)`. -/
def waveletKernelFinRescaled (φ : ℝ → ℝ) (j : ℕ) (x y : ℝ) : ℝ :=
  (2 : ℝ) ^ j * waveletKernelFin φ j ((2 : ℝ) ^ j * x) ((2 : ℝ) ^ j * y)

/-- Definitional unfolding of `waveletKernelFinRescaled`. -/
theorem waveletKernelFinRescaled_def (φ : ℝ → ℝ) (j : ℕ) : waveletKernelFinRescaled φ j =
    fun x y ↦ (2 : ℝ) ^ j * waveletKernelFin φ j ((2 : ℝ) ^ j * x) ((2 : ℝ) ^ j * y) := (rfl)

/-- Pointwise evaluation of `waveletKernelFinRescaled`. -/
theorem waveletKernelFinRescaled_apply (φ : ℝ → ℝ) (j : ℕ) (x y : ℝ) :
    waveletKernelFinRescaled φ j x y =
      (2 : ℝ) ^ j * waveletKernelFin φ j ((2 : ℝ) ^ j * x) ((2 : ℝ) ^ j * y) := (rfl)

/-- Multivariate `d`-dimensional tensor kernel using the `ℤ`-sum kernel. -/
def tensorKernelZ (d : ℕ) (φ : ℝ → ℝ) (x y : Fin d → ℝ) : ℝ :=
  ∏ m : Fin d, waveletKernelZ φ (x m) (y m)

/-- Definitional unfolding of `tensorKernelZ`. -/
theorem tensorKernelZ_def (d : ℕ) (φ : ℝ → ℝ) :
    tensorKernelZ d φ = fun x y ↦ ∏ m : Fin d, waveletKernelZ φ (x m) (y m) := (rfl)

/-- Pointwise evaluation of `tensorKernelZ`. -/
theorem tensorKernelZ_apply (d : ℕ) (φ : ℝ → ℝ) (x y : Fin d → ℝ) :
    tensorKernelZ d φ x y = ∏ m : Fin d, waveletKernelZ φ (x m) (y m) := (rfl)

/-- Rescaled multivariate `d`-dimensional tensor kernel using `waveletKernelZRescaled`. -/
def tensorKernelZRescaled (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) (x y : Fin d → ℝ) : ℝ :=
  ∏ m : Fin d, waveletKernelZRescaled φ j (x m) (y m)

/-- Definitional unfolding of `tensorKernelZRescaled`. -/
theorem tensorKernelZRescaled_def (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) : tensorKernelZRescaled d φ j =
    fun x y ↦ ∏ m : Fin d, waveletKernelZRescaled φ j (x m) (y m) := (rfl)

/-- Pointwise evaluation of `tensorKernelZRescaled`. -/
theorem tensorKernelZRescaled_apply (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) (x y : Fin d → ℝ) :
    tensorKernelZRescaled d φ j x y = ∏ m : Fin d, waveletKernelZRescaled φ j (x m) (y m) := (rfl)

/-- Factorization `K_j(x, y) = 2^{d j} K(2^j x, 2^j y)` for `tensorKernelZRescaled`. -/
theorem tensorKernelZRescaled_eq (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) (x y : Fin d → ℝ) :
    tensorKernelZRescaled d φ j x y = (2 : ℝ) ^ (d * j) *
      tensorKernelZ d φ (fun m ↦ (2 : ℝ) ^ j * x m) (fun m ↦ (2 : ℝ) ^ j * y m) := by
  rw [tensorKernelZRescaled_apply, tensorKernelZ_apply]; simp_rw [waveletKernelZRescaled_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    mul_comm j d]

/-- Multivariate `d`-dimensional tensor kernel using the truncated finite-sum kernel. -/
def tensorKernelFin (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) (x y : Fin d → ℝ) : ℝ :=
  ∏ m : Fin d, waveletKernelFin φ j (x m) (y m)

/-- Definitional unfolding of `tensorKernelFin`. -/
theorem tensorKernelFin_def (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) :
    tensorKernelFin d φ j = fun x y ↦ ∏ m : Fin d, waveletKernelFin φ j (x m) (y m) := (rfl)

/-- Pointwise evaluation of `tensorKernelFin`. -/
theorem tensorKernelFin_apply (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) (x y : Fin d → ℝ) :
    tensorKernelFin d φ j x y = ∏ m : Fin d, waveletKernelFin φ j (x m) (y m) := (rfl)

/-- Rescaled multivariate `d`-dimensional tensor kernel using `waveletKernelFinRescaled`. -/
def tensorKernelFinRescaled (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) (x y : Fin d → ℝ) : ℝ :=
  ∏ m : Fin d, waveletKernelFinRescaled φ j (x m) (y m)

/-- Definitional unfolding of `tensorKernelFinRescaled`. -/
theorem tensorKernelFinRescaled_def (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) : tensorKernelFinRescaled d φ j =
    fun x y ↦ ∏ m : Fin d, waveletKernelFinRescaled φ j (x m) (y m) := (rfl)

/-- Pointwise evaluation of `tensorKernelFinRescaled`. -/
theorem tensorKernelFinRescaled_apply (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) (x y : Fin d → ℝ) :
    tensorKernelFinRescaled d φ j x y =
      ∏ m : Fin d, waveletKernelFinRescaled φ j (x m) (y m) := (rfl)

/-- Factorization `K_{j}(x, y) = 2^{d j} K(2^j x, 2^j y)` for `tensorKernelFinRescaled`. -/
theorem tensorKernelFinRescaled_eq (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) (x y : Fin d → ℝ) :
    tensorKernelFinRescaled d φ j x y = (2 : ℝ) ^ (d * j) *
      tensorKernelFin d φ j (fun m ↦ (2 : ℝ) ^ j * x m) (fun m ↦ (2 : ℝ) ^ j * y m) := by
  rw [tensorKernelFinRescaled_apply, tensorKernelFin_apply]
  simp_rw [waveletKernelFinRescaled_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    mul_comm j d]

/-- The `L²(ℝᵈ)` squared norm of `x ↦ tensorKernelZ d φ x (2^j u)`. -/
def kernelSqIntegral (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) (u : Fin d → ℝ) : ℝ :=
  ∫ x : Fin d → ℝ, (tensorKernelZ d φ x (fun m ↦ (2 : ℝ) ^ j * u m)) ^ 2

/-- Definitional unfolding of `kernelSqIntegral`. -/
theorem kernelSqIntegral_def (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) : kernelSqIntegral d φ j = fun u ↦
    ∫ x : Fin d → ℝ, (tensorKernelZ d φ x (fun m ↦ (2 : ℝ) ^ j * u m)) ^ 2 := (rfl)

/-- Pointwise evaluation of `kernelSqIntegral`. -/
theorem kernelSqIntegral_apply (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) (u : Fin d → ℝ) :
    kernelSqIntegral d φ j u =
      ∫ x : Fin d → ℝ, (tensorKernelZ d φ x (fun m ↦ (2 : ℝ) ^ j * u m)) ^ 2 := (rfl)

/-- The `L²(ℝᵈ)` squared norm of `x ↦ tensorKernelFin d φ j x (2^j u)`. -/
def kernelFinSqIntegral (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) (u : Fin d → ℝ) : ℝ :=
  ∫ x : Fin d → ℝ, (tensorKernelFin d φ j x (fun m ↦ (2 : ℝ) ^ j * u m)) ^ 2

/-- Definitional unfolding of `kernelFinSqIntegral`. -/
theorem kernelFinSqIntegral_def (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) : kernelFinSqIntegral d φ j =
    fun u ↦ ∫ x : Fin d → ℝ, (tensorKernelFin d φ j x (fun m ↦ (2 : ℝ) ^ j * u m)) ^ 2 := (rfl)

/-- Pointwise evaluation of `kernelFinSqIntegral`. -/
theorem kernelFinSqIntegral_apply (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) (u : Fin d → ℝ) :
    kernelFinSqIntegral d φ j u =
      ∫ x : Fin d → ℝ, (tensorKernelFin d φ j x (fun m ↦ (2 : ℝ) ^ j * u m)) ^ 2 := (rfl)

/-- Support index containment: if `φ (y - l) ≠ 0` and `φ` vanishes outside `[0, B]`, then
`l ∈ Finset.Icc (⌈y⌉ - B) ⌊y⌋`. -/
theorem mem_Icc_of_phi_sub_ne_zero {φ : ℝ → ℝ} {B : ℕ}
    (hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) {y : ℝ} {l : ℤ}
    (hl : φ (y - (l : ℝ)) ≠ 0) : l ∈ Finset.Icc (⌈y⌉ - (B : ℤ)) ⌊y⌋ := by
  have hy : y - (l : ℝ) ∈ Set.Icc (0 : ℝ) (B : ℝ) := by by_contra h; exact hl (hsupp _ h)
  rw [Finset.mem_Icc]
  exact ⟨by linarith [Int.ceil_le.mpr (show y ≤ ((l + (B : ℤ) : ℤ) : ℝ) by
    push_cast; linarith [hy.2])], Int.le_floor.mpr (by linarith [hy.1])⟩

/-- Vanishing of `φ (y - l)` outside `Finset.Icc (⌈y⌉ - B) ⌊y⌋` when `φ` vanishes outside
`[0, B]`. -/
theorem phi_sub_eq_zero_of_notMem_Icc {φ : ℝ → ℝ} {B : ℕ}
    (hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) {y : ℝ} {l : ℤ}
    (hl : l ∉ Finset.Icc (⌈y⌉ - (B : ℤ)) ⌊y⌋) : φ (y - (l : ℝ)) = 0 := by
  by_contra hne; exact hl (mem_Icc_of_phi_sub_ne_zero hsupp hne)

/-- Symmetry of the translation-invariant kernel `waveletKernelZ`. -/
theorem waveletKernelZ_symm (φ : ℝ → ℝ) (x y : ℝ) :
    waveletKernelZ φ x y = waveletKernelZ φ y x := by
  rw [waveletKernelZ_apply, waveletKernelZ_apply]; exact tsum_congr fun l ↦ mul_comm _ _

/-- Integer-shift invariance `K(x + m, y + m) = K(x, y)` for `m : ℤ`. -/
theorem waveletKernelZ_shift_int (φ : ℝ → ℝ) (x y : ℝ) (m : ℤ) :
    waveletKernelZ φ (x + (m : ℝ)) (y + (m : ℝ)) = waveletKernelZ φ x y := by
  rw [waveletKernelZ_apply, waveletKernelZ_apply,
    ← (Equiv.subRight m).tsum_eq (fun l : ℤ ↦ φ (x - (l : ℝ)) * φ (y - (l : ℝ)))]
  exact tsum_congr fun l ↦ by simp only [Equiv.subRight_apply, Int.cast_sub]; ring_nf

/-- When `φ` vanishes outside `[0, B]`, `l ↦ φ(x - l) φ(y - l)` is summable over `ℤ`. -/
theorem summable_waveletKernelZ {φ : ℝ → ℝ} {B : ℕ}
    (hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) (x y : ℝ) :
    Summable (fun l : ℤ ↦ φ (x - (l : ℝ)) * φ (y - (l : ℝ))) :=
  summable_of_ne_finset_zero (s := Finset.Icc (⌈y⌉ - (B : ℤ)) ⌊y⌋) fun l hl ↦ by
    simp [phi_sub_eq_zero_of_notMem_Icc hsupp hl]

/-- Finite-sum reduction of `waveletKernelZ φ x y` over `Finset.Icc (⌈y⌉ - B) ⌊y⌋`. -/
theorem waveletKernelZ_eq_sum_Icc {φ : ℝ → ℝ} {B : ℕ}
    (hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) (x y : ℝ) : waveletKernelZ φ x y =
    ∑ l ∈ Finset.Icc (⌈y⌉ - (B : ℤ)) ⌊y⌋, φ (x - (l : ℝ)) * φ (y - (l : ℝ)) :=
  (waveletKernelZ_apply φ x y).symm ▸
    tsum_eq_sum fun l hl ↦ by simp [phi_sub_eq_zero_of_notMem_Icc hsupp hl]

/-- Symmetric finite-sum reduction of `waveletKernelZ φ x y` over `Finset.Icc (⌈x⌉ - B) ⌊x⌋`. -/
theorem waveletKernelZ_eq_sum_Icc_fst {φ : ℝ → ℝ} {B : ℕ}
    (hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) (x y : ℝ) : waveletKernelZ φ x y =
    ∑ l ∈ Finset.Icc (⌈x⌉ - (B : ℤ)) ⌊x⌋, φ (x - (l : ℝ)) * φ (y - (l : ℝ)) := by
  rw [waveletKernelZ_symm, waveletKernelZ_eq_sum_Icc hsupp]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- When `φ` vanishes outside `[0, B]`, `waveletKernelZ φ x y = 0` whenever `|x - y| > B`. -/
theorem waveletKernelZ_eq_zero_of_abs_sub_gt {φ : ℝ → ℝ} {B : ℕ}
    (hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) {x y : ℝ} (hxy : (B : ℝ) < |x - y|) :
    waveletKernelZ φ x y = 0 := by
  rw [waveletKernelZ_apply, tsum_eq_sum (s := (∅ : Finset ℤ)) fun l _ ↦ ?_]; · simp
  by_contra hl; have hm := mul_ne_zero_iff.mp hl
  have hx : x - (l : ℝ) ∈ Set.Icc (0 : ℝ) (B : ℝ) := by by_contra h; exact hm.1 (hsupp _ h)
  have hy : y - (l : ℝ) ∈ Set.Icc (0 : ℝ) (B : ℝ) := by by_contra h; exact hm.2 (hsupp _ h)
  exact hxy.not_ge (abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩)

/-- Joint continuity of `(x, y) ↦ waveletKernelZ φ x y` for continuous compactly supported `φ`. -/
theorem continuous_waveletKernelZ {φ : ℝ → ℝ} {B : ℕ} (hφ : Continuous φ)
    (hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) :
    Continuous (fun p : ℝ × ℝ ↦ waveletKernelZ φ p.1 p.2) := by
  rw [continuous_iff_continuousAt]; intro p₀
  let L : Finset ℤ := Finset.Icc (⌈p₀.2 - 1⌉ - (B : ℤ)) ⌊p₀.2 + 1⌋
  have hcont : Continuous (fun p : ℝ × ℝ ↦ ∑ l ∈ L, φ (p.1 - (l : ℝ)) * φ (p.2 - (l : ℝ))) :=
    continuous_finsetSum L fun l _ ↦ (hφ.comp (continuous_fst.sub continuous_const)).mul
      (hφ.comp (continuous_snd.sub continuous_const))
  refine hcont.continuousAt.congr ?_
  filter_upwards [(isOpen_univ.prod (isOpen_Ioo (a := p₀.2 - 1) (b := p₀.2 + 1))).mem_nhds
      ⟨trivial, by linarith, by linarith⟩] with p hp
  rw [waveletKernelZ_apply]; symm; refine tsum_eq_sum fun l hl ↦ ?_
  have h0 : φ (p.2 - (l : ℝ)) = 0 := by
    by_contra hne
    have hm : p.2 - (l : ℝ) ∈ Set.Icc (0 : ℝ) (B : ℝ) := by by_contra h; exact hne (hsupp _ h)
    apply hl; rw [Finset.mem_Icc]
    have h1 : p₀.2 - 1 ≤ ((l + (B : ℤ) : ℤ) : ℝ) := by push_cast; linarith [hp.2.1, hm.2]
    exact ⟨by linarith [Int.ceil_le.mpr h1], Int.le_floor.mpr (by linarith [hp.2.2, hm.1])⟩
  simp [h0]

/-- Continuity of `x ↦ waveletKernelZ φ x y` for fixed `y`. -/
theorem continuous_waveletKernelZ_fst {φ : ℝ → ℝ} {B : ℕ} (hφ : Continuous φ)
    (hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) (y : ℝ) :
    Continuous (fun x ↦ waveletKernelZ φ x y) :=
  (continuous_waveletKernelZ hφ hsupp).comp (continuous_id.prodMk continuous_const)

/-- Continuity of `y ↦ waveletKernelZ φ x y` for fixed `x`. -/
theorem continuous_waveletKernelZ_snd {φ : ℝ → ℝ} {B : ℕ} (hφ : Continuous φ)
    (hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) (x : ℝ) :
    Continuous (fun y ↦ waveletKernelZ φ x y) :=
  (continuous_waveletKernelZ hφ hsupp).comp (continuous_const.prodMk continuous_id)

/-- Joint measurability of `(x, y) ↦ waveletKernelZ φ x y`. -/
theorem measurable_waveletKernelZ {φ : ℝ → ℝ} {B : ℕ} (hφ : Measurable φ)
    (hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) :
    Measurable (fun p : ℝ × ℝ ↦ waveletKernelZ φ p.1 p.2) := by
  let S (N : ℕ) (p : ℝ × ℝ) : ℝ :=
    ∑ l ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), φ (p.1 - (l : ℝ)) * φ (p.2 - (l : ℝ))
  refine measurable_of_tendsto_metrizable (f := S) (fun N ↦ Finset.measurable_sum _ fun _ _ ↦
    (hφ.comp (measurable_fst.sub measurable_const)).mul
      (hφ.comp (measurable_snd.sub measurable_const))) (tendsto_pi_nhds.mpr fun p ↦ ?_)
  obtain ⟨N, hN⟩ :
      ∃ N : ℕ, Finset.Icc (⌈p.2⌉ - (B : ℤ)) ⌊p.2⌋ ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
    ⟨max (⌈p.2⌉ - (B : ℤ)).natAbs ⌊p.2⌋.natAbs, fun l hl ↦ by
      rw [Finset.mem_Icc] at hl ⊢; omega⟩
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
  rw [waveletKernelZ_eq_sum_Icc hsupp]
  exact Finset.sum_subset (hN.trans (Finset.Icc_subset_Icc (by omega) (by omega)))
    fun l _ hl ↦ by simp [phi_sub_eq_zero_of_notMem_Icc hsupp hl]

/-- Measurability of `x ↦ waveletKernelZ φ x y`. -/
theorem measurable_waveletKernelZ_fst {φ : ℝ → ℝ} {B : ℕ} (hφ : Measurable φ)
    (hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) (y : ℝ) :
    Measurable (fun x ↦ waveletKernelZ φ x y) :=
  (measurable_waveletKernelZ hφ hsupp).comp (measurable_id.prodMk measurable_const)

/-- Measurability of `y ↦ waveletKernelZ φ x y`. -/
theorem measurable_waveletKernelZ_snd {φ : ℝ → ℝ} {B : ℕ} (hφ : Measurable φ)
    (hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) (x : ℝ) :
    Measurable (fun y ↦ waveletKernelZ φ x y) :=
  (measurable_waveletKernelZ hφ hsupp).comp (measurable_const.prodMk measurable_id)

/-- Upper bound `(B : ℝ) + 1` on the cardinality of `Finset.Icc (⌈x⌉ - B) ⌊x⌋`. -/
theorem card_Icc_ceil_sub_floor_le (B : ℕ) (x : ℝ) :
    ((Finset.Icc (⌈x⌉ - (B : ℤ)) ⌊x⌋).card : ℝ) ≤ (B : ℝ) + 1 := by
  have hle : ⌊x⌋ ≤ ⌈x⌉ := Int.floor_le_ceil x
  rw [Int.card_Icc]; exact_mod_cast (show (⌊x⌋ + 1 - (⌈x⌉ - (B : ℤ))).toNat ≤ B + 1 by omega)

/-- Summability of `l ↦ |φ(x - l)|` when `φ` vanishes outside `[0, B]`. -/
theorem summable_abs_phi_sub {φ : ℝ → ℝ} {B : ℕ}
    (hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) (x : ℝ) :
    Summable (fun l : ℤ ↦ |φ (x - (l : ℝ))|) :=
  summable_of_ne_finset_zero (s := Finset.Icc (⌈x⌉ - (B : ℤ)) ⌊x⌋) fun l hl ↦ by
    simp [phi_sub_eq_zero_of_notMem_Icc hsupp hl]

/-- Uniform bound on `θ_φ(x) = ∑_{l ∈ ℤ} |φ(x - l)|` for compactly supported bounded `φ`. -/
theorem thetaPhi_bdd {φ : ℝ → ℝ} {B : ℕ} {M₀ : ℝ}
    (hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (B : ℝ), φ x = 0) (hM₀ : ∀ x, |φ x| ≤ M₀) (x : ℝ) :
    (∑' l : ℤ, |φ (x - (l : ℝ))|) ≤ ((B : ℝ) + 2) * M₀ := by
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (φ 0)).trans (hM₀ 0)
  rw [tsum_eq_sum (s := Finset.Icc (⌈x⌉ - (B : ℤ)) ⌊x⌋) fun l hl ↦ by
    simp [phi_sub_eq_zero_of_notMem_Icc hsupp hl]]
  calc ∑ l ∈ Finset.Icc (⌈x⌉ - (B : ℤ)) ⌊x⌋, |φ (x - (l : ℝ))|
      ≤ ∑ _l ∈ Finset.Icc (⌈x⌉ - (B : ℤ)) ⌊x⌋, M₀ := Finset.sum_le_sum fun l _ ↦ hM₀ _
    _ ≤ ((B : ℝ) + 1) * M₀ := by
        simpa using mul_le_mul_of_nonneg_right (card_Icc_ceil_sub_floor_le B x) hM₀_nn
    _ ≤ ((B : ℝ) + 2) * M₀ := by nlinarith

/-- Product factorization of the `d`-dimensional squared kernel integral via Fubini's theorem. -/
theorem kernelSqIntegral_eq_prod (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) (u : Fin d → ℝ) :
    kernelSqIntegral d φ j u =
      ∏ m : Fin d, ∫ t : ℝ, (waveletKernelZ φ t ((2 : ℝ) ^ j * u m)) ^ 2 := by
  rw [kernelSqIntegral_apply]; simp_rw [tensorKernelZ_apply, ← Finset.prod_pow]
  exact MeasureTheory.integral_fin_nat_prod_volume_eq_prod
    (fun m t ↦ (waveletKernelZ φ t ((2 : ℝ) ^ j * u m)) ^ 2)

/-- Product factorization of the `d`-dimensional squared finite-sum kernel integral. -/
theorem kernelFinSqIntegral_eq_prod (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) (u : Fin d → ℝ) :
    kernelFinSqIntegral d φ j u =
      ∏ m : Fin d, ∫ t : ℝ, (waveletKernelFin φ j t ((2 : ℝ) ^ j * u m)) ^ 2 := by
  rw [kernelFinSqIntegral_apply]; simp_rw [tensorKernelFin_apply, ← Finset.prod_pow]
  exact MeasureTheory.integral_fin_nat_prod_volume_eq_prod
    (fun m t ↦ (waveletKernelFin φ j t ((2 : ℝ) ^ j * u m)) ^ 2)

end Papers.arxiv_2303_05627
