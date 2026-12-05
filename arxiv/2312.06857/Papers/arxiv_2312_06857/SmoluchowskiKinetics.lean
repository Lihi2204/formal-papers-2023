module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Lukashevich, Ivan Tyukin, Nikolay
   Brilliantov, "Knowledge-Informed Neuro-Integrators for Aggregation Kinetics",
   arXiv:2312.06857 (v1), https://arxiv.org/abs/2312.06857. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Infinite Discrete Smoluchowski Aggregation Kinetics and Mass Conservation

This module formalizes the discrete reaction-rate kernels and the spatially homogeneous
infinite-dimensional Smoluchowski coagulation equations studied in `arXiv:2312.06857v1`:

1. **Discrete reaction-rate kernels and initial/source profiles**: nonnegative symmetric kernels
   `IsDiscreteSymmetricKernel`, the two-exponent homogeneous kernel family
   `homogeneousDiscreteKernel μ ν`, the three benchmark kernels (`unitDiscreteKernel`,
   `productDiscreteKernel`, `sumSqrtDiscreteKernel`), and the Kronecker-delta profiles
   `monodisperseInit` and `monomerSource`.
2. **Infinite discrete Smoluchowski dynamics and mass conservation**: gain, loss, and net
   coagulation operators (`discreteGainOp`, `discreteLossOp`, `discreteSmoluchowskiOp`), total
   cluster mass `discreteTotalMass`, guarded infinite first-moment cancellation, conservation of
   total mass under dominated collision-mass summability, and linear mass growth `M(t) = t + 1`
   with a unit monomer source from monodisperse initial data.

## Main declarations

* `Papers.arxiv_2312_06857.IsDiscreteSymmetricKernel`
* `Papers.arxiv_2312_06857.homogeneousDiscreteKernel`,
  `Papers.arxiv_2312_06857.homogeneousDiscreteKernel_scale`
* `Papers.arxiv_2312_06857.unitDiscreteKernel`,
  `Papers.arxiv_2312_06857.productDiscreteKernel`,
  `Papers.arxiv_2312_06857.sumSqrtDiscreteKernel`
* `Papers.arxiv_2312_06857.monodisperseInit`, `Papers.arxiv_2312_06857.monomerSource`
* `Papers.arxiv_2312_06857.discreteGainOp`, `Papers.arxiv_2312_06857.discreteLossOp`,
  `Papers.arxiv_2312_06857.discreteSmoluchowskiOp`,
  `Papers.arxiv_2312_06857.discreteTotalMass`
* `Papers.arxiv_2312_06857.summable_mass_discreteSmoluchowskiOp`,
  `Papers.arxiv_2312_06857.tsum_mass_discreteSmoluchowskiOp_eq_zero`
* `Papers.arxiv_2312_06857.IsDiscreteSmoluchowskiSolOn`,
  `Papers.arxiv_2312_06857.IsDiscreteSourceSmoluchowskiSolOn`
* `Papers.arxiv_2312_06857.discreteTotalMass_eq_of_isDiscreteSmoluchowskiSolOn`,
  `Papers.arxiv_2312_06857.discreteTotalMass_eq_add_one_of_isDiscreteSourceSmoluchowskiSolOn`

## Source correspondence

From `main.tex` (`arXiv:2312.06857v1`):

* Section II.A, `\eqref{eq:Smol1}`: `discreteGainOp`, `discreteLossOp`, `discreteSmoluchowskiOp`,
  `IsDiscreteSmoluchowskiSolOn`.
* Section II.A, `\eqref{eq:Mass}`: `discreteTotalMass`, `tsum_mass_discreteSmoluchowskiOp_eq_zero`,
  `discreteTotalMass_eq_of_isDiscreteSmoluchowskiSolOn`.
* Section II.A, `\eqref{eq:Cijgen}`: `IsDiscreteSymmetricKernel`, `homogeneousDiscreteKernel`,
  `homogeneousDiscreteKernel_pos`, `homogeneousDiscreteKernel_scale`.
* Section II.B (`\eqref{problem:smol-bin}`, `M(t) = t + 1`), Section II.D (`\eqref{monodisp}`,
  `\eqref{Kij1}`), Section III.A–III.B, and Appendix D: `monodisperseInit`, `monomerSource`,
  `unitDiscreteKernel`, `productDiscreteKernel`, `sumSqrtDiscreteKernel`,
  `IsDiscreteSourceSmoluchowskiSolOn`,
  `discreteTotalMass_eq_add_one_of_isDiscreteSourceSmoluchowskiSolOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_06857

/-! ### Section 1: Discrete Reaction-Rate Kernels and Initial/Source Profiles -/

/-- A discrete coagulation kernel `K : ℕ → ℕ → ℝ` is nonnegative and symmetric on physical
cluster sizes `i, j ≥ 1`. -/
def IsDiscreteSymmetricKernel (K : ℕ → ℕ → ℝ) : Prop :=
  (∀ ⦃i j : ℕ⦄, 1 ≤ i → 1 ≤ j → 0 ≤ K i j) ∧
    (∀ ⦃i j : ℕ⦄, 1 ≤ i → 1 ≤ j → K i j = K j i)

theorem isDiscreteSymmetricKernel_def (K : ℕ → ℕ → ℝ) :
    IsDiscreteSymmetricKernel K =
      ((∀ ⦃i j : ℕ⦄, 1 ≤ i → 1 ≤ j → 0 ≤ K i j) ∧
        (∀ ⦃i j : ℕ⦄, 1 ≤ i → 1 ≤ j → K i j = K j i)) :=
  by rfl

@[simp, grind =]
theorem isDiscreteSymmetricKernel_iff {K : ℕ → ℕ → ℝ} :
    IsDiscreteSymmetricKernel K ↔
      (∀ ⦃i j : ℕ⦄, 1 ≤ i → 1 ≤ j → 0 ≤ K i j) ∧
        (∀ ⦃i j : ℕ⦄, 1 ≤ i → 1 ≤ j → K i j = K j i) :=
  Iff.rfl

/-- Nonnegativity of an `IsDiscreteSymmetricKernel` on positive cluster sizes. -/
theorem IsDiscreteSymmetricKernel.nonneg {K : ℕ → ℕ → ℝ} (hK : IsDiscreteSymmetricKernel K)
    ⦃i j : ℕ⦄ (hi : 1 ≤ i) (hj : 1 ≤ j) : 0 ≤ K i j :=
  hK.1 hi hj

/-- Symmetry of an `IsDiscreteSymmetricKernel` on positive cluster sizes. -/
theorem IsDiscreteSymmetricKernel.symm {K : ℕ → ℕ → ℝ} (hK : IsDiscreteSymmetricKernel K)
    ⦃i j : ℕ⦄ (hi : 1 ≤ i) (hj : 1 ≤ j) : K i j = K j i :=
  hK.2 hi hj

/-- Two-exponent homogeneous discrete coagulation kernel `K_{i,j} = i^ν j^μ + i^μ j^ν` for
`μ, ν ∈ ℝ`. -/
noncomputable def homogeneousDiscreteKernel (μ ν : ℝ) (i j : ℕ) : ℝ :=
  (i : ℝ) ^ ν * (j : ℝ) ^ μ + (i : ℝ) ^ μ * (j : ℝ) ^ ν

theorem homogeneousDiscreteKernel_def (μ ν : ℝ) (i j : ℕ) :
    homogeneousDiscreteKernel μ ν i j =
      (i : ℝ) ^ ν * (j : ℝ) ^ μ + (i : ℝ) ^ μ * (j : ℝ) ^ ν :=
  by rfl

/-- Symmetry of `homogeneousDiscreteKernel μ ν` in the cluster sizes `(i, j)`. -/
theorem homogeneousDiscreteKernel_symm (μ ν : ℝ) (i j : ℕ) :
    homogeneousDiscreteKernel μ ν i j = homogeneousDiscreteKernel μ ν j i := by
  simp only [homogeneousDiscreteKernel_def]
  ring

/-- Symmetry of `homogeneousDiscreteKernel μ ν` in the homogeneity exponents `(μ, ν)`. -/
theorem homogeneousDiscreteKernel_comm (μ ν : ℝ) (i j : ℕ) :
    homogeneousDiscreteKernel μ ν i j = homogeneousDiscreteKernel ν μ i j := by
  simp only [homogeneousDiscreteKernel_def]
  ring

/-- Strict positivity of `homogeneousDiscreteKernel μ ν i j` on physical cluster sizes
`i, j ≥ 1`. -/
theorem homogeneousDiscreteKernel_pos (μ ν : ℝ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    0 < homogeneousDiscreteKernel μ ν i j := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  rw [homogeneousDiscreteKernel_def]
  exact add_pos (mul_pos (Real.rpow_pos_of_pos hi_pos ν) (Real.rpow_pos_of_pos hj_pos μ))
    (mul_pos (Real.rpow_pos_of_pos hi_pos μ) (Real.rpow_pos_of_pos hj_pos ν))

/-- Every `homogeneousDiscreteKernel μ ν` is a nonnegative symmetric discrete kernel. -/
theorem isDiscreteSymmetricKernel_homogeneousDiscreteKernel (μ ν : ℝ) :
    IsDiscreteSymmetricKernel (homogeneousDiscreteKernel μ ν) :=
  ⟨fun _ _ hi hj ↦ (homogeneousDiscreteKernel_pos μ ν hi hj).le,
    fun i j _ _ ↦ homogeneousDiscreteKernel_symm μ ν i j⟩

/-- Degree-`(μ + ν)` scaling homogeneity of `homogeneousDiscreteKernel μ ν` for positive real scale
factors `0 < r` and cluster sizes `1 ≤ i`, `1 ≤ j`. -/
theorem homogeneousDiscreteKernel_scale (μ ν : ℝ) {r : ℝ} {i j : ℕ}
    (hr : 0 < r) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (r * (i : ℝ)) ^ ν * (r * (j : ℝ)) ^ μ + (r * (i : ℝ)) ^ μ * (r * (j : ℝ)) ^ ν =
      r ^ (μ + ν) * homogeneousDiscreteKernel μ ν i j := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hri : ∀ α : ℝ, (r * (i : ℝ)) ^ α = r ^ α * (i : ℝ) ^ α := fun α ↦ by
    rw [Real.rpow_def_of_pos (mul_pos hr hi_pos), Real.rpow_def_of_pos hr,
      Real.rpow_def_of_pos hi_pos, Real.log_mul hr.ne' hi_pos.ne', add_mul, Real.exp_add]
  have hrj : ∀ α : ℝ, (r * (j : ℝ)) ^ α = r ^ α * (j : ℝ) ^ α := fun α ↦ by
    rw [Real.rpow_def_of_pos (mul_pos hr hj_pos), Real.rpow_def_of_pos hr,
      Real.rpow_def_of_pos hj_pos, Real.log_mul hr.ne' hj_pos.ne', add_mul, Real.exp_add]
  rw [hri ν, hrj μ, hri μ, hrj ν, homogeneousDiscreteKernel_def]
  have hr_add : r ^ (μ + ν) = r ^ μ * r ^ ν := Real.rpow_add hr μ ν
  rw [hr_add]
  ring

/-- Constant unit coagulation kernel `K_{i,j} = 1`. -/
def unitDiscreteKernel : ℕ → ℕ → ℝ := fun _ _ ↦ 1

theorem unitDiscreteKernel_def : unitDiscreteKernel = fun _ _ ↦ 1 := by rfl

@[simp, grind =]
theorem unitDiscreteKernel_apply (i j : ℕ) : unitDiscreteKernel i j = 1 := by rfl

/-- The constant unit kernel `unitDiscreteKernel` is nonnegative and symmetric. -/
theorem isDiscreteSymmetricKernel_unitDiscreteKernel :
    IsDiscreteSymmetricKernel unitDiscreteKernel :=
  ⟨fun _ _ _ _ ↦ zero_le_one, fun _ _ _ _ ↦ rfl⟩

/-- Relation between `unitDiscreteKernel` and `homogeneousDiscreteKernel 0 0`. -/
theorem unitDiscreteKernel_eq_half_homogeneousDiscreteKernel (i j : ℕ) :
    unitDiscreteKernel i j = (1 / 2 : ℝ) * homogeneousDiscreteKernel 0 0 i j := by
  simp only [unitDiscreteKernel_apply, homogeneousDiscreteKernel_def, Real.rpow_zero]
  norm_num

/-- Product benchmark coagulation kernel `K_{i,j} = (i j)^{1/5}` (`(i j)^{0.2}`). -/
noncomputable def productDiscreteKernel (i j : ℕ) : ℝ :=
  ((i : ℝ) * (j : ℝ)) ^ (1 / 5 : ℝ)

theorem productDiscreteKernel_def (i j : ℕ) :
    productDiscreteKernel i j = ((i : ℝ) * (j : ℝ)) ^ (1 / 5 : ℝ) :=
  by rfl

@[simp, grind =]
theorem productDiscreteKernel_apply (i j : ℕ) :
    productDiscreteKernel i j = ((i : ℝ) * (j : ℝ)) ^ (1 / 5 : ℝ) :=
  by rfl

/-- Relation between `productDiscreteKernel` and `homogeneousDiscreteKernel (1 / 5) (1 / 5)`. -/
theorem productDiscreteKernel_eq_half_homogeneousDiscreteKernel (i j : ℕ) :
    productDiscreteKernel i j =
      (1 / 2 : ℝ) * homogeneousDiscreteKernel (1 / 5) (1 / 5) i j := by
  rw [productDiscreteKernel_apply, homogeneousDiscreteKernel_def,
    Real.mul_rpow (Nat.cast_nonneg i) (Nat.cast_nonneg j)]
  ring

/-- The product benchmark kernel `productDiscreteKernel` is nonnegative and symmetric. -/
theorem isDiscreteSymmetricKernel_productDiscreteKernel :
    IsDiscreteSymmetricKernel productDiscreteKernel := by
  refine ⟨fun i j _ _ ↦ ?_, fun i j _ _ ↦ ?_⟩
  · rw [productDiscreteKernel_apply]
    positivity
  · simp only [productDiscreteKernel_apply, mul_comm (i : ℝ) (j : ℝ)]

/-- Sum-like square-root benchmark coagulation kernel `K_{i,j} = i^{1/2} + j^{1/2}`. -/
noncomputable def sumSqrtDiscreteKernel (i j : ℕ) : ℝ :=
  (i : ℝ) ^ (1 / 2 : ℝ) + (j : ℝ) ^ (1 / 2 : ℝ)

theorem sumSqrtDiscreteKernel_def (i j : ℕ) :
    sumSqrtDiscreteKernel i j = (i : ℝ) ^ (1 / 2 : ℝ) + (j : ℝ) ^ (1 / 2 : ℝ) :=
  by rfl

@[simp, grind =]
theorem sumSqrtDiscreteKernel_apply (i j : ℕ) :
    sumSqrtDiscreteKernel i j = (i : ℝ) ^ (1 / 2 : ℝ) + (j : ℝ) ^ (1 / 2 : ℝ) :=
  by rfl

/-- Exact identification `sumSqrtDiscreteKernel i j = homogeneousDiscreteKernel 0 (1 / 2) i j`. -/
theorem sumSqrtDiscreteKernel_eq_homogeneousDiscreteKernel (i j : ℕ) :
    sumSqrtDiscreteKernel i j = homogeneousDiscreteKernel 0 (1 / 2) i j := by
  simp only [sumSqrtDiscreteKernel_apply, homogeneousDiscreteKernel_def, Real.rpow_zero]
  ring

/-- The sum-like square-root kernel `sumSqrtDiscreteKernel` is nonnegative and symmetric. -/
theorem isDiscreteSymmetricKernel_sumSqrtDiscreteKernel :
    IsDiscreteSymmetricKernel sumSqrtDiscreteKernel := by
  refine ⟨fun i j _ _ ↦ ?_, fun i j _ _ ↦ ?_⟩
  · rw [sumSqrtDiscreteKernel_apply]
    positivity
  · simp only [sumSqrtDiscreteKernel_apply, add_comm]

/-- Monodisperse initial cluster density `c_k(0) = δ_{k,1}`. -/
def monodisperseInit (k : ℕ) : ℝ :=
  if k = 1 then 1 else 0

theorem monodisperseInit_def (k : ℕ) : monodisperseInit k = if k = 1 then 1 else 0 := by rfl

@[simp, grind =]
theorem monodisperseInit_one : monodisperseInit 1 = 1 := by rfl

@[grind =]
theorem monodisperseInit_zero : monodisperseInit 0 = 0 := by rfl

@[simp, grind =]
theorem monodisperseInit_of_ne_one {k : ℕ} (hk : k ≠ 1) : monodisperseInit k = 0 :=
  ite_eq_right hk

/-- Nonnegativity of the monodisperse initial profile at every cluster size `k`. -/
theorem monodisperseInit_nonneg (k : ℕ) : 0 ≤ monodisperseInit k := by
  rw [monodisperseInit_def]
  split_ifs <;> norm_num

/-- Unit-intensity monomer source profile `δ_{k,1}`. -/
def monomerSource (k : ℕ) : ℝ :=
  if k = 1 then 1 else 0

theorem monomerSource_def (k : ℕ) : monomerSource k = if k = 1 then 1 else 0 := by rfl

@[simp, grind =]
theorem monomerSource_one : monomerSource 1 = 1 := by rfl

@[grind =]
theorem monomerSource_zero : monomerSource 0 = 0 := by rfl

@[simp, grind =]
theorem monomerSource_of_ne_one {k : ℕ} (hk : k ≠ 1) : monomerSource k = 0 :=
  ite_eq_right hk

/-- Nonnegativity of the monomer source profile at every cluster size `k`. -/
theorem monomerSource_nonneg (k : ℕ) : 0 ≤ monomerSource k := by
  rw [monomerSource_def]
  split_ifs <;> norm_num

/-! ### Section 2: Infinite Discrete Smoluchowski Equations and Mass Conservation -/

/-- Discrete coagulation gain operator
`(1 / 2) ∑_{i + j = k, i ≥ 1, j ≥ 1} K_{i,j} c_i c_j`. -/
noncomputable def discreteGainOp (K : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p ∈ (Finset.antidiagonal k).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2),
    K p.1 p.2 * c p.1 * c p.2

theorem discreteGainOp_def (K : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (k : ℕ) :
    discreteGainOp K c k =
      (1 / 2 : ℝ) * ∑ p ∈ (Finset.antidiagonal k).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2),
        K p.1 p.2 * c p.1 * c p.2 :=
  by rfl

@[simp, grind =]
theorem discreteGainOp_zero (K : ℕ → ℕ → ℝ) (c : ℕ → ℝ) : discreteGainOp K c 0 = 0 := by
  rw [discreteGainOp_def]
  have h_empty : (Finset.antidiagonal 0).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun ⟨i, j⟩ hp ↦ ?_
    have hij : i + j = 0 := Finset.mem_antidiagonal.mp hp
    omega
  rw [h_empty, Finset.sum_empty, mul_zero]

@[simp, grind =]
theorem discreteGainOp_one (K : ℕ → ℕ → ℝ) (c : ℕ → ℝ) : discreteGainOp K c 1 = 0 := by
  rw [discreteGainOp_def]
  have h_empty : (Finset.antidiagonal 1).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun ⟨i, j⟩ hp ↦ ?_
    have hij : i + j = 1 := Finset.mem_antidiagonal.mp hp
    omega
  rw [h_empty, Finset.sum_empty, mul_zero]

/-- Infinite discrete coagulation loss operator `c_k ∑'_{i ≥ 1} K_{i,k} c_i`. -/
noncomputable def discreteLossOp (K : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  c k * ∑' i : ℕ, if 1 ≤ i then K i k * c i else 0

theorem discreteLossOp_def (K : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (k : ℕ) :
    discreteLossOp K c k = c k * ∑' i : ℕ, if 1 ≤ i then K i k * c i else 0 :=
  by rfl

/-- Infinite discrete Smoluchowski right-hand side `discreteGainOp K c k - discreteLossOp K c k`. -/
noncomputable def discreteSmoluchowskiOp (K : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  discreteGainOp K c k - discreteLossOp K c k

theorem discreteSmoluchowskiOp_def (K : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (k : ℕ) :
    discreteSmoluchowskiOp K c k = discreteGainOp K c k - discreteLossOp K c k :=
  by rfl

/-- Total cluster mass `M = ∑'_{k ≥ 1} k c_k` of a discrete cluster density profile `c`. -/
noncomputable def discreteTotalMass (c : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, if 1 ≤ k then (k : ℝ) * c k else 0

theorem discreteTotalMass_def (c : ℕ → ℝ) :
    discreteTotalMass c = ∑' k : ℕ, if 1 ≤ k then (k : ℝ) * c k else 0 :=
  by rfl

private lemma mass_monodisperseInit_eq_ite (k : ℕ) :
    (if 1 ≤ k then (k : ℝ) * monodisperseInit k else 0) = if k = 1 then (1 : ℝ) else 0 := by
  by_cases hk : k = 1
  · subst hk
    simp
  · simp [hk]

/-- Total cluster mass of the monodisperse initial profile `monodisperseInit` is `1`. -/
@[simp]
theorem discreteTotalMass_monodisperseInit : discreteTotalMass monodisperseInit = 1 := by
  rw [discreteTotalMass_def]
  simp_rw [mass_monodisperseInit_eq_ite, tsum_ite_eq]

/-- Summability of the first-moment mass series for `monodisperseInit`. -/
theorem summable_mass_monodisperseInit :
    Summable fun k : ℕ ↦ if 1 ≤ k then (k : ℝ) * monodisperseInit k else 0 := by
  simp_rw [mass_monodisperseInit_eq_ite]
  exact (hasSum_ite_eq (1 : ℕ) (1 : ℝ)).summable

private def collisionMassTerm (K : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  if 1 ≤ p.1 ∧ 1 ≤ p.2 then ((p.1 + p.2 : ℕ) : ℝ) * (K p.1 p.2 * c p.1 * c p.2) else 0

private def collisionMassRight (K : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  if 1 ≤ p.1 ∧ 1 ≤ p.2 then (p.2 : ℝ) * (K p.1 p.2 * c p.1 * c p.2) else 0

private def collisionMassLeft (K : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  if 1 ≤ p.1 ∧ 1 ≤ p.2 then (p.1 : ℝ) * (K p.1 p.2 * c p.1 * c p.2) else 0

private lemma norm_collisionMassTerm (K : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (p : ℕ × ℕ) :
    ‖collisionMassTerm K c p‖ =
      if 1 ≤ p.1 ∧ 1 ≤ p.2 then ((p.1 + p.2 : ℕ) : ℝ) * |K p.1 p.2 * c p.1 * c p.2| else 0 := by
  dsimp only [collisionMassTerm]
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  · simp

private lemma norm_collisionMassRight_le (K : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (p : ℕ × ℕ) :
    ‖collisionMassRight K c p‖ ≤ ‖collisionMassTerm K c p‖ := by
  rw [norm_collisionMassTerm]
  dsimp only [collisionMassRight]
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    gcongr
    exact Nat.le_add_left p.2 p.1
  · simp

private lemma norm_collisionMassLeft_le (K : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (p : ℕ × ℕ) :
    ‖collisionMassLeft K c p‖ ≤ ‖collisionMassTerm K c p‖ := by
  rw [norm_collisionMassTerm]
  dsimp only [collisionMassLeft]
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    gcongr
    exact Nat.le_add_right p.1 p.2
  · simp

private lemma summable_antidiagonal_sum {M : ℕ × ℕ → ℝ} (hM : Summable M) :
    Summable fun k : ℕ ↦ ∑ p ∈ Finset.antidiagonal k, M p := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hsig : Summable (M ∘ e) := e.summable_iff.mpr hM
  refine hsig.sigma.congr fun k ↦ ?_
  rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
  rfl

private lemma tsum_antidiagonal_sum {M : ℕ × ℕ → ℝ} (hM : Summable M) :
    (∑' k : ℕ, ∑ p ∈ Finset.antidiagonal k, M p) = ∑' p : ℕ × ℕ, M p := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hsig : Summable (M ∘ e) := e.summable_iff.mpr hM
  have hcongr : ∀ k : ℕ,
      (∑ p ∈ Finset.antidiagonal k, M p) = ∑' x : Finset.antidiagonal k, (M ∘ e) ⟨k, x⟩ := by
    intro k
    rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
    rfl
  simp_rw [hcongr, ← hsig.tsum_sigma]
  exact e.tsum_eq M

private lemma gain_mass_term_eq_sum_antidiagonal (K : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (k : ℕ) :
    (if 1 ≤ k then (k : ℝ) * discreteGainOp K c k else 0) =
      (1 / 2 : ℝ) * ∑ p ∈ Finset.antidiagonal k, collisionMassTerm K c p := by
  by_cases hk : 1 ≤ k
  · rw [ite_eq_left hk, discreteGainOp_def, ← mul_left_comm (1 / 2 : ℝ), Finset.mul_sum,
      Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    dsimp only [collisionMassTerm]
    split_ifs
    · rw [hp_sum]
    · simp
  · rw [ite_eq_right hk]
    have hk0 : k = 0 := by omega
    subst hk0
    simp [collisionMassTerm]

private lemma summable_loss_slice_of_ne_zero {K : ℕ → ℕ → ℝ} {c : ℕ → ℝ}
    (hsum : Summable fun p : ℕ × ℕ ↦
      if 1 ≤ p.1 ∧ 1 ≤ p.2 then ((p.1 + p.2 : ℕ) : ℝ) * |K p.1 p.2 * c p.1 * c p.2| else 0)
    {k : ℕ} (hk : 1 ≤ k) (hck : c k ≠ 0) :
    Summable fun i : ℕ ↦ if 1 ≤ i then K i k * c i else 0 := by
  have hinj : Function.Injective (fun i : ℕ ↦ (i, k)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hslice := (hsum.comp_injective hinj).mul_left (|c k|)⁻¹
  refine Summable.of_norm_bounded hslice fun i ↦ ?_
  dsimp only [Function.comp_def]
  by_cases hi : 1 ≤ i
  · rw [ite_eq_left hi, ite_eq_left ⟨hi, hk⟩, Real.norm_eq_abs]
    have hck_pos : 0 < |c k| := abs_pos.mpr hck
    rw [le_inv_mul_iff₀ hck_pos]
    calc
      |c k| * |K i k * c i| = 1 * |K i k * c i * c k| := by
        rw [one_mul, abs_mul (K i k * c i) (c k), mul_comm]
      _ ≤ ((i + k : ℕ) : ℝ) * |K i k * c i * c k| := by
        gcongr
        have hk_one : 1 ≤ i + k := by omega
        exact_mod_cast hk_one
  · have hnot : ¬ (1 ≤ i ∧ 1 ≤ k) := fun h ↦ hi h.1
    rw [ite_eq_right hi, ite_eq_right hnot]
    simp

private lemma loss_mass_term_eq_tsum (K : ℕ → ℕ → ℝ) (c : ℕ → ℝ)
    (hsum : Summable fun p : ℕ × ℕ ↦
      if 1 ≤ p.1 ∧ 1 ≤ p.2 then ((p.1 + p.2 : ℕ) : ℝ) * |K p.1 p.2 * c p.1 * c p.2| else 0)
    (k : ℕ) :
    (if 1 ≤ k then (k : ℝ) * discreteLossOp K c k else 0) =
      ∑' i : ℕ, collisionMassRight K c (i, k) := by
  by_cases hk : 1 ≤ k
  · rw [ite_eq_left hk, discreteLossOp_def]
    by_cases hck : c k = 0
    · have hzero : ∀ i : ℕ, collisionMassRight K c (i, k) = 0 := fun i ↦ by
        simp [collisionMassRight, hck]
      simp [hck, hzero]
    · have hslice := summable_loss_slice_of_ne_zero hsum hk hck
      rw [← mul_assoc, ← hslice.tsum_mul_left]
      congr 1
      ext i
      dsimp only [collisionMassRight]
      by_cases hi : 1 ≤ i
      · rw [ite_eq_left hi, ite_eq_left ⟨hi, hk⟩]
        ring
      · have hnot : ¬ (1 ≤ i ∧ 1 ≤ k) := fun h ↦ hi h.1
        rw [ite_eq_right hi, ite_eq_right hnot, mul_zero]
  · rw [ite_eq_right hk]
    have hzero : ∀ i : ℕ, collisionMassRight K c (i, k) = 0 := fun i ↦ by
      dsimp only [collisionMassRight]
      rw [ite_eq_right (fun h ↦ hk h.2)]
    simp [hzero]

private lemma summable_gain_and_loss_mass {K : ℕ → ℕ → ℝ} {c : ℕ → ℝ}
    (hsum : Summable fun p : ℕ × ℕ ↦
      if 1 ≤ p.1 ∧ 1 ≤ p.2 then ((p.1 + p.2 : ℕ) : ℝ) * |K p.1 p.2 * c p.1 * c p.2| else 0) :
    (Summable fun k : ℕ ↦ if 1 ≤ k then (k : ℝ) * discreteGainOp K c k else 0) ∧
      Summable fun k : ℕ ↦ if 1 ≤ k then (k : ℝ) * discreteLossOp K c k else 0 := by
  have hW_norm : Summable fun p : ℕ × ℕ ↦ ‖collisionMassTerm K c p‖ := by
    simp_rw [norm_collisionMassTerm]; exact hsum
  have hW2 : Summable (collisionMassRight K c) :=
    Summable.of_norm_bounded hW_norm (norm_collisionMassRight_le K c)
  refine ⟨?_, ?_⟩
  · simp_rw [gain_mass_term_eq_sum_antidiagonal]
    exact (summable_antidiagonal_sum hW_norm.of_norm).mul_left (1 / 2 : ℝ)
  · simp_rw [loss_mass_term_eq_tsum K c hsum]
    exact hW2.prod_symm.prod

/-- Absolute summability of the double mass-collision series implies summability of the first-moment
series `∑'_{k ≥ 1} k discreteSmoluchowskiOp K c k`, ensuring the infinite series is genuinely
convergent rather than defaulting to zero. -/
theorem summable_mass_discreteSmoluchowskiOp {K : ℕ → ℕ → ℝ} {c : ℕ → ℝ}
    (hsum : Summable fun p : ℕ × ℕ ↦
      if 1 ≤ p.1 ∧ 1 ≤ p.2 then ((p.1 + p.2 : ℕ) : ℝ) * |K p.1 p.2 * c p.1 * c p.2| else 0) :
    Summable fun k : ℕ ↦ if 1 ≤ k then (k : ℝ) * discreteSmoluchowskiOp K c k else 0 := by
  obtain ⟨hgain, hloss⟩ := summable_gain_and_loss_mass hsum
  refine (hgain.sub hloss).congr fun k ↦ ?_
  by_cases hk : 1 ≤ k <;> simp [hk, discreteSmoluchowskiOp_def, mul_sub]

/-- Guarded infinite first-moment cancellation: for a kernel `K` symmetric on `i, j ≥ 1` and a
cluster profile `c` with absolutely summable mass-weighted collision series on `ℕ × ℕ`, the net
rate of change of total mass vanishes (`∑'_{k ≥ 1} k discreteSmoluchowskiOp K c k = 0`). -/
theorem tsum_mass_discreteSmoluchowskiOp_eq_zero {K : ℕ → ℕ → ℝ} {c : ℕ → ℝ}
    (hK : ∀ ⦃i j : ℕ⦄, 1 ≤ i → 1 ≤ j → K i j = K j i)
    (hsum : Summable fun p : ℕ × ℕ ↦
      if 1 ≤ p.1 ∧ 1 ≤ p.2 then ((p.1 + p.2 : ℕ) : ℝ) * |K p.1 p.2 * c p.1 * c p.2| else 0) :
    (∑' k : ℕ, if 1 ≤ k then (k : ℝ) * discreteSmoluchowskiOp K c k else 0) = 0 := by
  have hW_norm : Summable fun p : ℕ × ℕ ↦ ‖collisionMassTerm K c p‖ := by
    simp_rw [norm_collisionMassTerm]; exact hsum
  have hW : Summable (collisionMassTerm K c) := hW_norm.of_norm
  have hW1 : Summable (collisionMassLeft K c) :=
    Summable.of_norm_bounded hW_norm (norm_collisionMassLeft_le K c)
  have hW2 : Summable (collisionMassRight K c) :=
    Summable.of_norm_bounded hW_norm (norm_collisionMassRight_le K c)
  obtain ⟨hgain, hloss⟩ := summable_gain_and_loss_mass hsum
  have hsub : (fun k : ℕ ↦ if 1 ≤ k then (k : ℝ) * discreteSmoluchowskiOp K c k else 0) =
      fun k : ℕ ↦ (if 1 ≤ k then (k : ℝ) * discreteGainOp K c k else 0) -
        (if 1 ≤ k then (k : ℝ) * discreteLossOp K c k else 0) := by
    ext k; by_cases hk : 1 ≤ k <;> simp [hk, discreteSmoluchowskiOp_def, mul_sub]
  rw [hsub, hgain.tsum_sub hloss]
  have hgain_val : (∑' k : ℕ, if 1 ≤ k then (k : ℝ) * discreteGainOp K c k else 0) =
      (1 / 2 : ℝ) * ∑' p : ℕ × ℕ, collisionMassTerm K c p := by
    simp_rw [gain_mass_term_eq_sum_antidiagonal, tsum_mul_left, tsum_antidiagonal_sum hW]
  have hloss_val : (∑' k : ℕ, if 1 ≤ k then (k : ℝ) * discreteLossOp K c k else 0) =
      ∑' p : ℕ × ℕ, collisionMassRight K c p := by
    simp_rw [loss_mass_term_eq_tsum K c hsum]
    exact hW2.prod_symm.tsum_prod.symm.trans ((Equiv.prodComm ℕ ℕ).tsum_eq (collisionMassRight K c))
  have hW_split :
      collisionMassTerm K c = fun p ↦ collisionMassLeft K c p + collisionMassRight K c p := by
    ext p; dsimp only [collisionMassTerm, collisionMassLeft, collisionMassRight]
    split_ifs
    · push_cast; ring
    · simp
  have hswap :
      (∑' p : ℕ × ℕ, collisionMassLeft K c p) = ∑' p : ℕ × ℕ, collisionMassRight K c p := by
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (collisionMassLeft K c)]
    congr 1; ext ⟨i, j⟩
    dsimp only [Equiv.prodComm_apply, Prod.swap, collisionMassLeft, collisionMassRight]
    by_cases hij : 1 ≤ i ∧ 1 ≤ j
    · rw [ite_eq_left ⟨hij.2, hij.1⟩, ite_eq_left hij, hK hij.2 hij.1]; ring
    · rw [ite_eq_right (fun h ↦ hij ⟨h.2, h.1⟩), ite_eq_right hij]
  rw [hgain_val, hloss_val, hW_split, hW1.tsum_add hW2, hswap]
  ring

/-- Trajectory predicate for solutions `c : ℝ → ℕ → ℝ` of the infinite discrete Smoluchowski
coagulation system on `[0, T]`, guarding the loss-operator series by explicit summability. -/
def IsDiscreteSmoluchowskiSolOn (K : ℕ → ℕ → ℝ) (c : ℝ → ℕ → ℝ) (T : ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, ∀ k ≥ 1, Summable fun i : ℕ ↦ if 1 ≤ i then K i k * c t i else 0) ∧
    ∀ k ≥ 1, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ c s k) (discreteSmoluchowskiOp K (c t) k) (Set.Icc 0 T) t

theorem isDiscreteSmoluchowskiSolOn_def (K : ℕ → ℕ → ℝ) (c : ℝ → ℕ → ℝ) (T : ℝ) :
    IsDiscreteSmoluchowskiSolOn K c T =
      ((∀ t ∈ Set.Icc 0 T, ∀ k ≥ 1, Summable fun i : ℕ ↦ if 1 ≤ i then K i k * c t i else 0) ∧
        ∀ k ≥ 1, ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt (fun s ↦ c s k) (discreteSmoluchowskiOp K (c t) k) (Set.Icc 0 T) t) :=
  by rfl

@[simp, grind =]
theorem isDiscreteSmoluchowskiSolOn_iff {K : ℕ → ℕ → ℝ} {c : ℝ → ℕ → ℝ} {T : ℝ} :
    IsDiscreteSmoluchowskiSolOn K c T ↔
      (∀ t ∈ Set.Icc 0 T, ∀ k ≥ 1, Summable fun i : ℕ ↦ if 1 ≤ i then K i k * c t i else 0) ∧
        ∀ k ≥ 1, ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt (fun s ↦ c s k) (discreteSmoluchowskiOp K (c t) k) (Set.Icc 0 T) t :=
  Iff.rfl

/-- Trajectory predicate for solutions `c : ℝ → ℕ → ℝ` of the infinite discrete Smoluchowski
coagulation system with unit monomer source `monomerSource` on `[0, T]`. -/
def IsDiscreteSourceSmoluchowskiSolOn (K : ℕ → ℕ → ℝ) (c : ℝ → ℕ → ℝ) (T : ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, ∀ k ≥ 1, Summable fun i : ℕ ↦ if 1 ≤ i then K i k * c t i else 0) ∧
    ∀ k ≥ 1, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ c s k)
        (discreteSmoluchowskiOp K (c t) k + monomerSource k) (Set.Icc 0 T) t

theorem isDiscreteSourceSmoluchowskiSolOn_def (K : ℕ → ℕ → ℝ) (c : ℝ → ℕ → ℝ) (T : ℝ) :
    IsDiscreteSourceSmoluchowskiSolOn K c T =
      ((∀ t ∈ Set.Icc 0 T, ∀ k ≥ 1, Summable fun i : ℕ ↦ if 1 ≤ i then K i k * c t i else 0) ∧
        ∀ k ≥ 1, ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt (fun s ↦ c s k)
            (discreteSmoluchowskiOp K (c t) k + monomerSource k) (Set.Icc 0 T) t) :=
  by rfl

@[simp, grind =]
theorem isDiscreteSourceSmoluchowskiSolOn_iff {K : ℕ → ℕ → ℝ} {c : ℝ → ℕ → ℝ} {T : ℝ} :
    IsDiscreteSourceSmoluchowskiSolOn K c T ↔
      (∀ t ∈ Set.Icc 0 T, ∀ k ≥ 1, Summable fun i : ℕ ↦ if 1 ≤ i then K i k * c t i else 0) ∧
        ∀ k ≥ 1, ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt (fun s ↦ c s k)
            (discreteSmoluchowskiOp K (c t) k + monomerSource k) (Set.Icc 0 T) t :=
  Iff.rfl

private lemma tsum_eq_of_hasDerivWithinAt_tsum_zero {T : ℝ} (hT : 0 ≤ T)
    {f f' : ℕ → ℝ → ℝ} {u : ℕ → ℝ}
    (hu : Summable u)
    (hf0 : Summable fun k ↦ f k 0)
    (hderiv : ∀ k, ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt (f k) (f' k s) (Set.Icc 0 T) s)
    (hbound : ∀ k, ∀ s ∈ Set.Icc 0 T, ‖f' k s‖ ≤ u k)
    (htsum_zero : ∀ s ∈ Set.Icc 0 T, (∑' k, f' k s) = 0) :
    (∀ t ∈ Set.Icc 0 T, Summable fun k ↦ f k t) ∧
      ∀ t ∈ Set.Icc 0 T, (∑' k, f k t) = ∑' k, f k 0 := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT
  have hft_sum : ∀ t ∈ Set.Icc 0 T, Summable fun k ↦ f k t := by
    intro t ht
    have hdiff : Summable fun k ↦ f k t - f k 0 := by
      refine Summable.of_norm_bounded (hu.mul_right ‖t - 0‖) fun k ↦ ?_
      exact (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s hs ↦ hderiv k s hs) (fun s hs ↦ hbound k s hs) h0_mem ht
    refine (hdiff.add hf0).congr fun k ↦ ?_
    ring
  refine ⟨hft_sum, fun t ht ↦ ?_⟩
  have hF_le : ∀ F : Finset ℕ,
      ‖(∑ k ∈ F, f k t) - ∑ k ∈ F, f k 0‖ ≤ ((∑' k, u k) - ∑ k ∈ F, u k) * ‖t - 0‖ := by
    intro F
    have hSF_deriv : ∀ s ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun r ↦ ∑ k ∈ F, f k r) (∑ k ∈ F, f' k s) (Set.Icc 0 T) s :=
      fun s hs ↦ HasDerivWithinAt.fun_sum fun k _ ↦ hderiv k s hs
    have hSF_bound : ∀ s ∈ Set.Icc 0 T, ‖∑ k ∈ F, f' k s‖ ≤ (∑' k, u k) - ∑ k ∈ F, u k := by
      intro s hs
      have hf's : Summable fun k ↦ f' k s :=
        Summable.of_norm_bounded hu fun k ↦ hbound k s hs
      have hcompl_eq : (∑ k ∈ F, f' k s) = -∑' k : ↥(Fᶜ : Set ℕ), f' k s := by
        have hsum_eq := hf's.sum_add_tsum_compl (s := F)
        rw [htsum_zero s hs] at hsum_eq
        linarith
      have hu_compl : Summable fun k : ↥(Fᶜ : Set ℕ) ↦ u k := hu.subtype _
      have hf's_norm_compl : Summable fun k : ↥(Fᶜ : Set ℕ) ↦ ‖f' k s‖ :=
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hbound k s hs) hu).subtype _
      rw [hcompl_eq, norm_neg]
      calc
        ‖∑' k : ↥(Fᶜ : Set ℕ), f' k s‖ ≤ ∑' k : ↥(Fᶜ : Set ℕ), ‖f' k s‖ :=
          norm_tsum_le_tsum_norm hf's_norm_compl
        _ ≤ ∑' k : ↥(Fᶜ : Set ℕ), u k :=
          hf's_norm_compl.tsum_le_tsum (fun k ↦ hbound k.1 s hs) hu_compl
        _ = (∑' k, u k) - ∑ k ∈ F, u k := by
          linarith [hu.sum_add_tsum_compl (s := F)]
    exact (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hSF_deriv hSF_bound h0_mem ht
  have h_atTop : ∀ {g : ℕ → ℝ} {a : ℝ}, HasSum g a →
      Filter.Tendsto (fun F : Finset ℕ ↦ ∑ k ∈ F, g k) Filter.atTop (nhds a) := by
    intro g a hga
    rwa [HasSum, SummationFilter.unconditional_filter] at hga
  have hlhs : Filter.Tendsto (fun F : Finset ℕ ↦ ‖(∑ k ∈ F, f k t) - ∑ k ∈ F, f k 0‖)
      Filter.atTop (nhds ‖(∑' k, f k t) - ∑' k, f k 0‖) :=
    ((h_atTop (hft_sum t ht).hasSum).sub (h_atTop hf0.hasSum)).norm
  have hrhs : Filter.Tendsto (fun F : Finset ℕ ↦ ((∑' k, u k) - ∑ k ∈ F, u k) * ‖t - 0‖)
      Filter.atTop (nhds 0) := by
    simpa only [sub_self, zero_mul] using
      ((tendsto_const_nhds (x := ∑' k, u k)).sub (h_atTop hu.hasSum)).mul_const ‖t - 0‖
  have hnorm_le : ‖(∑' k, f k t) - ∑' k, f k 0‖ ≤ 0 :=
    le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hF_le)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_le)

private lemma mass_op_dominated_by_majorant {K : ℕ → ℕ → ℝ} {c : ℝ → ℕ → ℝ} {T : ℝ}
    {M : ℕ × ℕ → ℝ} (hK : IsDiscreteSymmetricKernel K)
    (hsol_sum :
      ∀ t ∈ Set.Icc 0 T, ∀ k ≥ 1, Summable fun i : ℕ ↦ if 1 ≤ i then K i k * c t i else 0)
    (hM : Summable M)
    (hM_bound : ∀ t ∈ Set.Icc 0 T, ∀ ⦃i j : ℕ⦄, 1 ≤ i → 1 ≤ j →
      ((i + j : ℕ) : ℝ) * K i j * |c t i| * |c t j| ≤ M (i, j)) :
    ∃ u : ℕ → ℝ, Summable u ∧
      (∀ t ∈ Set.Icc 0 T,
        Summable fun p : ℕ × ℕ ↦
          if 1 ≤ p.1 ∧ 1 ≤ p.2 then
            ((p.1 + p.2 : ℕ) : ℝ) * |K p.1 p.2 * c t p.1 * c t p.2|
          else 0) ∧
      ∀ k : ℕ, ∀ t ∈ Set.Icc 0 T,
        ‖if 1 ≤ k then (k : ℝ) * discreteSmoluchowskiOp K (c t) k else 0‖ ≤ u k := by
  let Mplus : ℕ × ℕ → ℝ := fun p ↦ |M p|
  have hMplus : Summable Mplus := hM.abs
  have hterm_le : ∀ t ∈ Set.Icc 0 T, ∀ p : ℕ × ℕ,
      (if 1 ≤ p.1 ∧ 1 ≤ p.2 then
        ((p.1 + p.2 : ℕ) : ℝ) * |K p.1 p.2 * c t p.1 * c t p.2|
      else 0) ≤ Mplus p := by
    intro t ht p
    split_ifs with hp
    · have hK_nn : 0 ≤ K p.1 p.2 := hK.nonneg hp.1 hp.2
      have h_eq : ((p.1 + p.2 : ℕ) : ℝ) * |K p.1 p.2 * c t p.1 * c t p.2| =
          ((p.1 + p.2 : ℕ) : ℝ) * K p.1 p.2 * |c t p.1| * |c t p.2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hK_nn]
        ring
      rw [h_eq]
      exact (hM_bound t ht hp.1 hp.2).trans (le_abs_self (M p))
    · exact abs_nonneg (M p)
  have hcoll_sum : ∀ t ∈ Set.Icc 0 T,
      Summable fun p : ℕ × ℕ ↦
        if 1 ≤ p.1 ∧ 1 ≤ p.2 then
          ((p.1 + p.2 : ℕ) : ℝ) * |K p.1 p.2 * c t p.1 * c t p.2|
        else 0 := by
    intro t ht
    refine Summable.of_nonneg_of_le (fun p ↦ ?_) (hterm_le t ht) hMplus
    split_ifs <;> positivity
  let u : ℕ → ℝ := fun k ↦
    (1 / 2 : ℝ) * (∑ p ∈ Finset.antidiagonal k, Mplus p) + ∑' i : ℕ, Mplus (i, k)
  have hu : Summable u :=
    ((summable_antidiagonal_sum hMplus).mul_left (1 / 2 : ℝ)).add hMplus.prod_symm.prod
  refine ⟨u, hu, hcoll_sum, fun k t ht ↦ ?_⟩
  by_cases hk : 1 ≤ k
  · rw [ite_eq_left hk, discreteSmoluchowskiOp_def, mul_sub]
    have hgain_le : ‖(k : ℝ) * discreteGainOp K (c t) k‖ ≤
        (1 / 2 : ℝ) * ∑ p ∈ Finset.antidiagonal k, Mplus p := by
      have hg := gain_mass_term_eq_sum_antidiagonal K (c t) k
      rw [ite_eq_left hk] at hg
      rw [hg, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      gcongr
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      rw [norm_collisionMassTerm]
      exact hterm_le t ht p
    have hloss_le : ‖(k : ℝ) * discreteLossOp K (c t) k‖ ≤ ∑' i : ℕ, Mplus (i, k) := by
      rw [discreteLossOp_def, ← mul_assoc, ← (hsol_sum t ht k hk).tsum_mul_left]
      have hslice_M : Summable fun i : ℕ ↦ Mplus (i, k) := hMplus.prod_symm.prod_factor k
      have hslice_le : ∀ i : ℕ,
          ‖(k : ℝ) * c t k * (if 1 ≤ i then K i k * c t i else 0)‖ ≤ Mplus (i, k) := by
        intro i
        by_cases hi : 1 ≤ i
        · rw [ite_eq_left hi, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (Nat.cast_nonneg k)]
          calc
            (k : ℝ) * |c t k| * |K i k * c t i|
              ≤ ((i + k : ℕ) : ℝ) * |K i k * c t i * c t k| := by
                have h_eq : (k : ℝ) * |c t k| * |K i k * c t i| =
                    (k : ℝ) * |K i k * c t i * c t k| := by
                  rw [abs_mul (K i k * c t i) (c t k)]
                  ring
                rw [h_eq]
                gcongr
                exact Nat.le_add_left k i
            _ ≤ Mplus (i, k) := by
                have ht_ik := hterm_le t ht (i, k)
                simpa [hi, hk] using ht_ik
        · rw [ite_eq_right hi, mul_zero, norm_zero]
          exact abs_nonneg (M (i, k))
      have hnorm_sum : Summable fun i : ℕ ↦
          ‖(k : ℝ) * c t k * (if 1 ≤ i then K i k * c t i else 0)‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hslice_le hslice_M
      exact (norm_tsum_le_tsum_norm hnorm_sum).trans
        (hnorm_sum.tsum_le_tsum hslice_le hslice_M)
    exact (norm_sub_le _ _).trans (add_le_add hgain_le hloss_le)
  · rw [ite_eq_right hk, norm_zero]
    have h1 : 0 ≤ (1 / 2 : ℝ) * ∑ p ∈ Finset.antidiagonal k, Mplus p :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have h2 : 0 ≤ ∑' i : ℕ, Mplus (i, k) := tsum_nonneg fun _ ↦ abs_nonneg _
    exact add_nonneg h1 h2

/-- Conservation of total cluster mass for the infinite discrete Smoluchowski system: if `K` is a
nonnegative symmetric kernel, `c` solves `IsDiscreteSmoluchowskiSolOn K c T` on `[0, T]` (`0 ≤ T`)
with summable initial mass at `t = 0` and collision-mass series uniformly dominated on `[0, T]` by
a summable `M : ℕ × ℕ → ℝ`, then the mass series converges at every `t ∈ [0, T]`, differentiates
termwise, and satisfies `discreteTotalMass (c t) = discreteTotalMass (c 0)`. -/
theorem discreteTotalMass_eq_of_isDiscreteSmoluchowskiSolOn {K : ℕ → ℕ → ℝ} {c : ℝ → ℕ → ℝ}
    {T : ℝ} {M : ℕ × ℕ → ℝ} (hT : 0 ≤ T) (hK : IsDiscreteSymmetricKernel K)
    (hsol : IsDiscreteSmoluchowskiSolOn K c T)
    (hc0 : Summable fun k : ℕ ↦ if 1 ≤ k then (k : ℝ) * c 0 k else 0)
    (hM : Summable M)
    (hM_bound : ∀ t ∈ Set.Icc 0 T, ∀ ⦃i j : ℕ⦄, 1 ≤ i → 1 ≤ j →
      ((i + j : ℕ) : ℝ) * K i j * |c t i| * |c t j| ≤ M (i, j)) :
    (∀ t ∈ Set.Icc 0 T, Summable fun k : ℕ ↦ if 1 ≤ k then (k : ℝ) * c t k else 0) ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun s ↦ discreteTotalMass (c s))
          (∑' k : ℕ, if 1 ≤ k then (k : ℝ) * discreteSmoluchowskiOp K (c t) k else 0)
          (Set.Icc 0 T) t) ∧
      ∀ t ∈ Set.Icc 0 T, discreteTotalMass (c t) = discreteTotalMass (c 0) := by
  obtain ⟨u, hu, hcoll_sum, hubound⟩ := mass_op_dominated_by_majorant hK hsol.1 hM hM_bound
  let f : ℕ → ℝ → ℝ := fun k s ↦ if 1 ≤ k then (k : ℝ) * c s k else 0
  let f' : ℕ → ℝ → ℝ := fun k s ↦ if 1 ≤ k then (k : ℝ) * discreteSmoluchowskiOp K (c s) k else 0
  have hderiv : ∀ k, ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt (f k) (f' k s) (Set.Icc 0 T) s := by
    intro k s hs
    dsimp only [f, f']
    by_cases hk : 1 ≤ k
    · simp only [ite_eq_left hk]
      exact (hsol.2 k hk s hs).const_mul (k : ℝ)
    · simp only [ite_eq_right hk]
      exact hasDerivWithinAt_const s (Set.Icc 0 T) 0
  have hzero : ∀ s ∈ Set.Icc 0 T, (∑' k, f' k s) = 0 := fun s hs ↦
    tsum_mass_discreteSmoluchowskiOp_eq_zero hK.symm (hcoll_sum s hs)
  obtain ⟨hf_sum, hf_eq⟩ :=
    tsum_eq_of_hasDerivWithinAt_tsum_zero (f := f) (f' := f') hT hu hc0 hderiv hubound hzero
  refine ⟨hf_sum, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hzero t ht]
    exact (hasDerivWithinAt_const t (Set.Icc 0 T) (discreteTotalMass (c 0))).congr
      (fun s hs ↦ by simpa only [discreteTotalMass_def] using hf_eq s hs)
      (by simpa only [discreteTotalMass_def] using hf_eq t ht)
  · simpa only [discreteTotalMass_def] using hf_eq t ht

/-- Linear growth `discreteTotalMass (c t) = t + 1` of total cluster mass for the infinite discrete
Smoluchowski system with unit monomer source starting from `c 0 = monodisperseInit` on `[0, T]`. -/
theorem discreteTotalMass_eq_add_one_of_isDiscreteSourceSmoluchowskiSolOn
    {K : ℕ → ℕ → ℝ} {c : ℝ → ℕ → ℝ} {T : ℝ} {M : ℕ × ℕ → ℝ}
    (hT : 0 ≤ T) (hK : IsDiscreteSymmetricKernel K)
    (hsol : IsDiscreteSourceSmoluchowskiSolOn K c T)
    (hc0 : c 0 = monodisperseInit)
    (hM : Summable M)
    (hM_bound : ∀ t ∈ Set.Icc 0 T, ∀ ⦃i j : ℕ⦄, 1 ≤ i → 1 ≤ j →
      ((i + j : ℕ) : ℝ) * K i j * |c t i| * |c t j| ≤ M (i, j)) :
    (∀ t ∈ Set.Icc 0 T, Summable fun k : ℕ ↦ if 1 ≤ k then (k : ℝ) * c t k else 0) ∧
      ∀ t ∈ Set.Icc 0 T, discreteTotalMass (c t) = t + 1 := by
  obtain ⟨u, hu, hcoll_sum, hubound⟩ := mass_op_dominated_by_majorant hK hsol.1 hM hM_bound
  let f : ℕ → ℝ → ℝ := fun k s ↦
    if k = 1 then c s 1 - s else if 1 ≤ k then (k : ℝ) * c s k else 0
  let f' : ℕ → ℝ → ℝ := fun k s ↦ if 1 ≤ k then (k : ℝ) * discreteSmoluchowskiOp K (c s) k else 0
  have hfun_decomp : ∀ (s : ℝ) (k : ℕ),
      (if 1 ≤ k then (k : ℝ) * c s k else 0) = f k s + if k = 1 then s else 0 := by
    intro s k; dsimp only [f]
    by_cases hk1 : k = 1
    · subst hk1; simp
    · simp [hk1]
  have hf0 : Summable fun k ↦ f k 0 := by
    refine summable_mass_monodisperseInit.congr fun k ↦ ?_
    have h0 := hfun_decomp 0 k
    rw [hc0, ite_self, add_zero] at h0
    exact h0
  have hderiv : ∀ k, ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt (f k) (f' k s) (Set.Icc 0 T) s := by
    intro k s hs; dsimp only [f, f']
    by_cases hk1 : k = 1
    · subst hk1; simp only [ite_true, le_refl, Nat.cast_one, one_mul]
      simpa [monomerSource_one] using (hsol.2 1 le_rfl s hs).fun_sub
        (hasDerivWithinAt_id s (Set.Icc 0 T))
    · simp only [ite_eq_right hk1]
      by_cases hk : 1 ≤ k
      · simp only [ite_eq_left hk]
        have hk_src := hsol.2 k hk s hs
        rw [monomerSource_of_ne_one hk1, add_zero] at hk_src
        exact hk_src.const_mul (k : ℝ)
      · simp only [ite_eq_right hk]; exact hasDerivWithinAt_const s (Set.Icc 0 T) 0
  have hzero : ∀ s ∈ Set.Icc 0 T, (∑' k, f' k s) = 0 := fun s hs ↦
    tsum_mass_discreteSmoluchowskiOp_eq_zero hK.symm (hcoll_sum s hs)
  obtain ⟨hf_sum, hf_eq⟩ :=
    tsum_eq_of_hasDerivWithinAt_tsum_zero (f := f) (f' := f') hT hu hf0 hderiv hubound hzero
  have h_ite_sum : ∀ s : ℝ, Summable fun k : ℕ ↦ if k = 1 then s else 0 :=
    fun s ↦ (hasSum_ite_eq (1 : ℕ) s).summable
  have hmass_sum : ∀ t ∈ Set.Icc 0 T,
      Summable fun k : ℕ ↦ if 1 ≤ k then (k : ℝ) * c t k else 0 :=
    fun t ht ↦ ((hf_sum t ht).add (h_ite_sum t)).congr fun k ↦ (hfun_decomp t k).symm
  refine ⟨hmass_sum, fun t ht ↦ ?_⟩
  have hmass_decomp : ∀ s ∈ Set.Icc 0 T, discreteTotalMass (c s) = (∑' k, f k s) + s := by
    intro s hs
    have hfun : (fun k : ℕ ↦ if 1 ≤ k then (k : ℝ) * c s k else 0) =
        fun k : ℕ ↦ f k s + (if k = 1 then s else 0) := funext (hfun_decomp s)
    rw [discreteTotalMass_def, hfun, (hf_sum s hs).tsum_add (h_ite_sum s), tsum_ite_eq]
  have h0_val : discreteTotalMass (c 0) = 1 := by rw [hc0, discreteTotalMass_monodisperseInit]
  linarith [hmass_decomp 0 (Set.left_mem_Icc.mpr hT), h0_val, hmass_decomp t ht, hf_eq t ht]

end Papers.arxiv_2312_06857
