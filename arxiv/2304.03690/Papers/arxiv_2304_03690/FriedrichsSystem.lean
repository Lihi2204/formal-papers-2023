module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jau-Uei Chen, Shinhoo Kang, Tan Bui-Thanh,
   John N. Shadid, "Unified $hp$-HDG Frameworks for Friedrichs' PDE systems", arXiv:2304.03690,
   https://arxiv.org/abs/2304.03690v1, DOI: https://doi.org/10.1016/j.camwa.2023.12.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03690.SpectralSplitting
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Abstract One-Field and Two-Field Friedrichs' PDE Systems

This module formalizes abstract one-field and two-field linear Friedrichs' PDE systems, their
boundedness, symmetry, full and partial coercivity conditions, admissible boundary operators, and
model instantiations for elliptic, linear advection, and convection-diffusion PDEs.

## Main declarations

### Matrix calculus, normal fluxes, and quadratic nonnegativity
* `matPartialDeriv` and `matDiv`: entrywise directional
  partial derivatives `∂_k A_k` and matrix divergence `∑ k, ∂_k A_k` on `EuclideanSpace ℝ (Fin d)`.
* `vecDiv`: spatial divergence `∑ k, ∂_k (β_k)` of a vector field `β`.
* `normalFluxOp`: boundary normal flux matrix `∑ k, n_k A_k`, with `_def`,
  `normalFluxOp_neg`, and `isHermitian_normalFluxOp`.
* `IsQuadNonneg`: non-symmetric quadratic nonnegativity `∀ v, 0 ≤ v ⬝ᵥ (M *ᵥ v)`
  (`isQuadNonneg_def`, `isQuadNonneg_iff`, `IsQuadNonneg.of_posSemidef`,
  `isQuadNonneg_iff_posSemidef_add_transpose`).

### One-field and two-field Friedrichs' systems
* `OneFieldFriedrichs`: abstract one-field Friedrichs' system `(Ω, G, A)`
  satisfying `(A.1)–(A.3)`, together with `IsFullyCoercive` `(A.4)`.
* `TwoFieldFriedrichs`: block-structured two-field Friedrichs' system satisfying
  `(A.1)–(A.3)` and `(A.5)–(A.6)`, with `TwoFieldFriedrichs.toOneField` transferring `(A.1)–(A.3)`.
* `IsPartiallyCoercive`, `HasConstantBAndZeroOffDiagG`,
  `IsPartiallyCoerciveLiteral`, and
  `IsPartiallyCoercive.of_isFullyCoercive`.

### Boundary admissibility
* `IsAdmissibleBdryOp`: Friedrichs boundary admissibility `(M1)–(M2)`.
* `isAdmissibleBdryOp_cfc_abs`: admissibility of `M = CFC.abs A_n` for Hermitian
  `A_n`.
* `twoFieldBdryOp`, `isQuadNonneg_twoFieldBdryOp_iff`, and
  `isAdmissibleBdryOp_twoFieldBdryOp`: two-field boundary operator
  `[[0, -α B], [α Bᵀ, Muu]]` and its admissibility for `α ∈ {1, -1}`.

### Model PDE instantiations
* `ellipticTwoFieldSystem` and
  `not_isPartiallyCoerciveLiteral_ellipticTwoFieldSystem_fin_two`: anisotropic
  elliptic system in mixed form and counterexample refuting `IsPartiallyCoerciveLiteral`.
* `advectionOneFieldSystem` and
  `advectionTransformedOneFieldSystem`: steady linear advection and its
  exponentially transformed coercive formulation `χ = exp(-γ (x - x₀) · β)`.
* `convDiffTwoFieldSystem`: steady convection-diffusion system.

## Source correspondence

Corresponds to `arXiv:2304.03690`:
* Section 2 (`eq:general_PDE`, `(A.1)–(A.6)`, `(A4.a)–(A4.b)`, `eq:Fds_block_mat`,
  `eq:Abstrct_BC`, `eq:General_BC`, `eq:Abstrct_M1`, `eq:Abstrct_M2`).
* Section 3 (`eq:FdsMBnd`, `eq:Fds_two_hdg_bc_constraints`).
* Section 5 (`eq:AniDiffMixed`, `eq:Fds_block_mat_elliptic`, `eq:FdsMBnd_elliptic`,
  `eq:Fds_block_mat_hyper`, `eq:Fds_block_mat_Tran_hyper`, `eq:ConvDiff`,
  `eq:Fds_block_mat_mixed`, `eq:FdsMBnd_mixed`).

## Formalization Notes

* In `(A4.a)` (`2_Friedrichs_System.tex`, line 90), the paper writes
  `G + Gᵀ + ∑_{k=1}^d A_k ≥ 2 μ₀ I_{m^σ}^o`, omitting the partial derivative `∂_k` on `A_k`.
  `IsPartiallyCoercive` formalizes the corrected inequality with `matDiv` (`∑ k, ∂_k A_k`), while
  `IsPartiallyCoerciveLiteral` records the literal expression and
  `not_isPartiallyCoerciveLiteral_ellipticTwoFieldSystem_fin_two` demonstrates that the literal
  inequality fails for the 2D Poisson system `κ = I₂`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Elementwise MatrixOrder

namespace Papers.arxiv_2304_03690

open Matrix

/-! ### Matrix Partial Derivatives, Normal Fluxes, and Quadratic Nonnegativity -/

section MatrixCalculusAndPositivity

/-- Entrywise `k`-th partial derivative `∂_k (A_k)(x)`. -/
def matPartialDeriv {d : ℕ} {m n : Type*} (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix m n ℝ)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ A k y i j) x (EuclideanSpace.single k 1)

/-- Definitional equation for `matPartialDeriv`. -/
theorem matPartialDeriv_def {d : ℕ} {m n : Type*}
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix m n ℝ)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    matPartialDeriv A k x =
      Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ A k y i j) x (EuclideanSpace.single k 1) := rfl

@[simp, grind =]
theorem matPartialDeriv_apply {d : ℕ} {m n : Type*}
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix m n ℝ)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) (i : m) (j : n) :
    matPartialDeriv A k x i j = fderiv ℝ (fun y ↦ A k y i j) x (EuclideanSpace.single k 1) := rfl

/-- Matrix divergence `∑ k, ∂_k (A_k)(x)`. -/
def matDiv {d : ℕ} {m n : Type*} (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix m n ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix m n ℝ :=
  ∑ k : Fin d, matPartialDeriv A k x

/-- Definitional equation for `matDiv`. -/
theorem matDiv_def {d : ℕ} {m n : Type*} (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix m n ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : matDiv A x = ∑ k : Fin d, matPartialDeriv A k x := rfl

@[simp, grind =]
theorem matDiv_apply {d : ℕ} {m n : Type*} (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix m n ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : m) (j : n) :
    matDiv A x i j = ∑ k : Fin d, fderiv ℝ (fun y ↦ A k y i j) x (EuclideanSpace.single k 1) := by
  simp [matDiv_def, Matrix.sum_apply]

/-- `matPartialDeriv` vanishes for spatially constant `A k`. -/
theorem matPartialDeriv_const {d : ℕ} {m n : Type*}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix m n ℝ} {k : Fin d} {A₀ : Matrix m n ℝ}
    (hA : ∀ y, A k y = A₀) (x : EuclideanSpace ℝ (Fin d)) : matPartialDeriv A k x = 0 := by
  ext i j
  have hf : (fun y ↦ A k y i j) = fun _ ↦ A₀ i j := funext fun y ↦ congrFun (congrFun (hA y) i) j
  simp [hf]

/-- `matDiv` vanishes when each `A k` is spatially constant. -/
theorem matDiv_const {d : ℕ} {m n : Type*}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix m n ℝ}
    (hA : ∀ k, ∃ A₀ : Matrix m n ℝ, ∀ y, A k y = A₀) (x : EuclideanSpace ℝ (Fin d)) :
    matDiv A x = 0 := by
  rw [matDiv_def]
  exact Finset.sum_eq_zero fun k _ ↦ by obtain ⟨A₀, hAk⟩ := hA k; exact matPartialDeriv_const hAk x

@[simp]
theorem matDiv_zero {d : ℕ} {m n : Type*} (x : EuclideanSpace ℝ (Fin d)) :
    matDiv (fun (_ : Fin d) (_ : EuclideanSpace ℝ (Fin d)) ↦ (0 : Matrix m n ℝ)) x = 0 :=
  matDiv_const (fun _ ↦ ⟨0, fun _ ↦ rfl⟩) x

/-- `matDiv` commutes with transpose. -/
theorem matDiv_transpose {d : ℕ} {m n : Type*}
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix m n ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    matDiv (fun j y ↦ (A j y)ᵀ) x = (matDiv A x)ᵀ := by
  ext i j; simp [Matrix.transpose_apply]

/-- `matDiv` commutes with `Matrix.fromBlocks`. -/
theorem matDiv_fromBlocks {d : ℕ} {m₁ m₂ n₁ n₂ : Type*}
    (A₁₁ : Fin d → EuclideanSpace ℝ (Fin d) → Matrix m₁ n₁ ℝ)
    (A₁₂ : Fin d → EuclideanSpace ℝ (Fin d) → Matrix m₁ n₂ ℝ)
    (A₂₁ : Fin d → EuclideanSpace ℝ (Fin d) → Matrix m₂ n₁ ℝ)
    (A₂₂ : Fin d → EuclideanSpace ℝ (Fin d) → Matrix m₂ n₂ ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    matDiv (fun j y ↦ Matrix.fromBlocks (A₁₁ j y) (A₁₂ j y) (A₂₁ j y) (A₂₂ j y)) x =
      Matrix.fromBlocks (matDiv A₁₁ x) (matDiv A₁₂ x) (matDiv A₂₁ x) (matDiv A₂₂ x) := by
  ext (i | i) (j | j) <;> simp [matDiv_apply]

/-- If every `A k` is Hermitian everywhere, then `matDiv A x` is Hermitian. -/
theorem isHermitian_matDiv {d : ℕ} {m : Type*}
    {A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix m m ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hA : ∀ k y, (A k y).IsHermitian) :
    (matDiv A x).IsHermitian := by
  rw [matDiv_def]
  refine isSelfAdjoint_sum (Finset.univ : Finset (Fin d)) fun k _ ↦ ?_
  ext i j
  have heq : (fun y ↦ A k y j i) = fun y ↦ A k y i j := funext fun y ↦ (hA k y).apply i j
  simp [heq]

/-- Spatial divergence `∑ k, ∂_k (β_k)(x)` of a vector field `β`. -/
def vecDiv {d : ℕ} (β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, fderiv ℝ (fun y ↦ β y k) x (EuclideanSpace.single k 1)

/-- Definitional equation for `vecDiv`. -/
theorem vecDiv_def {d : ℕ} (β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    vecDiv β x = ∑ k : Fin d, fderiv ℝ (fun y ↦ β y k) x (EuclideanSpace.single k 1) := rfl

/-- Normal boundary flux operator `A_n = ∑ k, n_k • A_k`. -/
def normalFluxOp {d : ℕ} {m n : Type*} (A : Fin d → Matrix m n ℝ) (v : Fin d → ℝ) :
    Matrix m n ℝ :=
  ∑ k : Fin d, v k • A k

/-- Definitional equation for `normalFluxOp`. -/
theorem normalFluxOp_def {d : ℕ} {m n : Type*} (A : Fin d → Matrix m n ℝ) (v : Fin d → ℝ) :
    normalFluxOp A v = ∑ k : Fin d, v k • A k := rfl

@[simp, grind =]
theorem normalFluxOp_apply {d : ℕ} {m n : Type*} (A : Fin d → Matrix m n ℝ) (v : Fin d → ℝ)
    (i : m) (j : n) : normalFluxOp A v i j = ∑ k : Fin d, v k * A k i j := by
  simp [normalFluxOp_def, Matrix.sum_apply]

@[simp]
theorem normalFluxOp_neg {d : ℕ} {m n : Type*} (A : Fin d → Matrix m n ℝ) (v : Fin d → ℝ) :
    normalFluxOp A (-v) = -normalFluxOp A v := by
  simp [normalFluxOp_def, Finset.sum_neg_distrib]

/-- `normalFluxOp A v` is Hermitian whenever each `A k` is Hermitian. -/
theorem isHermitian_normalFluxOp {d : ℕ} {m : Type*}
    {A : Fin d → Matrix m m ℝ} (hA : ∀ k, (A k).IsHermitian) (v : Fin d → ℝ) :
    (normalFluxOp A v).IsHermitian := by
  rw [normalFluxOp_def]
  exact isSelfAdjoint_sum Finset.univ fun k _ ↦ IsSelfAdjoint.smul (IsSelfAdjoint.all (v k)) (hA k)

/-- Non-symmetric quadratic nonnegativity predicate `∀ v, 0 ≤ v ⬝ᵥ (M *ᵥ v)`. -/
def IsQuadNonneg {m : Type*} [Fintype m] (M : Matrix m m ℝ) : Prop :=
  ∀ v : m → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v)

/-- Definitional characterization of `IsQuadNonneg`. -/
theorem isQuadNonneg_def {m : Type*} [Fintype m] (M : Matrix m m ℝ) :
    IsQuadNonneg M ↔ ∀ v : m → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v) := Iff.rfl

@[simp, grind =]
theorem isQuadNonneg_iff {m : Type*} [Fintype m] (M : Matrix m m ℝ) :
    IsQuadNonneg M ↔ ∀ v : m → ℝ, 0 ≤ v ⬝ᵥ (M *ᵥ v) := Iff.rfl

/-- Every symmetric positive semidefinite matrix satisfies `IsQuadNonneg`. -/
theorem IsQuadNonneg.of_posSemidef {m : Type*} [Fintype m] {M : Matrix m m ℝ}
    (hM : M.PosSemidef) : IsQuadNonneg M := fun v ↦ by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v

/-- `IsQuadNonneg M` holds iff `M + Mᵀ` is positive semidefinite. -/
theorem isQuadNonneg_iff_posSemidef_add_transpose {m : Type*} [Fintype m] (M : Matrix m m ℝ) :
    IsQuadNonneg M ↔ (M + Mᵀ).PosSemidef := by
  have hsymm : (M + Mᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, add_comm]
  have hquad : ∀ v : m → ℝ, v ⬝ᵥ ((M + Mᵀ) *ᵥ v) = 2 * (v ⬝ᵥ (M *ᵥ v)) := fun v ↦ by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.dotProduct_mulVec v Mᵀ v,
      Matrix.vecMul_transpose, dotProduct_comm (M *ᵥ v) v]; ring
  constructor
  · intro hM; refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v ↦ ?_
    rw [star_trivial, hquad]; exact mul_nonneg (by norm_num) (hM v)
  · intro hPSD v
    have hv : 0 ≤ v ⬝ᵥ ((M + Mᵀ) *ᵥ v) := by
      simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg v
    rw [hquad] at hv; linarith

/-- Scaling by a nonnegative scalar preserves `IsQuadNonneg`. -/
theorem IsQuadNonneg.smul {m : Type*} [Fintype m] {M : Matrix m m ℝ} {c : ℝ}
    (hM : IsQuadNonneg M) (hc : 0 ≤ c) : IsQuadNonneg (c • M) := fun v ↦ by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; exact mul_nonneg hc (hM v)

end MatrixCalculusAndPositivity

/-! ### One-Field Friedrichs' Systems -/

section OneFieldSystem

/-- Abstract one-field Friedrichs' PDE system `∑ k, ∂_k (A_k z) + G z = f` on `Ω` satisfying
`(A.1)–(A.3)`. -/
structure OneFieldFriedrichs (d : ℕ) (m : Type*) [Fintype m] where
  /-- Spatial domain `Ω ⊂ ℝ^d`. -/
  Ω : Set (EuclideanSpace ℝ (Fin d))
  /-- Zero-order reaction/damping matrix `G`. -/
  G : EuclideanSpace ℝ (Fin d) → Matrix m m ℝ
  /-- First-order flux matrices `A_k`. -/
  A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix m m ℝ
  /-- Measurability of `G` (`(A.1)`). -/
  G_meas : AEStronglyMeasurable G (volume.restrict Ω)
  /-- Essential boundedness of `G` (`(A.1)`). -/
  G_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖G x‖ ≤ C
  /-- Measurability of each `A_k` (`(A.2)`). -/
  A_meas : ∀ k, AEStronglyMeasurable (A k) (volume.restrict Ω)
  /-- Essential boundedness of each `A_k` (`(A.2)`). -/
  A_bdd : ∀ k, ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖A k x‖ ≤ C
  /-- Essential boundedness of `∑ k, ∂_k A_k` (`(A.2)`). -/
  divA_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖matDiv A x‖ ≤ C
  /-- Almost everywhere symmetry of each `A_k` (`(A.3)`). -/
  A_symm : ∀ k, ∀ᵐ x ∂volume.restrict Ω, (A k x).IsHermitian

/-- Measurability of `matDiv A` holds unconditionally on `EuclideanSpace ℝ (Fin d)`. -/
theorem aestronglyMeasurable_matDiv {d : ℕ} {m n : Type*} [Finite m] [Finite n]
    (A : Fin d → EuclideanSpace ℝ (Fin d) → Matrix m n ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : AEStronglyMeasurable (matDiv A) μ := by
  classical
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n
  have hsingle : ∀ k : Fin d, ∀ i : m, ∀ j : n, StronglyMeasurable fun x ↦
      (fderiv ℝ (fun y ↦ A k y i j) x (EuclideanSpace.single k 1)) •
        Matrix.single i j (1 : ℝ) :=
    fun k i j ↦ (measurable_fderiv_apply_const ℝ (fun y ↦ A k y i j)
      (EuclideanSpace.single k 1)).stronglyMeasurable.smul_const _
  have heq : matDiv A = fun x ↦ ∑ k : Fin d, ∑ i : m, ∑ j : n,
      (fderiv ℝ (fun y ↦ A k y i j) x (EuclideanSpace.single k 1)) •
        Matrix.single i j (1 : ℝ) := by
    ext x a b
    simp only [matDiv_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [hjb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro i _ hia; exact Finset.sum_eq_zero fun j _ ↦ by simp [hia]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [heq]
  exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
    Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ hsingle k i j).aestronglyMeasurable

/-- Divergence `matDiv sys.A` is `AEStronglyMeasurable` on `sys.Ω`. -/
theorem OneFieldFriedrichs.divA_meas {d : ℕ} {m : Type*} [Fintype m]
    (sys : OneFieldFriedrichs d m) : AEStronglyMeasurable (matDiv sys.A) (volume.restrict sys.Ω) :=
  aestronglyMeasurable_matDiv sys.A _

/-- Full coercivity assumption `(A.4)` for a one-field Friedrichs' system. -/
def IsFullyCoercive {d : ℕ} {m : Type*} [Fintype m] (sys : OneFieldFriedrichs d m) : Prop :=
  ∃ μ₀ > 0, ∀ᵐ x ∂volume.restrict sys.Ω, ∀ v : m → ℝ,
    2 * μ₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((sys.G x + (sys.G x)ᵀ + matDiv sys.A x) *ᵥ v)

/-- Definitional characterization of `IsFullyCoercive`. -/
theorem isFullyCoercive_def {d : ℕ} {m : Type*} [Fintype m] (sys : OneFieldFriedrichs d m) :
    IsFullyCoercive sys ↔ ∃ μ₀ > 0, ∀ᵐ x ∂volume.restrict sys.Ω, ∀ v : m → ℝ,
      2 * μ₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((sys.G x + (sys.G x)ᵀ + matDiv sys.A x) *ᵥ v) := Iff.rfl

@[simp, grind =]
theorem isFullyCoercive_iff {d : ℕ} {m : Type*} [Fintype m] (sys : OneFieldFriedrichs d m) :
    IsFullyCoercive sys ↔ ∃ μ₀ > 0, ∀ᵐ x ∂volume.restrict sys.Ω, ∀ v : m → ℝ,
      2 * μ₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((sys.G x + (sys.G x)ᵀ + matDiv sys.A x) *ᵥ v) := Iff.rfl

end OneFieldSystem

/-! ### Two-Field Friedrichs' Systems and Partial Coercivity -/

section TwoFieldSystem

private lemma aestronglyMeasurable_fromBlocks {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m₁ m₂ n₁ n₂ : Type*} {A₁₁ : α → Matrix m₁ n₁ ℝ} {A₁₂ : α → Matrix m₁ n₂ ℝ}
    {A₂₁ : α → Matrix m₂ n₁ ℝ} {A₂₂ : α → Matrix m₂ n₂ ℝ}
    (h₁₁ : AEStronglyMeasurable A₁₁ μ) (h₁₂ : AEStronglyMeasurable A₁₂ μ)
    (h₂₁ : AEStronglyMeasurable A₂₁ μ) (h₂₂ : AEStronglyMeasurable A₂₂ μ) :
    AEStronglyMeasurable (fun x ↦ Matrix.fromBlocks (A₁₁ x) (A₁₂ x) (A₂₁ x) (A₂₂ x)) μ := by
  have hcont : Continuous (fun p : Matrix m₁ n₁ ℝ × Matrix m₁ n₂ ℝ × Matrix m₂ n₁ ℝ ×
      Matrix m₂ n₂ ℝ ↦ Matrix.fromBlocks p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    cases i with
    | inl i => cases j with
      | inl j => exact (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
      | inr j => exact (continuous_apply j).comp ((continuous_apply i).comp
          (continuous_fst.comp continuous_snd))
    | inr i => cases j with
      | inl j => exact (continuous_apply j).comp ((continuous_apply i).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      | inr j => exact (continuous_apply j).comp ((continuous_apply i).comp
          (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  exact hcont.comp_aestronglyMeasurable (h₁₁.prodMk (h₁₂.prodMk (h₂₁.prodMk h₂₂)))

private lemma aestronglyMeasurable_transpose {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {m n : Type*} {A : α → Matrix m n ℝ} (hA : AEStronglyMeasurable A μ) :
    AEStronglyMeasurable (fun x ↦ (A x)ᵀ) μ :=
  (continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_apply i).comp (continuous_apply j) :
      Continuous (Matrix.transpose : Matrix m n ℝ → Matrix n m ℝ)).comp_aestronglyMeasurable hA

private lemma norm_fromBlocks_le {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (M₁₁ : Matrix m₁ n₁ ℝ) (M₁₂ : Matrix m₁ n₂ ℝ)
    (M₂₁ : Matrix m₂ n₁ ℝ) (M₂₂ : Matrix m₂ n₂ ℝ) :
    ‖Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂‖ ≤ max (max ‖M₁₁‖ ‖M₁₂‖) (max ‖M₂₁‖ ‖M₂₂‖) := by
  refine (Matrix.norm_le_iff (by positivity)).2 fun i j ↦ ?_
  cases i with
  | inl i => cases j with
    | inl j => simpa only [Matrix.fromBlocks_apply₁₁] using
        (Matrix.norm_apply_le_norm M₁₁).trans ((le_max_left _ _).trans (le_max_left _ _))
    | inr j => simpa only [Matrix.fromBlocks_apply₁₂] using
        (Matrix.norm_apply_le_norm M₁₂).trans ((le_max_right _ _).trans (le_max_left _ _))
  | inr i => cases j with
    | inl j => simpa only [Matrix.fromBlocks_apply₂₁] using
        (Matrix.norm_apply_le_norm M₂₁).trans ((le_max_left _ _).trans (le_max_right _ _))
    | inr j => simpa only [Matrix.fromBlocks_apply₂₂] using
        (Matrix.norm_apply_le_norm M₂₂).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Abstract two-field Friedrichs' PDE system on `Fin mSigma ⊕ Fin mU` satisfying `(A.1)–(A.3)`,
`(A.5)`, and `(A.6)`. -/
structure TwoFieldFriedrichs (d mSigma mU : ℕ) where
  /-- Spatial domain `Ω ⊂ ℝ^d`. -/
  Ω : Set (EuclideanSpace ℝ (Fin d))
  /-- Reaction block `G^{σσ}`. -/
  Gss : EuclideanSpace ℝ (Fin d) → Matrix (Fin mSigma) (Fin mSigma) ℝ
  /-- Reaction block `G^{σu}`. -/
  Gsu : EuclideanSpace ℝ (Fin d) → Matrix (Fin mSigma) (Fin mU) ℝ
  /-- Reaction block `G^{uσ}`. -/
  Gus : EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mSigma) ℝ
  /-- Reaction block `G^{uu}`. -/
  Guu : EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ
  /-- Flux block `A_k^{σσ}`. -/
  Ass : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin mSigma) (Fin mSigma) ℝ
  /-- Coupling flux block `B_k`. -/
  B : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin mSigma) (Fin mU) ℝ
  /-- Flux block `C_k`. -/
  C : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin mU) (Fin mU) ℝ
  /-- Measurability of `G^{σσ}`. -/
  Gss_meas : AEStronglyMeasurable Gss (volume.restrict Ω)
  /-- Essential boundedness of `G^{σσ}`. -/
  Gss_bdd : ∃ M, ∀ᵐ x ∂volume.restrict Ω, ‖Gss x‖ ≤ M
  /-- Measurability of `G^{σu}`. -/
  Gsu_meas : AEStronglyMeasurable Gsu (volume.restrict Ω)
  /-- Essential boundedness of `G^{σu}`. -/
  Gsu_bdd : ∃ M, ∀ᵐ x ∂volume.restrict Ω, ‖Gsu x‖ ≤ M
  /-- Measurability of `G^{uσ}`. -/
  Gus_meas : AEStronglyMeasurable Gus (volume.restrict Ω)
  /-- Essential boundedness of `G^{uσ}`. -/
  Gus_bdd : ∃ M, ∀ᵐ x ∂volume.restrict Ω, ‖Gus x‖ ≤ M
  /-- Measurability of `G^{uu}`. -/
  Guu_meas : AEStronglyMeasurable Guu (volume.restrict Ω)
  /-- Essential boundedness of `G^{uu}`. -/
  Guu_bdd : ∃ M, ∀ᵐ x ∂volume.restrict Ω, ‖Guu x‖ ≤ M
  /-- Measurability of `B_k`. -/
  B_meas : ∀ k, AEStronglyMeasurable (B k) (volume.restrict Ω)
  /-- Essential boundedness of `B_k`. -/
  B_bdd : ∀ k, ∃ M, ∀ᵐ x ∂volume.restrict Ω, ‖B k x‖ ≤ M
  /-- Essential boundedness of `∑ k, ∂_k B_k`. -/
  divB_bdd : ∃ M, ∀ᵐ x ∂volume.restrict Ω, ‖matDiv B x‖ ≤ M
  /-- Measurability of `C_k`. -/
  C_meas : ∀ k, AEStronglyMeasurable (C k) (volume.restrict Ω)
  /-- Essential boundedness of `C_k`. -/
  C_bdd : ∀ k, ∃ M, ∀ᵐ x ∂volume.restrict Ω, ‖C k x‖ ≤ M
  /-- Essential boundedness of `∑ k, ∂_k C_k`. -/
  divC_bdd : ∃ M, ∀ᵐ x ∂volume.restrict Ω, ‖matDiv C x‖ ≤ M
  /-- Almost everywhere symmetry of `C_k` (`(A.3)`). -/
  C_symm : ∀ k, ∀ᵐ x ∂volume.restrict Ω, (C k x).IsHermitian
  /-- Assumption `(A.5)`: `A_k^{σσ} = 0`. -/
  Ass_eq_zero : Ass = 0
  /-- Assumption `(A.6)`: uniform coercivity `G^{σσ} ≥ k₀ I` a.e. on `Ω`. -/
  Gss_coercive : ∃ k₀ > 0, ∀ᵐ x ∂volume.restrict Ω, ∀ v : Fin mSigma → ℝ,
    k₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Gss x *ᵥ v)

variable {d mSigma mU : ℕ} (sys : TwoFieldFriedrichs d mSigma mU)

/-- Transfer of `(A.1)` measurability for `TwoFieldFriedrichs`. -/
theorem TwoFieldFriedrichs.toOneField_G_meas :
    AEStronglyMeasurable
      (fun x ↦ Matrix.fromBlocks (sys.Gss x) (sys.Gsu x) (sys.Gus x) (sys.Guu x))
      (volume.restrict sys.Ω) :=
  aestronglyMeasurable_fromBlocks sys.Gss_meas sys.Gsu_meas sys.Gus_meas sys.Guu_meas

/-- Transfer of `(A.1)` essential boundedness for `TwoFieldFriedrichs`. -/
theorem TwoFieldFriedrichs.toOneField_G_bdd :
    ∃ C, ∀ᵐ x ∂volume.restrict sys.Ω,
      ‖Matrix.fromBlocks (sys.Gss x) (sys.Gsu x) (sys.Gus x) (sys.Guu x)‖ ≤ C := by
  obtain ⟨M₁₁, h₁₁⟩ := sys.Gss_bdd; obtain ⟨M₁₂, h₁₂⟩ := sys.Gsu_bdd
  obtain ⟨M₂₁, h₂₁⟩ := sys.Gus_bdd; obtain ⟨M₂₂, h₂₂⟩ := sys.Guu_bdd
  refine ⟨max (max M₁₁ M₁₂) (max M₂₁ M₂₂), ?_⟩
  filter_upwards [h₁₁, h₁₂, h₂₁, h₂₂] with x hx₁₁ hx₁₂ hx₂₁ hx₂₂
  exact (norm_fromBlocks_le _ _ _ _).trans (by gcongr)

/-- Transfer of `(A.2)` measurability for `TwoFieldFriedrichs`. -/
theorem TwoFieldFriedrichs.toOneField_A_meas (k : Fin d) :
    AEStronglyMeasurable
      (fun x ↦ Matrix.fromBlocks (sys.Ass k x) (sys.B k x) (sys.B k x)ᵀ (sys.C k x))
      (volume.restrict sys.Ω) := by
  have hAss : AEStronglyMeasurable (sys.Ass k) (volume.restrict sys.Ω) := by
    have hz : sys.Ass k = 0 := by simp [sys.Ass_eq_zero]
    rw [hz]; exact aestronglyMeasurable_const
  exact aestronglyMeasurable_fromBlocks hAss (sys.B_meas k)
    (aestronglyMeasurable_transpose (sys.B_meas k)) (sys.C_meas k)

/-- Transfer of `(A.2)` essential boundedness for `TwoFieldFriedrichs`. -/
theorem TwoFieldFriedrichs.toOneField_A_bdd (k : Fin d) :
    ∃ C, ∀ᵐ x ∂volume.restrict sys.Ω,
      ‖Matrix.fromBlocks (sys.Ass k x) (sys.B k x) (sys.B k x)ᵀ (sys.C k x)‖ ≤ C := by
  obtain ⟨MB, hB⟩ := sys.B_bdd k; obtain ⟨MC, hC⟩ := sys.C_bdd k
  refine ⟨max (max 0 MB) (max MB MC), ?_⟩
  filter_upwards [hB, hC] with x hxB hxC
  rw [show sys.Ass k x = 0 by simp [sys.Ass_eq_zero]]
  refine (norm_fromBlocks_le _ _ _ _).trans ?_
  have hB' : ‖(sys.B k x)ᵀ‖ ≤ MB := by simpa only [Matrix.norm_transpose] using hxB
  have h0 : ‖(0 : Matrix (Fin mSigma) (Fin mSigma) ℝ)‖ ≤ 0 := by simp
  gcongr

/-- Transfer of `(A.2)` divergence boundedness for `TwoFieldFriedrichs`. -/
theorem TwoFieldFriedrichs.toOneField_divA_bdd :
    ∃ C, ∀ᵐ x ∂volume.restrict sys.Ω,
      ‖matDiv (fun k y ↦
        Matrix.fromBlocks (sys.Ass k y) (sys.B k y) (sys.B k y)ᵀ (sys.C k y)) x‖ ≤ C := by
  obtain ⟨MB, hB⟩ := sys.divB_bdd; obtain ⟨MC, hC⟩ := sys.divC_bdd
  refine ⟨max (max 0 MB) (max MB MC), ?_⟩
  filter_upwards [hB, hC] with x hxB hxC
  have hAss0 : matDiv sys.Ass x = 0 :=
    matDiv_const (fun k ↦ ⟨0, fun y ↦ by simp [sys.Ass_eq_zero]⟩) x
  rw [matDiv_fromBlocks, hAss0, matDiv_transpose]
  refine (norm_fromBlocks_le _ _ _ _).trans ?_
  have hB' : ‖(matDiv sys.B x)ᵀ‖ ≤ MB := by simpa only [Matrix.norm_transpose] using hxB
  have h0 : ‖(0 : Matrix (Fin mSigma) (Fin mSigma) ℝ)‖ ≤ 0 := by simp
  gcongr

/-- Transfer of `(A.3)` symmetry for `TwoFieldFriedrichs`. -/
theorem TwoFieldFriedrichs.toOneField_A_symm (k : Fin d) :
    ∀ᵐ x ∂volume.restrict sys.Ω,
      (Matrix.fromBlocks (sys.Ass k x) (sys.B k x) (sys.B k x)ᵀ (sys.C k x)).IsHermitian := by
  filter_upwards [sys.C_symm k] with x hxC
  rw [show sys.Ass k x = 0 by simp [sys.Ass_eq_zero], Matrix.IsHermitian,
    Matrix.fromBlocks_conjTranspose]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_zero,
    Matrix.transpose_transpose]
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial (sys.C k x), hxC.eq]

/-- Assembly of a `TwoFieldFriedrichs` system into a `OneFieldFriedrichs` system on
`Fin mSigma ⊕ Fin mU`, transferring `(A.1)–(A.3)`. -/
def TwoFieldFriedrichs.toOneField : OneFieldFriedrichs d (Fin mSigma ⊕ Fin mU) where
  Ω := sys.Ω
  G x := Matrix.fromBlocks (sys.Gss x) (sys.Gsu x) (sys.Gus x) (sys.Guu x)
  A k x := Matrix.fromBlocks (sys.Ass k x) (sys.B k x) (sys.B k x)ᵀ (sys.C k x)
  G_meas := sys.toOneField_G_meas; G_bdd := sys.toOneField_G_bdd
  A_meas := sys.toOneField_A_meas; A_bdd := sys.toOneField_A_bdd
  divA_bdd := sys.toOneField_divA_bdd; A_symm := sys.toOneField_A_symm

@[simp]
theorem TwoFieldFriedrichs.toOneField_Ω : sys.toOneField.Ω = sys.Ω := rfl

/-- Definitional block representation of `sys.toOneField.G x`. -/
theorem TwoFieldFriedrichs.toOneField_G_def (x : EuclideanSpace ℝ (Fin d)) :
    sys.toOneField.G x = Matrix.fromBlocks (sys.Gss x) (sys.Gsu x) (sys.Gus x) (sys.Guu x) := rfl

/-- Definitional block representation of `sys.toOneField.A k x`. -/
theorem TwoFieldFriedrichs.toOneField_A_def (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    sys.toOneField.A k x =
      Matrix.fromBlocks (sys.Ass k x) (sys.B k x) (sys.B k x)ᵀ (sys.C k x) := rfl

@[simp]
theorem TwoFieldFriedrichs.toOneField_G_mulVec (x : EuclideanSpace ℝ (Fin d))
    (σ : Fin mSigma → ℝ) (u : Fin mU → ℝ) :
    sys.toOneField.G x *ᵥ Sum.elim σ u =
      Sum.elim (sys.Gss x *ᵥ σ + sys.Gsu x *ᵥ u) (sys.Gus x *ᵥ σ + sys.Guu x *ᵥ u) := by
  rw [toOneField_G_def, Matrix.fromBlocks_mulVec]; rfl

@[simp]
theorem TwoFieldFriedrichs.toOneField_A_mulVec (k : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (σ : Fin mSigma → ℝ) (u : Fin mU → ℝ) :
    sys.toOneField.A k x *ᵥ Sum.elim σ u =
      Sum.elim (sys.B k x *ᵥ u) ((sys.B k x)ᵀ *ᵥ σ + sys.C k x *ᵥ u) := by
  rw [toOneField_A_def, show sys.Ass k x = 0 by simp [sys.Ass_eq_zero], Matrix.fromBlocks_mulVec]
  simp

/-- Block formula for `matDiv sys.toOneField.A x`. -/
theorem TwoFieldFriedrichs.matDiv_toOneField_A (x : EuclideanSpace ℝ (Fin d)) :
    matDiv sys.toOneField.A x =
      Matrix.fromBlocks 0 (matDiv sys.B x) (matDiv sys.B x)ᵀ (matDiv sys.C x) := by
  have hAss0 : matDiv sys.Ass x = 0 :=
    matDiv_const (fun k ↦ ⟨0, fun y ↦ by simp [sys.Ass_eq_zero]⟩) x
  change matDiv (fun k y ↦ Matrix.fromBlocks (sys.Ass k y) (sys.B k y) (sys.B k y)ᵀ
    (sys.C k y)) x = _
  rw [matDiv_fromBlocks, hAss0, matDiv_transpose]

/-- Partial coercivity assumption `(A4.a)` (corrected with `matDiv`). -/
def IsPartiallyCoercive : Prop :=
  ∃ μ₀ > 0, ∀ᵐ x ∂volume.restrict sys.Ω, ∀ z : Fin mSigma ⊕ Fin mU → ℝ,
    2 * μ₀ * ((z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl)) ≤
      z ⬝ᵥ ((sys.toOneField.G x + (sys.toOneField.G x)ᵀ + matDiv sys.toOneField.A x) *ᵥ z)

/-- Definitional characterization of `IsPartiallyCoercive`. -/
theorem isPartiallyCoercive_def :
    IsPartiallyCoercive sys ↔
      ∃ μ₀ > 0, ∀ᵐ x ∂volume.restrict sys.Ω, ∀ z : Fin mSigma ⊕ Fin mU → ℝ,
        2 * μ₀ * ((z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl)) ≤
          z ⬝ᵥ ((sys.toOneField.G x + (sys.toOneField.G x)ᵀ + matDiv sys.toOneField.A x) *ᵥ z) :=
  Iff.rfl

@[simp, grind =]
theorem isPartiallyCoercive_iff :
    IsPartiallyCoercive sys ↔
      ∃ μ₀ > 0, ∀ᵐ x ∂volume.restrict sys.Ω, ∀ z : Fin mSigma ⊕ Fin mU → ℝ,
        2 * μ₀ * ((z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl)) ≤
          z ⬝ᵥ ((sys.toOneField.G x + (sys.toOneField.G x)ᵀ + matDiv sys.toOneField.A x) *ᵥ z) :=
  Iff.rfl

/-- Assumption `(A4.b)`: `G^{σu} = 0`, `G^{uσ} = 0`, and constant coupling matrices `B_k`. -/
def HasConstantBAndZeroOffDiagG : Prop :=
  sys.Gsu = 0 ∧ sys.Gus = 0 ∧
    ∀ k : Fin d, ∃ B₀ : Matrix (Fin mSigma) (Fin mU) ℝ, ∀ x, sys.B k x = B₀

/-- Definitional characterization of `HasConstantBAndZeroOffDiagG`. -/
theorem hasConstantBAndZeroOffDiagG_def :
    HasConstantBAndZeroOffDiagG sys ↔
      sys.Gsu = 0 ∧ sys.Gus = 0 ∧
        ∀ k : Fin d, ∃ B₀ : Matrix (Fin mSigma) (Fin mU) ℝ, ∀ x, sys.B k x = B₀ := Iff.rfl

@[simp, grind =]
theorem hasConstantBAndZeroOffDiagG_iff :
    HasConstantBAndZeroOffDiagG sys ↔
      sys.Gsu = 0 ∧ sys.Gus = 0 ∧
        ∀ k : Fin d, ∃ B₀ : Matrix (Fin mSigma) (Fin mU) ℝ, ∀ x, sys.B k x = B₀ := Iff.rfl

/-- Literal reading of `(A4.a)` from `2_Friedrichs_System.tex` using `∑ k, A_k` without `∂_k`. -/
def IsPartiallyCoerciveLiteral : Prop :=
  ∃ μ₀ > 0, ∀ᵐ x ∂volume.restrict sys.Ω, ∀ z : Fin mSigma ⊕ Fin mU → ℝ,
    2 * μ₀ * ((z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl)) ≤
      z ⬝ᵥ ((sys.toOneField.G x + (sys.toOneField.G x)ᵀ +
        ∑ k : Fin d, sys.toOneField.A k x) *ᵥ z)

/-- Definitional characterization of `IsPartiallyCoerciveLiteral`. -/
theorem isPartiallyCoerciveLiteral_def :
    IsPartiallyCoerciveLiteral sys ↔
      ∃ μ₀ > 0, ∀ᵐ x ∂volume.restrict sys.Ω, ∀ z : Fin mSigma ⊕ Fin mU → ℝ,
        2 * μ₀ * ((z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl)) ≤
          z ⬝ᵥ ((sys.toOneField.G x + (sys.toOneField.G x)ᵀ +
            ∑ k : Fin d, sys.toOneField.A k x) *ᵥ z) := Iff.rfl

@[simp, grind =]
theorem isPartiallyCoerciveLiteral_iff :
    IsPartiallyCoerciveLiteral sys ↔
      ∃ μ₀ > 0, ∀ᵐ x ∂volume.restrict sys.Ω, ∀ z : Fin mSigma ⊕ Fin mU → ℝ,
        2 * μ₀ * ((z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl)) ≤
          z ⬝ᵥ ((sys.toOneField.G x + (sys.toOneField.G x)ᵀ +
            ∑ k : Fin d, sys.toOneField.A k x) *ᵥ z) := Iff.rfl

/-- Full coercivity `(A.4)` of `sys.toOneField` implies partial coercivity `(A4.a)` of `sys`. -/
theorem IsPartiallyCoercive.of_isFullyCoercive {sys : TwoFieldFriedrichs d mSigma mU}
    (hfull : IsFullyCoercive sys.toOneField) : IsPartiallyCoercive sys := by
  obtain ⟨μ₀, hμ₀, hcoerc⟩ := hfull
  rw [TwoFieldFriedrichs.toOneField_Ω] at hcoerc
  refine ⟨μ₀, hμ₀, ?_⟩
  filter_upwards [hcoerc] with x hx z
  have hsplit : z ⬝ᵥ z =
      (z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl) + (z ∘ Sum.inr) ⬝ᵥ (z ∘ Sum.inr) := by
    simp [dotProduct, Fintype.sum_sum_type]
  have hinr : 0 ≤ (z ∘ Sum.inr) ⬝ᵥ (z ∘ Sum.inr) := by
    simpa only [star_trivial] using dotProduct_self_star_nonneg (z ∘ Sum.inr)
  exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (hx z)

end TwoFieldSystem

/-! ### Boundary Admissibility and Two-Field Boundary Operators -/

section BoundaryAdmissibility

/-- Friedrichs' abstract boundary admissibility conditions `(M1)–(M2)`. -/
def IsAdmissibleBdryOp {m : Type*} [Fintype m] (A_n M : Matrix m m ℝ) : Prop :=
  IsQuadNonneg M ∧
    LinearMap.ker (A_n - M).mulVecLin ⊔ LinearMap.ker (A_n + M).mulVecLin = ⊤

/-- Definitional characterization of `IsAdmissibleBdryOp`. -/
theorem isAdmissibleBdryOp_def {m : Type*} [Fintype m] (A_n M : Matrix m m ℝ) :
    IsAdmissibleBdryOp A_n M ↔
      IsQuadNonneg M ∧
        LinearMap.ker (A_n - M).mulVecLin ⊔ LinearMap.ker (A_n + M).mulVecLin = ⊤ := Iff.rfl

/-- Equivalence characterization of `IsAdmissibleBdryOp`. -/
theorem isAdmissibleBdryOp_iff {m : Type*} [Fintype m] (A_n M : Matrix m m ℝ) :
    IsAdmissibleBdryOp A_n M ↔
      IsQuadNonneg M ∧
        LinearMap.ker (A_n - M).mulVecLin ⊔ LinearMap.ker (A_n + M).mulVecLin = ⊤ := Iff.rfl

section AbsAdmissible

attribute [local instance] Classical.decEq

/-- For any Hermitian matrix `A_n`, `M = CFC.abs A_n` is an admissible boundary operator. -/
theorem isAdmissibleBdryOp_cfc_abs {m : Type*} [Fintype m]
    {A_n : Matrix m m ℝ} (hA : A_n.IsHermitian) :
    IsAdmissibleBdryOp A_n (CFC.abs A_n) := by
  refine ⟨IsQuadNonneg.of_posSemidef (Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg A_n)), ?_⟩
  let U : Matrix m m ℝ := (hA.eigenvectorUnitary : Matrix m m ℝ)
  let lam : m → ℝ := hA.eigenvalues
  let M₀ : Matrix m m ℝ := U * Matrix.diagonal (fun i ↦ |lam i|) * Uᴴ
  have hU_mem := hA.eigenvectorUnitary.prop
  have hUU_conj : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU_mem
  have hU_conj_U : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU_mem
  have hM₀_psd : M₀.PosSemidef :=
    (Matrix.PosSemidef.diagonal fun i ↦ abs_nonneg (lam i)).mul_mul_conjTranspose_same U
  have hA_eq : A_n = U * Matrix.diagonal lam * Uᴴ := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using hA.spectral_theorem
  have hdiag_conj : ∀ d₁ d₂ : m → ℝ,
      (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ) =
        U * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * Uᴴ := fun d₁ d₂ ↦ by
    calc
      (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ)
          = U * Matrix.diagonal d₁ * (Uᴴ * U) * Matrix.diagonal d₂ * Uᴴ := by
              simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Uᴴ := by
              rw [hU_conj_U, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ d₁ i * d₂ i) * Uᴴ := by
              rw [Matrix.diagonal_mul_diagonal]
  have hM₀_sq : M₀ * M₀ = A_nᴴ * A_n := by
    have hsq_fn : (fun i ↦ |lam i| * |lam i|) = fun i ↦ lam i * lam i :=
      funext fun i ↦ abs_mul_abs_self (lam i)
    rw [hA.eq, hdiag_conj (fun i ↦ |lam i|) (fun i ↦ |lam i|), hsq_fn]
    conv_rhs => rw [hA_eq, hdiag_conj lam lam]
  rw [cfc_abs_eq_of_posSemidef_sq hM₀_psd hM₀_sq, eq_top_iff]
  intro x _
  let y : m → ℝ := Uᴴ *ᵥ x
  let y₁ : m → ℝ := fun i ↦ if 0 ≤ lam i then y i else 0
  let y₂ : m → ℝ := fun i ↦ if lam i < 0 then y i else 0
  have hy_sum : y₁ + y₂ = y := by
    ext i; simp only [Pi.add_apply, y₁, y₂]
    by_cases h : 0 ≤ lam i
    · simp [h, not_lt_of_ge h]
    · simp [h, lt_of_not_ge h]
  have hx_sum : x = U *ᵥ y₁ + U *ᵥ y₂ := by
    have h1 : (U * Uᴴ) *ᵥ x = U *ᵥ y := by dsimp [y]; simp only [Matrix.mulVec_mulVec]
    calc
      x = (1 : Matrix m m ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (U * Uᴴ) *ᵥ x := by rw [hUU_conj]
      _ = U *ᵥ (y₁ + y₂) := by rw [h1, ← hy_sum]
      _ = U *ᵥ y₁ + U *ᵥ y₂ := Matrix.mulVec_add U y₁ y₂
  have hconj_mul : ∀ (D : Matrix m m ℝ) (v : m → ℝ),
      (U * D * Uᴴ) *ᵥ (U *ᵥ v) = U *ᵥ (D *ᵥ v) := fun D v ↦ by
    calc
      (U * D * Uᴴ) *ᵥ (U *ᵥ v) = (U * (D * (Uᴴ * U))) *ᵥ v := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = (U * D) *ᵥ v := by rw [hU_conj_U, Matrix.mul_one]
      _ = U *ᵥ (D *ᵥ v) := by simp only [Matrix.mulVec_mulVec]
  have hx₁ : U *ᵥ y₁ ∈ LinearMap.ker (A_n - M₀).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, hA_eq,
      hconj_mul (Matrix.diagonal lam) y₁,
      hconj_mul (Matrix.diagonal (fun i ↦ |lam i|)) y₁, ← Matrix.mulVec_sub]
    have hzero : Matrix.diagonal lam *ᵥ y₁ - Matrix.diagonal (fun i ↦ |lam i|) *ᵥ y₁ = 0 := by
      ext i; simp only [Pi.sub_apply, Matrix.mulVec_diagonal, Pi.zero_apply, y₁]
      by_cases h : 0 ≤ lam i <;> simp [h, abs_of_nonneg]
    rw [hzero, Matrix.mulVec_zero]
  have hx₂ : U *ᵥ y₂ ∈ LinearMap.ker (A_n + M₀).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec, hA_eq,
      hconj_mul (Matrix.diagonal lam) y₂,
      hconj_mul (Matrix.diagonal (fun i ↦ |lam i|)) y₂, ← Matrix.mulVec_add]
    have hzero : Matrix.diagonal lam *ᵥ y₂ + Matrix.diagonal (fun i ↦ |lam i|) *ᵥ y₂ = 0 := by
      ext i; simp only [Pi.add_apply, Matrix.mulVec_diagonal, Pi.zero_apply, y₂]
      by_cases h : lam i < 0
      · simp [h, abs_of_neg h]
      · simp [h]
    rw [hzero, Matrix.mulVec_zero]
  rw [hx_sum]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hx₁) (Submodule.mem_sup_right hx₂)

end AbsAdmissible

variable {d mSigma mU : ℕ}

/-- Two-field boundary matrix `M = [[0, -α B], [α Bᵀ, Muu]]`. -/
def twoFieldBdryOp (α : ℝ) (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (Muu : Matrix (Fin mU) (Fin mU) ℝ) :
    Matrix (Fin mSigma ⊕ Fin mU) (Fin mSigma ⊕ Fin mU) ℝ :=
  Matrix.fromBlocks 0 (-α • B) (α • Bᵀ) Muu

/-- Definitional equation for `twoFieldBdryOp`. -/
theorem twoFieldBdryOp_def (α : ℝ) (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (Muu : Matrix (Fin mU) (Fin mU) ℝ) :
    twoFieldBdryOp α B Muu = Matrix.fromBlocks 0 (-α • B) (α • Bᵀ) Muu := rfl

@[simp] theorem twoFieldBdryOp_toBlocks₁₁ (α : ℝ) (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (Muu : Matrix (Fin mU) (Fin mU) ℝ) : (twoFieldBdryOp α B Muu).toBlocks₁₁ = 0 := rfl

@[simp] theorem twoFieldBdryOp_toBlocks₁₂ (α : ℝ) (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (Muu : Matrix (Fin mU) (Fin mU) ℝ) : (twoFieldBdryOp α B Muu).toBlocks₁₂ = -α • B := rfl

@[simp] theorem twoFieldBdryOp_toBlocks₂₁ (α : ℝ) (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (Muu : Matrix (Fin mU) (Fin mU) ℝ) : (twoFieldBdryOp α B Muu).toBlocks₂₁ = α • Bᵀ := rfl

@[simp] theorem twoFieldBdryOp_toBlocks₂₂ (α : ℝ) (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (Muu : Matrix (Fin mU) (Fin mU) ℝ) : (twoFieldBdryOp α B Muu).toBlocks₂₂ = Muu := rfl

@[simp]
theorem twoFieldBdryOp_mulVec (α : ℝ) (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (Muu : Matrix (Fin mU) (Fin mU) ℝ) (σ : Fin mSigma → ℝ) (u : Fin mU → ℝ) :
    twoFieldBdryOp α B Muu *ᵥ Sum.elim σ u =
      Sum.elim (-α • (B *ᵥ u)) (α • (Bᵀ *ᵥ σ) + Muu *ᵥ u) := by
  rw [twoFieldBdryOp_def, Matrix.fromBlocks_mulVec]; simp [Matrix.neg_mulVec, Matrix.smul_mulVec]

/-- `IsQuadNonneg (twoFieldBdryOp α B Muu) ↔ IsQuadNonneg Muu`. -/
theorem isQuadNonneg_twoFieldBdryOp_iff (α : ℝ) (B : Matrix (Fin mSigma) (Fin mU) ℝ)
    (Muu : Matrix (Fin mU) (Fin mU) ℝ) :
    IsQuadNonneg (twoFieldBdryOp α B Muu) ↔ IsQuadNonneg Muu := by
  have hquad : ∀ (σ : Fin mSigma → ℝ) (u : Fin mU → ℝ),
      Sum.elim σ u ⬝ᵥ (twoFieldBdryOp α B Muu *ᵥ Sum.elim σ u) = u ⬝ᵥ (Muu *ᵥ u) := fun σ u ↦ by
    rw [twoFieldBdryOp_mulVec, sumElim_dotProduct_sumElim]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [Matrix.dotProduct_mulVec u Bᵀ σ, Matrix.vecMul_transpose, dotProduct_comm (B *ᵥ u) σ]
    ring
  constructor
  · intro hM u; simpa only [hquad 0 u] using hM (Sum.elim 0 u)
  · intro hMuu z
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
    rw [hz, hquad]; exact hMuu (z ∘ Sum.inr)

/-- Admissibility of `twoFieldBdryOp α B Muu` relative to `[[0, B], [Bᵀ, C]]` whenever
`α ∈ {1, -1}`, `B` has injective `mulVec`, and `Muu` is quadratically nonnegative. -/
theorem isAdmissibleBdryOp_twoFieldBdryOp {α : ℝ} (hα : α = 1 ∨ α = -1)
    {B : Matrix (Fin mSigma) (Fin mU) ℝ} (hB : Function.Injective B.mulVec)
    (C : Matrix (Fin mU) (Fin mU) ℝ)
    {Muu : Matrix (Fin mU) (Fin mU) ℝ} (hMuu : IsQuadNonneg Muu) :
    IsAdmissibleBdryOp (Matrix.fromBlocks 0 B Bᵀ C) (twoFieldBdryOp α B Muu) := by
  refine ⟨(isQuadNonneg_twoFieldBdryOp_iff α B Muu).mpr hMuu, ?_⟩
  have hBtB_pd : (Bᵀ * B).PosDef := by
    have heq : Bᴴ * B = Bᵀ * B := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    simpa only [heq] using Matrix.PosDef.conjTranspose_mul_self B hB
  have hBtB_mul_inv : (Bᵀ * B) * (Bᵀ * B)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hBtB_pd.isUnit)
  have hcancel : ∀ w : Fin mU → ℝ,
      Bᵀ *ᵥ (-(1 / 2 : ℝ) • (B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ w))) = -(1 / 2 : ℝ) • w := fun w ↦ by
    rw [Matrix.mulVec_smul]; congr 1
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hBtB_mul_inv, Matrix.one_mulVec]
  rw [eq_top_iff]; intro z _
  let σ : Fin mSigma → ℝ := z ∘ Sum.inl; let u : Fin mU → ℝ := z ∘ Sum.inr
  have hz_eq : z = Sum.elim σ u := by ext (i | j) <;> rfl
  rcases hα with rfl | rfl
  · let σ' : Fin mSigma → ℝ := -(1 / 2 : ℝ) • (B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ ((C + Muu) *ᵥ u)))
    have hker₁ : Sum.elim (σ - σ') 0 ∈
        LinearMap.ker (Matrix.fromBlocks 0 B Bᵀ C - twoFieldBdryOp 1 B Muu).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.fromBlocks_mulVec,
        twoFieldBdryOp_mulVec]; ext (i | j) <;> simp
    have hker₂ : Sum.elim σ' u ∈
        LinearMap.ker (Matrix.fromBlocks 0 B Bᵀ C + twoFieldBdryOp 1 B Muu).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.fromBlocks_mulVec,
        twoFieldBdryOp_mulVec]
      have hsolve : Bᵀ *ᵥ σ' + C *ᵥ u + (1 • (Bᵀ *ᵥ σ') + Muu *ᵥ u) = 0 := by
        rw [one_smul, hcancel ((C + Muu) *ᵥ u), Matrix.add_mulVec]
        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
      ext (i | j)
      · simp
      · simpa [σ', Matrix.add_mulVec] using congrFun hsolve j
    rw [hz_eq, show Sum.elim σ u = Sum.elim (σ - σ') 0 + Sum.elim σ' u by ext (i | j) <;> simp]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hker₁) (Submodule.mem_sup_right hker₂)
  · let σ' : Fin mSigma → ℝ := -(1 / 2 : ℝ) • (B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ ((C - Muu) *ᵥ u)))
    have hker₁ : Sum.elim σ' u ∈
        LinearMap.ker (Matrix.fromBlocks 0 B Bᵀ C - twoFieldBdryOp (-1) B Muu).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.fromBlocks_mulVec,
        twoFieldBdryOp_mulVec]
      have hsolve : Bᵀ *ᵥ σ' + C *ᵥ u - ((-1 : ℝ) • (Bᵀ *ᵥ σ') + Muu *ᵥ u) = 0 := by
        rw [hcancel ((C - Muu) *ᵥ u), Matrix.sub_mulVec]
        ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        ring
      ext (i | j)
      · simp
      · simpa [σ', Matrix.sub_mulVec] using congrFun hsolve j
    have hker₂ : Sum.elim (σ - σ') 0 ∈
        LinearMap.ker (Matrix.fromBlocks 0 B Bᵀ C + twoFieldBdryOp (-1) B Muu).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.fromBlocks_mulVec,
        twoFieldBdryOp_mulVec]; ext (i | j) <;> simp
    rw [hz_eq, show Sum.elim σ u = Sum.elim σ' u + Sum.elim (σ - σ') 0 by ext (i | j) <;> simp]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hker₁) (Submodule.mem_sup_right hker₂)

/-- Specialization of `isAdmissibleBdryOp_twoFieldBdryOp` to `Muu = (2 * ρ) • 1 + C`. -/
theorem isAdmissibleBdryOp_twoFieldBdryOp_add_smul {α ρ : ℝ} (hα : α = 1 ∨ α = -1)
    {B : Matrix (Fin mSigma) (Fin mU) ℝ} (hB : Function.Injective B.mulVec)
    (C : Matrix (Fin mU) (Fin mU) ℝ)
    (hC : IsQuadNonneg ((2 * ρ) • (1 : Matrix (Fin mU) (Fin mU) ℝ) + C)) :
    IsAdmissibleBdryOp (Matrix.fromBlocks 0 B Bᵀ C)
      (twoFieldBdryOp α B ((2 * ρ) • (1 : Matrix (Fin mU) (Fin mU) ℝ) + C)) :=
  isAdmissibleBdryOp_twoFieldBdryOp hα hB C hC

/-- Specialization of `isAdmissibleBdryOp_twoFieldBdryOp` using `JointlyInjectiveCol` on `B`. -/
theorem isAdmissibleBdryOp_twoFieldBdryOp_of_jointlyInjectiveCol {α : ℝ} (hα : α = 1 ∨ α = -1)
    {B : Fin d → Matrix (Fin mSigma) (Fin mU) ℝ} (hB : JointlyInjectiveCol B)
    {n : Fin d → ℝ} (hn : n ≠ 0) (C : Matrix (Fin mU) (Fin mU) ℝ)
    {Muu : Matrix (Fin mU) (Fin mU) ℝ} (hMuu : IsQuadNonneg Muu) :
    IsAdmissibleBdryOp (Matrix.fromBlocks 0 (∑ k, n k • B k) (∑ k, n k • B k)ᵀ C)
      (twoFieldBdryOp α (∑ k, n k • B k) Muu) :=
  isAdmissibleBdryOp_twoFieldBdryOp hα
    ((injective_iff_map_eq_zero (∑ k, n k • B k).mulVecLin).mpr fun u hu ↦
      ker_sum_smul_eq_bot_of_jointlyInjectiveCol hB n hn u hu) C hMuu

end BoundaryAdmissibility

/-! ### Model PDE Instantiations -/

section ModelSystems

private lemma dotProduct_self_pos_of_ne_zero {m : Type*} [Fintype m] {v : m → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (by simpa only [star_trivial] using dotProduct_self_star_nonneg v)
    (fun h0 ↦ hv (dotProduct_self_eq_zero.mp h0.symm))

private lemma posDef_of_lower_bound {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsHermitian) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ v : Fin d → ℝ, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K *ᵥ v)) : K.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hK, fun v hv ↦ ?_⟩
  rw [star_trivial]; exact lt_of_lt_of_le (mul_pos hc₀ (dotProduct_self_pos_of_ne_zero hv)) (hlow v)

private lemma norm_inv_le_of_lower_bound {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsHermitian) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ v : Fin d → ℝ, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K *ᵥ v)) : ‖K⁻¹‖ ≤ 1 / c₀ := by
  have hKKinv : K * K⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_of_lower_bound hK hc₀ hlow).isUnit)
  refine (Matrix.norm_le_iff (by positivity)).2 fun i j ↦ ?_
  let w : Fin d → ℝ := K⁻¹ *ᵥ Pi.single j 1
  have hKw : K *ᵥ w = Pi.single j 1 := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, hKKinv, Matrix.one_mulVec]
  have hw_low : c₀ * (w ⬝ᵥ w) ≤ w j := by
    have hdot : w ⬝ᵥ (K *ᵥ w) = w j := by rw [hKw, dotProduct_single, mul_one]
    exact hdot ▸ hlow w
  have hw_sq : ∀ k, w k ^ 2 ≤ w ⬝ᵥ w := fun k ↦ by
    simpa only [dotProduct, sq] using
      Finset.single_le_sum (fun a _ ↦ mul_self_nonneg (w a)) (Finset.mem_univ k)
  have hwj_abs : |w j| ≤ 1 / c₀ := by
    by_cases hwj0 : w j = 0
    · simp only [hwj0, abs_zero]; positivity
    · have habs_pos : 0 < |w j| := abs_pos.mpr hwj0
      have h1 : c₀ * |w j| ^ 2 ≤ |w j| := by
        calc c₀ * |w j| ^ 2 = c₀ * w j ^ 2 := by rw [sq_abs]
          _ ≤ c₀ * (w ⬝ᵥ w) := mul_le_mul_of_nonneg_left (hw_sq j) hc₀.le
          _ ≤ |w j| := hw_low.trans (le_abs_self _)
      exact (le_div_iff₀ hc₀).2 (by nlinarith)
  have hdot_le : w ⬝ᵥ w ≤ (1 / c₀) ^ 2 := by
    calc w ⬝ᵥ w ≤ (1 / c₀) / c₀ :=
          (le_div_iff₀' hc₀).2 (hw_low.trans ((le_abs_self _).trans hwj_abs))
      _ = (1 / c₀) ^ 2 := by ring
  have hwi_abs : |w i| ≤ 1 / c₀ :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by rw [sq_abs]; exact (hw_sq i).trans hdot_le)
  have hentry : K⁻¹ i j = w i := by simp [w]
  simpa only [Real.norm_eq_abs, hentry] using hwi_abs

private lemma lower_bound_inv_of_bounds {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.IsHermitian) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hlow : ∀ v : Fin d → ℝ, c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K *ᵥ v))
    (hup : ∀ v : Fin d → ℝ, v ⬝ᵥ (K *ᵥ v) ≤ c₁ * (v ⬝ᵥ v))
    (v : Fin d → ℝ) : (1 / c₁) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (K⁻¹ *ᵥ v) := by
  by_cases hv : v = 0
  · simp [hv]
  have hKKinv : K * K⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_of_lower_bound hK hc₀ hlow).isUnit)
  let w : Fin d → ℝ := K⁻¹ *ᵥ v
  have hKw : K *ᵥ w = v := by dsimp [w]; rw [Matrix.mulVec_mulVec, hKKinv, Matrix.one_mulVec]
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv (by rw [← hKw, hw0, Matrix.mulVec_zero])
  let a : ℝ := w ⬝ᵥ (K *ᵥ w); let b : ℝ := v ⬝ᵥ v
  have ha_eq : a = v ⬝ᵥ (K⁻¹ *ᵥ v) := by dsimp [a, w]; rw [hKw, dotProduct_comm]
  have ha_pos : 0 < a :=
    lt_of_lt_of_le (mul_pos hc₀ (dotProduct_self_pos_of_ne_zero hw_ne)) (hlow w)
  have hb_pos : 0 < b := dotProduct_self_pos_of_ne_zero hv
  have hvw_eq : v ⬝ᵥ (K *ᵥ w) = b := by rw [hKw]
  have hwv_eq : w ⬝ᵥ (K *ᵥ v) = b := by
    have hsym : Kᵀ = K := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.eq
    rw [Matrix.dotProduct_mulVec]; conv_lhs => rw [← hsym]
    rw [Matrix.vecMul_transpose, hKw, dotProduct_comm]
  have hnonneg : 0 ≤ (a • v - b • w) ⬝ᵥ (K *ᵥ (a • v - b • w)) :=
    (mul_nonneg hc₀.le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)).trans (hlow _)
  have hexp : (a • v - b • w) ⬝ᵥ (K *ᵥ (a • v - b • w)) =
      a * (a * (v ⬝ᵥ (K *ᵥ v)) - b ^ 2) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hvw_eq, hwv_eq]
    have ha : w ⬝ᵥ (K *ᵥ w) = a := rfl
    rw [ha]; ring
  rw [hexp] at hnonneg
  have hquad : b ^ 2 ≤ a * (v ⬝ᵥ (K *ᵥ v)) := by nlinarith
  have h1 : b ^ 2 ≤ a * (c₁ * b) := hquad.trans (mul_le_mul_of_nonneg_left (hup v) ha_pos.le)
  have h2 : b ≤ a * c₁ := le_of_mul_le_mul_right (by linarith [h1]) hb_pos
  rw [← ha_eq, one_div, inv_mul_eq_div]; exact (div_le_iff₀ hc₁).2 h2

/-- Pointwise matrix inversion preserves `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_matrix_inv {d : ℕ}
    {κ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hκ : AEStronglyMeasurable κ μ) :
    AEStronglyMeasurable (fun x ↦ (κ x)⁻¹) μ := by
  have heq : (fun x ↦ (κ x)⁻¹) = fun x ↦ ((κ x).det)⁻¹ • (κ x).adjugate := by
    ext x i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  have hdet : AEStronglyMeasurable (fun x ↦ ((κ x).det)⁻¹) μ :=
    (measurable_inv.comp_aemeasurable
      (continuous_id.matrix_det.comp_aestronglyMeasurable hκ).aemeasurable).aestronglyMeasurable
  exact hdet.smul (continuous_id.matrix_adjugate.comp_aestronglyMeasurable hκ)

private lemma replicateCol_mulVec_injective {d : ℕ} {n : Fin d → ℝ} (hn : n ≠ 0) :
    Function.Injective (Matrix.replicateCol (Fin 1) n).mulVec := by
  refine (injective_iff_map_eq_zero (Matrix.replicateCol (Fin 1) n).mulVecLin).mpr fun u hu ↦ ?_
  ext j; fin_cases j; by_contra hu0
  exact hn (funext fun i ↦ (mul_eq_zero.mp (by
    simpa [Matrix.mulVec, Matrix.replicateCol_apply, dotProduct] using congrFun hu i)).resolve_right
    hu0)

private lemma block_diag_G_quad {d : ℕ} (Gss : Matrix (Fin d) (Fin d) ℝ)
    (z : Fin d ⊕ Fin 1 → ℝ) :
    z ⬝ᵥ ((Matrix.fromBlocks Gss (0 : Matrix (Fin d) (Fin 1) ℝ) 0 0 +
        (Matrix.fromBlocks Gss (0 : Matrix (Fin d) (Fin 1) ℝ) 0 0)ᵀ) *ᵥ z) =
      2 * ((z ∘ Sum.inl) ⬝ᵥ (Gss *ᵥ (z ∘ Sum.inl))) := by
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
  rw [Matrix.add_mulVec, dotProduct_add,
    Matrix.dotProduct_mulVec z (Matrix.fromBlocks Gss 0 0 0)ᵀ z,
    Matrix.vecMul_transpose, dotProduct_comm (_ *ᵥ z) z]
  conv_lhs => rw [hz]
  rw [Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp [Matrix.zero_mulVec, dotProduct_zero]; ring

private lemma matDiv_canonicalBasisColVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    matDiv (fun k _ ↦ canonicalBasisColVec d k) x = 0 :=
  matDiv_const (fun k ↦ ⟨canonicalBasisColVec d k, fun _ ↦ rfl⟩) x

/-- Pointwise scalar-flux matrices `(β x k) • 1` inherit `AEStronglyMeasurable` from `β`. -/
theorem aestronglyMeasurable_scalarFlux {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    (hβ_meas : AEStronglyMeasurable β (volume.restrict Ω)) (k : Fin d) :
    AEStronglyMeasurable (fun x ↦ (β x k) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (volume.restrict Ω) :=
  ((continuous_apply k).smul continuous_const :
    Continuous (fun v : Fin d → ℝ ↦ (v k) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
    |>.comp_aestronglyMeasurable hβ_meas

private lemma matDiv_scalarFlux {d : ℕ} (β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    matDiv (fun k y ↦ (β y k) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x =
      (vecDiv β x) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp [matDiv_apply, vecDiv_def]

section EllipticAndConvDiffModels

variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
  (κ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
  (hκ_meas : AEStronglyMeasurable κ (volume.restrict Ω))
  (hκ_symm : ∀ᵐ x ∂volume.restrict Ω, (κ x).IsHermitian)
  (hκ_bounds : ∃ c₀ > 0, ∃ c₁ > 0, ∀ᵐ x ∂volume.restrict Ω, ∀ v : Fin d → ℝ,
    c₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (κ x *ᵥ v) ∧ v ⬝ᵥ (κ x *ᵥ v) ≤ c₁ * (v ⬝ᵥ v))

/-- Two-field Friedrichs' system for the mixed anisotropic elliptic equation
`κ⁻¹ σ + ∇ u = 0`, `∇ · σ = f` (`eq:AniDiffMixed`, `eq:Fds_block_mat_elliptic`). -/
def ellipticTwoFieldSystem : TwoFieldFriedrichs d d 1 where
  Ω := Ω; Gss x := (κ x)⁻¹; Gsu := 0; Gus := 0; Guu := 0; Ass := 0
  B k _ := canonicalBasisColVec d k; C := 0
  Gss_meas := aestronglyMeasurable_matrix_inv hκ_meas
  Gss_bdd := by
    obtain ⟨c₀, hc₀, _, _, hbounds⟩ := hκ_bounds
    refine ⟨1 / c₀, ?_⟩
    filter_upwards [hκ_symm, hbounds] with x hsymm hxb
    exact norm_inv_le_of_lower_bound hsymm hc₀ fun v ↦ (hxb v).1
  Gsu_meas := aestronglyMeasurable_const; Gsu_bdd := ⟨0, ae_of_all _ fun _ ↦ by simp⟩
  Gus_meas := aestronglyMeasurable_const; Gus_bdd := ⟨0, ae_of_all _ fun _ ↦ by simp⟩
  Guu_meas := aestronglyMeasurable_const; Guu_bdd := ⟨0, ae_of_all _ fun _ ↦ by simp⟩
  B_meas _ := aestronglyMeasurable_const
  B_bdd k := ⟨‖canonicalBasisColVec d k‖, ae_of_all _ fun _ ↦ le_rfl⟩
  divB_bdd := ⟨0, ae_of_all _ fun x ↦ by rw [matDiv_canonicalBasisColVec]; simp⟩
  C_meas _ := aestronglyMeasurable_const; C_bdd _ := ⟨0, ae_of_all _ fun _ ↦ by simp⟩
  divC_bdd := ⟨0, ae_of_all _ fun x ↦ by
    change ‖matDiv (fun (_ : Fin d) (_ : EuclideanSpace ℝ (Fin d)) ↦
      (0 : Matrix (Fin 1) (Fin 1) ℝ)) x‖ ≤ 0
    rw [matDiv_zero]; simp⟩
  C_symm _ := ae_of_all _ fun _ ↦ Matrix.isHermitian_zero; Ass_eq_zero := rfl
  Gss_coercive := by
    obtain ⟨c₀, hc₀, c₁, hc₁, hbounds⟩ := hκ_bounds
    refine ⟨1 / c₁, by positivity, ?_⟩
    filter_upwards [hκ_symm, hbounds] with x hsymm hxb v
    exact lower_bound_inv_of_bounds hsymm hc₀ hc₁ (fun w ↦ (hxb w).1) (fun w ↦ (hxb w).2) v

/-- Assumption `(A4.a)` (`IsPartiallyCoercive`) holds for `ellipticTwoFieldSystem`. -/
theorem ellipticTwoFieldSystem_isPartiallyCoercive :
    IsPartiallyCoercive (ellipticTwoFieldSystem Ω κ hκ_meas hκ_symm hκ_bounds) := by
  let sys := ellipticTwoFieldSystem Ω κ hκ_meas hκ_symm hκ_bounds
  obtain ⟨k₀, hk₀, hcoerc⟩ := sys.Gss_coercive
  refine ⟨k₀, hk₀, ?_⟩
  filter_upwards [hcoerc] with x hxk z
  have hB0 : matDiv sys.B x = 0 := matDiv_canonicalBasisColVec x
  have hC0 : matDiv sys.C x = 0 := matDiv_zero x
  have hdiv : matDiv sys.toOneField.A x = 0 := by
    rw [TwoFieldFriedrichs.matDiv_toOneField_A, hB0, hC0, Matrix.transpose_zero]
    ext (i | i) (j | j) <;> simp
  rw [hdiv, add_zero, TwoFieldFriedrichs.toOneField_G_def, show sys.Gsu x = 0 from rfl,
    show sys.Gus x = 0 from rfl, show sys.Guu x = 0 from rfl, block_diag_G_quad]
  linarith [hxk (z ∘ Sum.inl)]

/-- Assumption `(A4.b)` (`HasConstantBAndZeroOffDiagG`) holds for `ellipticTwoFieldSystem`. -/
theorem ellipticTwoFieldSystem_hasConstantBAndZeroOffDiagG :
    HasConstantBAndZeroOffDiagG (ellipticTwoFieldSystem Ω κ hκ_meas hκ_symm hκ_bounds) :=
  ⟨rfl, rfl, fun k ↦ ⟨canonicalBasisColVec d k, fun _ ↦ rfl⟩⟩

/-- Normal boundary flux of `ellipticTwoFieldSystem` equals `ellipticBoundaryOp n`. -/
theorem ellipticTwoFieldSystem_normalFluxOp_eq (x : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℝ) :
    normalFluxOp
        (fun k ↦ (ellipticTwoFieldSystem Ω κ hκ_meas hκ_symm hκ_bounds).toOneField.A k x) n =
      ellipticBoundaryOp n := by
  rw [ellipticBoundaryOp_eq_sum n, normalFluxOp_def]; rfl

omit Ω κ hκ_meas hκ_symm hκ_bounds in
/-- Boundary admissibility `(eq:FdsMBnd_elliptic)` for the elliptic model. -/
theorem ellipticTwoFieldSystem_isAdmissibleBdryOp {α ρ : ℝ}
    (hα : α = 1 ∨ α = -1) (hρ : 0 ≤ ρ) {n : Fin d → ℝ} (hn : n ≠ 0) :
    IsAdmissibleBdryOp (ellipticBoundaryOp n)
      (twoFieldBdryOp α (Matrix.replicateCol (Fin 1) n)
        ((2 * ρ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  have hMuu : IsQuadNonneg ((2 * ρ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
    (IsQuadNonneg.of_posSemidef Matrix.PosSemidef.one).smul (by positivity)
  rw [show ellipticBoundaryOp n = Matrix.fromBlocks 0 (Matrix.replicateCol (Fin 1) n)
      (Matrix.replicateCol (Fin 1) n)ᵀ 0 by
    rw [ellipticBoundaryOp_def, Matrix.transpose_replicateCol]]
  exact isAdmissibleBdryOp_twoFieldBdryOp hα (replicateCol_mulVec_injective hn) 0 hMuu

omit Ω κ hκ_meas hκ_symm hκ_bounds in
/-- Counterexample showing `IsPartiallyCoerciveLiteral` (`2_Friedrichs_System.tex`, line 90) fails
for the 2D Poisson system `κ = I₂` on any domain `Ω₀` with `volume Ω₀ ≠ 0`. -/
theorem not_isPartiallyCoerciveLiteral_ellipticTwoFieldSystem_fin_two
    (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) (hΩ : volume Ω₀ ≠ 0) :
    ¬ IsPartiallyCoerciveLiteral
      (ellipticTwoFieldSystem Ω₀ (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        aestronglyMeasurable_const (ae_of_all _ fun _ ↦ Matrix.isHermitian_one)
        ⟨1, one_pos, 1, one_pos, ae_of_all _ fun _ v ↦ ⟨by simp, by simp⟩⟩) := by
  intro ⟨μ₀, hμ₀, hcoerc⟩
  let sys := ellipticTwoFieldSystem Ω₀ (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
    aestronglyMeasurable_const (ae_of_all _ fun _ ↦ Matrix.isHermitian_one)
    ⟨1, one_pos, 1, one_pos, ae_of_all _ fun _ v ↦ ⟨by simp, by simp⟩⟩
  have hneBot : (ae (volume.restrict sys.Ω)).NeBot :=
    MeasureTheory.ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hΩ)
  obtain ⟨x, hx⟩ := hcoerc.exists
  let z : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![-1, -1] ![2]
  have hz := hx z
  have hlhs : 2 * μ₀ * ((z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl)) = 4 * μ₀ := by
    simp [z, dotProduct, Fin.sum_univ_two]; ring
  have hrhs : z ⬝ᵥ ((sys.toOneField.G x + (sys.toOneField.G x)ᵀ +
      ∑ k : Fin 2, sys.toOneField.A k x) *ᵥ z) = -4 := by
    simp only [sys, z, TwoFieldFriedrichs.toOneField_G_def, TwoFieldFriedrichs.toOneField_A_def,
      ellipticTwoFieldSystem, Matrix.add_mulVec, dotProduct_add, Fin.sum_univ_two,
      Matrix.fromBlocks_mulVec, Matrix.fromBlocks_transpose, inv_one, Pi.zero_apply,
      Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim, canonicalBasisColVec_mulVec]
    simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec, canonicalBasisColVec_apply]
    norm_num
  linarith

section ConvDiffModel

variable (β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
  (hβ_meas : AEStronglyMeasurable β (volume.restrict Ω))
  (hβ_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖β x‖ ≤ C)
  (hdivβ_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, |vecDiv β x| ≤ C)

/-- Two-field Friedrichs' system for the steady convection-diffusion equation
`∇ · (β u - κ ∇ u) = f` (`eq:ConvDiff`, `eq:Fds_block_mat_mixed`). -/
def convDiffTwoFieldSystem : TwoFieldFriedrichs d d 1 :=
  { ellipticTwoFieldSystem Ω κ hκ_meas hκ_symm hκ_bounds with
    C := fun k x ↦ (β x k) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    C_meas := fun k ↦ aestronglyMeasurable_scalarFlux hβ_meas k
    C_bdd := fun k ↦ by
      obtain ⟨C, hC⟩ := hβ_bdd
      refine ⟨C, ?_⟩
      filter_upwards [hC] with x hx
      rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs]
      exact (norm_le_pi_norm (β x) k).trans hx
    divC_bdd := by
      obtain ⟨C, hC⟩ := hdivβ_bdd
      refine ⟨C, ?_⟩
      filter_upwards [hC] with x hx
      rw [matDiv_scalarFlux, norm_smul, norm_one, mul_one, Real.norm_eq_abs]; exact hx
    C_symm := fun k ↦ ae_of_all _ fun x ↦
      IsSelfAdjoint.smul (IsSelfAdjoint.all (β x k)) Matrix.isHermitian_one }

/-- Assumption `(A4.a)` (`IsPartiallyCoercive`) holds for `convDiffTwoFieldSystem` whenever
`0 ≤ vecDiv β` a.e. on `Ω` (`eq:ConvDiff_assumption`). -/
theorem convDiffTwoFieldSystem_isPartiallyCoercive
    (hdivβ_nonneg : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ vecDiv β x) :
    IsPartiallyCoercive
      (convDiffTwoFieldSystem Ω κ hκ_meas hκ_symm hκ_bounds β hβ_meas hβ_bdd hdivβ_bdd) := by
  let sys := convDiffTwoFieldSystem Ω κ hκ_meas hκ_symm hκ_bounds β hβ_meas hβ_bdd hdivβ_bdd
  obtain ⟨k₀, hk₀, hcoerc⟩ := sys.Gss_coercive
  refine ⟨k₀, hk₀, ?_⟩
  filter_upwards [hcoerc, hdivβ_nonneg] with x hxk hdiv_nn z
  have hB0 : matDiv sys.B x = 0 := matDiv_canonicalBasisColVec x
  have hCdiv : matDiv sys.C x = (vecDiv β x) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    matDiv_scalarFlux β x
  have hdiv : matDiv sys.toOneField.A x =
      Matrix.fromBlocks 0 0 0 ((vecDiv β x) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [TwoFieldFriedrichs.matDiv_toOneField_A, hB0, Matrix.transpose_zero, hCdiv]
  have hG_quad : z ⬝ᵥ ((sys.toOneField.G x + (sys.toOneField.G x)ᵀ) *ᵥ z) =
      2 * ((z ∘ Sum.inl) ⬝ᵥ ((κ x)⁻¹ *ᵥ (z ∘ Sum.inl))) := by
    rw [TwoFieldFriedrichs.toOneField_G_def, show sys.Gss x = (κ x)⁻¹ from rfl,
      show sys.Gsu x = 0 from rfl, show sys.Gus x = 0 from rfl, show sys.Guu x = 0 from rfl]
    exact block_diag_G_quad (κ x)⁻¹ z
  have hdiv_quad : z ⬝ᵥ (matDiv sys.toOneField.A x *ᵥ z) =
      vecDiv β x * ((z ∘ Sum.inr) ⬝ᵥ (z ∘ Sum.inr)) := by
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (i | j) <;> rfl
    conv_lhs => rw [hz]
    rw [hdiv, Matrix.fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp [Matrix.zero_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [Matrix.add_mulVec, dotProduct_add, hG_quad, hdiv_quad]
  have htail : 0 ≤ vecDiv β x * ((z ∘ Sum.inr) ⬝ᵥ (z ∘ Sum.inr)) :=
    mul_nonneg hdiv_nn
      (by simpa only [star_trivial] using dotProduct_self_star_nonneg (z ∘ Sum.inr))
  have hx' : k₀ * ((z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl)) ≤
      (z ∘ Sum.inl) ⬝ᵥ ((κ x)⁻¹ *ᵥ (z ∘ Sum.inl)) := hxk (z ∘ Sum.inl)
  linarith

/-- Assumption `(A4.b)` (`HasConstantBAndZeroOffDiagG`) holds for `convDiffTwoFieldSystem`. -/
theorem convDiffTwoFieldSystem_hasConstantBAndZeroOffDiagG :
    HasConstantBAndZeroOffDiagG
      (convDiffTwoFieldSystem Ω κ hκ_meas hκ_symm hκ_bounds β hβ_meas hβ_bdd hdivβ_bdd) :=
  ⟨rfl, rfl, fun k ↦ ⟨canonicalBasisColVec d k, fun _ ↦ rfl⟩⟩

/-- Normal boundary flux of `convDiffTwoFieldSystem` equals `convDiffBoundaryOp n (β x ⬝ᵥ n)`. -/
theorem convDiffTwoFieldSystem_normalFluxOp_eq (x : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℝ) :
    normalFluxOp (fun k ↦ (convDiffTwoFieldSystem Ω κ hκ_meas hκ_symm hκ_bounds β hβ_meas hβ_bdd
      hdivβ_bdd).toOneField.A k x) n = convDiffBoundaryOp n (β x ⬝ᵥ n) := by
  rw [convDiffBoundaryOp_eq_sum n (β x), normalFluxOp_def]; rfl

omit Ω κ hκ_meas hκ_symm hκ_bounds β hβ_meas hβ_bdd hdivβ_bdd in
/-- Boundary admissibility `(eq:FdsMBnd_mixed)` for convection-diffusion. -/
theorem convDiffTwoFieldSystem_isAdmissibleBdryOp {α ρ βn : ℝ}
    (hα : α = 1 ∨ α = -1) (hM : 0 ≤ 2 * ρ + βn) {n : Fin d → ℝ} (hn : n ≠ 0) :
    IsAdmissibleBdryOp (convDiffBoundaryOp n βn)
      (twoFieldBdryOp α (Matrix.replicateCol (Fin 1) n)
        ((2 * ρ + βn) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
  have hMuu : IsQuadNonneg ((2 * ρ + βn) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
    (IsQuadNonneg.of_posSemidef Matrix.PosSemidef.one).smul hM
  rw [show convDiffBoundaryOp n βn = Matrix.fromBlocks 0 (Matrix.replicateCol (Fin 1) n)
    (Matrix.replicateCol (Fin 1) n)ᵀ (βn • (1 : Matrix (Fin 1) (Fin 1) ℝ)) by
    rw [convDiffBoundaryOp_def, Matrix.transpose_replicateCol]]
  exact isAdmissibleBdryOp_twoFieldBdryOp hα (replicateCol_mulVec_injective hn)
    (βn • (1 : Matrix (Fin 1) (Fin 1) ℝ)) hMuu

end ConvDiffModel

end EllipticAndConvDiffModels

section AdvectionModel

variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
  (β : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
  (hβ_meas : AEStronglyMeasurable β (volume.restrict Ω))
  (hβ_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, ‖β x‖ ≤ C)
  (hdivβ_bdd : ∃ C, ∀ᵐ x ∂volume.restrict Ω, |vecDiv β x| ≤ C)

/-- One-field Friedrichs' system for steady linear advection `∇ · (β u) = f`
(`eq:Fds_block_mat_hyper`) with `m = 1`, `G = 0`, and `A_k = (β_k) • 1`. -/
def advectionOneFieldSystem : OneFieldFriedrichs d (Fin 1) where
  Ω := Ω; G _ := 0; A k x := (β x k) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  G_meas := aestronglyMeasurable_const; G_bdd := ⟨0, ae_of_all _ fun _ ↦ by simp⟩
  A_meas k := aestronglyMeasurable_scalarFlux hβ_meas k
  A_bdd k := by
    obtain ⟨C, hC⟩ := hβ_bdd; refine ⟨C, ?_⟩; filter_upwards [hC] with x hx
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs]; exact (norm_le_pi_norm (β x) k).trans hx
  divA_bdd := by
    obtain ⟨C, hC⟩ := hdivβ_bdd; refine ⟨C, ?_⟩; filter_upwards [hC] with x hx
    rw [matDiv_scalarFlux, norm_smul, norm_one, mul_one, Real.norm_eq_abs]; exact hx
  A_symm k := ae_of_all _ fun x ↦ IsSelfAdjoint.smul (IsSelfAdjoint.all (β x k))
    Matrix.isHermitian_one

/-- Full coercivity `(A.4)` for `advectionOneFieldSystem` when `2 μ₀ ≤ vecDiv β` a.e. on `Ω`. -/
theorem advectionOneFieldSystem_isFullyCoercive
    (hdivβ_pos : ∃ μ₀ > 0, ∀ᵐ x ∂volume.restrict Ω, 2 * μ₀ ≤ vecDiv β x) :
    IsFullyCoercive (advectionOneFieldSystem Ω β hβ_meas hβ_bdd hdivβ_bdd) := by
  obtain ⟨μ₀, hμ₀, hdiv⟩ := hdivβ_pos
  refine ⟨μ₀, hμ₀, ?_⟩
  filter_upwards [hdiv] with x hx v
  have hdiv_eq : matDiv (advectionOneFieldSystem Ω β hβ_meas hβ_bdd hdivβ_bdd).A x =
      (vecDiv β x) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := matDiv_scalarFlux β x
  have hG_eq : (advectionOneFieldSystem Ω β hβ_meas hβ_bdd hdivβ_bdd).G x = 0 := rfl
  rw [hG_eq, Matrix.transpose_zero, zero_add, zero_add, hdiv_eq, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hx (by
    simpa only [star_trivial] using dotProduct_self_star_nonneg v)

omit Ω β hβ_meas hβ_bdd hdivβ_bdd in
/-- Exponential integrating factor `χ(x) = exp(-γ (x - x₀) · β₀)` (`eq:LinAd_TranMap`). -/
def advectionExpWeight (β₀ : Fin d → ℝ) (γ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-γ * ∑ j : Fin d, (x j - x₀ j) * β₀ j)

omit Ω β hβ_meas hβ_bdd hdivβ_bdd in
/-- Definitional equation for `advectionExpWeight`. -/
theorem advectionExpWeight_def (β₀ : Fin d → ℝ) (γ : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    advectionExpWeight β₀ γ x₀ x = Real.exp (-γ * ∑ j : Fin d, (x j - x₀ j) * β₀ j) := rfl

omit Ω β hβ_meas hβ_bdd hdivβ_bdd in
/-- Exact spatial divergence formula `∇ · (χ β₀) = -γ ‖β₀‖₂² χ` (`eq:LinAdv_Tran`). -/
theorem vecDiv_advectionExpWeight_smul (β₀ : Fin d → ℝ) (γ : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin d)) :
    vecDiv (fun y k ↦ advectionExpWeight β₀ γ x₀ y * β₀ k) x =
      -γ * (β₀ ⬝ᵥ β₀) * advectionExpWeight β₀ γ x₀ x := by
  let b : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 β₀
  have hinner_eq : ∀ y : EuclideanSpace ℝ (Fin d),
      (∑ j : Fin d, (y j - x₀ j) * β₀ j) =
        @inner ℝ _ _ b y - @inner ℝ _ _ b x₀ := fun y ↦ by
    simp only [b, PiLp.inner_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; simp; ring
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (-γ) • innerSL ℝ b
  have hf_exp : HasFDerivAt (advectionExpWeight β₀ γ x₀)
      (advectionExpWeight β₀ γ x₀ x • L) x := by
    have hlin : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦ -γ * (@inner ℝ _ _ b y - @inner ℝ _ _ b x₀)) L x := by
      convert ((innerSL ℝ b).hasFDerivAt.sub_const (@inner ℝ _ _ b x₀)).const_mul (-γ) using 1
      ext y; simp
    have hfun : advectionExpWeight β₀ γ x₀ =
        fun y ↦ Real.exp (-γ * (@inner ℝ _ _ b y - @inner ℝ _ _ b x₀)) := by
      ext y; rw [advectionExpWeight_def, hinner_eq y]
    rw [hfun]; simpa only [advectionExpWeight_def, hinner_eq x] using hlin.exp
  have hL_single : ∀ k : Fin d, L (EuclideanSpace.single k 1) = -γ * β₀ k := fun k ↦ by
    simp [L, b, EuclideanSpace.inner_single_right]
  rw [vecDiv_def]
  have hterm : ∀ k : Fin d,
      fderiv ℝ (fun y ↦ advectionExpWeight β₀ γ x₀ y * β₀ k) x (EuclideanSpace.single k 1) =
        -γ * (β₀ k * β₀ k) * advectionExpWeight β₀ γ x₀ x := fun k ↦ by
    have hk : HasFDerivAt (fun y ↦ advectionExpWeight β₀ γ x₀ y * β₀ k)
        ((β₀ k) • (advectionExpWeight β₀ γ x₀ x • L)) x := by
      simpa [smul_eq_mul, mul_comm] using hf_exp.mul_const (β₀ k)
    rw [hk.fderiv, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hL_single k]; ring
  calc
    ∑ k : Fin d, fderiv ℝ (fun y ↦ advectionExpWeight β₀ γ x₀ y * β₀ k) x
        (EuclideanSpace.single k 1)
        = ∑ k : Fin d, (-γ * (β₀ k * β₀ k) * advectionExpWeight β₀ γ x₀ x) :=
            Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = -γ * (β₀ ⬝ᵥ β₀) * advectionExpWeight β₀ γ x₀ x := by
        simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]

private lemma advectionExpWeight_bounds_on_bounded
    {Ω₀ : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω₀)
    (β₀ : Fin d → ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (cmin cmax : ℝ), 0 < cmin ∧ ∀ x ∈ closure Ω₀,
      cmin ≤ advectionExpWeight β₀ γ x₀ x ∧ advectionExpWeight β₀ γ x₀ x ≤ cmax := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hΩ.closure
  let b : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 β₀
  let M : ℝ := |γ| * (‖b‖ * (R + ‖x₀‖))
  refine ⟨Real.exp (-M), Real.exp M, Real.exp_pos (-M), fun x hx ↦ ?_⟩
  have hinner : |∑ j : Fin d, (x j - x₀ j) * β₀ j| ≤ ‖b‖ * (R + ‖x₀‖) := by
    have heq : (∑ j : Fin d, (x j - x₀ j) * β₀ j) = @inner ℝ _ _ b (x - x₀) := by
      simp only [b, PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [mul_comm]
    rw [heq]
    refine (abs_real_inner_le_norm b (x - x₀)).trans ?_
    exact mul_le_mul_of_nonneg_left ((norm_sub_le x x₀).trans (add_le_add (hR x hx) le_rfl))
      (norm_nonneg b)
  have harg : |-γ * ∑ j : Fin d, (x j - x₀ j) * β₀ j| ≤ M := by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hinner (abs_nonneg γ)
  have hle := abs_le.mp harg
  exact ⟨Real.exp_le_exp.mpr hle.1, Real.exp_le_exp.mpr hle.2⟩

omit β hβ_meas hβ_bdd hdivβ_bdd in
/-- Exponentially transformed one-field Friedrichs' system `u = χ ũ` (`eq:LinAdv_Tran`,
`eq:Fds_block_mat_Tran_hyper`) on a bounded domain `Ω` for constant velocity `β₀`. -/
def advectionTransformedOneFieldSystem (hΩ : Bornology.IsBounded Ω)
    (β₀ : Fin d → ℝ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    OneFieldFriedrichs d (Fin 1) :=
  advectionOneFieldSystem Ω (fun y k ↦ advectionExpWeight β₀ γ x₀ y * β₀ k)
    (by
      have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
          fun k ↦ advectionExpWeight β₀ γ x₀ y * β₀ k) :=
        continuous_pi fun k ↦
          (by unfold advectionExpWeight; fun_prop :
            Continuous (advectionExpWeight β₀ γ x₀)).mul continuous_const
      exact hcont.aestronglyMeasurable)
    (by
      obtain ⟨_, cmax, _, hbounds⟩ := advectionExpWeight_bounds_on_bounded hΩ β₀ γ x₀
      let B : ℝ := ∑ k : Fin d, |β₀ k|
      have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      refine ⟨cmax * B, ?_⟩
      have hae_cl : ∀ᵐ x ∂volume.restrict (closure Ω),
          ‖fun k ↦ advectionExpWeight β₀ γ x₀ x * β₀ k‖ ≤ cmax * B := by
        refine ae_restrict_of_forall_mem isClosed_closure.measurableSet fun x hx ↦ ?_
        have hc := (hbounds x hx).2
        have hpos : 0 ≤ advectionExpWeight β₀ γ x₀ x := (Real.exp_pos _).le
        refine (pi_norm_le_iff_of_nonneg (mul_nonneg (hpos.trans hc) hB_nonneg)).2 fun k ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
        exact mul_le_mul hc (Finset.single_le_sum (fun j _ ↦ abs_nonneg (β₀ j))
          (Finset.mem_univ k)) (abs_nonneg _) (hpos.trans hc)
      exact hae_cl.filter_mono (ae_mono (Measure.restrict_mono subset_closure le_rfl)))
    (by
      obtain ⟨_, cmax, _, hbounds⟩ := advectionExpWeight_bounds_on_bounded hΩ β₀ γ x₀
      refine ⟨|γ| * (β₀ ⬝ᵥ β₀) * cmax, ?_⟩
      have hae_cl : ∀ᵐ x ∂volume.restrict (closure Ω),
          |vecDiv (fun y k ↦ advectionExpWeight β₀ γ x₀ y * β₀ k) x| ≤
            |γ| * (β₀ ⬝ᵥ β₀) * cmax := by
        refine ae_restrict_of_forall_mem isClosed_closure.measurableSet fun x hx ↦ ?_
        rw [vecDiv_advectionExpWeight_smul]
        have hpos : 0 ≤ advectionExpWeight β₀ γ x₀ x := (Real.exp_pos _).le
        have hdot : 0 ≤ β₀ ⬝ᵥ β₀ := by
          simpa only [star_trivial] using dotProduct_self_star_nonneg β₀
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hdot, abs_of_nonneg hpos]
        exact mul_le_mul_of_nonneg_left (hbounds x hx).2 (mul_nonneg (abs_nonneg γ) hdot)
      exact hae_cl.filter_mono (ae_mono (Measure.restrict_mono subset_closure le_rfl)))

omit β hβ_meas hβ_bdd hdivβ_bdd in
/-- For constant nonzero `β₀` and `γ < 0` on a bounded domain `Ω`,
`advectionTransformedOneFieldSystem` satisfies `(A.4)` (`IsFullyCoercive`). -/
theorem advectionTransformedOneFieldSystem_isFullyCoercive (hΩ : Bornology.IsBounded Ω)
    {β₀ : Fin d → ℝ} (hβ : β₀ ≠ 0) {γ : ℝ} (hγ : γ < 0) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsFullyCoercive (advectionTransformedOneFieldSystem Ω hΩ β₀ γ x₀) := by
  refine advectionOneFieldSystem_isFullyCoercive Ω _ _ _ _ ?_
  obtain ⟨cmin, _, hcmin_pos, hbounds⟩ := advectionExpWeight_bounds_on_bounded hΩ β₀ γ x₀
  have hdot_pos : 0 < β₀ ⬝ᵥ β₀ := dotProduct_self_pos_of_ne_zero hβ
  let μ₀ : ℝ := ((-γ) * (β₀ ⬝ᵥ β₀) * cmin) / 2
  refine ⟨μ₀, by have := neg_pos.mpr hγ; positivity, ?_⟩
  have hae_cl : ∀ᵐ x ∂volume.restrict (closure Ω),
      2 * μ₀ ≤ vecDiv (fun y k ↦ advectionExpWeight β₀ γ x₀ y * β₀ k) x := by
    refine ae_restrict_of_forall_mem isClosed_closure.measurableSet fun x hx ↦ ?_
    rw [vecDiv_advectionExpWeight_smul]
    rw [show 2 * μ₀ = (-γ) * (β₀ ⬝ᵥ β₀) * cmin by ring]
    exact mul_le_mul_of_nonneg_left (hbounds x hx).1
      (mul_nonneg (neg_pos.mpr hγ).le hdot_pos.le)
  exact hae_cl.filter_mono (ae_mono (Measure.restrict_mono subset_closure le_rfl))

end AdvectionModel

end ModelSystems

end Papers.arxiv_2304_03690
