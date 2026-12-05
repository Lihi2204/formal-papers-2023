module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sankalp Tiwari, Anindya Chatterjee,
   "Solution of planar elastic stress problems using stress basis functions", arXiv:2304.13251,
   https://arxiv.org/abs/2304.13251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.PDE.NeumannEvolution.Spectral
public import PaperLib.Analysis.Spectral.CompactCoercive
public import Papers.arxiv_2304_13251.Defs

import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainLipschitz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-!
# Sobolev Residual Stress Space and Appendix A Spectral Basis

Formalization of the residual stress Sobolev space and the Appendix A
variational eigenvalue problem of
`arXiv:2304.13251v1` (*Solution of planar elastic stress problems using stress basis functions*,
Tiwari & Chatterjee):

1. **Sobolev residual stress space (`\ref{eqdefS}`)**: `MatrixH1`, `MatrixL2`,
   `residualStressH1Submodule`, compactness of `residualStressL2InclL` via Rellich–Kondrachov,
   embedding of classical `C¹` residual stresses, and infinite-dimensionality via compactly
   supported Airy test functions on disjoint balls.
2. **Appendix A variational eigenvalue problem (`\ref{extreme}`, `\ref{three_eqns2}`,
   `\ref{ort1}`)**: `IsWeakResidualEigenpair`, mutual `L²` and `H¹` orthogonality,
   classical-to-weak equivalence, and existence of the countable `L²`-orthonormal Hilbert basis.

## Main declarations

- `Papers.arxiv_2304_13251.MatrixH1`, `MatrixL2`, `residualStressH1Submodule`
- `Papers.arxiv_2304_13251.residualStressL2InclL`, `isCompactOperator_residualStressL2InclL`
- `Papers.arxiv_2304_13251.smooth_residualStress_mem_residualStressH1`
- `Papers.arxiv_2304_13251.not_finiteDimensional_rangeClosure_residualStressL2InclL`
- `Papers.arxiv_2304_13251.IsWeakResidualEigenpair`, `residual_eigenproblem_orthogonality`
- `Papers.arxiv_2304_13251.classical_residual_eigenproblem_weak`
- `Papers.arxiv_2304_13251.exists_residual_stress_hilbertBasis`

## Source correspondence

- `ManuscriptArXiv.tex:432-450` (Section 3), `1202-1247` (Appendix A)

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_13251

open Bornology Elasticity Filter Matrix MeasureTheory Metric Set TopologicalSpace Topology
open TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Matrix Sobolev Spaces and Residual Stress Space `H¹_R(Ω)` -/

section ResidualSobolevSpace

variable {d : ℕ}

/-- First-order Hilbert Sobolev space `H¹(Ω; ℝ^{d × d})` with `ℓ²` entrywise graph norm. -/
abbrev MatrixH1 (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  PiLp 2 (fun _ : Fin d × Fin d ↦ W1p volume Ω 2)

/-- Square-integrable matrix space `L²(Ω; ℝ^{d × d})`. -/
abbrev MatrixL2 (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  PiLp 2 (fun _ : Fin d × Fin d ↦
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))

private def matrixPiLpMapL {d : ℕ} {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    PiLp 2 (fun _ : Fin d × Fin d ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin d × Fin d ↦ Y) :=
  LinearMap.mkContinuous ({
    toFun := fun u ↦ WithLp.toLp 2 (fun p ↦ T (u p))
    map_add' := fun u v ↦ PiLp.ext fun p ↦ map_add T (u p) (v p)
    map_smul' := fun c u ↦ PiLp.ext fun p ↦ map_smul T c (u p) } :
    PiLp 2 (fun _ : Fin d × Fin d ↦ X) →ₗ[ℝ] PiLp 2 (fun _ : Fin d × Fin d ↦ Y)) ‖T‖ fun u ↦
    le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (u p)) 2).trans_eq (mul_pow _ _ 2))
      (mul_nonneg (norm_nonneg T) (norm_nonneg u))

private def matrixPiLpSingleL {d : ℕ} {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : Fin d × Fin d) : Y →L[ℝ] PiLp 2 (fun _ : Fin d × Fin d ↦ Y) :=
  LinearMap.mkContinuous ({
    toFun := fun y ↦ WithLp.toLp 2 (fun q ↦ if q = p then y else 0)
    map_add' := fun _ _ ↦ PiLp.ext fun q ↦ by by_cases hq : q = p <;> simp [hq]
    map_smul' := fun _ _ ↦ PiLp.ext fun q ↦ by by_cases hq : q = p <;> simp [hq] } :
    Y →ₗ[ℝ] PiLp 2 (fun _ : Fin d × Fin d ↦ Y)) 1 fun y ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg y)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [PiLp.norm_sq_eq_of_L2]
      have hs : (∑ q : Fin d × Fin d, ‖if q = p then y else (0 : Y)‖ ^ 2) =
          ∑ q : Fin d × Fin d, if q = p then ‖y‖ ^ 2 else 0 :=
        Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> simp
      rw [hs, Finset.sum_ite_eq' Finset.univ p]; simp

private theorem isCompactOperator_matrixPiLpMapL {d : ℕ} {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y} (hT : IsCompactOperator T) :
    IsCompactOperator (matrixPiLpMapL (d := d) T) := by
  classical
  let E := PiLp 2 (fun _ : Fin d × Fin d ↦ X); let F := PiLp 2 (fun _ : Fin d × Fin d ↦ Y)
  let pr := fun p ↦ (PiLp.proj 2 (fun _ : Fin d × Fin d ↦ X) p : E →L[ℝ] X)
  let term := fun p ↦ (matrixPiLpSingleL p).comp (T.comp (pr p))
  have hsum : (matrixPiLpMapL (d := d) T : E →L[ℝ] F) = ∑ p : Fin d × Fin d, term p := by
    refine ContinuousLinearMap.ext fun u ↦ PiLp.ext fun q ↦ ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, term, ContinuousLinearMap.comp_apply, pr,
      PiLp.proj_apply]
    have hq : ∀ s : Finset (Fin d × Fin d), (∑ p ∈ s, matrixPiLpSingleL p (T (u p))) q =
        ∑ p ∈ s, if q = p then T (u p) else 0 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]; rfl
    rw [hq Finset.univ, Finset.sum_ite_eq Finset.univ q]; simp [matrixPiLpMapL]
  have hmem : ∀ s : Finset (Fin d × Fin d), IsCompactOperator ⇑(∑ p ∈ s, term p) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => convert isCompactOperator_zero (M₁ := E) (M₂ := F) using 1; funext u; simp
    | insert a s ha ih =>
      have haK : IsCompactOperator ⇑(term a) :=
        (hT.comp_clm (pr a)).clm_comp (matrixPiLpSingleL a)
      convert haK.add ih using 1; funext u; simp [Finset.sum_insert ha]
  simpa only [hsum] using hmem Finset.univ

/-- The continuous linear `L²` value inclusion `H¹(Ω; ℝ^{d × d}) → L²(Ω; ℝ^{d × d})`. -/
def matrixH1ValueL (Ω : Opens (EuclideanSpace ℝ (Fin d))) : MatrixH1 Ω →L[ℝ] MatrixL2 Ω :=
  matrixPiLpMapL (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))

@[simp]
theorem matrixH1ValueL_apply (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : MatrixH1 Ω)
    (p : Fin d × Fin d) : matrixH1ValueL Ω u p = W1p.value (u p) := W1p.valueL_apply (u p)

/-- The `H¹` gradient inner product `\int_Ω \nabla u \cdot \nabla v \, dA` on `MatrixH1 Ω`. -/
def matrixH1GradInner (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u v : MatrixH1 Ω) : ℝ :=
  ∑ p : Fin d × Fin d, ⟪W1p.gradient (u p), W1p.gradient (v p)⟫_ℝ

theorem matrixH1GradInner_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u v : MatrixH1 Ω) :
    matrixH1GradInner Ω u v =
      ∑ p : Fin d × Fin d, ⟪W1p.gradient (u p), W1p.gradient (v p)⟫_ℝ := by rfl

theorem matrixH1GradInner_comm (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u v : MatrixH1 Ω) :
    matrixH1GradInner Ω u v = matrixH1GradInner Ω v u :=
  Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _

theorem matrixH1GradInner_self_nonneg (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : MatrixH1 Ω) :
    0 ≤ matrixH1GradInner Ω u u := Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg

theorem matrixH1GradInner_add_left (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u₁ u₂ v : MatrixH1 Ω) :
    matrixH1GradInner Ω (u₁ + u₂) v =
      matrixH1GradInner Ω u₁ v + matrixH1GradInner Ω u₂ v := by
  simp only [matrixH1GradInner_def, PiLp.add_apply, W1p.gradient_add, inner_add_left,
    Finset.sum_add_distrib]

theorem matrixH1GradInner_smul_left (Ω : Opens (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (u v : MatrixH1 Ω) : matrixH1GradInner Ω (c • u) v = c * matrixH1GradInner Ω u v := by
  simp only [matrixH1GradInner_def]
  have hsm : ∀ p, W1p.gradient ((c • u) p) = c • W1p.gradient (u p) := fun p ↦ by
    rw [← W1p.gradientL_apply, PiLp.smul_apply, map_smul, W1p.gradientL_apply]
  simp_rw [hsm, inner_smul_left, RCLike.conj_to_real, ← Finset.mul_sum]

/-- Orthogonal decomposition of `⟪u, v⟫` on `MatrixH1 Ω` into gradient and `L²` parts. -/
theorem inner_matrixH1_eq (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u v : MatrixH1 Ω) :
    ⟪u, v⟫_ℝ = matrixH1GradInner Ω u v + ⟪matrixH1ValueL Ω u, matrixH1ValueL Ω v⟫_ℝ := by
  simp only [PiLp.inner_apply, inner_w1p_eq_neumannForm_one, neumannForm_apply, one_mul,
    matrixH1GradInner_def, matrixH1ValueL_apply, Finset.sum_add_distrib]

private def weakTractionTestL (Ω : Opens (EuclideanSpace ℝ (Fin d))) (q : SobolevH1Vec Ω) :
    MatrixH1 Ω →L[ℝ] ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ((innerSL ℝ (w1pPartialDerivL j (q i))).comp
    (W1p.valueL (mu := volume) (Omega := Ω) (p := 2))).comp
    (PiLp.proj 2 (fun _ : Fin d × Fin d ↦ W1p volume Ω 2) (i, j))

private theorem weakTractionTestL_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (q : SobolevH1Vec Ω) (σ : MatrixH1 Ω) : weakTractionTestL Ω q σ =
      ∑ i : Fin d, ∑ j : Fin d, ⟪W1p.value (σ (i, j)), w1pPartialDerivL j (q i)⟫_ℝ := by
  simp only [weakTractionTestL, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, W1p.valueL_apply, innerSL_apply_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ real_inner_comm _ _

private def symmSwapDiffL (Ω : Opens (EuclideanSpace ℝ (Fin d))) (i j : Fin d) :
    MatrixH1 Ω →L[ℝ] W1p volume Ω 2 :=
  (PiLp.proj 2 (fun _ : Fin d × Fin d ↦ W1p volume Ω 2) (i, j) : MatrixH1 Ω →L[ℝ] _) -
  (PiLp.proj 2 (fun _ : Fin d × Fin d ↦ W1p volume Ω 2) (j, i) : MatrixH1 Ω →L[ℝ] _)

/-- The closed Hilbert subspace `H¹_R(Ω)` of symmetric `W^{1,2}` stress tensors satisfying the
weak self-equilibrium and traction-free identity (`\ref{eqdefS}`). -/
def residualStressH1Submodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (MatrixH1 Ω) where
  carrier := {σ | (∀ i j : Fin d, σ (i, j) = σ (j, i)) ∧
    ∀ q : SobolevH1Vec Ω,
      ∑ i : Fin d, ∑ j : Fin d, ⟪W1p.value (σ (i, j)), w1pPartialDerivL j (q i)⟫_ℝ = 0}
  add_mem' := fun {σ₁ σ₂} h₁ h₂ ↦ ⟨fun i j ↦ by simp [h₁.1 i j, h₂.1 i j], fun q ↦ by
    have hadd : ∀ i j, W1p.value ((σ₁ + σ₂) (i, j)) =
        W1p.value (σ₁ (i, j)) + W1p.value (σ₂ (i, j)) := fun i j ↦ by
      rw [← W1p.valueL_apply, PiLp.add_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
    simp_rw [hadd, inner_add_left, Finset.sum_add_distrib, h₁.2 q, h₂.2 q, add_zero]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, fun q ↦ by
    have h0 : W1p.value (0 : W1p volume Ω 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
    simp [h0]⟩
  smul_mem' := fun c {σ} hσ ↦ ⟨fun i j ↦ by simp [hσ.1 i j], fun q ↦ by
    have hsm : ∀ i j, W1p.value ((c • σ) (i, j)) = c • W1p.value (σ (i, j)) := fun i j ↦ by
      rw [← W1p.valueL_apply, PiLp.smul_apply, map_smul, W1p.valueL_apply]
    simp_rw [hsm, inner_smul_left, RCLike.conj_to_real, ← Finset.mul_sum, hσ.2 q, mul_zero]⟩

theorem residualStressH1Submodule_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (residualStressH1Submodule Ω : Set (MatrixH1 Ω)) =
      {σ | (∀ i j : Fin d, σ (i, j) = σ (j, i)) ∧
        ∀ q : SobolevH1Vec Ω,
          ∑ i : Fin d, ∑ j : Fin d, ⟪W1p.value (σ (i, j)), w1pPartialDerivL j (q i)⟫_ℝ = 0} := by
  rfl

@[simp]
theorem mem_residualStressH1Submodule_iff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (σ : MatrixH1 Ω) :
    σ ∈ residualStressH1Submodule Ω ↔ (∀ i j : Fin d, σ (i, j) = σ (j, i)) ∧
      ∀ q : SobolevH1Vec Ω,
        ∑ i : Fin d, ∑ j : Fin d, ⟪W1p.value (σ (i, j)), w1pPartialDerivL j (q i)⟫_ℝ = 0 := by
  rw [← SetLike.mem_coe, residualStressH1Submodule_def, Set.mem_ofPred_eq]

/-- `residualStressH1Submodule Ω` is a closed subspace of `H¹(Ω; ℝ^{d × d})`. -/
theorem isClosed_residualStressH1Submodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    IsClosed (residualStressH1Submodule Ω : Set (MatrixH1 Ω)) := by
  have heq : (residualStressH1Submodule Ω : Set (MatrixH1 Ω)) =
      (⋂ (i : Fin d) (j : Fin d), (symmSwapDiffL Ω i j) ⁻¹' {0}) ∩
      (⋂ q : SobolevH1Vec Ω, (weakTractionTestL Ω q) ⁻¹' {0}) := by
    ext σ; simp only [mem_residualStressH1Submodule_iff, SetLike.mem_coe, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, symmSwapDiffL,
      sub_apply, PiLp.proj_apply, sub_eq_zero, weakTractionTestL_apply]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_singleton.preimage (symmSwapDiffL Ω i j).continuous).inter
    (isClosed_iInter fun q ↦ isClosed_singleton.preimage (weakTractionTestL Ω q).continuous)

/-- `residualStressH1Submodule Ω` is a complete Hilbert space. -/
theorem completeSpace_residualStressH1Submodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace (residualStressH1Submodule Ω) :=
  (isClosed_residualStressH1Submodule Ω).completeSpace_coe

/-- The compact `L²` inclusion `J : H¹_R(Ω) →L[ℝ] L²(Ω; ℝ^{d × d})`. -/
def residualStressL2InclL (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    residualStressH1Submodule Ω →L[ℝ] MatrixL2 Ω :=
  (matrixH1ValueL Ω).comp (residualStressH1Submodule Ω).subtypeL

@[simp]
theorem residualStressL2InclL_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : residualStressH1Submodule Ω) (p : Fin d × Fin d) :
    residualStressL2InclL Ω u p = W1p.value ((u : MatrixH1 Ω) p) :=
  W1p.valueL_apply ((u : MatrixH1 Ω) p)

/-- By Rellich–Kondrachov compactness, `residualStressL2InclL Ω` is compact (`d ≥ 1`). -/
theorem isCompactOperator_residualStressL2InclL (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (residualStressL2InclL Ω) :=
  (isCompactOperator_matrixPiLpMapL
    (isCompactOperator_valueL_of_isSmoothBoundedDomain hd hΩ)).comp_clm
    (residualStressH1Submodule Ω).subtypeL

private theorem volume_frontier_eq_zero_of_isCompactSmoothDomain (hd : 2 ≤ d)
    {Ω' : Set (EuclideanSpace ℝ (Fin d))} (hΩ' : IsCompactSmoothDomain Ω') :
    volume (frontier Ω') = 0 := by
  have hlt : μHE[d - 1] (frontier (interior Ω')) < ⊤ := by
    have hsm := surfaceMeasure_lt_top hd hΩ'.isSmoothBoundedDomain_interior
    rwa [surfaceMeasure_def, Measure.restrict_apply_univ] at hsm
  have h0 : μHE[d] (frontier (interior Ω')) = 0 :=
    (Measure.euclideanHausdorffMeasure_zero_or_top (by omega : d - 1 < d) _).resolve_right hlt.ne
  rwa [← hΩ'.frontier_interior, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume d]

private theorem denseRange_restrict_testFunctionVec (hd : 1 ≤ d)
    {Ω' : Set (EuclideanSpace ℝ (Fin d))} (hΩ' : IsCompactSmoothDomain Ω') :
    DenseRange (fun φ : Fin d → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) ↦
      (WithLp.toLp 2 fun i ↦ W1p.restrictL (le_top : (⟨interior Ω', isOpen_interior⟩ :
          Opens (EuclideanSpace ℝ (Fin d))) ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (φ i)) :
        SobolevH1Vec (⟨interior Ω', isOpen_interior⟩ : Opens (EuclideanSpace ℝ (Fin d))))) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨interior Ω', isOpen_interior⟩
  obtain ⟨T, hT⟩ := exists_extensionL_of_isSmoothBoundedDomain (Ω := Ω) hd
    hΩ'.isSmoothBoundedDomain_interior
  have hsurj : Function.Surjective (W1p.restrictL (p := 2) (mu := volume) (le_top : Ω ≤ ⊤)) :=
    fun v ↦ ⟨T v, by simpa using congrArg (· v) hT⟩
  have hdense := hsurj.denseRange.comp
    (W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2) ENNReal.ofNat_ne_top)
    (W1p.restrictL le_top).continuous
  rw [Metric.denseRange_iff]; intro q ε hε
  choose φ hφ using fun i : Fin d ↦
    Metric.denseRange_iff.mp hdense (q i) (ε / ((d : ℝ) + 1)) (by positivity)
  refine ⟨φ, ?_⟩; rw [dist_eq_norm]
  let Rφ : SobolevH1Vec Ω := WithLp.toLp 2 fun i ↦
    W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (φ i))
  change ‖q - Rφ‖ < ε
  have hsq : ‖q - Rφ‖ ^ 2 < ε ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; have hlt : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by nlinarith
    calc ∑ i : Fin d, ‖q i - Rφ i‖ ^ 2 ≤ ∑ _i : Fin d, (ε / ((d : ℝ) + 1)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
            ((dist_eq_norm _ _).symm.trans_le (hφ i).le) 2
      _ = ((d : ℝ) / ((d : ℝ) + 1) ^ 2) * ε ^ 2 := by simp [Finset.sum_const]; field_simp
      _ < 1 * ε ^ 2 :=
          mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr hlt) (sq_pos_of_pos hε)
      _ = ε ^ 2 := one_mul _
  nlinarith [norm_nonneg (q - Rφ), hε]

/-- Every classical `C¹` residual stress on a compact smooth domain `Ω'` (`\mathcal{Q}_R`)
embeds into the Sobolev residual stress space `residualStressH1Submodule (interior Ω')`. -/
theorem smooth_residualStress_mem_residualStressH1 (hd : 2 ≤ d)
    {Ω' W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ' : IsCompactSmoothDomain Ω') (hW : IsOpen W) (hΩ'W : Ω' ⊆ W)
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hσ : IsResidualStress σ Ω' W) :
    ∃ u : residualStressH1Submodule (⟨interior Ω', isOpen_interior⟩ :
        Opens (EuclideanSpace ℝ (Fin d))),
      ∀ i j : Fin d,
        W1p.value ((u : MatrixH1 (⟨interior Ω', isOpen_interior⟩ :
            Opens (EuclideanSpace ℝ (Fin d)))) (i, j)) =ᵐ[volume.restrict (interior Ω')]
          fun x ↦ σ x i j := by
  classical
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨interior Ω', isOpen_interior⟩
  have hΩsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω' := interior_subset
  have hσ_reg := (isResidualStress_iff.mp hσ).1
  have hσ_cd := (isRegularStressOn_iff.mp hσ_reg).2
  have hσ_symm := (isRegularStressOn_iff.mp hσ_reg).1
  choose u hu_val _ using fun p : Fin d × Fin d ↦
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω)
      (p := 2) hW (hσ_cd p.1 p.2) hΩ'.isCompact hΩsub hΩ'W
  let U : MatrixH1 Ω := WithLp.toLp 2 u
  have hsymm : ∀ i j : Fin d, U (i, j) = U (j, i) := fun i j ↦ by
    apply W1p.ext_value; apply Lp.ext
    filter_upwards [hu_val (i, j), hu_val (j, i), ae_restrict_mem isOpen_interior.measurableSet]
      with x hx1 hx2 hxΩ
    change W1p.value (u (i, j)) x = W1p.value (u (j, i)) x
    rw [hx1, hx2, (hσ_symm x (hΩ'W (hΩsub hxΩ))).apply j i]
  have hvol0 : volume (Ω' \ (Ω : Set (EuclideanSpace ℝ (Fin d)))) = 0 :=
    hΩ'.frontier_eq_diff ▸ volume_frontier_eq_zero_of_isCompactSmoothDomain hd hΩ'
  have hweak : ∀ φ : Fin d → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      ∑ i : Fin d, ∑ j : Fin d, ⟪W1p.value (U (i, j)),
        w1pPartialDerivL j (W1p.restrictL (le_top : Ω ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ 2 (φ i)))⟫_ℝ = 0 := fun φ ↦ by
    let q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ WithLp.toLp 2 (fun i ↦ φ i x)
    have hq_cd : ContDiffOn ℝ 1 q W :=
      ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.contDiff.of_le
        le_top).comp_contDiffOn (contDiffOn_pi.mpr fun i ↦
          ((φ i).contDiff.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffOn)
    have hset_eq : (Ω : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] Ω' :=
      MeasureTheory.ae_eq_set.mpr
        ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hΩsub ▸ subset_rfl) measure_empty, hvol0⟩
    have hint_eq : (∫ x in (Ω : Set _),
        ⟪σ x, Matrix.infinitesimalStrain (Matrix.deformationMatrix q x)⟫_ℝ) = 0 := by
      rw [setIntegral_congr_set hset_eq]
      exact integral_residual_inner_infinitesimalStrain_eq_zero hd hΩ' hW hΩ'W hσ hq_cd
    have hinner_eq : ∀ i j : Fin d, ⟪W1p.value (U (i, j)),
        w1pPartialDerivL j (W1p.restrictL (le_top : Ω ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ 2 (φ i)))⟫_ℝ =
        ∫ x in (Ω : Set _),
          σ x i j * fderiv ℝ (fun y ↦ φ i y) x (EuclideanSpace.single j (1 : ℝ)) := fun i j ↦ by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      have hw := w1pPartialDerivL_apply_ae j (W1p.restrictL (le_top : Ω ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 (φ i)))
      have hg := (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 (φ i))).trans
        ((W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (φ i)).filter_mono
          (ae_mono Measure.restrict_le_self))
      filter_upwards [hu_val (i, j), hw, hg] with x hval hderiv hgrad
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
      change W1p.value (u (i, j)) x * _ = _; rw [hval, hderiv, hgrad, inner_gradient_left]
    have hdef_eq : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪σ x, Matrix.infinitesimalStrain (Matrix.deformationMatrix q x)⟫_ℝ =
          ∑ i : Fin d, ∑ j : Fin d,
            σ x i j * fderiv ℝ (fun y ↦ φ i y) x (EuclideanSpace.single j 1) := fun x hx ↦ by
      rw [← frobenius_inner_eq_infinitesimalStrain (hσ_symm x (hΩ'W (hΩsub hx))),
        frobenius_real_inner_eq_sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hdm : Matrix.deformationMatrix q x i j =
          fderiv ℝ (fun y ↦ φ i y) x (EuclideanSpace.single j (1 : ℝ)) := by
        have h1 := Matrix.deformationMatrix_mulVec q x (EuclideanSpace.single j (1 : ℝ))
        have h2 : ((Matrix.deformationMatrix q x).toEuclideanLin
            (EuclideanSpace.single j (1 : ℝ))) i = Matrix.deformationMatrix q x i j := by
          change ((Matrix.deformationMatrix q x).mulVec (EuclideanSpace.single j (1 : ℝ))) i = _
          simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
        have hqdiff : HasFDerivAt q
            ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap.comp
              (ContinuousLinearMap.pi fun k ↦ fderiv ℝ (fun y ↦ φ k y) x)) x :=
          (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp x
            (hasFDerivAt_pi.mpr fun k ↦ ((φ k).contDiff.differentiable (by simp) x).hasFDerivAt)
        rw [← h2, congrArg (fun v ↦ v i) h1, hqdiff.fderiv]; rfl
      rw [hdm, mul_comm]
    have hint_term : ∀ i j : Fin d, Integrable (fun x ↦ σ x i j *
        fderiv ℝ (fun y ↦ φ i y) x (EuclideanSpace.single j (1 : ℝ)))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun i j ↦
      ((((hσ_cd i j).continuousOn.mono hΩ'W).mul
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).continuous.comp
          ((φ i).contDiff.continuous_fderiv (by simp))).continuousOn).integrableOn_compact
        hΩ'.isCompact).mono_set hΩsub
    simp_rw [hinner_eq]
    rw [← Finset.sum_congr rfl (fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hint_term i j),
      ← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_term i j, ← hint_eq]
    exact setIntegral_congr_fun isOpen_interior.measurableSet fun x hx ↦ (hdef_eq x hx).symm
  let L : SobolevH1Vec Ω →L[ℝ] ℝ := ∑ i : Fin d, ∑ j : Fin d,
    ((innerSL ℝ (W1p.value (U (i, j)))).comp (w1pPartialDerivL j)).comp (PiLp.proj 2 _ i)
  have hL_apply : ∀ q : SobolevH1Vec Ω,
      L q = ∑ i : Fin d, ∑ j : Fin d, ⟪W1p.value (U (i, j)), w1pPartialDerivL j (q i)⟫_ℝ :=
    fun q ↦ by simp [L]
  have hL_zero : ∀ q : SobolevH1Vec Ω, L q = 0 := fun q ↦
    congrFun ((denseRange_restrict_testFunctionVec (by omega : 1 ≤ d) hΩ').equalizer
      L.continuous continuous_const (funext fun φ ↦ by
        change L (WithLp.toLp 2 fun i ↦ W1p.restrictL (le_top : Ω ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ 2 (φ i))) = 0
        rw [hL_apply]; exact hweak φ)) q
  exact ⟨⟨U, hsymm, fun q ↦ by rw [← hL_apply]; exact hL_zero q⟩, fun i j ↦ hu_val (i, j)⟩

private def airyTestEntry {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (ψ : 𝓓(Ω, ℝ)) (i j : Fin d) : 𝓓(Ω, ℝ) :=
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  if i.1 = 0 ∧ j.1 = 0 then LineDeriv.lineDerivOp e₁ (LineDeriv.lineDerivOp e₁ ψ)
  else if i.1 = 1 ∧ j.1 = 1 then LineDeriv.lineDerivOp e₀ (LineDeriv.lineDerivOp e₀ ψ)
  else if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then
    -(LineDeriv.lineDerivOp e₀ (LineDeriv.lineDerivOp e₁ ψ))
  else 0

private theorem airyTestEntry_symm {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (ψ : 𝓓(Ω, ℝ)) (i j : Fin d) :
    airyTestEntry hd ψ i j = airyTestEntry hd ψ j i := by
  dsimp only [airyTestEntry]
  by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0 <;>
    by_cases hi1 : i.1 = 1 <;> by_cases hj1 : j.1 = 1 <;> simp [hi0, hj0, hi1, hj1]

private theorem airyTestEntry_div_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (ψ : 𝓓(Ω, ℝ)) (i : Fin d) :
    ∑ j : Fin d, LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ))
      (airyTestEntry hd ψ i j) = 0 := by
  classical
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  let e₀ := EuclideanSpace.single i₀ (1 : ℝ); let e₁ := EuclideanSpace.single i₁ (1 : ℝ)
  have hne : i₀ ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; simp [i₀, i₁] at hv
  have hsum2 : (∑ j : Fin d, LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ))
        (airyTestEntry hd ψ i j)) =
      LineDeriv.lineDerivOp e₀ (airyTestEntry hd ψ i i₀) +
        LineDeriv.lineDerivOp e₁ (airyTestEntry hd ψ i i₁) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase i₀).erase i₁,
        LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) (airyTestEntry hd ψ i j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj0 : j.1 ≠ 0 :=
          fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
        have hj1 : j.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp [airyTestEntry, hj0, hj1]
    rw [hrest, add_zero]
  rw [hsum2]
  by_cases hi0 : i.1 = 0
  · simp [airyTestEntry, hi0, i₀, i₁, e₀, e₁, LineDeriv.lineDerivOp_neg,
      TestFunction.lineDerivOp_comm (LineDeriv.lineDerivOp e₁ ψ) e₀ e₁]
  · by_cases hi1 : i.1 = 1
    · simp [airyTestEntry, hi1, i₀, i₁, e₀, e₁, LineDeriv.lineDerivOp_neg,
        TestFunction.lineDerivOp_comm (LineDeriv.lineDerivOp e₀ ψ) e₁ e₀,
        TestFunction.lineDerivOp_comm ψ e₀ e₁]
    · simp [airyTestEntry, hi0, hi1]

private lemma integrable_test_mul_lp {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(Ω, ℝ)) (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Integrable (fun x ↦ φ x * v x) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine ((Lp.memLp (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ))).integrable_mul
    (Lp.memLp v)).congr ?_
  filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ] with x hx
  dsimp only [Pi.mul_apply]; rw [hx]

private theorem airyStressSobolev_mem {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (ψ : 𝓓(Ω, ℝ)) :
    (WithLp.toLp 2 fun p : Fin d × Fin d ↦
      W1p.ofTestFunctionₗ volume Ω 2 (airyTestEntry hd ψ p.1 p.2)) ∈
        residualStressH1Submodule Ω := by
  let U : MatrixH1 Ω := WithLp.toLp 2 fun p : Fin d × Fin d ↦
    W1p.ofTestFunctionₗ volume Ω 2 (airyTestEntry hd ψ p.1 p.2)
  refine (mem_residualStressH1Submodule_iff U).mpr ⟨fun i j ↦ ?_, fun q ↦ ?_⟩
  · change W1p.ofTestFunctionₗ volume Ω 2 (airyTestEntry hd ψ i j) =
      W1p.ofTestFunctionₗ volume Ω 2 (airyTestEntry hd ψ j i); rw [airyTestEntry_symm]
  · have hterm : ∀ i j : Fin d, ⟪W1p.value (U (i, j)), w1pPartialDerivL j (q i)⟫_ℝ =
        - ∫ x in (Ω : Set _), (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ))
            (airyTestEntry hd ψ i j)) x * W1p.value (q i) x := fun i j ↦ by
      let φij := airyTestEntry hd ψ i j
      let dφ := LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) φij
      have hibp := (mem_w1pSubmodule_iff (q i : Sobolev1JetLp volume Ω 2)).mp (q i).property
        φij (EuclideanSpace.single j (1 : ℝ))
      have h1 : ∫ x in (Ω : Set _),
          (dφ x * W1p.value (q i) x + φij x * w1pPartialDerivL j (q i) x) = 0 := by
        refine (integral_congr_ae ?_).trans hibp
        filter_upwards [w1pPartialDerivL_apply_ae j (q i)] with x hx
        simp only [dφ, TestFunction.lineDerivOp_apply]
        rw [← W1p.value_coe (q i), Sobolev1JetLp.candidateWeakFDeriv_apply,
          ← W1p.gradient_coe (q i), real_inner_comm, ← hx]
      rw [integral_add (integrable_test_mul_lp dφ (W1p.value (q i)))
        (integrable_test_mul_lp φij (w1pPartialDerivL j (q i)))] at h1
      have hl : ⟪W1p.value (U (i, j)), w1pPartialDerivL j (q i)⟫_ℝ =
          ∫ x in (Ω : Set _), φij x * w1pPartialDerivL j (q i) x := by
        change ⟪W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φij), _⟫_ℝ = _
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φij]
          with x hx; rw [RCLike.inner_apply, conj_trivial, mul_comm, hx]
      rw [hl]; linarith
    simp_rw [hterm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_neg_distrib, neg_eq_zero, ← integral_finsetSum Finset.univ fun j _ ↦
      integrable_test_mul_lp _ (W1p.value (q i))]
    have hsum0 : (fun x ↦ ∑ j : Fin d, (LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ))
        (airyTestEntry hd ψ i j)) x * W1p.value (q i) x) = fun _ ↦ (0 : ℝ) := funext fun x ↦ by
      have h0 := congrArg (fun f : 𝓓(Ω, ℝ) ↦ f x) (airyTestEntry_div_eq_zero hd ψ i)
      simp only [Finset.sum_apply, FunLike.coe_sum, FunLike.coe_zero, Pi.zero_apply] at h0
      rw [← Finset.sum_mul, h0, zero_mul]
    rw [hsum0, integral_zero]

private def airyStressSobolev {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (ψ : 𝓓(Ω, ℝ)) : residualStressH1Submodule Ω :=
  ⟨WithLp.toLp 2 fun p : Fin d × Fin d ↦
      W1p.ofTestFunctionₗ volume Ω 2 (airyTestEntry hd ψ p.1 p.2), airyStressSobolev_mem hd ψ⟩

private theorem isBump_airyStress_ne_zero {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 < r) (hball : closedBall c (3 * r / 4) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ ψ : 𝓓(Ω, ℝ),
      tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ closedBall c (3 * r / 4) ∧
      residualStressL2InclL Ω (airyStressSobolev hd ψ) ≠ 0 := by
  classical
  let χ : ContDiffBump c :=
    { rIn := r / 2, rOut := 3 * r / 4, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let ψ : 𝓓(Ω, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, by rw [χ.tsupport_eq]; exact hball⟩
  refine ⟨ψ, by rw [show (ψ : _ → ℝ) = χ from rfl, χ.tsupport_eq], fun h0 ↦ ?_⟩
  have hu00 : W1p.value ((airyStressSobolev hd ψ : MatrixH1 Ω) (⟨0, by omega⟩, ⟨0, by omega⟩)) =
      0 := by
    simpa [residualStressL2InclL_apply] using
      congrArg (fun z : MatrixL2 Ω ↦ z (⟨0, by omega⟩, ⟨0, by omega⟩)) h0
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  let φ00 : 𝓓(Ω, ℝ) := airyTestEntry hd ψ ⟨0, by omega⟩ ⟨0, by omega⟩
  have hφ00_ae : (φ00 : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
    have hae := W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ00
    change W1p.value ((airyStressSobolev hd ψ : MatrixH1 Ω) (⟨0, by omega⟩, ⟨0, by omega⟩))
      =ᵐ[_] _ at hae
    rw [hu00] at hae
    have hz : ((0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : _ → ℝ)
        =ᵐ[volume.restrict (Ω : Set _)] 0 := Lp.coeFn_zero ℝ 2 _
    filter_upwards [hae, hz] with x hx hzx; exact hx.symm.trans hzx
  have hφ00_Ω : ∀ x ∈ (Ω : Set _), φ00 x = 0 := fun x hx ↦ by
    by_contra hne
    have hpos : 0 < volume ({y ∈ (Ω : Set _) | φ00 y ≠ 0}) :=
      (Ω.isOpen.inter (isOpen_ne.preimage φ00.contDiff.continuous)).measure_pos volume
        ⟨x, hx, hne⟩
    have hset : {y ∈ (Ω : Set _) | φ00 y ≠ 0} = {y | ¬ (y ∈ (Ω : Set _) → φ00 y = 0)} := by
      ext y; simp
    exact hpos.ne' (hset ▸ ae_iff.mp ((ae_restrict_iff' Ω.isOpen.measurableSet).mp hφ00_ae))
  have hφ00_all : ∀ x, φ00 x = 0 := fun x ↦ if hx : x ∈ (Ω : Set _) then hφ00_Ω x hx
    else image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ00.tsupport_subset' hm)
  have hφ00_eq : φ00 = LineDeriv.lineDerivOp e₁ (LineDeriv.lineDerivOp e₁ ψ) := by
    simp [φ00, airyTestEntry, e₁]
  let f : ℝ → ℝ := fun t ↦ ψ (c + t • e₁)
  let g : ℝ → ℝ := fun t ↦ (LineDeriv.lineDerivOp e₁ ψ) (c + t • e₁)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ c + s • e₁) e₁ t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const e₁).const_add c
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (g t) t := fun t ↦ by
    have hcomp := (ψ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hline t)
    dsimp only [f, g]; rwa [TestFunction.lineDerivOp_apply_eq_fderiv]
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have hcomp := ((LineDeriv.lineDerivOp e₁ ψ).contDiff.differentiable (by simp)
      (c + t • e₁)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have hval : fderiv ℝ ((LineDeriv.lineDerivOp e₁ ψ : _ → ℝ)) (c + t • e₁) e₁ = 0 := by
      rw [← TestFunction.lineDerivOp_apply_eq_fderiv, ← hφ00_eq]; exact hφ00_all _
    dsimp only [g]; rwa [hval] at hcomp
  have hg_const : ∀ t : ℝ, g t = g 0 := fun t ↦ is_const_of_deriv_eq_zero
    (fun s ↦ (hg_deriv s).differentiableAt) (fun s ↦ (hg_deriv s).deriv) t 0
  have hlin : ∀ t : ℝ, f t - g 0 * t = f 0 := fun t ↦ by
    have h : ∀ s : ℝ, HasDerivAt (fun r ↦ f r - g 0 * r) 0 s := fun s ↦ by
      have h1 := (hf_deriv s).sub ((hasDerivAt_id s).const_mul (g 0))
      rwa [hg_const s, mul_one, sub_self] at h1
    simpa using is_const_of_deriv_eq_zero (fun s ↦ (h s).differentiableAt)
      (fun s ↦ (h s).deriv) t 0
  have hf0 : f 0 = 1 := by
    dsimp only [f]; rw [zero_smul, add_zero]
    exact χ.one_of_mem_closedBall (mem_closedBall_self (by positivity))
  have he1_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have hfz : ∀ t : ℝ, r ≤ |t| → f t = 0 := fun t ht ↦ Function.notMem_support.mp fun hm ↦ by
    have hm' : c + t • e₁ ∈ Function.support (χ : _ → ℝ) := hm
    rw [χ.support_eq, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      he1_norm, mul_one] at hm'
    linarith [show |t| < 3 * r / 4 from hm']
  have h1 := hlin r; have h2 := hlin (-r)
  rw [hfz r (by rw [abs_of_pos hr]), hf0] at h1
  rw [hfz (-r) (by rw [abs_neg, abs_of_pos hr]), hf0] at h2; linarith

/-- For `d ≥ 2` and any nonempty open set `Ω ⊆ ℝ^d`, the `L²`-closure of the Sobolev residual
stress space `residualStressH1Submodule Ω` is infinite-dimensional. -/
theorem not_finiteDimensional_rangeClosure_residualStressL2InclL (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ¬ FiniteDimensional ℝ
      (LinearMap.range (residualStressL2InclL Ω).toLinearMap).topologicalClosure := by
  intro hfin; obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨R, hR, hRball⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let rad : ℕ → ℝ := fun n ↦ R / 2 ^ (n + 3)
  let c : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ x₀ + (R / 2 ^ (n + 1)) • e₀
  have hpow : ∀ n, (2 : ℝ) ^ (n + 3) = 4 * 2 ^ (n + 1) := fun n ↦ by
    rw [show n + 3 = (n + 1) + 2 by omega, pow_add]; ring
  have hc_ball : ∀ n, closedBall (c n) (3 * rad n / 4) ⊆ (Ω : Set _) := fun n x hx ↦ by
    refine hRball (mem_ball.mpr ?_); rw [dist_eq_norm]
    have hx1 : ‖x - c n‖ ≤ 3 * rad n / 4 := by simpa [mem_closedBall, dist_eq_norm] using hx
    have hc1 : ‖c n - x₀‖ = R / 2 ^ (n + 1) := by
      simp [c, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R / 2 ^ (n + 1)), he₀_norm]
    have hpow2 : (2 : ℝ) ≤ 2 ^ (n + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ n + 1)
    have hsum_lt : 3 * rad n / 4 + R / 2 ^ (n + 1) < R := by
      dsimp only [rad]; rw [hpow n]
      calc 3 * (R / (4 * 2 ^ (n + 1))) / 4 + R / 2 ^ (n + 1)
          = (19 / 16) * (R / 2 ^ (n + 1)) := by ring
        _ ≤ (19 / 16) * (R / 2) := by gcongr
        _ < R := by linarith
    exact (norm_sub_le_norm_sub_add_norm_sub x (c n) x₀).trans_lt
      (lt_of_le_of_lt (add_le_add hx1 hc1.le) hsum_lt)
  have hdisj_lt : ∀ m n : ℕ, m < n →
      Disjoint (closedBall (c m) (3 * rad m / 4)) (closedBall (c n) (3 * rad n / 4)) := by
    intro m n hmn; refine Set.disjoint_left.mpr fun x hxm hxn ↦ ?_
    have hxm' : ‖x - c m‖ ≤ 3 * rad m / 4 := by simpa [mem_closedBall, dist_eq_norm] using hxm
    have hxn' : ‖x - c n‖ ≤ 3 * rad n / 4 := by simpa [mem_closedBall, dist_eq_norm] using hxn
    have hpow_ge : 2 * (2 : ℝ) ^ (m + 1) ≤ 2 ^ (n + 1) := by
      rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hcmn : ‖c m - c n‖ = R / 2 ^ (m + 1) - R / 2 ^ (n + 1) := by
      have heq : c m - c n = (R / 2 ^ (m + 1) - R / 2 ^ (n + 1)) • e₀ := by
        simp only [c]; rw [sub_smul]; abel
      rw [heq, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg]
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left hR.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega)))
    have hrad_le : rad n ≤ rad m / 2 := by
      dsimp only [rad]; rw [hpow m, hpow n]
      calc R / (4 * 2 ^ (n + 1)) ≤ R / (2 * (4 * 2 ^ (m + 1))) :=
            div_le_div_of_nonneg_left hR.le (by positivity) (by linarith)
        _ = (R / (4 * 2 ^ (m + 1))) / 2 := by ring
    have hcmn_ge : R / (2 * 2 ^ (m + 1)) ≤ ‖c m - c n‖ := by
      have hpos_m : (0 : ℝ) < 2 * 2 ^ (m + 1) := by positivity
      have hle := div_le_div_of_nonneg_left hR.le hpos_m hpow_ge
      rw [hcmn]; linarith [show R / (2 : ℝ) ^ (m + 1) = 2 * (R / (2 * 2 ^ (m + 1))) by ring]
    have hsum_lt : 3 * rad m / 4 + 3 * rad n / 4 < R / (2 * 2 ^ (m + 1)) := by
      have hpos_pow : 0 < (2 : ℝ) ^ (m + 1) := by positivity
      calc 3 * rad m / 4 + 3 * rad n / 4 ≤ 3 * rad m / 4 + 3 * (rad m / 2) / 4 := by linarith
        _ = (9 / 32) * (R / 2 ^ (m + 1)) := by dsimp only [rad]; rw [hpow m]; ring
        _ < (1 / 2) * (R / 2 ^ (m + 1)) :=
            mul_lt_mul_of_pos_right (by norm_num) (div_pos hR hpos_pow)
        _ = R / (2 * 2 ^ (m + 1)) := by ring
    have htri := norm_sub_le_norm_sub_add_norm_sub (c m) x (c n)
    rw [norm_sub_rev (c m) x] at htri; linarith
  have hdisj : ∀ m n : ℕ, m ≠ n →
      Disjoint (closedBall (c m) (3 * rad m / 4)) (closedBall (c n) (3 * rad n / 4)) :=
    fun m n hmn ↦ (lt_or_gt_of_ne hmn).elim (hdisj_lt m n) fun h ↦ (hdisj_lt n m h).symm
  choose ψ hψ_supp hψ_ne using fun n ↦
    isBump_airyStress_ne_zero hd (by dsimp only [rad]; positivity) (hc_ball n)
  let M : Submodule ℝ (MatrixL2 Ω) :=
    (LinearMap.range (residualStressL2InclL Ω).toLinearMap).topologicalClosure
  let J_u : ℕ → MatrixL2 Ω := fun n ↦ residualStressL2InclL Ω (airyStressSobolev hd (ψ n))
  let v : ℕ → M := fun n ↦ ⟨‖J_u n‖⁻¹ • J_u n,
    M.smul_mem _ (Submodule.le_topologicalClosure _ ⟨airyStressSobolev hd (ψ n), rfl⟩)⟩
  have horth : Orthonormal ℝ v := by
    refine ⟨fun n ↦ ?_, fun m n hmn ↦ ?_⟩
    · change ‖‖J_u n‖⁻¹ • J_u n‖ = 1
      rw [norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hψ_ne n))
    · change ⟪‖J_u m‖⁻¹ • J_u m, ‖J_u n‖⁻¹ • J_u n⟫_ℝ = 0
      rw [real_inner_smul_left, real_inner_smul_right]
      have hzero : ⟪J_u m, J_u n⟫_ℝ = 0 := by
        dsimp only [J_u]; rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun p _ ↦ ?_
        rw [residualStressL2InclL_apply, residualStressL2InclL_apply, L2.inner_def]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2)
            (airyTestEntry hd (ψ m) p.1 p.2),
          W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2)
            (airyTestEntry hd (ψ n) p.1 p.2)] with x hxm hxn
        change W1p.value (W1p.ofTestFunctionₗ volume Ω 2
          (airyTestEntry hd (ψ m) p.1 p.2)) x = _ at hxm
        change W1p.value (W1p.ofTestFunctionₗ volume Ω 2
          (airyTestEntry hd (ψ n) p.1 p.2)) x = _ at hxn
        change (W1p.value (W1p.ofTestFunctionₗ volume Ω 2
          (airyTestEntry hd (ψ n) p.1 p.2)) x) * (W1p.value (W1p.ofTestFunctionₗ volume Ω 2
          (airyTestEntry hd (ψ m) p.1 p.2)) x) = 0
        rw [hxm, hxn]
        have hsupp : ∀ (k : ℕ) (i j : Fin d),
            tsupport (airyTestEntry hd (ψ k) i j : _ → ℝ) ⊆ closedBall (c k) (3 * rad k / 4) :=
          fun k i j ↦ Subset.trans (by
            dsimp only [airyTestEntry]; split_ifs
            · exact (TestFunction.tsupport_lineDerivOp_subset _ _).trans
                (TestFunction.tsupport_lineDerivOp_subset _ _)
            · exact (TestFunction.tsupport_lineDerivOp_subset _ _).trans
                (TestFunction.tsupport_lineDerivOp_subset _ _)
            · rw [FunLike.coe_neg, tsupport_neg]
              exact (TestFunction.tsupport_lineDerivOp_subset _ _).trans
                (TestFunction.tsupport_lineDerivOp_subset _ _)
            · rw [FunLike.coe_zero, tsupport_zero]; exact empty_subset _) (hψ_supp k)
        by_cases hxm_in : x ∈ closedBall (c m) (3 * rad m / 4)
        · have hnot : x ∉ tsupport (airyTestEntry hd (ψ n) p.1 p.2 : _ → ℝ) := fun hm ↦
            Set.disjoint_left.mp (hdisj m n hmn) hxm_in (hsupp n p.1 p.2 hm)
          simp [image_eq_zero_of_notMem_tsupport hnot]
        · have hnot : x ∉ tsupport (airyTestEntry hd (ψ m) p.1 p.2 : _ → ℝ) := fun hm ↦
            hxm_in (hsupp m p.1 p.2 hm)
          simp [image_eq_zero_of_notMem_tsupport hnot]
      rw [hzero, mul_zero, mul_zero]
  have hcard : Cardinal.aleph0 ≤ Module.rank ℝ M := by
    simpa [Cardinal.mk_nat] using horth.linearIndependent.cardinal_le_rank
  exact (not_lt_of_ge hcard) (Module.rank_lt_aleph0 ℝ M)

end ResidualSobolevSpace

/-! ### 2. Appendix A Variational Eigenvalue Problem (`\ref{three_eqns2}`, `\ref{ort1}`) -/

section VariationalEigenproblem

variable {d : ℕ}

/-- Weak variational formulation of the Appendix A eigenvalue problem (`\ref{three_eqns2}`). -/
def IsWeakResidualEigenpair (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : residualStressH1Submodule Ω) (lam : ℝ) : Prop :=
  ∀ v : residualStressH1Submodule Ω, matrixH1GradInner Ω (u : MatrixH1 Ω) (v : MatrixH1 Ω) =
    lam * ⟪residualStressL2InclL Ω u, residualStressL2InclL Ω v⟫_ℝ

theorem isWeakResidualEigenpair_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : residualStressH1Submodule Ω) (lam : ℝ) :
    IsWeakResidualEigenpair Ω u lam =
      ∀ v : residualStressH1Submodule Ω, matrixH1GradInner Ω (u : MatrixH1 Ω) (v : MatrixH1 Ω) =
        lam * ⟪residualStressL2InclL Ω u, residualStressL2InclL Ω v⟫_ℝ := by rfl

/-- **Appendix A Orthogonality (`\ref{ort1}`, `ManuscriptArXiv.tex:1228`)**: any two weak
eigenpairs `(u₁, λ₁)` and `(u₂, λ₂)` with `λ₁ ≠ λ₂` are orthogonal in `L²(Ω)` and `H¹(Ω)`. -/
theorem residual_eigenproblem_orthogonality {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u₁ u₂ : residualStressH1Submodule Ω} {lam₁ lam₂ : ℝ}
    (h₁ : IsWeakResidualEigenpair Ω u₁ lam₁) (h₂ : IsWeakResidualEigenpair Ω u₂ lam₂)
    (hne : lam₁ ≠ lam₂) :
    ⟪residualStressL2InclL Ω u₁, residualStressL2InclL Ω u₂⟫_ℝ = 0 ∧
      matrixH1GradInner Ω (u₁ : MatrixH1 Ω) (u₂ : MatrixH1 Ω) = 0 := by
  have heq1 := h₁ u₂; have heq2 := h₂ u₁
  rw [matrixH1GradInner_comm, real_inner_comm] at heq2
  have hl2 : ⟪residualStressL2InclL Ω u₁, residualStressL2InclL Ω u₂⟫_ℝ = 0 :=
    (mul_eq_zero.mp (by linarith : (lam₁ - lam₂) * _ = 0)).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨hl2, by rw [heq1, hl2, mul_zero]⟩

private theorem continuousOn_finset_sum {ι α E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    exact heq ▸ (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Classical-to-weak equivalence (`\ref{three_eqns2}`, `ManuscriptArXiv.tex:1219-1220`)**:
any `C²` residual stress `(σ, μ, λ)` satisfying `-Δσ + ∇_s μ = λ σ` in `Ω`, `σ n = 0` on `∂Ω`,
and `∇_n σ · v = 0` against all symmetric `v n = 0` on `∂Ω` satisfies the weak variational
eigenvalue identity against every classical residual stress `v ∈ \mathcal{Q}_R`. -/
theorem classical_residual_eigenproblem_weak (hd : 2 ≤ d)
    {Ω' W : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ' : IsCompactSmoothDomain Ω') (hW : IsOpen W) (hΩ'W : Ω' ⊆ W)
    {σ v : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {μ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    (hσ : IsResidualStress σ Ω' W) (hσ2 : ∀ i j : Fin d, ContDiffOn ℝ 2 (fun x ↦ σ x i j) W)
    (hμ : ContDiffOn ℝ 1 μ W) (hv : IsResidualStress v Ω' W)
    (hpde : ∀ x ∈ Ω', ∀ i j : Fin d,
      -(∑ k : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ σ z i j) y
        (EuclideanSpace.single k (1 : ℝ))) x (EuclideanSpace.single k (1 : ℝ))) +
        Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x) i j = lam * σ x i j)
    (hbc : ∀ x ∈ frontier Ω', ∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin d,
        boundaryOutwardUnitNormal Ω' x k *
          fderiv ℝ (fun y ↦ σ y i j) x (EuclideanSpace.single k (1 : ℝ))) * v x i j = 0) :
    (∫ x in Ω', ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        fderiv ℝ (fun y ↦ σ y i j) x (EuclideanSpace.single k (1 : ℝ)) *
          fderiv ℝ (fun y ↦ v y i j) x (EuclideanSpace.single k (1 : ℝ))) =
      lam * ∫ x in Ω', ⟪σ x, v x⟫_ℝ := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  let d1 (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :=
    fderiv ℝ f x (e k)
  have hv_reg := (isResidualStress_iff.mp hv).1
  have hv_cd := (isRegularStressOn_iff.mp hv_reg).2
  have hσ_cd := (isRegularStressOn_iff.mp (isResidualStress_iff.mp hσ).1).2
  have hfd_σ : ∀ i j : Fin d, ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ (fun y ↦ σ y i j) x) W :=
    fun i j ↦ ((hσ2 i j).fderivWithin hW.uniqueDiffOn (m := 1) le_rfl).congr fun x hx ↦
      (fderivWithin_of_isOpen hW hx).symm
  have hcont_d1 : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ 1 f W → ∀ k,
      ContinuousOn (fun x ↦ d1 f x k) W := fun f hf k ↦
    (ContinuousLinearMap.apply ℝ ℝ (e k)).continuous.comp_continuousOn
      ((hf.continuousOn_fderivWithin hW.uniqueDiffOn (by simp)).congr fun x hx ↦
        (fderivWithin_of_isOpen hW hx).symm)
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
    WithLp.toLp 2 fun k ↦ ∑ i : Fin d, ∑ j : Fin d, v x i j * d1 (fun y ↦ σ y i j) x k
  have hF_cd : ContDiffOn ℝ 1 F W :=
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.contDiff.of_le
      le_top).comp_contDiffOn (contDiffOn_pi.mpr fun k ↦ ContDiffOn.sum fun i _ ↦
        ContDiffOn.sum fun j _ ↦ (hv_cd i j).mul
          ((ContinuousLinearMap.apply ℝ ℝ (e k)).contDiff.comp_contDiffOn (hfd_σ i j)))
  have hdivF : ∀ x ∈ Ω', divVec F x = (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        d1 (fun y ↦ σ y i j) x k * d1 (fun y ↦ v y i j) x k) + (∑ i : Fin d, ∑ j : Fin d,
        v x i j * ∑ k : Fin d, d1 (fun y ↦ d1 (fun z ↦ σ z i j) y k) x k) := fun x hx ↦ by
    have hxW := hΩ'W hx
    rw [divVec_eq_sum_single ((hF_cd.differentiableOn (by simp)).differentiableAt
      (hW.mem_nhds hxW))]
    have hcoord_eq : ∀ k : Fin d, d1 (fun y ↦ F y k) x k = ∑ i : Fin d, ∑ j : Fin d,
        (d1 (fun y ↦ σ y i j) x k * d1 (fun y ↦ v y i j) x k +
          v x i j * d1 (fun y ↦ d1 (fun z ↦ σ z i j) y k) x k) := fun k ↦ by
      have hterm : ∀ i j : Fin d, HasFDerivAt (fun y ↦ v y i j * d1 (fun z ↦ σ z i j) y k)
          (v x i j • fderiv ℝ (fun y ↦ d1 (fun z ↦ σ z i j) y k) x +
            d1 (fun z ↦ σ z i j) x k • fderiv ℝ (fun y ↦ v y i j) x) x := fun i j ↦
        (hv_reg.differentiableAt_entry hW hxW i j).hasFDerivAt.mul
          ((((ContinuousLinearMap.apply ℝ ℝ (e k)).contDiff.comp_contDiffOn
            (hfd_σ i j)).differentiableOn (by simp)).differentiableAt
            (hW.mem_nhds hxW)).hasFDerivAt
      have hsum : HasFDerivAt (fun y ↦ F y k) (∑ i : Fin d, ∑ j : Fin d,
          (v x i j • fderiv ℝ (fun y ↦ d1 (fun z ↦ σ z i j) y k) x +
            d1 (fun z ↦ σ z i j) x k • fderiv ℝ (fun y ↦ v y i j) x)) x := by
        change HasFDerivAt (fun y ↦ ∑ i : Fin d, ∑ j : Fin d,
          v y i j * d1 (fun z ↦ σ z i j) y k) _ x
        exact HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hterm i j
      change fderiv ℝ (fun y ↦ F y k) x (e k) = _; rw [hsum.fderiv]
      simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    change ∑ k : Fin d, d1 (fun y ↦ F y k) x k = _; simp_rw [hcoord_eq, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
  have hbdry0 : ∫ x, ⟪F x, boundaryOutwardUnitNormal Ω' x⟫_ℝ ∂surfaceMeasure Ω' = 0 := by
    rw [← hΩ'.surfaceMeasure_interior]; refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [ae_surfaceMeasure_frontier (interior Ω')] with x hx
    rw [hΩ'.frontier_interior] at hx
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change ∑ k : Fin d, boundaryOutwardUnitNormal Ω' x k *
      (∑ i : Fin d, ∑ j : Fin d, v x i j * d1 (fun y ↦ σ y i j) x k) = 0
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hre : (∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d,
        boundaryOutwardUnitNormal Ω' x k * (v x i j * d1 (fun y ↦ σ y i j) x k)) =
        ∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin d, boundaryOutwardUnitNormal Ω' x k *
          d1 (fun y ↦ σ y i j) x k) * v x i j := Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_mul]; simp_rw [mul_assoc, mul_comm (v x i j)]
    rw [hre]; exact hbc x hx
  have hdiv_zero : ∫ x in Ω', divVec F x = 0 :=
    (gaussGreen_outward hd hΩ' hW hΩ'W hF_cd).trans hbdry0
  have hA_cont : ContinuousOn (fun x ↦ ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      d1 (fun y ↦ σ y i j) x k * d1 (fun y ↦ v y i j) x k) W :=
    continuousOn_finset_sum Finset.univ fun i _ ↦ continuousOn_finset_sum Finset.univ fun j _ ↦
      continuousOn_finset_sum Finset.univ fun k _ ↦
        (hcont_d1 _ (hσ_cd i j) k).mul (hcont_d1 _ (hv_cd i j) k)
  have hB_cont : ContinuousOn (fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
      v x i j * ∑ k : Fin d, d1 (fun y ↦ d1 (fun z ↦ σ z i j) y k) x k) W :=
    continuousOn_finset_sum Finset.univ fun i _ ↦ continuousOn_finset_sum Finset.univ fun j _ ↦
      (hv_cd i j).continuousOn.mul (continuousOn_finset_sum Finset.univ fun k _ ↦ hcont_d1 _
        ((ContinuousLinearMap.apply ℝ ℝ (e k)).contDiff.comp_contDiffOn (hfd_σ i j)) k)
  have hB_eq : ∀ x ∈ Ω', (∑ i : Fin d, ∑ j : Fin d,
      v x i j * ∑ k : Fin d, d1 (fun y ↦ d1 (fun z ↦ σ z i j) y k) x k) =
      ⟪v x, Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x)⟫_ℝ -
        lam * ⟪σ x, v x⟫_ℝ := fun x hx ↦ by
    have hstep : ∀ i j : Fin d, ∑ k : Fin d, d1 (fun y ↦ d1 (fun z ↦ σ z i j) y k) x k =
        Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x) i j - lam * σ x i j :=
      fun i j ↦ by linarith [hpde x hx i j]
    simp_rw [hstep, frobenius_real_inner_eq_sum_mul (v x), frobenius_real_inner_eq_sum_mul (σ x),
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_eq : (∫ x in Ω', ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        d1 (fun y ↦ σ y i j) x k * d1 (fun y ↦ v y i j) x k) +
      (∫ x in Ω', ∑ i : Fin d, ∑ j : Fin d,
        v x i j * ∑ k : Fin d, d1 (fun y ↦ d1 (fun z ↦ σ z i j) y k) x k) = 0 := by
    rw [← integral_add ((hA_cont.mono hΩ'W).integrableOn_compact hΩ'.isCompact)
        ((hB_cont.mono hΩ'W).integrableOn_compact hΩ'.isCompact), ← hdiv_zero]
    exact setIntegral_congr_fun hΩ'.isClosed.measurableSet fun x hx ↦ (hdivF x hx).symm
  have hcont_sv : ContinuousOn (fun x ↦ lam * ⟪σ x, v x⟫_ℝ) W :=
    continuousOn_const.mul ((isResidualStress_iff.mp hσ).1.continuousOn.inner hv_reg.continuousOn)
  have hint_sv := (hcont_sv.mono hΩ'W).integrableOn_compact (μ := volume) hΩ'.isCompact
  have hint_μ : IntegrableOn
      (fun x ↦ ⟪v x, Matrix.infinitesimalStrain (Matrix.deformationMatrix μ x)⟫_ℝ) Ω' :=
    (((hB_cont.add hcont_sv).mono hΩ'W).integrableOn_compact (μ := volume)
      hΩ'.isCompact).congr_fun
      (fun x hx ↦ by rw [Pi.add_apply, hB_eq x hx, sub_add_cancel]) hΩ'.isClosed.measurableSet
  have hibp_μ := integral_residual_inner_infinitesimalStrain_eq_zero hd hΩ' hW hΩ'W hv hμ
  have hB_int_eq : (∫ x in Ω', ∑ i : Fin d, ∑ j : Fin d,
      v x i j * ∑ k : Fin d, d1 (fun y ↦ d1 (fun z ↦ σ z i j) y k) x k) =
      -(lam * ∫ x in Ω', ⟪σ x, v x⟫_ℝ) := by
    rw [setIntegral_congr_fun hΩ'.isClosed.measurableSet hB_eq, integral_sub hint_μ hint_sv,
      hibp_μ, zero_sub, integral_const_mul]
  linarith

/-- **Appendix A Spectral Expansion Theorem (`ManuscriptArXiv.tex:438-448, 1216-1246`)**:
on any nonempty smooth bounded domain `Ω ⊂ ℝ^d` (`d ≥ 2`), the variational eigenvalue problem
admits an `L²`-orthonormal `HilbertBasis` of `(range J).topologicalClosure` with eigenvalues
`0 ≤ eigval 0 ≤ eigval 1 ≤ ... → +∞` and eigenfunctions orthogonal in `L²(Ω)` and `H¹(Ω)`. -/
theorem exists_residual_stress_hilbertBasis (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    ∃ (basis : HilbertBasis ℕ ℝ
        (LinearMap.range (residualStressL2InclL Ω).toLinearMap).topologicalClosure)
      (eigval : ℕ → ℝ) (eigvec : ℕ → residualStressH1Submodule Ω),
      (∀ n, 0 ≤ eigval n) ∧ Monotone eigval ∧ Tendsto eigval atTop atTop ∧
      (∀ n, residualStressL2InclL Ω (eigvec n) = (basis n : MatrixL2 Ω)) ∧
      (∀ n, IsWeakResidualEigenpair Ω (eigvec n) (eigval n)) ∧
      (∀ p q : ℕ, p ≠ q →
        ⟪residualStressL2InclL Ω (eigvec p), residualStressL2InclL Ω (eigvec q)⟫_ℝ = 0 ∧
          matrixH1GradInner Ω (eigvec p : MatrixH1 Ω) (eigvec q : MatrixH1 Ω) = 0) := by
  have : CompleteSpace (residualStressH1Submodule Ω) := completeSpace_residualStressH1Submodule Ω
  let B : residualStressH1Submodule Ω →L[ℝ] residualStressH1Submodule Ω →L[ℝ] ℝ := innerSL ℝ
  have hB : IsCoercive B := ⟨1, zero_lt_one, fun u ↦ by
    change 1 * ‖u‖ * ‖u‖ ≤ ⟪u, u⟫_ℝ; rw [one_mul, real_inner_self_eq_norm_mul_norm]⟩
  have hspec := IsCoercive.exists_hilbertBasis_rangeClosure_nat_forall_apply_eq_smul_inner
    (V := residualStressH1Submodule Ω) (H := MatrixL2 Ω) hB
    (isCompactOperator_residualStressL2InclL (by omega : 1 ≤ d) hΩ)
    (fun u v ↦ real_inner_comm v u)
    (not_finiteDimensional_rangeClosure_residualStressL2InclL hd hne)
  rcases hspec with ⟨basis, κ, eigvec, _, hmono_κ, htend_κ, hJeq, heig_κ⟩
  let eigval : ℕ → ℝ := fun n ↦ κ n - 1
  have heig : ∀ n, IsWeakResidualEigenpair Ω (eigvec n) (eigval n) := fun n v ↦ by
    have hB_eq : B (eigvec n) v = matrixH1GradInner Ω (eigvec n : MatrixH1 Ω) (v : MatrixH1 Ω) +
        ⟪residualStressL2InclL Ω (eigvec n), residualStressL2InclL Ω v⟫_ℝ := by
      change innerSL ℝ (eigvec n) v = _
      rw [innerSL_apply_apply]
      exact inner_matrixH1_eq Ω (eigvec n : MatrixH1 Ω) (v : MatrixH1 Ω)
    have hsum := hB_eq.symm.trans (heig_κ n v); dsimp only [eigval]; linarith
  have hnonneg : ∀ n, 0 ≤ eigval n := fun n ↦ by
    have hnorm1 :
        ⟪residualStressL2InclL Ω (eigvec n), residualStressL2InclL Ω (eigvec n)⟫_ℝ = 1 :=
      (congrArg₂ (inner ℝ) (hJeq n) (hJeq n)).trans (by
        change ⟪basis n, basis n⟫_ℝ = 1
        rw [real_inner_self_eq_norm_sq, basis.orthonormal.1 n, one_pow])
    exact ((heig n (eigvec n)).trans (by rw [hnorm1, mul_one])) ▸
      matrixH1GradInner_self_nonneg Ω (eigvec n : MatrixH1 Ω)
  have htend : Tendsto eigval atTop atTop := by
    simpa only [eigval, sub_eq_add_neg] using
      htend_κ.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  refine ⟨basis, eigval, eigvec, hnonneg, fun m n hmn ↦ sub_le_sub_right (hmono_κ hmn) 1,
    htend, hJeq, heig, fun p q hpq ↦ ?_⟩
  have hl2 : ⟪residualStressL2InclL Ω (eigvec p), residualStressL2InclL Ω (eigvec q)⟫_ℝ = 0 :=
    (congrArg₂ (inner ℝ) (hJeq p) (hJeq q)).trans (basis.orthonormal.2 hpq)
  exact ⟨hl2, (heig p (eigvec q)).trans (by rw [hl2, mul_zero])⟩

end VariationalEigenproblem

end Papers.arxiv_2304_13251
