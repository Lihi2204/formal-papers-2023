/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giannis Daras, Kulin Shah, Yuval Dagan,
   Aravind Gollakota, Alexandros G. Dimakis, Adam Klivans, "Ambient Diffusion: Learning Clean
   Distributions from Corrupted Data", arXiv:2305.19256 (v1), https://arxiv.org/abs/2305.19256.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19256.Objectives
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.Tweedie
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Papers.arxiv_2305_19256.MinimizerTheorem

/-!
# Reduction from Sampling to Conditional Expectations (Appendix A.2, Lemma 1)

This module formalizes Appendix A.2 (`\label{sec:reduction}` and `\label{lemma:reduction}`) of
Daras, Shah, Dagan, Gollakota, Dimakis, and Klivans,
*Ambient Diffusion: Learning Clean Distributions from Corrupted Data* (`arXiv:2305.19256v1`).

## Main declarations

- `Papers.arxiv_2305_19256.corruptLaw`: the joint distribution `\mathrm{crp}(p_A, p_0)` of
  pairs `(A, A x₀)` for `A ~ p_A` and `x₀ ~ p_0`.
- `Papers.arxiv_2305_19256.veJointLaw`: the Variance-Exploding joint distribution
  `p_{0,t}(x₀, x_t)` of `(x₀, x₀ + σ η)` for `x₀ ~ p_0` and `η ~ N(0, I_n)`.
- `Papers.arxiv_2305_19256.ReconstructibleFromCorruptions`: identifiability of `p_0` from
  `corruptLaw p_A p_0`.
- `Papers.arxiv_2305_19256.IsCondExpOracleFor` and `ReconstructibleFromCondExp`:
  identifiability of `p_0` from the family of conditional expectations `𝔼[x₀ | A x_t, A]`.
- `Papers.arxiv_2305_19256.exists_condExpOracle`: non-vacuity showing every integrable
  probability measure `p_0` admits a conditional-expectation oracle.
- `Papers.arxiv_2305_19256.reconstructibleFromCondExp_of_reconstructibleFromCorruptions`:
  **Lemma 1**. If `p_0` is uniquely reconstructible from random
  corruptions `corruptLaw p_A p_0`, then `p_0` is uniquely reconstructible from the conditional
  expectations `𝔼[x₀ | A x_t, A]` for `A ∈ supp(p_A)` and `σ > 0`.
-/

namespace Papers.arxiv_2305_19256

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

@[expose] public section

/-- The corrupted-pair distribution `\mathrm{crp}(p_A, p_0)` over `(A, A x₀)` obtained by
independently sampling `A ~ p_A` and `x₀ ~ p_0`. -/
noncomputable def corruptLaw {m n : ℕ}
    (pA : Measure (Matrix (Fin m) (Fin n) ℝ))
    (p0 : Measure (EuclideanSpace ℝ (Fin n))) :
    Measure (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) :=
  (pA.prod p0).map fun q ↦ (q.1, mulVecEuclid q.1 q.2)

theorem corruptLaw_def {m n : ℕ}
    (pA : Measure (Matrix (Fin m) (Fin n) ℝ))
    (p0 : Measure (EuclideanSpace ℝ (Fin n))) :
    corruptLaw pA p0 = (pA.prod p0).map fun q ↦ (q.1, mulVecEuclid q.1 q.2) :=
  rfl

instance isProbabilityMeasure_corruptLaw {m n : ℕ}
    (pA : Measure (Matrix (Fin m) (Fin n) ℝ))
    (p0 : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure pA] [IsProbabilityMeasure p0] :
    IsProbabilityMeasure (corruptLaw pA p0) := by
  rw [corruptLaw_def]
  infer_instance

/-- The Variance-Exploding (VE) forward joint distribution `p_{0,t}(x₀, x_t)` over `(x₀, x_t)`
obtained by independently sampling `x₀ ~ p_0` and `η ~ N(0, I_n)` and setting `x_t = x₀ + σ η`. -/
noncomputable def veJointLaw {n : ℕ}
    (p0 : Measure (EuclideanSpace ℝ (Fin n))) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (p0.prod (stdGaussian (EuclideanSpace ℝ (Fin n)))).map fun q ↦ (q.1, q.1 + σ • q.2)

theorem veJointLaw_def {n : ℕ}
    (p0 : Measure (EuclideanSpace ℝ (Fin n))) (σ : ℝ) :
    veJointLaw p0 σ =
      (p0.prod (stdGaussian (EuclideanSpace ℝ (Fin n)))).map fun q ↦ (q.1, q.1 + σ • q.2) :=
  rfl

instance isProbabilityMeasure_veJointLaw {n : ℕ}
    (p0 : Measure (EuclideanSpace ℝ (Fin n))) (σ : ℝ)
    [IsProbabilityMeasure p0] :
    IsProbabilityMeasure (veJointLaw p0 σ) := by
  rw [veJointLaw_def]
  infer_instance

/-- Reconstructibility of clean data distributions from random corruptions `A ~ p_A`:
whenever two integrable probability distributions `p_0` and `p_0'` induce the same corrupted-pair
law `\mathrm{crp}(p_A, p_0) = \mathrm{crp}(p_A, p_0')`, we have `p_0 = p_0'`. -/
def ReconstructibleFromCorruptions {m n : ℕ}
    (pA : Measure (Matrix (Fin m) (Fin n) ℝ)) : Prop :=
  ∀ (p0 p0' : Measure (EuclideanSpace ℝ (Fin n))),
    IsProbabilityMeasure p0 → IsProbabilityMeasure p0' →
    Integrable id p0 → Integrable id p0' →
    corruptLaw pA p0 = corruptLaw pA p0' → p0 = p0'

/-- A measurable oracle `oracle A σ y` realizes the conditional expectation
`𝔼_{(x₀, x_t) ~ p_{0,t}}[x₀ | A x_t = y]` for `p_0` if for every `A ∈ supp(p_A)` and every
`σ > 0`, `oracle A σ (A x_t)` agrees `p_{0,t}`-almost surely with the conditional expectation of
`x₀` given `A x_t`. -/
def IsCondExpOracleFor {m n : ℕ}
    (pA : Measure (Matrix (Fin m) (Fin n) ℝ))
    (p0 : Measure (EuclideanSpace ℝ (Fin n)))
    (oracle : Matrix (Fin m) (Fin n) ℝ → ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  (∀ (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ), Measurable (oracle A σ)) ∧
  ∀ (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ),
    A ∈ Measure.support pA → 0 < σ →
    (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      oracle A σ (mulVecEuclid A q.2)) =ᵐ[veJointLaw p0 σ]
      (veJointLaw p0 σ)[Prod.fst |
        MeasurableSpace.comap
          (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            mulVecEuclid A q.2)
          inferInstance]

/-- Reconstructibility of clean data distributions from conditional expectations given `A ~ p_A`:
if two integrable probability distributions `p_0` and `p_0'` share a conditional-expectation
oracle `𝔼[x₀ | A x_t, A]` for all `A ∈ supp(p_A)` and `σ > 0`, then `p_0 = p_0'`. -/
def ReconstructibleFromCondExp {m n : ℕ}
    (pA : Measure (Matrix (Fin m) (Fin n) ℝ)) : Prop :=
  ∀ (p0 p0' : Measure (EuclideanSpace ℝ (Fin n)))
    (oracle : Matrix (Fin m) (Fin n) ℝ → ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)),
    IsProbabilityMeasure p0 → IsProbabilityMeasure p0' →
    Integrable id p0 → Integrable id p0' →
    IsCondExpOracleFor pA p0 oracle → IsCondExpOracleFor pA p0' oracle →
    p0 = p0'

/-- **Non-vacuity of `IsCondExpOracleFor`**: for any integrable probability measure `p_0`, the
canonical conditional distribution kernel `condDistrib` defines a valid conditional-expectation
oracle. -/
theorem exists_condExpOracle {m n : ℕ}
    (pA : Measure (Matrix (Fin m) (Fin n) ℝ))
    (p0 : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure p0] (hint : Integrable id p0) :
    ∃ oracle, IsCondExpOracleFor pA p0 oracle := by
  refine ⟨fun A σ y ↦
    ∫ x, x ∂(condDistrib Prod.fst
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ mulVecEuclid A q.2)
      (veJointLaw p0 σ) y),
    ⟨fun _ _ ↦ continuous_snd.stronglyMeasurable.integral_condDistrib.measurable,
      fun A σ _ _ ↦ ?_⟩⟩
  have hmeas_Y : Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      mulVecEuclid A q.2) :=
    (measurable_mulVecEuclid A).comp measurable_snd
  have hint_X : Integrable
      (Prod.fst : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (veJointLaw p0 σ) := by
    rw [veJointLaw_def]
    have hφ : Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (q.1, q.1 + σ • q.2)) := by fun_prop
    rw [integrable_map_measure measurable_fst.aestronglyMeasurable hφ.aemeasurable]
    exact hint.comp_fst (ν := stdGaussian (EuclideanSpace ℝ (Fin n)))
  exact (condExp_ae_eq_integral_condDistrib hmeas_Y measurable_fst.aemeasurable
    continuous_id.stronglyMeasurable hint_X).symm

end

section Helpers

private abbrev Eucl (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Range of `mulVecCLM A` as a submodule of `Eucl m`. -/
private noncomputable def rangeSubmodule {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Submodule ℝ (Eucl m) :=
  LinearMap.range (mulVecCLM A).toLinearMap

/-- Range of `(mulVecCLM A).adjoint` as a submodule of `Eucl n`. -/
private noncomputable def adjointRangeSubmodule {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Submodule ℝ (Eucl n) :=
  LinearMap.range (mulVecCLM A).adjoint.toLinearMap

/-- `T.adjoint` vanishes on `V⊥` where `V = range T`. -/
private lemma adjoint_eq_zero_of_mem_orthogonal {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {y : Eucl m}
    (hy : y ∈ (rangeSubmodule A)ᗮ) :
    (mulVecCLM A).adjoint y = 0 := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, real_inner_comm]
  exact hy ((mulVecCLM A) x) (LinearMap.mem_range_self _ x)

/-- `T.adjoint` is injective on `V = range T`. -/
private lemma adjoint_injective_on_range {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {v : rangeSubmodule A}
    (hv : (mulVecCLM A).adjoint (v : Eucl m) = 0) :
    v = 0 := by
  apply Subtype.ext
  rcases v.2 with ⟨x, hx⟩
  have h0 : ⟪(v : Eucl m), (v : Eucl m)⟫ = 0 := by
    calc ⟪(v : Eucl m), (v : Eucl m)⟫
        = ⟪(v : Eucl m), (mulVecCLM A) x⟫ := congrArg (inner ℝ (v : Eucl m)) hx.symm
      _ = ⟪(mulVecCLM A).adjoint (v : Eucl m), x⟫ :=
          ((mulVecCLM A).adjoint_inner_left x (v : Eucl m)).symm
      _ = 0 := by rw [hv, inner_zero_left]
  exact inner_self_eq_zero.mp h0

/-- Linear isomorphism between `V = range(mulVecCLM A)` and `W = range((mulVecCLM A).adjoint)`
induced by `(mulVecCLM A).adjoint`. -/
private noncomputable def rangeToAdjointRangeEquiv {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    rangeSubmodule A ≃ₗ[ℝ] adjointRangeSubmodule A where
  toFun v := ⟨(mulVecCLM A).adjoint (v : Eucl m), LinearMap.mem_range_self _ (v : Eucl m)⟩
  map_add' u v := by ext; simp
  map_smul' c v := by ext; simp
  invFun w := (rangeSubmodule A).orthogonalProjectionOnto w.2.choose
  left_inv v := by
    apply Subtype.ext
    let y := (⟨(mulVecCLM A).adjoint (v : Eucl m),
      LinearMap.mem_range_self _ (v : Eucl m)⟩ : adjointRangeSubmodule A).2.choose
    have hy : (mulVecCLM A).adjoint y = (mulVecCLM A).adjoint (v : Eucl m) :=
      (⟨(mulVecCLM A).adjoint (v : Eucl m),
        LinearMap.mem_range_self _ (v : Eucl m)⟩ : adjointRangeSubmodule A).2.choose_spec
    suffices h : (⟨((rangeSubmodule A).orthogonalProjectionOnto y : Eucl m) - (v : Eucl m),
        Submodule.sub_mem _ ((rangeSubmodule A).orthogonalProjectionOnto y).2 v.2⟩ :
        rangeSubmodule A) = 0 by
      exact sub_eq_zero.mp (congrArg Subtype.val h)
    apply adjoint_injective_on_range A
    dsimp only
    rw [map_sub, sub_eq_zero]
    have horth : y - ((rangeSubmodule A).orthogonalProjectionOnto y : Eucl m) ∈
        (rangeSubmodule A)ᗮ :=
      (rangeSubmodule A).sub_starProjection_mem_orthogonal y
    have hzero := adjoint_eq_zero_of_mem_orthogonal A horth
    rw [map_sub, sub_eq_zero] at hzero
    rw [← hzero, hy]
  right_inv w := by
    apply Subtype.ext
    dsimp only
    have horth : w.2.choose -
        ((rangeSubmodule A).orthogonalProjectionOnto w.2.choose : Eucl m) ∈
        (rangeSubmodule A)ᗮ :=
      (rangeSubmodule A).sub_starProjection_mem_orthogonal w.2.choose
    have hzero := adjoint_eq_zero_of_mem_orthogonal A horth
    rw [map_sub, sub_eq_zero] at hzero
    rw [← hzero]
    exact w.2.choose_spec

/-- Dimension of `adjointRangeSubmodule A`. -/
private noncomputable def adjointRangeRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  Module.finrank ℝ (adjointRangeSubmodule A)

/-- Standard orthonormal basis on `W = adjointRangeSubmodule A`. -/
private noncomputable def adjointRangeBasis {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    OrthonormalBasis (Fin (adjointRangeRank A)) ℝ (adjointRangeSubmodule A) :=
  stdOrthonormalBasis ℝ (adjointRangeSubmodule A)

/-- Whitening equivalence `Ψ : Eucl r ≃L[ℝ] V` (where `V = range(mulVecCLM A)` and
`r = finrank W`) such that `mulVecEuclid A η = Ψ (π_W η)` for all `η : Eucl n`, where
`π_W η = (adjointRangeBasis A).repr ((adjointRangeSubmodule A).orthogonalProjectionOnto η)`. -/
private noncomputable def rangeWhiteningEquiv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Eucl (adjointRangeRank A) ≃L[ℝ] rangeSubmodule A := by
  let L : rangeSubmodule A ≃L[ℝ] Eucl (adjointRangeRank A) :=
    ((rangeToAdjointRangeEquiv A).trans
      (adjointRangeBasis A).repr.toLinearEquiv).toContinuousLinearEquiv
  exact
    { toLinearEquiv :=
        { toFun := L.toContinuousLinearMap.adjoint
          map_add' := map_add _
          map_smul' := map_smul _
          invFun := L.symm.toContinuousLinearMap.adjoint
          left_inv := fun z ↦ by
            refine ext_inner_left ℝ fun u ↦ ?_
            rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
            simp
          right_inv := fun v ↦ by
            refine ext_inner_left ℝ fun z ↦ ?_
            rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
            simp }
      continuous_toFun := L.toContinuousLinearMap.adjoint.continuous
      continuous_invFun := L.symm.toContinuousLinearMap.adjoint.continuous }

/-- Orthogonal projection of `η : Eucl n` onto `W = adjointRangeSubmodule A` in coordinates. -/
private noncomputable def adjointProjCoords {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (η : Eucl n) : Eucl (adjointRangeRank A) :=
  (adjointRangeBasis A).repr ((adjointRangeSubmodule A).orthogonalProjectionOnto η)

/-- Key whitening factorization:
`mulVecEuclid A η = (rangeWhiteningEquiv A (adjointProjCoords A η) : Eucl m)`. -/
private lemma mulVecEuclid_eq_rangeWhitening {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (η : Eucl n) :
    mulVecEuclid A η = (rangeWhiteningEquiv A (adjointProjCoords A η) : Eucl m) := by
  let v₁ : rangeSubmodule A := ⟨mulVecEuclid A η, LinearMap.mem_range_self _ η⟩
  let v₂ : rangeSubmodule A := rangeWhiteningEquiv A (adjointProjCoords A η)
  suffices h : v₁ = v₂ from congrArg Subtype.val h
  refine ext_inner_left ℝ fun v ↦ ?_
  have h1 : ⟪v, v₁⟫ = ⟪(mulVecCLM A).adjoint (v : Eucl m), η⟫ := by
    change ⟪(v : Eucl m), (mulVecCLM A) η⟫ = ⟪(mulVecCLM A).adjoint (v : Eucl m), η⟫
    exact ((mulVecCLM A).adjoint_inner_left η (v : Eucl m)).symm
  have h2 : ⟪(mulVecCLM A).adjoint (v : Eucl m), η⟫ =
      ⟪(rangeToAdjointRangeEquiv A v : Eucl n),
        ((adjointRangeSubmodule A).orthogonalProjectionOnto η : Eucl n)⟫ := by
    have hself : (adjointRangeSubmodule A).starProjection
        (rangeToAdjointRangeEquiv A v : Eucl n) = (rangeToAdjointRangeEquiv A v : Eucl n) :=
      Submodule.starProjection_eq_self_iff.mpr (rangeToAdjointRangeEquiv A v).2
    calc ⟪(rangeToAdjointRangeEquiv A v : Eucl n), η⟫
        = ⟪(adjointRangeSubmodule A).starProjection
            (rangeToAdjointRangeEquiv A v : Eucl n), η⟫ := by rw [hself]
      _ = ⟪(rangeToAdjointRangeEquiv A v : Eucl n),
            ((adjointRangeSubmodule A).orthogonalProjectionOnto η : Eucl n)⟫ :=
          (adjointRangeSubmodule A).inner_starProjection_left_eq_right
            (rangeToAdjointRangeEquiv A v) η
  have h3 : ⟪(rangeToAdjointRangeEquiv A v : Eucl n),
        ((adjointRangeSubmodule A).orthogonalProjectionOnto η : Eucl n)⟫ =
      ⟪(adjointRangeBasis A).repr (rangeToAdjointRangeEquiv A v),
        adjointProjCoords A η⟫ := by
    change ⟪rangeToAdjointRangeEquiv A v,
      (adjointRangeSubmodule A).orthogonalProjectionOnto η⟫ =
      ⟪(adjointRangeBasis A).repr (rangeToAdjointRangeEquiv A v),
        (adjointRangeBasis A).repr ((adjointRangeSubmodule A).orthogonalProjectionOnto η)⟫
    exact ((adjointRangeBasis A).repr.inner_map_map _ _).symm
  have h4 : ⟪(adjointRangeBasis A).repr (rangeToAdjointRangeEquiv A v),
        adjointProjCoords A η⟫ = ⟪v, v₂⟫ := by
    let L : rangeSubmodule A ≃L[ℝ] Eucl (adjointRangeRank A) :=
      ((rangeToAdjointRangeEquiv A).trans
        (adjointRangeBasis A).repr.toLinearEquiv).toContinuousLinearEquiv
    change ⟪L v, adjointProjCoords A η⟫ =
      ⟪v, L.toContinuousLinearMap.adjoint (adjointProjCoords A η)⟫
    exact (ContinuousLinearMap.adjoint_inner_right L.toContinuousLinearMap v
      (adjointProjCoords A η)).symm
  rw [h1, h2, h3, h4]

/-- Pushing forward `stdGaussian (Eucl n)` along `adjointProjCoords A` gives
`stdGaussian (Eucl r)`. -/
private lemma map_adjointProjCoords_stdGaussian {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (stdGaussian (Eucl n)).map (adjointProjCoords A) =
      stdGaussian (Eucl (adjointRangeRank A)) := by
  let πW : Eucl n →L[ℝ] Eucl (adjointRangeRank A) :=
    (adjointRangeBasis A).repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (adjointRangeSubmodule A).orthogonalProjectionOnto
  have hπW_fun : (πW : Eucl n → Eucl (adjointRangeRank A)) = adjointProjCoords A := rfl
  rw [← hπW_fun]
  refine Measure.ext_of_charFun (funext fun ζ ↦ ?_)
  let w : Eucl n := ((adjointRangeBasis A).repr.symm ζ : Eucl n)
  have hinner : ∀ η : Eucl n, ⟪ζ, πW η⟫ = ⟪w, η⟫ := fun η ↦ by
    change ⟪ζ, (adjointRangeBasis A).repr ((adjointRangeSubmodule A).orthogonalProjectionOnto η)⟫ =
      ⟪((adjointRangeBasis A).repr.symm ζ : Eucl n), η⟫
    have hself : (adjointRangeSubmodule A).starProjection
        ((adjointRangeBasis A).repr.symm ζ : Eucl n) =
        ((adjointRangeBasis A).repr.symm ζ : Eucl n) :=
      Submodule.starProjection_eq_self_iff.mpr ((adjointRangeBasis A).repr.symm ζ).2
    calc ⟪ζ, (adjointRangeBasis A).repr ((adjointRangeSubmodule A).orthogonalProjectionOnto η)⟫
        = ⟪(adjointRangeBasis A).repr ((adjointRangeBasis A).repr.symm ζ),
            (adjointRangeBasis A).repr ((adjointRangeSubmodule A).orthogonalProjectionOnto η)⟫ := by
          rw [LinearIsometryEquiv.apply_symm_apply]
      _ = ⟪(adjointRangeBasis A).repr.symm ζ,
            (adjointRangeSubmodule A).orthogonalProjectionOnto η⟫ :=
          (adjointRangeBasis A).repr.inner_map_map _ _
      _ = ⟪(adjointRangeSubmodule A).starProjection
            ((adjointRangeBasis A).repr.symm ζ : Eucl n), η⟫ :=
          ((adjointRangeSubmodule A).inner_starProjection_left_eq_right
            ((adjointRangeBasis A).repr.symm ζ) η).symm
      _ = ⟪((adjointRangeBasis A).repr.symm ζ : Eucl n), η⟫ := by rw [hself]
  have hnorm : ‖w‖ = ‖ζ‖ := by
    dsimp only [w]
    rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map]
  rw [charFun_apply (μ := Measure.map πW (stdGaussian (Eucl n))),
    integral_map πW.continuous.measurable.aemeasurable
      (by fun_prop : Continuous fun y : Eucl (adjointRangeRank A) ↦
        Complex.exp (⟪y, ζ⟫ * Complex.I)).aestronglyMeasurable]
  have hinner' : ∀ η : Eucl n, ⟪πW η, ζ⟫ = ⟪η, w⟫ := fun η ↦ by
    rw [real_inner_comm, hinner η, real_inner_comm]
  simp_rw [hinner']
  rw [← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, hnorm]

/-- Continuity of the Tweedie score `u ↦ gradient (fun y ↦ Real.log (ouSmoothedPDF P σ y)) u` on a
finite-dimensional inner product space for any probability measure `P` and `σ > 0`. -/
private lemma continuous_gradient_log_ouSmoothedPDF
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    (P : Measure H) [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun u : H ↦ gradient (fun y ↦ Real.log (ouSmoothedPDF P σ y)) u) := by
  have heq : (fun u : H ↦ gradient (fun y ↦ Real.log (ouSmoothedPDF P σ y)) u) =
      fun u : H ↦ (ouSmoothedPDF P σ u)⁻¹ •
        ∫ x, ouKernelPDF σ u x • (-(σ ^ 2)⁻¹ • (u - √(1 - σ ^ 2) • x)) ∂P := by
    ext u
    exact (hasGradientAt_log_ouSmoothedPDF P hσ u).gradient
  rw [heq]
  refine Continuous.smul ?_ ?_
  · exact (continuous_ouSmoothedPDF P σ).inv₀ fun u ↦ (ouSmoothedPDF_pos P hσ u).ne'
  · let C : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ H : ℝ) / 2) * σ⁻¹
    refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ C)
      (fun u ↦ ?_)
      (fun u ↦ ae_of_all P fun x ↦ norm_ouKernelPDF_gradient_le hσ u x)
      (integrable_const C)
      (ae_of_all P fun x ↦ ?_)
    · have hcont : Continuous (fun x : H ↦
          ouKernelPDF σ u x • (-(σ ^ 2)⁻¹ • (u - √(1 - σ ^ 2) • x))) := by
        have hk := continuous_ouKernelPDF_right (E := H) σ u
        fun_prop
      exact hcont.aestronglyMeasurable
    · have hk := continuous_ouKernelPDF_left (E := H) σ x
      fun_prop

/-- If two probability measures `Q` and `Q'` on a finite-dimensional inner product space `H`
have the same reverse-kernel conditional expectation `ouLaw Q τ`-almost everywhere for some
`0 < τ < 1`, then `ouLaw Q τ = ouLaw Q' τ`. -/
private lemma ouLaw_eq_of_same_reverse_expectation
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H] [OpensMeasurableSpace H]
    (Q Q' : Measure H) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    (hrev : ∀ᵐ u ∂(ouLaw Q τ),
      ∫ x, x ∂(ouReverseKernel Q τ u) = ∫ x, x ∂(ouReverseKernel Q' τ u)) :
    ouLaw Q τ = ouLaw Q' τ := by
  let gQ : H → H := fun u ↦ gradient (fun y ↦ Real.log (ouSmoothedPDF Q τ y)) u
  let gQ' : H → H := fun u ↦ gradient (fun y ↦ Real.log (ouSmoothedPDF Q' τ y)) u
  have hae_ou : ∀ᵐ u ∂(ouLaw Q τ), gQ u = gQ' u := by
    filter_upwards [hrev] with u hu
    dsimp only [gQ, gQ']
    rw [gradient_log_ouSmoothedPDF_eq_ouReverseKernel Q hτ₀ hτ₁.le u,
      gradient_log_ouSmoothedPDF_eq_ouReverseKernel Q' hτ₀ hτ₁.le u, hu]
  have hae_vol : gQ =ᵐ[volume] gQ' := by
    rw [ouLaw_eq_withDensity Q hτ₀] at hae_ou
    rw [ae_withDensity_iff (measurable_ouSmoothedPDF Q τ).ennreal_ofReal] at hae_ou
    filter_upwards [hae_ou] with u hu
    exact hu (ENNReal.ofReal_pos.mpr (ouSmoothedPDF_pos Q hτ₀ u)).ne'
  have hgrad_eq : ∀ u : H, gQ u = gQ' u :=
    fun u ↦ congrFun (((continuous_gradient_log_ouSmoothedPDF Q hτ₀).ae_eq_iff_eq
      (μ := volume) (continuous_gradient_log_ouSmoothedPDF Q' hτ₀)).mp hae_vol) u
  let d : H → ℝ := fun u ↦ Real.log (ouSmoothedPDF Q τ u) - Real.log (ouSmoothedPDF Q' τ u)
  have hd_fderiv : ∀ u : H, HasFDerivAt d (0 : H →L[ℝ] ℝ) u := by
    intro u
    have h1 := (hasGradientAt_log_ouSmoothedPDF Q hτ₀ u).hasFDerivAt
    have h2 := (hasGradientAt_log_ouSmoothedPDF Q' hτ₀ u).hasFDerivAt
    have hg : (InnerProductSpace.toDual ℝ H) (gQ u) = (InnerProductSpace.toDual ℝ H) (gQ' u) :=
      congrArg (InnerProductSpace.toDual ℝ H) (hgrad_eq u)
    have hsub := h1.sub h2
    have hzero : (InnerProductSpace.toDual ℝ H)
        ((ouSmoothedPDF Q τ u)⁻¹ •
          ∫ x, ouKernelPDF τ u x • -(τ ^ 2)⁻¹ • (u - √(1 - τ ^ 2) • x) ∂Q) -
      (InnerProductSpace.toDual ℝ H)
        ((ouSmoothedPDF Q' τ u)⁻¹ •
          ∫ x, ouKernelPDF τ u x • -(τ ^ 2)⁻¹ • (u - √(1 - τ ^ 2) • x) ∂Q') = 0 := by
      have hg_eq : (InnerProductSpace.toDual ℝ H)
          ((ouSmoothedPDF Q τ u)⁻¹ •
            ∫ x, ouKernelPDF τ u x • -(τ ^ 2)⁻¹ • (u - √(1 - τ ^ 2) • x) ∂Q) =
        (InnerProductSpace.toDual ℝ H)
          ((ouSmoothedPDF Q' τ u)⁻¹ •
            ∫ x, ouKernelPDF τ u x • -(τ ^ 2)⁻¹ • (u - √(1 - τ ^ 2) • x) ∂Q') := by
        simpa [gQ, gQ', (hasGradientAt_log_ouSmoothedPDF Q hτ₀ u).gradient,
          (hasGradientAt_log_ouSmoothedPDF Q' hτ₀ u).gradient] using hg
      exact sub_eq_zero.mpr hg_eq
    rwa [hzero] at hsub
  have hd_const : ∀ u v : H, d u = d v :=
    is_const_of_fderiv_eq_zero (fun u ↦ (hd_fderiv u).differentiableAt)
      (fun u ↦ (hd_fderiv u).fderiv)
  let c : ℝ := Real.exp (d 0)
  have hpdf_eq : ∀ u : H, ouSmoothedPDF Q τ u = c * ouSmoothedPDF Q' τ u := by
    intro u
    have hlog : Real.log (ouSmoothedPDF Q τ u) = d 0 + Real.log (ouSmoothedPDF Q' τ u) := by
      have hdu := hd_const u 0
      dsimp only [d] at hdu
      linarith
    calc ouSmoothedPDF Q τ u
        = Real.exp (Real.log (ouSmoothedPDF Q τ u)) :=
          (Real.exp_log (ouSmoothedPDF_pos Q hτ₀ u)).symm
      _ = Real.exp (d 0 + Real.log (ouSmoothedPDF Q' τ u)) := by rw [hlog]
      _ = c * ouSmoothedPDF Q' τ u := by
          rw [Real.exp_add, Real.exp_log (ouSmoothedPDF_pos Q' hτ₀ u)]
  have hc_one : c = 1 := by
    have hint1 : ∫ u : H, ouSmoothedPDF Q τ u = 1 := integral_ouSmoothedPDF_eq_one Q hτ₀
    have hint2 : ∫ u : H, ouSmoothedPDF Q' τ u = 1 := integral_ouSmoothedPDF_eq_one Q' hτ₀
    have hcongr : (fun u : H ↦ ouSmoothedPDF Q τ u) = fun u : H ↦ c * ouSmoothedPDF Q' τ u :=
      funext hpdf_eq
    rw [hcongr, integral_const_mul, hint2, mul_one] at hint1
    exact hint1
  rw [ouLaw_eq_withDensity Q hτ₀, ouLaw_eq_withDensity Q' hτ₀]
  congr 1
  ext u
  rw [hpdf_eq u, hc_one, one_mul]

/-- If `oracle A σ` computes the conditional expectation `𝔼[x₀ | A x_t]` under `veJointLaw p0 σ`
for some `σ > 0`, then for `Q₀ = p0.map u₀` and `τ = σ / √(1 + σ^2)`, the reverse-kernel
expectation `∫ u, u ∂(ouReverseKernel Q₀ τ w)` agrees `ouLaw Q₀ τ`-almost everywhere with the
pulled-back oracle `w ↦ Ψ.symm ⟨mulVecEuclid A (oracle A σ (Ψ (√(1 + σ^2) • w))), ...⟩`. -/
private lemma reverseKernel_expectation_ae_eq_oracle {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (p0 : Measure (Eucl n)) [IsProbabilityMeasure p0] (hint : Integrable id p0)
    {σ : ℝ} (hσ : 0 < σ)
    (oracle : Matrix (Fin m) (Fin n) ℝ → ℝ → Eucl m → Eucl n)
    (horacle_meas : Measurable (oracle A σ))
    (horacle :
      (fun q : Eucl n × Eucl n ↦ oracle A σ (mulVecEuclid A q.2)) =ᵐ[veJointLaw p0 σ]
        (veJointLaw p0 σ)[Prod.fst |
          MeasurableSpace.comap
            (fun q : Eucl n × Eucl n ↦ mulVecEuclid A q.2)
            inferInstance]) :
    let r := adjointRangeRank A
    let Ψ := rangeWhiteningEquiv A
    let u₀ : Eucl n → Eucl r := fun x ↦ Ψ.symm ⟨mulVecEuclid A x, LinearMap.mem_range_self _ x⟩
    let Q₀ : Measure (Eucl r) := p0.map u₀
    let τ : ℝ := σ / √(1 + σ ^ 2)
    let ι : Eucl r → Eucl m := fun w ↦ (Ψ (√(1 + σ ^ 2) • w) : Eucl m)
    let h_oracle : Eucl r → Eucl r := fun w ↦
      Ψ.symm ⟨mulVecEuclid A (oracle A σ (ι w)), LinearMap.mem_range_self _ _⟩
    ∀ᵐ w ∂(ouLaw Q₀ τ), ∫ u, u ∂(ouReverseKernel Q₀ τ w) = h_oracle w := by
  intro r Ψ u₀ Q₀ τ ι h_oracle
  have h1σ : 0 < 1 + σ ^ 2 := by positivity
  have hsqrt1σ : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.mpr h1σ
  have hτ₀ : 0 < τ := div_pos hσ hsqrt1σ
  have hτ₁ : τ < 1 := by
    rw [div_lt_one hsqrt1σ]
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  have h1τ : 1 - τ ^ 2 = (1 + σ ^ 2)⁻¹ := by
    dsimp only [τ]
    rw [div_pow, Real.sq_sqrt h1σ.le]
    field_simp [h1σ.ne']
    ring
  have hsqrt_1τ : √(1 + σ ^ 2) * √(1 - τ ^ 2) = 1 := by
    rw [h1τ, Real.sqrt_inv]
    exact mul_inv_cancel₀ hsqrt1σ.ne'
  have hsqrt_τ : √(1 + σ ^ 2) * τ = σ := by
    dsimp only [τ]
    exact mul_div_cancel₀ σ hsqrt1σ.ne'
  have hu₀_meas : Measurable u₀ :=
    Ψ.symm.continuous.measurable.comp (measurable_mulVecEuclid A).subtype_mk
  let πW : Eucl n → Eucl r := adjointProjCoords A
  have hπW_meas : Measurable πW := by
    dsimp only [πW, adjointProjCoords]
    exact (adjointRangeBasis A).repr.continuous.measurable.comp
      (adjointRangeSubmodule A).orthogonalProjectionOnto.continuous.measurable
  let μ₀ : Measure (Eucl n × Eucl n) := p0.prod (stdGaussian (Eucl n))
  let φ_ve : Eucl n × Eucl n → Eucl n × Eucl n := fun q ↦ (q.1, q.1 + σ • q.2)
  let φ_ou : Eucl n × Eucl n → Eucl r × Eucl r := fun q ↦ (u₀ q.1, πW q.2)
  have hφ_ve_meas : Measurable φ_ve := by fun_prop
  have hφ_ou_meas : Measurable φ_ou :=
    (hu₀_meas.comp measurable_fst).prodMk (hπW_meas.comp measurable_snd)
  have hmap_ou : μ₀.map φ_ou = Q₀.prod (stdGaussian (Eucl r)) := by
    have heq_fn : φ_ou = Prod.map u₀ πW := rfl
    dsimp only [μ₀, Q₀]
    rw [heq_fn, ← Measure.map_prod_map p0 (stdGaussian (Eucl n)) hu₀_meas hπW_meas,
      map_adjointProjCoords_stdGaussian A]
  have hι_ou : ∀ q : Eucl n × Eucl n,
      ι (ouPerturb τ (φ_ou q)) = mulVecEuclid A (φ_ve q).2 := by
    intro q
    dsimp only [ι, φ_ou, φ_ve, u₀, πW]
    rw [ouPerturb_def]
    dsimp only
    rw [smul_add, smul_smul, hsqrt_1τ, one_smul, smul_smul, hsqrt_τ,
      map_add, map_smul, Ψ.apply_symm_apply, Submodule.coe_add, Submodule.coe_smul_of_tower,
      mulVecEuclid_add, mulVecEuclid_smul, ← mulVecEuclid_eq_rangeWhitening]
  let projR : Eucl m →L[ℝ] Eucl r :=
    ((√(1 + σ ^ 2))⁻¹ • Ψ.symm.toContinuousLinearMap).comp
      (rangeSubmodule A).orthogonalProjectionOnto
  have hprojR_ι : ∀ w : Eucl r, projR (ι w) = w := by
    intro w
    dsimp only [projR, ι]
    have hmem : (Ψ (√(1 + σ ^ 2) • w) : Eucl m) ∈ rangeSubmodule A :=
      (Ψ (√(1 + σ ^ 2) • w)).2
    have horth : (rangeSubmodule A).orthogonalProjectionOnto (Ψ (√(1 + σ ^ 2) • w) : Eucl m) =
        Ψ (√(1 + σ ^ 2) • w) :=
      Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hmem)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, horth,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearEquiv.coe_coe,
      Ψ.symm_apply_apply, smul_smul, inv_mul_cancel₀ hsqrt1σ.ne', one_smul]
  have hprojR_range : ∀ x : Eucl n, √(1 + σ ^ 2) • projR (mulVecEuclid A x) = u₀ x := by
    intro x
    dsimp only [projR, u₀]
    have hmem : mulVecEuclid A x ∈ rangeSubmodule A := LinearMap.mem_range_self _ x
    have horth : (rangeSubmodule A).orthogonalProjectionOnto (mulVecEuclid A x) =
        ⟨mulVecEuclid A x, hmem⟩ :=
      Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hmem)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, horth,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearEquiv.coe_coe,
      smul_smul, mul_inv_cancel₀ hsqrt1σ.ne', one_smul]
  let f_rev : Eucl r → Eucl r := fun w ↦ ∫ u, u ∂(ouReverseKernel Q₀ τ w)
  have hint_u₀ : Integrable u₀ p0 := by
    have hnorm_le : ∀ x : Eucl n, ‖u₀ x‖ ≤ ‖Ψ.symm.toContinuousLinearMap‖ *
        ‖mulVecCLM A‖ * ‖x‖ := fun x ↦ by
      dsimp only [u₀]
      calc ‖Ψ.symm ⟨mulVecEuclid A x, _⟩‖
          ≤ ‖Ψ.symm.toContinuousLinearMap‖ * ‖(⟨mulVecEuclid A x, _⟩ : rangeSubmodule A)‖ :=
            Ψ.symm.toContinuousLinearMap.le_opNorm _
        _ = ‖Ψ.symm.toContinuousLinearMap‖ * ‖(mulVecCLM A) x‖ := rfl
        _ ≤ ‖Ψ.symm.toContinuousLinearMap‖ * (‖mulVecCLM A‖ * ‖x‖) := by
            gcongr
            exact (mulVecCLM A).le_opNorm x
        _ = ‖Ψ.symm.toContinuousLinearMap‖ * ‖mulVecCLM A‖ * ‖x‖ := by ring
    refine (hint.norm.const_mul (‖Ψ.symm.toContinuousLinearMap‖ * ‖mulVecCLM A‖)).mono'
      hu₀_meas.aestronglyMeasurable (ae_of_all p0 fun x ↦ ?_)
    simpa [Real.norm_eq_abs] using hnorm_le x
  have hint_Q₀ : Integrable (fun u : Eucl r ↦ u) Q₀ := by
    change Integrable id (p0.map u₀)
    rw [integrable_map_measure aestronglyMeasurable_id hu₀_meas.aemeasurable]
    exact hint_u₀
  have hcp := compProd_ouLaw_ouReverseKernel_eq Q₀ hτ₀.le hτ₁.le
  have hmap_int : Integrable (fun z : Eucl r × Eucl r ↦ z.2)
      ((ouLaw Q₀ τ) ⊗ₘ (ouReverseKernel Q₀ τ)) := by
    rw [hcp, integrable_map_measure measurable_snd.aestronglyMeasurable
      ((measurable_ouPerturb τ).prodMk measurable_fst).aemeasurable]
    exact hint_Q₀.comp_fst (ν := stdGaussian (Eucl r))
  have hf_rev_int : Integrable f_rev (ouLaw Q₀ τ) := hmap_int.integral_compProd
  let L_proj : Eucl n →L[ℝ] Eucl r := (√(1 + σ ^ 2) • projR).comp (mulVecCLM A)
  have hL_proj_eq : ∀ x : Eucl n, L_proj x = u₀ x := fun x ↦ hprojR_range x
  have hh_oracle_eq : ∀ w : Eucl r, h_oracle w = L_proj (oracle A σ (ι w)) := fun w ↦ by
    dsimp only [h_oracle, L_proj]
    rw [ContinuousLinearMap.coe_comp, Function.comp_apply, FunLike.coe_smul, Pi.smul_apply]
    exact (hprojR_range (oracle A σ (ι w))).symm
  have hou_eq_map : ouLaw Q₀ τ = μ₀.map (fun q ↦ ouPerturb τ (φ_ou q)) := by
    rw [ouLaw_def, ← hmap_ou, Measure.map_map (measurable_ouPerturb τ) hφ_ou_meas]
    rfl
  have hve_eq_map : veJointLaw p0 σ = μ₀.map φ_ve := rfl
  have hmeas_Y : Measurable (fun r : Eucl n × Eucl n ↦ mulVecEuclid A r.2) :=
    (measurable_mulVecEuclid A).comp measurable_snd
  have hint_X : Integrable (Prod.fst : Eucl n × Eucl n → Eucl n) (veJointLaw p0 σ) := by
    rw [hve_eq_map,
      integrable_map_measure measurable_fst.aestronglyMeasurable hφ_ve_meas.aemeasurable]
    exact hint.comp_fst (ν := stdGaussian (Eucl n))
  have hint_ce_ve : Integrable
      ((veJointLaw p0 σ)[Prod.fst |
        MeasurableSpace.comap (fun r : Eucl n × Eucl n ↦ mulVecEuclid A r.2) inferInstance])
      (veJointLaw p0 σ) :=
    integrable_condExp
  have hint_oracle_ve : Integrable
      (fun r : Eucl n × Eucl n ↦ oracle A σ (mulVecEuclid A r.2)) (veJointLaw p0 σ) :=
    hint_ce_ve.congr horacle.symm
  have hι_meas : Measurable ι :=
    measurable_subtype_coe.comp
      (Ψ.continuous.measurable.comp (measurable_const_smul _))
  let g_meas : Eucl m → Eucl n := optimalRestorer (veJointLaw p0 σ) A
  have hg_meas : Measurable g_meas := measurable_optimalRestorer (veJointLaw p0 σ) A
  have hg_ae_ve : (fun r : Eucl n × Eucl n ↦ oracle A σ (mulVecEuclid A r.2)) =ᵐ[veJointLaw p0 σ]
      fun r : Eucl n × Eucl n ↦ g_meas (mulVecEuclid A r.2) := by
    filter_upwards [horacle] with r hr
    dsimp only [g_meas]
    rw [hr, optimalRestorer_apply_mulVecEuclid]
  have hg_ae_map : (fun r : Eucl n × Eucl n ↦ oracle A σ (mulVecEuclid A r.2)) =ᵐ[μ₀.map φ_ve]
      fun r : Eucl n × Eucl n ↦ g_meas (mulVecEuclid A r.2) := hg_ae_ve
  have hg_ae_μ₀ : ∀ᵐ q ∂μ₀,
      oracle A σ (mulVecEuclid A (φ_ve q).2) = g_meas (mulVecEuclid A (φ_ve q).2) :=
    ae_eq_comp (f := φ_ve) hφ_ve_meas.aemeasurable hg_ae_map
  let ψ_ou : Eucl n × Eucl n → Eucl r := fun q ↦ ouPerturb τ (φ_ou q)
  have hψ_ou_meas : Measurable ψ_ou := (measurable_ouPerturb τ).comp hφ_ou_meas
  have hh_oracle_meas : Measurable h_oracle := by
    have heq : h_oracle = fun w ↦ L_proj (oracle A σ (ι w)) := funext hh_oracle_eq
    rw [heq]
    exact L_proj.continuous.measurable.comp (horacle_meas.comp hι_meas)
  have hh_meas_r : Measurable (fun w : Eucl r ↦ L_proj (g_meas (ι w))) :=
    L_proj.continuous.measurable.comp (hg_meas.comp hι_meas)
  have h_oracle_ae_meas : h_oracle =ᵐ[ouLaw Q₀ τ] fun w ↦ L_proj (g_meas (ι w)) := by
    change ∀ᵐ w ∂(ouLaw Q₀ τ), h_oracle w = L_proj (g_meas (ι w))
    have hdiff_meas : MeasurableSet {w : Eucl r | h_oracle w ≠ L_proj (g_meas (ι w))} :=
      (measurableSet_eq_fun hh_oracle_meas hh_meas_r).compl
    rw [hou_eq_map, ae_iff, Measure.map_apply hψ_ou_meas hdiff_meas]
    change μ₀ {q | ¬(h_oracle (ψ_ou q) = L_proj (g_meas (ι (ψ_ou q))))} = 0
    rw [← ae_iff]
    filter_upwards [hg_ae_μ₀] with q hq
    dsimp only [ψ_ou]
    rw [hh_oracle_eq, hι_ou q, hq]
  have hh_oracle_int : Integrable h_oracle (ouLaw Q₀ τ) := by
    refine Integrable.congr ?_ h_oracle_ae_meas.symm
    rw [hou_eq_map, integrable_map_measure hh_meas_r.aestronglyMeasurable hψ_ou_meas.aemeasurable]
    have hint_g_ve : Integrable
        (fun r : Eucl n × Eucl n ↦ L_proj (g_meas (mulVecEuclid A r.2))) (veJointLaw p0 σ) :=
      (L_proj.integrable_comp hint_oracle_ve).congr (by
        filter_upwards [hg_ae_ve] with r hr
        rw [hr])
    rw [hve_eq_map,
      integrable_map_measure hint_g_ve.aestronglyMeasurable hφ_ve_meas.aemeasurable] at hint_g_ve
    have hcomp_eq : ((fun w : Eucl r ↦ L_proj (g_meas (ι w))) ∘ ψ_ou) =
        ((fun r : Eucl n × Eucl n ↦ L_proj (g_meas (mulVecEuclid A r.2))) ∘ φ_ve) := by
      ext q; dsimp only [Function.comp_apply, ψ_ou]; rw [hι_ou]
    rw [hcomp_eq]
    exact hint_g_ve
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun B _ _ ↦ hf_rev_int.integrableOn)
    (fun B _ _ ↦ hh_oracle_int.integrableOn) fun B hB _ ↦ ?_
  let S : Set (Eucl m) := projR ⁻¹' B
  have hS_meas : MeasurableSet S := projR.continuous.measurable hB
  have hpre_ou : ψ_ou ⁻¹' B =
      φ_ve ⁻¹' ((fun r : Eucl n × Eucl n ↦ mulVecEuclid A r.2) ⁻¹' S) := by
    ext q
    simp only [Set.mem_preimage, S, ψ_ou, ← hι_ou q, hprojR_ι]
  have hlhs : ∫ w in B, f_rev w ∂(ouLaw Q₀ τ) = ∫ q in ψ_ou ⁻¹' B, u₀ q.1 ∂μ₀ := by
    dsimp only [f_rev]
    have huniv : ∀ w : Eucl r,
        (∫ u, u ∂(ouReverseKernel Q₀ τ w)) = ∫ u in Set.univ, u ∂(ouReverseKernel Q₀ τ w) :=
      fun _ ↦ setIntegral_univ.symm
    simp_rw [huniv]
    rw [← Measure.setIntegral_compProd hB MeasurableSet.univ hmap_int.integrableOn, hcp,
      Set.prod_univ,
      setIntegral_map (measurable_fst hB) measurable_snd.aestronglyMeasurable
        ((measurable_ouPerturb τ).prodMk measurable_fst).aemeasurable,
      ← hmap_ou]
    have hset_eq : (fun a : Eucl r × Eucl r ↦ (ouPerturb τ a, a.1)) ⁻¹' (Prod.fst ⁻¹' B) =
        (ouPerturb τ) ⁻¹' B := rfl
    have hint_eq : (fun x : Eucl r × Eucl r ↦ (ouPerturb τ x, x.1).2) = Prod.fst := rfl
    rw [hset_eq, hint_eq,
      setIntegral_map ((measurable_ouPerturb τ) hB)
        measurable_fst.aestronglyMeasurable hφ_ou_meas.aemeasurable]
    rfl
  have hrhs : ∫ w in B, h_oracle w ∂(ouLaw Q₀ τ) = ∫ q in ψ_ou ⁻¹' B, u₀ q.1 ∂μ₀ := by
    rw [setIntegral_congr_ae hB (h_oracle_ae_meas.mono fun _ h _ ↦ h),
      hou_eq_map, setIntegral_map hB hh_meas_r.aestronglyMeasurable hψ_ou_meas.aemeasurable,
      hpre_ou]
    have hψ_to_ve : ∀ q : Eucl n × Eucl n,
        L_proj (g_meas (ι (ψ_ou q))) = L_proj (g_meas (mulVecEuclid A (φ_ve q).2)) := fun q ↦ by
      dsimp only [ψ_ou]
      rw [hι_ou q]
    simp_rw [hψ_to_ve]
    rw [← setIntegral_map
        (f := fun r : Eucl n × Eucl n ↦ L_proj (g_meas (mulVecEuclid A r.2)))
        (hmeas_Y hS_meas)
        (L_proj.continuous.measurable.comp (hg_meas.comp hmeas_Y)).aestronglyMeasurable
        hφ_ve_meas.aemeasurable]
    have hcongr_ce : ∀ᵐ r ∂((veJointLaw p0 σ).restrict
        ((fun r : Eucl n × Eucl n ↦ mulVecEuclid A r.2) ⁻¹' S)),
        L_proj (g_meas (mulVecEuclid A r.2)) =
          L_proj ((veJointLaw p0 σ)[Prod.fst |
            MeasurableSpace.comap
              (fun r : Eucl n × Eucl n ↦ mulVecEuclid A r.2) inferInstance] r) := by
      refine ae_restrict_of_ae (ae_of_all _ fun r ↦ ?_)
      dsimp only [g_meas]
      rw [optimalRestorer_apply_mulVecEuclid]
    rw [← hve_eq_map, integral_congr_ae hcongr_ce,
      L_proj.integral_comp_comm hint_ce_ve.integrableOn,
      setIntegral_condExp hmeas_Y.comap_le hint_X ⟨S, hS_meas, rfl⟩,
      ← L_proj.integral_comp_comm hint_X.integrableOn,
      hve_eq_map, setIntegral_map
        (hmeas_Y hS_meas)
        (L_proj.integrable_comp hint_X).aestronglyMeasurable hφ_ve_meas.aemeasurable,
      ← hpre_ou]
    refine setIntegral_congr_fun (hψ_ou_meas hB) fun q _ ↦ ?_
    exact hL_proj_eq (φ_ve q).1
  rw [hlhs, hrhs]

/-- For a fixed matrix `A`, if `oracle` realizes `𝔼[x₀ | A x_t]` for both `p_0` and `p_0'` at
`σ = 1`, then `p_0.map (mulVecEuclid A) = p_0'.map (mulVecEuclid A)`. -/
private lemma corruptPushforward_eq_of_condExpOracle {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (p0 p0' : Measure (Eucl n))
    [IsProbabilityMeasure p0] [IsProbabilityMeasure p0']
    (hint : Integrable id p0) (hint' : Integrable id p0')
    (oracle : Matrix (Fin m) (Fin n) ℝ → ℝ → Eucl m → Eucl n)
    (horacle_meas : Measurable (oracle A 1))
    (horacle :
      (fun q : Eucl n × Eucl n ↦ oracle A 1 (mulVecEuclid A q.2)) =ᵐ[veJointLaw p0 1]
        (veJointLaw p0 1)[Prod.fst |
          MeasurableSpace.comap
            (fun q : Eucl n × Eucl n ↦ mulVecEuclid A q.2)
            inferInstance])
    (horacle' :
      (fun q : Eucl n × Eucl n ↦ oracle A 1 (mulVecEuclid A q.2)) =ᵐ[veJointLaw p0' 1]
        (veJointLaw p0' 1)[Prod.fst |
          MeasurableSpace.comap
            (fun q : Eucl n × Eucl n ↦ mulVecEuclid A q.2)
            inferInstance]) :
    p0.map (mulVecEuclid A) = p0'.map (mulVecEuclid A) := by
  let r := adjointRangeRank A
  let Ψ := rangeWhiteningEquiv A
  let u₀ : Eucl n → Eucl r := fun x ↦ Ψ.symm ⟨mulVecEuclid A x, LinearMap.mem_range_self _ x⟩
  let Q₀ : Measure (Eucl r) := p0.map u₀
  let Q₀' : Measure (Eucl r) := p0'.map u₀
  let τ : ℝ := (1 : ℝ) / √(1 + (1 : ℝ) ^ 2)
  let ι : Eucl r → Eucl m := fun w ↦ (Ψ (√(1 + (1 : ℝ) ^ 2) • w) : Eucl m)
  have hu₀_meas : Measurable u₀ :=
    Ψ.symm.continuous.measurable.comp (measurable_mulVecEuclid A).subtype_mk
  have h1σ : (0 : ℝ) < 1 + (1 : ℝ) ^ 2 := by positivity
  have hsqrt1σ : 0 < √(1 + (1 : ℝ) ^ 2) := Real.sqrt_pos.mpr h1σ
  have hτ₀ : 0 < τ := div_pos zero_lt_one hsqrt1σ
  have hτ₁ : τ < 1 := by
    rw [div_lt_one hsqrt1σ]
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  have hrev1 :=
    reverseKernel_expectation_ae_eq_oracle A p0 hint zero_lt_one oracle horacle_meas horacle
  have hrev2 :=
    reverseKernel_expectation_ae_eq_oracle A p0' hint' zero_lt_one oracle horacle_meas horacle'
  dsimp only at hrev1 hrev2
  have hou_eq : ouLaw Q₀ τ = ouLaw Q₀' τ := by
    refine ouLaw_eq_of_same_reverse_expectation Q₀ Q₀' hτ₀ hτ₁ ?_
    have hrev1_vol : ∀ᵐ w ∂(volume : Measure (Eucl r)),
        ∫ u, u ∂(ouReverseKernel Q₀ τ w) =
          Ψ.symm ⟨mulVecEuclid A (oracle A 1 (ι w)), LinearMap.mem_range_self _ _⟩ := by
      rw [ouLaw_eq_withDensity Q₀ hτ₀] at hrev1
      rw [ae_withDensity_iff (measurable_ouSmoothedPDF Q₀ τ).ennreal_ofReal] at hrev1
      filter_upwards [hrev1] with w hw
      exact hw (ENNReal.ofReal_pos.mpr (ouSmoothedPDF_pos Q₀ hτ₀ w)).ne'
    have hrev2_vol : ∀ᵐ w ∂(volume : Measure (Eucl r)),
        ∫ u, u ∂(ouReverseKernel Q₀' τ w) =
          Ψ.symm ⟨mulVecEuclid A (oracle A 1 (ι w)), LinearMap.mem_range_self _ _⟩ := by
      rw [ouLaw_eq_withDensity Q₀' hτ₀] at hrev2
      rw [ae_withDensity_iff (measurable_ouSmoothedPDF Q₀' τ).ennreal_ofReal] at hrev2
      filter_upwards [hrev2] with w hw
      exact hw (ENNReal.ofReal_pos.mpr (ouSmoothedPDF_pos Q₀' hτ₀ w)).ne'
    have hboth_vol : ∀ᵐ w ∂(volume : Measure (Eucl r)),
        ∫ u, u ∂(ouReverseKernel Q₀ τ w) = ∫ u, u ∂(ouReverseKernel Q₀' τ w) := by
      filter_upwards [hrev1_vol, hrev2_vol] with w hw1 hw2
      rw [hw1, hw2]
    rw [ouLaw_eq_withDensity Q₀ hτ₀,
      ae_withDensity_iff (measurable_ouSmoothedPDF Q₀ τ).ennreal_ofReal]
    filter_upwards [hboth_vol] with w hw _
    exact hw
  let πW : Eucl n → Eucl r := adjointProjCoords A
  have hπW_meas : Measurable πW := by
    dsimp only [πW, adjointProjCoords]
    exact (adjointRangeBasis A).repr.continuous.measurable.comp
      (adjointRangeSubmodule A).orthogonalProjectionOnto.continuous.measurable
  have h1τ : 1 - τ ^ 2 = (1 + (1 : ℝ) ^ 2)⁻¹ := by
    dsimp only [τ]
    rw [div_pow, Real.sq_sqrt h1σ.le]
    field_simp [h1σ.ne']
    ring
  have hsqrt_1τ : √(1 + (1 : ℝ) ^ 2) * √(1 - τ ^ 2) = 1 := by
    rw [h1τ, Real.sqrt_inv]
    exact mul_inv_cancel₀ hsqrt1σ.ne'
  have hsqrt_τ : √(1 + (1 : ℝ) ^ 2) * τ = 1 := by
    dsimp only [τ]
    exact mul_div_cancel₀ 1 hsqrt1σ.ne'
  have hι_meas : Measurable ι :=
    measurable_subtype_coe.comp
      (Ψ.continuous.measurable.comp (measurable_const_smul _))
  have hpush_ve : ∀ (P : Measure (Eucl n)),
      (veJointLaw P 1).map (fun q ↦ mulVecEuclid A q.2) =
        (ouLaw (P.map u₀) τ).map ι := by
    intro P
    have hφ_ve_meas : Measurable (fun q : Eucl n × Eucl n ↦ (q.1, q.1 + (1 : ℝ) • q.2)) := by
      fun_prop
    have hφ_ou_meas : Measurable (Prod.map u₀ πW) := hu₀_meas.prodMap hπW_meas
    have hprod_ou : (P.map u₀).prod ((stdGaussian (Eucl n)).map πW) =
        (P.prod (stdGaussian (Eucl n))).map (Prod.map u₀ πW) :=
      Measure.map_prod_map P (stdGaussian (Eucl n)) hu₀_meas hπW_meas
    change (veJointLaw P 1).map ((mulVecEuclid A) ∘ Prod.snd) = _
    rw [veJointLaw_def,
      Measure.map_map ((measurable_mulVecEuclid A).comp measurable_snd) hφ_ve_meas,
      ouLaw_def, ← map_adjointProjCoords_stdGaussian A,
      show adjointProjCoords A = πW from rfl, hprod_ou,
      Measure.map_map (measurable_ouPerturb τ) hφ_ou_meas,
      Measure.map_map hι_meas ((measurable_ouPerturb τ).comp hφ_ou_meas)]
    refine congrArg (fun f ↦ (P.prod (stdGaussian (Eucl n))).map f) (funext fun q ↦ ?_)
    dsimp only [Function.comp_apply, Prod.map, ι, u₀, πW]
    rw [ouPerturb_def]
    dsimp only
    rw [smul_add, smul_smul, hsqrt_1τ, one_smul, smul_smul, hsqrt_τ, one_smul,
      map_add, map_smul, Ψ.apply_symm_apply, Submodule.coe_add, Submodule.coe_smul_of_tower,
      mulVecEuclid_add, ← mulVecEuclid_eq_rangeWhitening]
    simp
  have hve_map_eq : (veJointLaw p0 1).map (fun q ↦ mulVecEuclid A q.2) =
      (veJointLaw p0' 1).map (fun q ↦ mulVecEuclid A q.2) := by
    rw [hpush_ve p0, hpush_ve p0', hou_eq]
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  have hcf_ve : ∀ (P : Measure (Eucl n)) [IsProbabilityMeasure P],
      charFun ((veJointLaw P 1).map (fun q ↦ mulVecEuclid A q.2)) ξ =
        charFun (P.map (mulVecEuclid A)) ξ *
          Complex.exp (- ‖(mulVecCLM A).adjoint ξ‖ ^ 2 / 2) := by
    intro P _
    have hφ_ve_meas : Measurable (fun q : Eucl n × Eucl n ↦ (q.1, q.1 + (1 : ℝ) • q.2)) := by
      fun_prop
    have hadd_meas : Measurable (fun r : Eucl m × Eucl m ↦ r.1 + r.2) :=
      measurable_fst.add measurable_snd
    have hprod_ve : (P.map (mulVecEuclid A)).prod ((stdGaussian (Eucl n)).map (mulVecEuclid A)) =
        (P.prod (stdGaussian (Eucl n))).map (Prod.map (mulVecEuclid A) (mulVecEuclid A)) :=
      Measure.map_prod_map P (stdGaussian (Eucl n))
        (measurable_mulVecEuclid A) (measurable_mulVecEuclid A)
    have hsum : (veJointLaw P 1).map (fun q ↦ mulVecEuclid A q.2) =
        ((P.map (mulVecEuclid A)).prod ((stdGaussian (Eucl n)).map (mulVecEuclid A))).map
          (fun r : Eucl m × Eucl m ↦ r.1 + r.2) := by
      change (veJointLaw P 1).map ((mulVecEuclid A) ∘ Prod.snd) = _
      rw [veJointLaw_def,
        Measure.map_map ((measurable_mulVecEuclid A).comp measurable_snd) hφ_ve_meas,
        hprod_ve,
        Measure.map_map hadd_meas
          ((measurable_mulVecEuclid A).prodMap (measurable_mulVecEuclid A))]
      refine congrArg (fun f ↦ (P.prod (stdGaussian (Eucl n))).map f) (funext fun q ↦ ?_)
      simp [mulVecEuclid_add]
    have hexp_cont : Continuous (fun y : Eucl m ↦ Complex.exp (⟪y, ξ⟫ * Complex.I)) := by
      fun_prop
    rw [hsum, charFun_apply,
      integral_map hadd_meas.aemeasurable hexp_cont.aestronglyMeasurable]
    have hfactor :
        (fun r : Eucl m × Eucl m ↦ Complex.exp (⟪r.1 + r.2, ξ⟫ * Complex.I)) =
          fun r : Eucl m × Eucl m ↦
            Complex.exp (⟪r.1, ξ⟫ * Complex.I) * Complex.exp (⟪r.2, ξ⟫ * Complex.I) := by
      ext r
      rw [inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [hfactor,
      integral_prod_mul
        (f := fun x : Eucl m ↦ Complex.exp (⟪x, ξ⟫ * Complex.I))
        (g := fun y : Eucl m ↦ Complex.exp (⟪y, ξ⟫ * Complex.I)),
      ← charFun_apply, ← charFun_apply]
    congr 1
    rw [charFun_apply, integral_map (measurable_mulVecEuclid A).aemeasurable
      hexp_cont.aestronglyMeasurable]
    have hadj : ∀ η : Eucl n, ⟪mulVecEuclid A η, ξ⟫ = ⟪η, (mulVecCLM A).adjoint ξ⟫ :=
      fun η ↦ ((mulVecCLM A).adjoint_inner_right η ξ).symm
    simp_rw [hadj]
    rw [← charFun_apply, charFun_stdGaussian]
  have hcf_eq := congrFun (congrArg charFun hve_map_eq) ξ
  rw [hcf_ve p0, hcf_ve p0'] at hcf_eq
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) hcf_eq

end Helpers

@[expose] public section

/-- **Lemma 1**:
Fix a distribution `p_A` over corruption matrices. If it is possible to reconstruct clean
distributions `p_0` from random corruptions `(A, A x₀) ~ \mathrm{crp}(p_A, p_0)`, then it is
possible to reconstruct `p_0` given access to a conditional-expectation oracle
`𝔼[x₀ | A x_t, A]` for `A ∈ supp(p_A)` and `σ > 0`. -/
theorem reconstructibleFromCondExp_of_reconstructibleFromCorruptions {m n : ℕ}
    (pA : Measure (Matrix (Fin m) (Fin n) ℝ))
    (hrec : ReconstructibleFromCorruptions pA) :
    ReconstructibleFromCondExp pA := by
  intro p0 p0' oracle hp0 hp0' hint hint' horacle horacle'
  rcases horacle with ⟨horacle_meas, horacle⟩
  rcases horacle' with ⟨_, horacle'⟩
  apply hrec p0 p0' hp0 hp0' hint hint'
  refine Measure.ext fun S hS ↦ ?_
  let φ : Matrix (Fin m) (Fin n) ℝ × Eucl n → Matrix (Fin m) (Fin n) ℝ × Eucl m :=
    fun q ↦ (q.1, mulVecEuclid q.1 q.2)
  have hφ_meas : Measurable φ :=
    measurable_fst.prodMk
      (measurable_mulVecEuclid_uncurry.comp (measurable_fst.prodMk measurable_snd))
  rw [corruptLaw_def, corruptLaw_def,
    Measure.map_apply hφ_meas hS, Measure.map_apply hφ_meas hS,
    Measure.prod_apply (hφ_meas hS), Measure.prod_apply (hφ_meas hS)]
  refine lintegral_congr_ae ?_
  have : HereditarilyLindelofSpace (Matrix (Fin m) (Fin n) ℝ) :=
    inferInstanceAs (HereditarilyLindelofSpace (Fin m → Fin n → ℝ))
  have hsupp : ∀ᵐ A ∂pA, A ∈ Measure.support pA := by
    rw [ae_iff]
    exact Measure.measure_compl_support (μ := pA)
  filter_upwards [hsupp] with A hA
  have hpush : p0.map (mulVecEuclid A) = p0'.map (mulVecEuclid A) :=
    corruptPushforward_eq_of_condExpOracle A p0 p0' hint hint' oracle (horacle_meas A 1)
      (horacle A 1 hA zero_lt_one) (horacle' A 1 hA zero_lt_one)
  have hsec : MeasurableSet {y : Eucl m | (A, y) ∈ S} :=
    (measurable_const.prodMk measurable_id) hS
  have hpre : Prod.mk A ⁻¹' (φ ⁻¹' S) = mulVecEuclid A ⁻¹' {y : Eucl m | (A, y) ∈ S} := rfl
  rw [hpre, ← Measure.map_apply (measurable_mulVecEuclid A) hsec,
    ← Measure.map_apply (measurable_mulVecEuclid A) hsec, hpush]

end

end Papers.arxiv_2305_19256
