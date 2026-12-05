module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin,
Shing-Tung Yau, "A Robust Hessian-based Trust Region Algorithm for Spherical Conformal
Parameterizations", arXiv:2311.18474 (v1), https://arxiv.org/abs/2311.18474. Original paper
copyright (c) 2023 Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin, Shing-Tung Yau, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2311_18474.HessianRegularity
public import Papers.arxiv_2311_18474.SubspaceProcrustes

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pinned Spherical Calculus and HBTR Algorithm 1

Formalizes the pinned $(2|V|-1)$-dimensional spherical conformal energy calculus, local
acceptance and Q-quadratic/Q-superlinear convergence for 2D subspace trust-region Newton steps,
Algorithm 1 (`\label{alg:TR}`) Procrustes step-error bounds, monotone energy descent, Ostrowski
cluster-point convergence, and the universal refutation of single-azimuth pinned Hessian coercivity
and invertibility at stationary points of `discreteConformalEnergy`, under standard Lean axioms.

## Main declarations

* `pinnedAnglesPack`, `extendPinnedCLM`, `extendPinnedLP`, `restrictPinnedLP`,
  `pinnedConformalEnergy`, `pinnedGradVec`, `pinnedHessianLP`: reduced $(2|V|-1)$-dimensional
  energy, gradient, and Hessian operators on `EuclideanSpace ℝ (PinnedSphCoord V i₀)`.
* `hasGradientAt_pinnedConformalEnergy`, `hasFDerivAt_pinnedGradVec`,
  `contDiffAt_pinnedHessian_entry`, `pinnedGradVec_eq_zero_iff`,
  `exists_ball_lipschitz_coercive_pinnedHessian`: exact pinned first/second derivatives and local
  regularity/coercivity neighborhoods.
* `hbtr_accept_local_qQuadratic_and_qSuperlinear`,
  `hbtr_conditional_accept_local_qQuadratic_and_qSuperlinear`, `hbtrNextAngles`, `hbtrStepError`,
  `hbtrStepError_le_norm_sq`, `hbtr_energy_antitone_and_tendsto`,
  `hbtr_tendsto_of_isolated_clusterPt`: HBTR step acceptance, Procrustes step-error control,
  monotone energy descent, cluster-point convergence, and generic coercive local
  Q-quadratic/Q-superlinear convergence.
* `exists_ker_pinnedHessian_of_sphericalGrad_eq_zero_of_sin_ne_zero`,
  `not_coercive_pinnedHessianLP_of_sphericalGrad_eq_zero`, `exists_stationary_nonDegenerate_pinned`:
  universal Case-2 refutation showing single-azimuth pinning leaves `pinnedHessianLP` singular and
  non-coercive at every non-degenerate stationary point of `sphericalConformalEnergy`, with standing
  non-vacuity witness on `regularSphericalTetrahedron`.

## Source correspondence

Corresponds to `arXiv:2311.18474v1`, Section 4 (`\label{sec:algorithm}`, lines 884–963):
* `\label{eq:newtonstephat}`, lines 896–916: `pinnedAnglesPack`, `pinnedConformalEnergy`,
  `pinnedGradVec`, `pinnedHessianLP`, `hasGradientAt_pinnedConformalEnergy`,
  `hasFDerivAt_pinnedGradVec`, and refutations
  `exists_ker_pinnedHessian_of_sphericalGrad_eq_zero_of_sin_ne_zero`,
  `not_coercive_pinnedHessianLP_of_sphericalGrad_eq_zero`.
* `\label{eq:error}`, lines 931–934, and Algorithm 1 (`\label{alg:TR}`), lines 60, 921–963:
  `hbtrNextAngles`, `hbtrStepError`, `hbtrStepError_le_norm_sq`, `hbtr_energy_antitone_and_tendsto`,
  `hbtr_tendsto_of_isolated_clusterPt`, `hbtr_accept_local_qQuadratic_and_qSuperlinear`,
  `hbtr_conditional_accept_local_qQuadratic_and_qSuperlinear`.

## Formalization notes

See `Papers/arxiv-2311.18474/README.md` (`## Formalization Notes` §4–§5) on the universal failure
of single-azimuth pinning `\eqref{eq:newtonstephat}` and Algorithm 1 (`\label{alg:TR}`) local
quadratic convergence on unregularized $E_C$, and on the omitted factor $\frac{1}{2}$ in
`\eqref{opt:subtr2D}` (`SubproblemWitness.lean`).
-/

public section

namespace Papers.arxiv_2311_18474

open DiscreteConformal Filter Matrix Set
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

/-! ### Pinned Spherical Energy Calculus on `EuclideanSpace ℝ (PinnedSphCoord V i₀)` -/

section PinnedCalculus

/-- Embed a pinned vector `u : PinnedSphCoord V i₀ → ℝ` into `Fin 2 × V → ℝ` with azimuthal angle
`θ₀` fixed at `(0, i₀)`. -/
def pinnedAnglesPack {V : Type*} [DecidableEq V] (i₀ : V) (θ₀ : ℝ)
    (u : PinnedSphCoord V i₀ → ℝ) : Fin 2 × V → ℝ :=
  fun p ↦ if hp : p = (0, i₀) then θ₀ else u ⟨p, hp⟩

lemma pinnedAnglesPack_def {V : Type*} [DecidableEq V] (i₀ : V) (θ₀ : ℝ)
    (u : PinnedSphCoord V i₀ → ℝ) :
    pinnedAnglesPack i₀ θ₀ u = fun p ↦ if hp : p = (0, i₀) then θ₀ else u ⟨p, hp⟩ := by rfl

@[simp, grind =] lemma pinnedAnglesPack_apply_eq {V : Type*} [DecidableEq V] (i₀ : V) (θ₀ : ℝ)
    (u : PinnedSphCoord V i₀ → ℝ) : pinnedAnglesPack i₀ θ₀ u (0, i₀) = θ₀ := by
  simp [pinnedAnglesPack_def]

@[simp] lemma pinnedAnglesPack_apply_ne {V : Type*} [DecidableEq V] (i₀ : V) (θ₀ : ℝ)
    (u : PinnedSphCoord V i₀ → ℝ) {p : Fin 2 × V} (hp : p ≠ (0, i₀)) :
    pinnedAnglesPack i₀ θ₀ u p = u ⟨p, hp⟩ := by
  simp [pinnedAnglesPack_def, hp]

lemma pinnedAnglesPack_eq_add_extendPinned {V : Type*} [DecidableEq V] (i₀ : V) (θ₀ : ℝ)
    (u : PinnedSphCoord V i₀ → ℝ) :
    pinnedAnglesPack i₀ θ₀ u = (fun p ↦ if p = (0, i₀) then θ₀ else 0) + extendPinned i₀ u := by
  ext p; by_cases hp : p = (0, i₀) <;> simp [hp]

lemma pinnedAnglesPack_add {V : Type*} [DecidableEq V] (i₀ : V) (θ₀ : ℝ)
    (u h : PinnedSphCoord V i₀ → ℝ) :
    pinnedAnglesPack i₀ θ₀ (u + h) = pinnedAnglesPack i₀ θ₀ u + extendPinned i₀ h := by
  ext p; by_cases hp : p = (0, i₀) <;> simp [hp]

@[simp] lemma pinnedAnglesPack_restrictPinned {V : Type*} [DecidableEq V] (i₀ : V)
    (ω : Fin 2 × V → ℝ) : pinnedAnglesPack i₀ (ω (0, i₀)) (restrictPinned i₀ ω) = ω := by
  ext p; by_cases hp : p = (0, i₀) <;> simp [hp]

@[simp] lemma restrictPinned_pinnedAnglesPack {V : Type*} [DecidableEq V] (i₀ : V) (θ₀ : ℝ)
    (u : PinnedSphCoord V i₀ → ℝ) : restrictPinned i₀ (pinnedAnglesPack i₀ θ₀ u) = u := by
  ext ⟨p, hp⟩; simp [hp]

/-- Continuous linear zero-extension from `PinnedSphCoord V i₀ → ℝ` to `Fin 2 × V → ℝ`. -/
noncomputable def extendPinnedCLM {V : Type*} [Fintype V] [DecidableEq V] (i₀ : V) :
    (PinnedSphCoord V i₀ → ℝ) →L[ℝ] (Fin 2 × V → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := extendPinned i₀
      map_add' := extendPinned_add i₀
      map_smul' := fun c u ↦ extendPinned_smul i₀ c u }

@[simp, grind =] lemma extendPinnedCLM_apply {V : Type*} [Fintype V] [DecidableEq V] (i₀ : V)
    (u : PinnedSphCoord V i₀ → ℝ) : extendPinnedCLM i₀ u = extendPinned i₀ u := by rfl

/-- Continuous linear extension from `EuclideanSpace ℝ (PinnedSphCoord V i₀)` to
`EuclideanSpace ℝ (Fin 2 × V)`. -/
noncomputable def extendPinnedLP {V : Type*} [Fintype V] [DecidableEq V] (i₀ : V) :
    EuclideanSpace ℝ (PinnedSphCoord V i₀) →L[ℝ] EuclideanSpace ℝ (Fin 2 × V) :=
  ((EuclideanSpace.equiv (Fin 2 × V) ℝ).symm.toContinuousLinearMap).comp
    ((extendPinnedCLM i₀).comp (EuclideanSpace.equiv (PinnedSphCoord V i₀) ℝ).toContinuousLinearMap)

@[simp, grind =] lemma extendPinnedLP_apply {V : Type*} [Fintype V] [DecidableEq V] (i₀ : V)
    (u : EuclideanSpace ℝ (PinnedSphCoord V i₀)) :
    extendPinnedLP i₀ u = WithLp.toLp 2 (extendPinned i₀ u.ofLp) := by rfl

/-- Continuous linear restriction from `EuclideanSpace ℝ (Fin 2 × V)` to
`EuclideanSpace ℝ (PinnedSphCoord V i₀)`. -/
noncomputable def restrictPinnedLP {V : Type*} [Fintype V] [DecidableEq V] (i₀ : V) :
    EuclideanSpace ℝ (Fin 2 × V) →L[ℝ] EuclideanSpace ℝ (PinnedSphCoord V i₀) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (restrictPinned i₀ z.ofLp)
      map_add' := fun x y ↦ by ext p; simp [restrictPinned_apply]
      map_smul' := fun c x ↦ by ext p; simp [restrictPinned_apply] }

@[simp, grind =] lemma restrictPinnedLP_apply {V : Type*} [Fintype V] [DecidableEq V] (i₀ : V)
    (z : EuclideanSpace ℝ (Fin 2 × V)) :
    restrictPinnedLP i₀ z = WithLp.toLp 2 (restrictPinned i₀ z.ofLp) := by rfl

/-- Adjoint identity `⟪z, extendPinnedLP i₀ h⟫_ℝ = ⟪restrictPinnedLP i₀ z, h⟫_ℝ`. -/
theorem inner_extendPinnedLP_eq {V : Type*} [Fintype V] [DecidableEq V] (i₀ : V)
    (z : EuclideanSpace ℝ (Fin 2 × V)) (h : EuclideanSpace ℝ (PinnedSphCoord V i₀)) :
    ⟪z, extendPinnedLP i₀ h⟫_ℝ = ⟪restrictPinnedLP i₀ z, h⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    extendPinnedLP_apply, restrictPinnedLP_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0, i₀)), extendPinned_apply_eq, zero_mul,
    zero_add,
    Finset.sum_subtype (Finset.univ.erase (0, i₀)) (p := fun p ↦ p ≠ (0, i₀))
      (fun p ↦ by simp)]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [extendPinned_apply_ne i₀ h.ofLp p.2, restrictPinned_apply]

section PinnedOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pinned discrete conformal energy $E_C$ on `EuclideanSpace ℝ (PinnedSphCoord V i₀)`. -/
noncomputable def pinnedConformalEnergy (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (i₀ : V) (θ₀ : ℝ)
    (u : EuclideanSpace ℝ (PinnedSphCoord V i₀)) : ℝ :=
  let ω := pinnedAnglesPack i₀ θ₀ u.ofLp
  sphericalConformalEnergy T v (sphThetaOf ω) (sphPhiOf ω)

/-- Pinned spherical gradient vector in `EuclideanSpace ℝ (PinnedSphCoord V i₀)`. -/
noncomputable def pinnedGradVec (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    (i₀ : V) (θ₀ : ℝ) (u : EuclideanSpace ℝ (PinnedSphCoord V i₀)) :
    EuclideanSpace ℝ (PinnedSphCoord V i₀) :=
  let ω := pinnedAnglesPack i₀ θ₀ u.ofLp
  WithLp.toLp 2 (pinnedGrad T v (sphThetaOf ω) (sphPhiOf ω) i₀)

/-- Pinned spherical Hessian CLM on `EuclideanSpace ℝ (PinnedSphCoord V i₀)`. -/
noncomputable def pinnedHessianLP (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    (i₀ : V) (θ₀ : ℝ) (u : EuclideanSpace ℝ (PinnedSphCoord V i₀)) :
    EuclideanSpace ℝ (PinnedSphCoord V i₀) →L[ℝ] EuclideanSpace ℝ (PinnedSphCoord V i₀) :=
  let ω := pinnedAnglesPack i₀ θ₀ u.ofLp
  (Matrix.toEuclideanLin (pinnedHessian T v (sphThetaOf ω) (sphPhiOf ω) i₀)).toContinuousLinearMap

lemma pinnedConformalEnergy_def (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    (i₀ : V) (θ₀ : ℝ) (u : EuclideanSpace ℝ (PinnedSphCoord V i₀)) :
    pinnedConformalEnergy T v i₀ θ₀ u =
      sphericalConformalEnergy T v (sphThetaOf (pinnedAnglesPack i₀ θ₀ u.ofLp))
        (sphPhiOf (pinnedAnglesPack i₀ θ₀ u.ofLp)) := by rfl

lemma pinnedGradVec_def (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    (i₀ : V) (θ₀ : ℝ) (u : EuclideanSpace ℝ (PinnedSphCoord V i₀)) :
    pinnedGradVec T v i₀ θ₀ u = WithLp.toLp 2
      (pinnedGrad T v (sphThetaOf (pinnedAnglesPack i₀ θ₀ u.ofLp))
        (sphPhiOf (pinnedAnglesPack i₀ θ₀ u.ofLp)) i₀) := by rfl

@[simp, grind =] lemma pinnedHessianLP_apply (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (i₀ : V) (θ₀ : ℝ)
    (u h : EuclideanSpace ℝ (PinnedSphCoord V i₀)) :
    pinnedHessianLP T v i₀ θ₀ u h = WithLp.toLp 2
      (pinnedHessian T v (sphThetaOf (pinnedAnglesPack i₀ θ₀ u.ofLp))
        (sphPhiOf (pinnedAnglesPack i₀ θ₀ u.ofLp)) i₀ *ᵥ h.ofLp) := by
  rfl

private lemma hasFDerivAt_pinnedAnglesPack (i₀ : V) (θ₀ : ℝ)
    (u : EuclideanSpace ℝ (PinnedSphCoord V i₀)) :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ (PinnedSphCoord V i₀) ↦ pinnedAnglesPack i₀ θ₀ x.ofLp)
      ((extendPinnedCLM i₀).comp
        (EuclideanSpace.equiv (PinnedSphCoord V i₀) ℝ).toContinuousLinearMap)
      u := by
  let L : EuclideanSpace ℝ (PinnedSphCoord V i₀) →L[ℝ] (Fin 2 × V → ℝ) :=
    (extendPinnedCLM i₀).comp
      (EuclideanSpace.equiv (PinnedSphCoord V i₀) ℝ).toContinuousLinearMap
  have heq : (fun x : EuclideanSpace ℝ (PinnedSphCoord V i₀) ↦ pinnedAnglesPack i₀ θ₀ x.ofLp) =
      fun x ↦ (fun p ↦ if p = (0, i₀) then θ₀ else 0) + L x := by
    ext x p; exact congrFun (pinnedAnglesPack_eq_add_extendPinned i₀ θ₀ x.ofLp) p
  rw [heq]; exact L.hasFDerivAt.const_add _

/-- Exact gradient of `pinnedConformalEnergy` at any non-degenerate spherical map. -/
theorem hasGradientAt_pinnedConformalEnergy (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (i₀ : V) (θ₀ : ℝ)
    {u : EuclideanSpace ℝ (PinnedSphCoord V i₀)}
    (hf : IsNonDegenerateEmbedding T
      (sphCoordMap (sphThetaOf (pinnedAnglesPack i₀ θ₀ u.ofLp))
        (sphPhiOf (pinnedAnglesPack i₀ θ₀ u.ofLp)))) :
    HasGradientAt (pinnedConformalEnergy T v i₀ θ₀) (pinnedGradVec T v i₀ θ₀ u) u := by
  set ω := pinnedAnglesPack i₀ θ₀ u.ofLp
  have hE := hasFDerivAt_sphericalConformalEnergy T v hf
  rw [sphAnglesPack_sphThetaOf_sphPhiOf] at hE
  have hcomp := hE.comp u (hasFDerivAt_pinnedAnglesPack i₀ θ₀ u)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext h
  have hinner := inner_extendPinnedLP_eq i₀
    (WithLp.toLp 2 (sphericalGrad T v (sphThetaOf ω) (sphPhiOf ω))) h
  have hpin : pinnedGradVec T v i₀ θ₀ u =
      restrictPinnedLP i₀ (WithLp.toLp 2 (sphericalGrad T v (sphThetaOf ω) (sphPhiOf ω))) := by
    rw [pinnedGradVec_def, pinnedGrad_def, restrictPinnedLP_apply]
  simp only [ContinuousLinearMap.comp_apply, extendPinnedCLM_apply, sphericalGradCLM_apply,
    InnerProductSpace.toDual_apply_apply]
  rw [hpin, ← hinner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    extendPinnedLP_apply, WithLp.ofLp_toLp, dotProduct_comm]
  rfl

/-- Exact Fréchet derivative of `pinnedGradVec` realized by `pinnedHessianLP`. -/
theorem hasFDerivAt_pinnedGradVec (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    (i₀ : V) (θ₀ : ℝ) {u : EuclideanSpace ℝ (PinnedSphCoord V i₀)}
    (hf : IsNonDegenerateEmbedding T
      (sphCoordMap (sphThetaOf (pinnedAnglesPack i₀ θ₀ u.ofLp))
        (sphPhiOf (pinnedAnglesPack i₀ θ₀ u.ofLp)))) :
    HasFDerivAt (pinnedGradVec T v i₀ θ₀) (pinnedHessianLP T v i₀ θ₀ u) u := by
  set ω := pinnedAnglesPack i₀ θ₀ u.ofLp
  have hG := hasFDerivAt_sphericalGrad T v hf
  rw [sphAnglesPack_sphThetaOf_sphPhiOf] at hG
  have hcomp := hG.comp u (hasFDerivAt_pinnedAnglesPack i₀ θ₀ u)
  let R : (Fin 2 × V → ℝ) →L[ℝ] EuclideanSpace ℝ (PinnedSphCoord V i₀) :=
    (restrictPinnedLP i₀).comp (EuclideanSpace.equiv (Fin 2 × V) ℝ).symm.toContinuousLinearMap
  have hRLP : ∀ x : EuclideanSpace ℝ (PinnedSphCoord V i₀),
      pinnedGradVec T v i₀ θ₀ x = R
        (sphericalGrad T v (sphThetaOf (pinnedAnglesPack i₀ θ₀ x.ofLp))
          (sphPhiOf (pinnedAnglesPack i₀ θ₀ x.ofLp))) := fun x ↦ by
    rw [pinnedGradVec_def, pinnedGrad_def]; rfl
  refine (R.hasFDerivAt.comp u hcomp).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hRLP) |>.congr_fderiv ?_
  ext h p
  simp only [R, ContinuousLinearMap.comp_apply, restrictPinnedLP_apply, extendPinnedCLM_apply,
    sphericalHessianCLM_apply, pinnedHessianLP_apply, pinnedHessian_def]
  change (restrictPinned i₀
      (sphericalHessian T v (sphThetaOf ω) (sphPhiOf ω) *ᵥ extendPinned i₀ h.ofLp)) p =
    (pinnedMatrix (sphericalHessian T v (sphThetaOf ω) (sphPhiOf ω)) i₀ *ᵥ h.ofLp) p
  rw [restrictPinned_mulVec_extendPinned]

/-- Entrywise $C^n$ smoothness of the pinned Hessian matrix around any non-degenerate spherical
map. -/
theorem contDiffAt_pinnedHessian_entry (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (i₀ : V) (θ₀ : ℝ)
    {u : EuclideanSpace ℝ (PinnedSphCoord V i₀)}
    (hf : IsNonDegenerateEmbedding T
      (sphCoordMap (sphThetaOf (pinnedAnglesPack i₀ θ₀ u.ofLp))
        (sphPhiOf (pinnedAnglesPack i₀ θ₀ u.ofLp))))
    (n : WithTop ℕ∞) (p q : PinnedSphCoord V i₀) :
    ContDiffAt ℝ n (fun x : EuclideanSpace ℝ (PinnedSphCoord V i₀) ↦
      pinnedHessian T v (sphThetaOf (pinnedAnglesPack i₀ θ₀ x.ofLp))
        (sphPhiOf (pinnedAnglesPack i₀ θ₀ x.ofLp)) i₀ p q) u := by
  let L : EuclideanSpace ℝ (PinnedSphCoord V i₀) →L[ℝ] EuclideanSpace ℝ (Fin 2 × V) :=
    extendPinnedLP i₀
  let base : EuclideanSpace ℝ (Fin 2 × V) :=
    WithLp.toLp 2 (fun r ↦ if r = (0, i₀) then θ₀ else 0)
  let φ : EuclideanSpace ℝ (PinnedSphCoord V i₀) → EuclideanSpace ℝ (Fin 2 × V) :=
    fun x ↦ base + L x
  have hφ_eq : ∀ x : EuclideanSpace ℝ (PinnedSphCoord V i₀),
      (φ x).ofLp = pinnedAnglesPack i₀ θ₀ x.ofLp := fun x ↦ by
    ext r; exact (congrFun (pinnedAnglesPack_eq_add_extendPinned i₀ θ₀ x.ofLp) r).symm
  have hf' : IsNonDegenerateEmbedding T
      (sphCoordMap (sphThetaOf (φ u).ofLp) (sphPhiOf (φ u).ofLp)) := by
    simpa only [hφ_eq] using hf
  have hcd := contDiffAt_sphericalHessian_entry T v hf' n p.1 q.1
  have hφ_cd : ContDiffAt ℝ n φ u := (contDiff_const.add L.contDiff).contDiffAt.of_le le_top
  refine (hcd.comp u hφ_cd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply, hφ_eq, pinnedHessian_def, pinnedMatrix_apply]

/-- Vanishing of the pinned gradient `pinnedGradVec` is equivalent to vanishing of the full
`sphericalGrad` vector (via `sum_sphericalGradTheta_eq_zero`). -/
theorem pinnedGradVec_eq_zero_iff (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    (i₀ : V) (θ₀ : ℝ) (u : EuclideanSpace ℝ (PinnedSphCoord V i₀)) :
    pinnedGradVec T v i₀ θ₀ u = 0 ↔
      sphericalGrad T v (sphThetaOf (pinnedAnglesPack i₀ θ₀ u.ofLp))
        (sphPhiOf (pinnedAnglesPack i₀ θ₀ u.ofLp)) = 0 := by
  set θ := sphThetaOf (pinnedAnglesPack i₀ θ₀ u.ofLp)
  set φ := sphPhiOf (pinnedAnglesPack i₀ θ₀ u.ofLp)
  constructor
  · intro h0
    have hrest : ∀ p : Fin 2 × V, p ≠ (0, i₀) → sphericalGrad T v θ φ p = 0 := fun p hp ↦ by
      have hp' := congrFun (congrArg WithLp.ofLp h0) ⟨p, hp⟩
      simpa only [pinnedGradVec_def, pinnedGrad_def, restrictPinned_apply, WithLp.ofLp_toLp,
        WithLp.ofLp_zero, Pi.zero_apply] using hp'
    have hsum := sum_sphericalGradTheta_eq_zero T v θ φ
    have hθ0 : sphericalGradTheta T v θ φ i₀ = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Finset.sum_eq_zero fun j hj ↦ ?_,
        add_zero] at hsum
      · exact hsum
      · have hne : ((0 : Fin 2), j) ≠ (0, i₀) :=
          fun heq ↦ Finset.ne_of_mem_erase hj (congrArg Prod.snd heq)
        simpa [sphericalGrad_apply] using hrest (0, j) hne
    ext ⟨a, i⟩
    by_cases hp : (a, i) = (0, i₀)
    · rw [hp]; simpa [sphericalGrad_apply] using hθ0
    · exact hrest (a, i) hp
  · intro h0; ext p
    rw [pinnedGradVec_def, WithLp.ofLp_toLp, pinnedGrad_def, restrictPinned_apply,
      WithLp.ofLp_zero, Pi.zero_apply]
    exact congrFun h0 p.1

/-- Local Lipschitz continuity and strict coercivity persistence for `pinnedHessianLP` around a
non-degenerate coercive point `uStar`. -/
theorem exists_ball_lipschitz_coercive_pinnedHessian (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (i₀ : V) (θ₀ : ℝ)
    {uStar : EuclideanSpace ℝ (PinnedSphCoord V i₀)} {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hf : IsNonDegenerateEmbedding T
      (sphCoordMap (sphThetaOf (pinnedAnglesPack i₀ θ₀ uStar.ofLp))
        (sphPhiOf (pinnedAnglesPack i₀ θ₀ uStar.ofLp))))
    (hCoerc : ∀ h : EuclideanSpace ℝ (PinnedSphCoord V i₀),
      μ₀ * ‖h‖ ^ 2 ≤ ⟪h, pinnedHessianLP T v i₀ θ₀ uStar h⟫_ℝ) :
    ∃ (r : ℝ) (K : NNReal), 0 < r ∧
      (∀ u ∈ Metric.ball uStar r, IsNonDegenerateEmbedding T
        (sphCoordMap (sphThetaOf (pinnedAnglesPack i₀ θ₀ u.ofLp))
          (sphPhiOf (pinnedAnglesPack i₀ θ₀ u.ofLp)))) ∧
      LipschitzOnWith K (pinnedHessianLP T v i₀ θ₀) (Metric.ball uStar r) ∧
      ∀ u ∈ Metric.ball uStar r, ∀ h : EuclideanSpace ℝ (PinnedSphCoord V i₀),
        (μ₀ / 2) * ‖h‖ ^ 2 ≤ ⟪h, pinnedHessianLP T v i₀ θ₀ u h⟫_ℝ := by
  let M : EuclideanSpace ℝ (PinnedSphCoord V i₀) →
      Matrix (PinnedSphCoord V i₀) (PinnedSphCoord V i₀) ℝ :=
    fun u ↦ pinnedHessian T v (sphThetaOf (pinnedAnglesPack i₀ θ₀ u.ofLp))
      (sphPhiOf (pinnedAnglesPack i₀ θ₀ u.ofLp)) i₀
  obtain ⟨r₁, K, hr₁, hLip, hCoercBall⟩ :=
    exists_ball_lipschitz_coercive_of_contDiffAt (M := M) hμ₀
      (fun p q ↦ contDiffAt_pinnedHessian_entry T v i₀ θ₀ hf 1 p q) hCoerc
  have hcont_map : Continuous (fun u : EuclideanSpace ℝ (PinnedSphCoord V i₀) ↦
      sphCoordMap (sphThetaOf (pinnedAnglesPack i₀ θ₀ u.ofLp))
        (sphPhiOf (pinnedAnglesPack i₀ θ₀ u.ofLp))) := by
    refine continuous_pi fun i ↦ ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun c ↦ ?_)
    have hθi : Continuous (fun u : EuclideanSpace ℝ (PinnedSphCoord V i₀) ↦
        sphThetaOf (pinnedAnglesPack i₀ θ₀ u.ofLp) i) := by
      by_cases hi : i = i₀
      · have heq : (fun u : EuclideanSpace ℝ (PinnedSphCoord V i₀) ↦
            sphThetaOf (pinnedAnglesPack i₀ θ₀ u.ofLp) i) = fun _ ↦ θ₀ := funext fun u ↦ by
          rw [hi, sphThetaOf_apply, pinnedAnglesPack_apply_eq]
        rw [heq]; exact continuous_const
      · have hne : ((0 : Fin 2), i) ≠ (0, i₀) := fun h ↦ hi (congrArg Prod.snd h)
        let p₀ : PinnedSphCoord V i₀ := ⟨((0 : Fin 2), i), hne⟩
        have heq : (fun u : EuclideanSpace ℝ (PinnedSphCoord V i₀) ↦
            sphThetaOf (pinnedAnglesPack i₀ θ₀ u.ofLp) i) = fun u ↦ u p₀ := funext fun u ↦ by
          rw [sphThetaOf_apply, pinnedAnglesPack_apply_ne _ _ _ hne]
        rw [heq]; exact (EuclideanSpace.proj p₀).continuous
    have hφi : Continuous (fun u : EuclideanSpace ℝ (PinnedSphCoord V i₀) ↦
        sphPhiOf (pinnedAnglesPack i₀ θ₀ u.ofLp) i) := by
      have hne : ((1 : Fin 2), i) ≠ (0, i₀) := by simp
      let p₁ : PinnedSphCoord V i₀ := ⟨((1 : Fin 2), i), hne⟩
      have heq : (fun u : EuclideanSpace ℝ (PinnedSphCoord V i₀) ↦
          sphPhiOf (pinnedAnglesPack i₀ θ₀ u.ofLp) i) = fun u ↦ u p₁ := funext fun u ↦ by
        rw [sphPhiOf_apply, pinnedAnglesPack_apply_ne _ _ _ hne]
      rw [heq]; exact (EuclideanSpace.proj p₁).continuous
    fin_cases c
    · simpa [Function.comp_def, Pi.mul_def] using
        (Real.continuous_cos.comp hθi).mul (Real.continuous_sin.comp hφi)
    · simpa [Function.comp_def, Pi.mul_def] using
        (Real.continuous_sin.comp hθi).mul (Real.continuous_sin.comp hφi)
    · simpa [Function.comp_def] using Real.continuous_cos.comp hφi
  have hnd_nhds : {u : EuclideanSpace ℝ (PinnedSphCoord V i₀) | IsNonDegenerateEmbedding T
      (sphCoordMap (sphThetaOf (pinnedAnglesPack i₀ θ₀ u.ofLp))
        (sphPhiOf (pinnedAnglesPack i₀ θ₀ u.ofLp)))} ∈ 𝓝 uStar :=
    (isOpen_nonDegenerateEmbedding T).preimage hcont_map |>.mem_nhds hf
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hnd_nhds
  refine ⟨min r₁ r₂, K, lt_min hr₁ hr₂,
    fun u hu ↦ hr₂_sub (Metric.ball_subset_ball (min_le_right _ _) hu),
    hLip.mono (Metric.ball_subset_ball (min_le_left _ _)),
    fun u hu h ↦ hCoercBall u (Metric.ball_subset_ball (min_le_left _ _) hu) h⟩

end PinnedOperators

end PinnedCalculus

/-! ### HBTR Algorithm 1 (`\label{alg:TR}`): Step Error, Monotone Descent, and Convergence -/

section HBTRAlgorithm

private lemma quadraticModel_toEuclideanLin_eq' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (g d : ι → ℝ) :
    Optimization.quadraticModel 0 (WithLp.toLp 2 g)
        ((Matrix.toEuclideanLin H).toContinuousLinearMap) 0 (WithLp.toLp 2 d) =
      Optimization.trQuadModel H g d := by
  rw [Optimization.quadraticModel_def, Optimization.trQuadModel_def, sub_zero, zero_add]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, dotProduct_comm d g,
    dotProduct_comm (H *ᵥ d) d]

private lemma mem_span_toLp_iff {ι : Type*} (s g d : ι → ℝ) :
    WithLp.toLp 2 d ∈ Submodule.span ℝ
        ({WithLp.toLp 2 s, WithLp.toLp 2 g} : Set (EuclideanSpace ℝ ι)) ↔
      d ∈ Submodule.span ℝ ({s, g} : Set (ι → ℝ)) := by
  let e : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap
  have himg : (e '' ({s, g} : Set (ι → ℝ))) =
      ({WithLp.toLp 2 s, WithLp.toLp 2 g} : Set (EuclideanSpace ℝ ι)) := by
    ext x; simp [e]
  rw [← himg, ← Submodule.map_span]
  change e d ∈ Submodule.map e (Submodule.span ℝ ({s, g} : Set (ι → ℝ))) ↔ _
  rw [Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hy'⟩ ↦ ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.injective hy') ▸ hy,
    fun hd ↦ ⟨d, hd, rfl⟩⟩

/-- Matrix-carrier local Q-quadratic and Q-superlinear convergence for 2D subspace trust-region
steps minimizing `Optimization.trQuadModel`, showing every non-stationary Newton trial step strictly
decreases `F`. -/
theorem hbtr_accept_local_qQuadratic_and_qSuperlinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ ι → ℝ} {G : EuclideanSpace ℝ ι → ι → ℝ}
    {H : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {xStar : EuclideanSpace ℝ ι} {r μ Δ_min : ℝ} {K : NNReal}
    (hr : 0 < r) (hμ : 0 < μ) (hΔ_min : 0 < Δ_min) (hCrit : G xStar = 0)
    (hDiff : ∀ y ∈ Metric.ball xStar r,
      HasGradientAt F (WithLp.toLp 2 (G y)) y ∧
        HasFDerivAt (fun z ↦ WithLp.toLp 2 (G z))
          ((Matrix.toEuclideanLin (H y)).toContinuousLinearMap) y)
    (hLip : LipschitzOnWith K
      (fun z ↦ (Matrix.toEuclideanLin (H z)).toContinuousLinearMap) (Metric.ball xStar r))
    (hCoerc : ∀ y ∈ Metric.ball xStar r, ∀ v : EuclideanSpace ℝ ι,
      μ * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin (H y) v⟫_ℝ) :
    ∃ δ > 0, δ ≤ r ∧
      (∀ y ∈ Metric.ball xStar δ, ∃! s : ι → ℝ, H y *ᵥ s = -G y) ∧
      ∀ (x : ℕ → EuclideanSpace ℝ ι) (s : ℕ → ι → ℝ) (Δ : ℕ → ℝ),
        x 0 ∈ Metric.ball xStar δ → (∀ k : ℕ, Δ_min ≤ Δ k) →
        (∀ k : ℕ, H (x k) *ᵥ s k = -G (x k)) →
        (∀ k : ℕ, ∃ d : ι → ℝ,
          d ∈ subspaceTrFeasible (s k) (G (x k)) (Δ k) ∧
          IsMinOn (Optimization.trQuadModel (H (x k)) (G (x k)))
            (subspaceTrFeasible (s k) (G (x k)) (Δ k)) d ∧
          x (k + 1) = x k + WithLp.toLp 2 d) →
        (∀ k : ℕ, x (k + 1) = x k + WithLp.toLp 2 (s k)) ∧
        (∀ k : ℕ, x k ∈ Metric.ball xStar δ) ∧
        (∀ k : ℕ, x k ≠ xStar → F (x (k + 1)) < F (x k)) ∧
        (∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ ((K : ℝ) / (2 * μ)) * ‖x k - xStar‖ ^ 2) ∧
        Optimization.ConvergesQSuperlinearlyTo x xStar := by
  have hCritLp : WithLp.toLp 2 (G xStar) = 0 := by ext i; simp [hCrit]
  obtain ⟨δ, hδ_pos, hδ_r, huniqLp, hconv⟩ := local_qQuadratic_and_qSuperlinear_subspace_tr
    hr hμ hΔ_min hCritLp hDiff hLip hCoerc
  refine ⟨δ, hδ_pos, hδ_r, fun y hy ↦ ?_, fun x s Δ hx0 hΔ hs hd_step ↦ ?_⟩
  · obtain ⟨s₀, hs₀, hs₀_uniq⟩ := huniqLp y hy
    refine ⟨s₀.ofLp, ?_, fun s' hs' ↦ ?_⟩
    · have := congrArg WithLp.ofLp hs₀
      simpa [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply] using this
    · have hs'Lp : (Matrix.toEuclideanLin (H y)).toContinuousLinearMap (WithLp.toLp 2 s') =
          -WithLp.toLp 2 (G y) := by
        ext i; exact congrFun hs' i
      exact congrArg WithLp.ofLp (hs₀_uniq (WithLp.toLp 2 s') hs'Lp)
  · refine hconv x (fun k ↦ WithLp.toLp 2 (s k)) Δ hx0 hΔ (fun k ↦ ?_) (fun k ↦ ?_)
    · ext i; exact congrFun (hs k) i
    · obtain ⟨d, hd_feas, hd_min, hxeq⟩ := hd_step k
      rw [mem_subspaceTrFeasible_iff] at hd_feas
      refine ⟨WithLp.toLp 2 d, hd_feas.1, (mem_span_toLp_iff _ _ _).mpr hd_feas.2,
        isMinOn_iff.mpr fun u hu ↦ ?_, hxeq⟩
      have hmin_u := isMinOn_iff.mp hd_min u.ofLp
        (mem_subspaceTrFeasible_iff.mpr ⟨by simpa using hu.1, (mem_span_toLp_iff _ _ _).mp hu.2⟩)
      rw [quadraticModel_toEuclideanLin_eq', ← show WithLp.toLp 2 u.ofLp = u from rfl,
        quadraticModel_toEuclideanLin_eq']
      exact hmin_u

/-- Algorithm 1 (`\label{alg:TR}`, lines 951–955) energy-acceptance update on stacked spherical
coordinates `ω : Fin 2 × V → ℝ`. -/
noncomputable def hbtrNextAngles {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    (ω d : Fin 2 × V → ℝ) : Fin 2 × V → ℝ :=
  if sphericalConformalEnergy T v (sphThetaOf (ω + d)) (sphPhiOf (ω + d)) <
      sphericalConformalEnergy T v (sphThetaOf ω) (sphPhiOf ω)
  then ω + d else ω

/-- Definitional unfolding of `hbtrNextAngles`. -/
theorem hbtrNextAngles_def {V : Type*} [Fintype V] [DecidableEq V] (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (ω d : Fin 2 × V → ℝ) :
    hbtrNextAngles T v ω d =
      if sphericalConformalEnergy T v (sphThetaOf (ω + d)) (sphPhiOf (ω + d)) <
          sphericalConformalEnergy T v (sphThetaOf ω) (sphPhiOf ω)
      then ω + d else ω := by rfl

/-- `hbtrNextAngles` never increases `sphericalConformalEnergy`. -/
theorem hbtrNextAngles_energy_le {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (ω d : Fin 2 × V → ℝ) :
    sphericalConformalEnergy T v (sphThetaOf (hbtrNextAngles T v ω d))
        (sphPhiOf (hbtrNextAngles T v ω d)) ≤
      sphericalConformalEnergy T v (sphThetaOf ω) (sphPhiOf ω) := by
  rw [hbtrNextAngles_def]; split_ifs with hlt <;> [exact hlt.le; exact le_rfl]

/-- Algorithm 1 (`\label{alg:TR}`) energy-acceptance update in pinned coordinates
`EuclideanSpace ℝ (PinnedSphCoord V i₀)`. -/
noncomputable def hbtrNextPinned {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (i₀ : V) (θ₀ : ℝ)
    (u d : EuclideanSpace ℝ (PinnedSphCoord V i₀)) : EuclideanSpace ℝ (PinnedSphCoord V i₀) :=
  if pinnedConformalEnergy T v i₀ θ₀ (u + d) < pinnedConformalEnergy T v i₀ θ₀ u
  then u + d else u

/-- Definitional unfolding of `hbtrNextPinned`. -/
theorem hbtrNextPinned_def {V : Type*} [Fintype V] [DecidableEq V] (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (i₀ : V) (θ₀ : ℝ)
    (u d : EuclideanSpace ℝ (PinnedSphCoord V i₀)) :
    hbtrNextPinned T v i₀ θ₀ u d =
      if pinnedConformalEnergy T v i₀ θ₀ (u + d) < pinnedConformalEnergy T v i₀ θ₀ u
      then u + d else u := by rfl

/-- Packing `hbtrNextPinned` matches `hbtrNextAngles` along `extendPinned i₀`. -/
theorem pinnedAnglesPack_hbtrNextPinned {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (i₀ : V) (θ₀ : ℝ)
    (u d : EuclideanSpace ℝ (PinnedSphCoord V i₀)) :
    pinnedAnglesPack i₀ θ₀ (hbtrNextPinned T v i₀ θ₀ u d).ofLp =
      hbtrNextAngles T v (pinnedAnglesPack i₀ θ₀ u.ofLp) (extendPinned i₀ d.ofLp) := by
  rw [hbtrNextPinned_def, hbtrNextAngles_def, pinnedConformalEnergy_def, pinnedConformalEnergy_def]
  have hadd : pinnedAnglesPack i₀ θ₀ (u + d).ofLp =
      pinnedAnglesPack i₀ θ₀ u.ofLp + extendPinned i₀ d.ofLp := by
    rw [WithLp.ofLp_add]; exact pinnedAnglesPack_add i₀ θ₀ u.ofLp d.ofLp
  rw [hadd]
  split_ifs
  · exact hadd
  · rfl

/-- Algorithm 1 (`\label{alg:TR}`) $\mathrm{SO}(3)$-Procrustes step error `\eqref{eq:error}` between
spherical angle vectors `ωNext` and `ωCurr`. -/
noncomputable def hbtrStepError {V : Type*} [Fintype V] (ωNext ωCurr : Fin 2 × V → ℝ) : ℝ :=
  procrustesError (sphCoordMap (sphThetaOf ωNext) (sphPhiOf ωNext))
    (sphCoordMap (sphThetaOf ωCurr) (sphPhiOf ωCurr))

/-- Definitional unfolding of `hbtrStepError`. -/
theorem hbtrStepError_def {V : Type*} [Fintype V] (ωNext ωCurr : Fin 2 × V → ℝ) :
    hbtrStepError ωNext ωCurr =
      procrustesError (sphCoordMap (sphThetaOf ωNext) (sphPhiOf ωNext))
        (sphCoordMap (sphThetaOf ωCurr) (sphPhiOf ωCurr)) := by rfl

/-- `hbtrStepError` is always non-negative. -/
theorem hbtrStepError_nonneg {V : Type*} [Fintype V] (ωNext ωCurr : Fin 2 × V → ℝ) :
    0 ≤ hbtrStepError ωNext ωCurr :=
  procrustesError_nonneg _ _

/-- A global azimuthal rotation $\boldsymbol{\theta} \mapsto \boldsymbol{\theta} + c\mathbf{1}$
incurs zero `hbtrStepError`. -/
theorem hbtrStepError_eq_zero_of_add_const_theta {V : Type*} [Fintype V]
    (ωCurr : Fin 2 × V → ℝ) (c : ℝ) :
    hbtrStepError (ωCurr + fun p ↦ if p.1 = 0 then c else 0) ωCurr = 0 := by
  rw [hbtrStepError_def]
  have hθ : sphThetaOf (ωCurr + fun p ↦ if p.1 = 0 then c else 0) =
      fun i ↦ sphThetaOf ωCurr i + c := by ext i; simp
  have hφ : sphPhiOf (ωCurr + fun p ↦ if p.1 = 0 then c else 0) = sphPhiOf ωCurr := by
    ext i; simp
  rw [hθ, hφ]
  exact procrustesError_sphCoordMap_add_const_theta _ _ c

/-- Adding vertex-wise integer multiples of $2\pi$ to either coordinate angle produces zero
`hbtrStepError`. -/
theorem hbtrStepError_eq_zero_of_add_two_pi {V : Type*} [Fintype V]
    (ωCurr : Fin 2 × V → ℝ) (k m : V → ℤ) :
    hbtrStepError
      (fun p ↦ ωCurr p + (if p.1 = 0 then (k p.2 : ℝ) else (m p.2 : ℝ)) * (2 * Real.pi))
      ωCurr = 0 := by
  rw [hbtrStepError_def]
  exact procrustesError_sphCoordMap_add_two_pi (sphThetaOf ωCurr) (sphPhiOf ωCurr) k m

private lemma norm_sq_sphCoordPoint_sub_le (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    ‖sphCoordPoint θ₁ φ₁ - sphCoordPoint θ₂ φ₂‖ ^ 2 ≤ (θ₁ - θ₂) ^ 2 + (φ₁ - φ₂) ^ 2 := by
  have hinn : ⟪sphCoordPoint θ₁ φ₁, sphCoordPoint θ₂ φ₂⟫_ℝ =
      Real.cos (θ₁ - θ₂) * (Real.sin φ₁ * Real.sin φ₂) + Real.cos φ₁ * Real.cos φ₂ := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [sphCoordPoint_zero, sphCoordPoint_one, sphCoordPoint_two, RCLike.inner_apply,
      conj_trivial, Real.cos_sub]
    ring
  have hcos_sub (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (x / 2)
    have hsc := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h2
    linarith
  have hdist : ‖sphCoordPoint θ₁ φ₁ - sphCoordPoint θ₂ φ₂‖ ^ 2 =
      4 * Real.sin ((φ₁ - φ₂) / 2) ^ 2 +
        4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 * (Real.sin φ₁ * Real.sin φ₂) := by
    rw [norm_sub_sq_real, norm_sphCoordPoint, norm_sphCoordPoint, one_pow, hinn]
    have h1 := hcos_sub (φ₁ - φ₂)
    have h2 := hcos_sub (θ₁ - θ₂)
    rw [Real.cos_sub] at h1
    linear_combination 2 * h1 + 2 * (Real.sin φ₁ * Real.sin φ₂) * h2
  have habs_sin (x : ℝ) : |Real.sin x| ≤ |x| := by
    by_cases hx0 : x = 0
    · simp [hx0]
    · have h0x : (0 : ℝ) < |x| := abs_pos.mpr hx0
      have hbd := norm_image_sub_le_of_norm_deriv_le_segment (f := Real.sin) (a := 0) (b := |x|)
        (C := 1) Real.differentiable_sin.differentiableOn (fun y hy ↦ by
          rw [Real.differentiableAt_sin.derivWithin ((uniqueDiffOn_Icc h0x).uniqueDiffWithinAt
            (Set.Ico_subset_Icc_self hy)), Real.deriv_sin]
          exact Real.abs_cos_le_one y) |x| (Set.right_mem_Icc.mpr h0x.le)
      rw [Real.sin_zero, sub_zero, Real.norm_eq_abs, sub_zero, one_mul] at hbd
      rcases abs_cases x with ⟨habs, _⟩ | ⟨habs, _⟩
      · calc |Real.sin x| = |Real.sin (|x|)| := by rw [habs]
          _ ≤ |x| := hbd
      · calc |Real.sin x| = |Real.sin (-x)| := by rw [Real.sin_neg, abs_neg]
          _ = |Real.sin (|x|)| := by rw [habs]
          _ ≤ |x| := hbd
  have hsin_sq_le (u : ℝ) : 4 * Real.sin (u / 2) ^ 2 ≤ u ^ 2 := by
    have h1 : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
      have habs : |Real.sin (u / 2)| ≤ |u / 2| := habs_sin (u / 2)
      nlinarith [sq_abs (Real.sin (u / 2)), sq_abs (u / 2), abs_nonneg (Real.sin (u / 2)),
        abs_nonneg (u / 2)]
    linarith
  have hprod : Real.sin φ₁ * Real.sin φ₂ ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hmul : 4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 * (Real.sin φ₁ * Real.sin φ₂) ≤
      4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 :=
    mul_le_of_le_one_right (by positivity) hprod
  linarith [hdist, hsin_sq_le (φ₁ - φ₂), hsin_sq_le (θ₁ - θ₂), hmul]

/-- The Procrustes step error `\eqref{eq:error}` is bounded above by the squared $\ell^2$ angular
step norm `‖WithLp.toLp 2 (ωNext - ωCurr)‖ ^ 2`. -/
theorem hbtrStepError_le_norm_sq {V : Type*} [Fintype V] (ωNext ωCurr : Fin 2 × V → ℝ) :
    hbtrStepError ωNext ωCurr ≤ ‖WithLp.toLp 2 (ωNext - ωCurr)‖ ^ 2 := by
  rw [hbtrStepError_def]
  refine (procrustesError_le_dist_sq _ _).trans ?_
  calc (∑ i : V, ‖sphCoordMap (sphThetaOf ωNext) (sphPhiOf ωNext) i -
          sphCoordMap (sphThetaOf ωCurr) (sphPhiOf ωCurr) i‖ ^ 2)
      ≤ ∑ i : V, ((ωNext (0, i) - ωCurr (0, i)) ^ 2 + (ωNext (1, i) - ωCurr (1, i)) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ norm_sq_sphCoordPoint_sub_le _ _ _ _
    _ = ‖WithLp.toLp 2 (ωNext - ωCurr)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
        simp [Real.norm_eq_abs, sq_abs]

/-- Algorithm 1 (`\label{alg:TR}`) monotone energy convergence: any accepted sequence of spherical
angle iterates produces an antitone conformal energy sequence converging to a non-negative limit
$E^* \ge 0$. -/
theorem hbtr_energy_antitone_and_tendsto {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) {v : V → EuclideanSpace ℝ (Fin 3)}
    (hv : IsNonDegenerateEmbedding T v) (ω : ℕ → Fin 2 × V → ℝ)
    (hstep : ∀ k : ℕ, ∃ d : Fin 2 × V → ℝ, ω (k + 1) = hbtrNextAngles T v (ω k) d) :
    let E := fun k : ℕ ↦ sphericalConformalEnergy T v (sphThetaOf (ω k)) (sphPhiOf (ω k))
    Antitone E ∧ (∀ k : ℕ, 0 ≤ E k) ∧ ∃ EStar : ℝ, 0 ≤ EStar ∧ Tendsto E atTop (𝓝 EStar) := by
  intro E
  have hanti : Antitone E := antitone_nat_of_succ_le fun k ↦ by
    obtain ⟨d, hd⟩ := hstep k
    change sphericalConformalEnergy T v (sphThetaOf (ω (k + 1))) (sphPhiOf (ω (k + 1))) ≤
      sphericalConformalEnergy T v (sphThetaOf (ω k)) (sphPhiOf (ω k))
    rw [hd]; exact hbtrNextAngles_energy_le T v (ω k) d
  have hnonneg : ∀ k : ℕ, 0 ≤ E k := fun k ↦
    discreteConformalEnergy_nonneg T hv (sphCoordMap (sphThetaOf (ω k)) (sphPhiOf (ω k)))
  refine ⟨hanti, hnonneg, ⨅ k : ℕ, E k, le_ciInf hnonneg, ?_⟩
  exact tendsto_atTop_ciInf hanti ⟨0, Set.forall_mem_range.mpr hnonneg⟩

/-- Ostrowski convergence for pinned HBTR iterates: if `u (k + 1) = hbtrNextPinned ... (u k) (d k)`
with vanishing step norms `‖d k‖ → 0` and admits an isolated cluster point `uStar`, then
`u k → uStar`. -/
theorem hbtr_tendsto_of_isolated_clusterPt {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (i₀ : V) (θ₀ : ℝ)
    {u d : ℕ → EuclideanSpace ℝ (PinnedSphCoord V i₀)}
    {uStar : EuclideanSpace ℝ (PinnedSphCoord V i₀)} {r : ℝ} (hr : 0 < r)
    (hstep : ∀ k : ℕ, u (k + 1) = hbtrNextPinned T v i₀ θ₀ (u k) (d k))
    (hd : Tendsto (fun k : ℕ ↦ ‖d k‖) atTop (𝓝 0))
    (hcluster : MapClusterPt uStar atTop u)
    (hisol : ∀ y ∈ Metric.closedBall uStar r, MapClusterPt y atTop u → y = uStar) :
    Tendsto u atTop (𝓝 uStar) := by
  have hnorm_succ : Tendsto (fun k : ℕ ↦ ‖u (k + 1) - u k‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hd
    rw [hstep k, hbtrNextPinned_def]
    split_ifs <;> simp
  exact Optimization.tendsto_of_isolated_mapClusterPt_normed_properSpace hr hcluster hnorm_succ
    hisol

private lemma segment_mem_ball' {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {xStar x y : E} {r : ℝ} (hx : x ∈ Metric.ball xStar r) (hy : y ∈ Metric.ball xStar r)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : x + τ • (y - x) ∈ Metric.ball xStar r := by
  have heq : x + τ • (y - x) = (1 - τ) • x + τ • y := by rw [smul_sub, sub_smul, one_smul]; abel
  exact heq ▸ (convex_ball xStar r) hx hy (sub_nonneg.mpr hτ.2) hτ.1 (sub_add_cancel 1 τ)

private lemma quadratic_newton_remainder_le' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E} {B : E → (E →L[ℝ] E)} {xStar y : E} {r : ℝ} {K : NNReal}
    (hStar : xStar ∈ Metric.ball xStar r) (hy : y ∈ Metric.ball xStar r)
    (hDiffG : ∀ z ∈ Metric.ball xStar r, HasFDerivAt G (B z) z)
    (hLip : LipschitzOnWith K B (Metric.ball xStar r)) :
    ‖G xStar - G y - B y (xStar - y)‖ ≤ (1 / 2 : ℝ) * (K : ℝ) * ‖y - xStar‖ ^ 2 := by
  let p := xStar - y; let φ := fun t : ℝ ↦ G (y + t • p) - G y - t • B y p
  have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ ((B (y + t • p) - B y) p) t := fun t ht ↦ by
    have hline : HasDerivAt (fun τ : ℝ ↦ y + τ • p) p t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const p).const_add y
    have h1 := (hDiffG (y + t • p) (segment_mem_ball' hy hStar ht)).comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ • B y p) (B y p) t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const (B y p)
    exact ((h1.sub_const (G y)).sub h2).congr_deriv (by simp)
  let Ψ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (K : ℝ) * ‖p‖ ^ 2 * t ^ 2
  have hΨ : ∀ t : ℝ, HasDerivAt Ψ ((K : ℝ) * ‖p‖ ^ 2 * t) t := fun t ↦ by
    convert ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * (K : ℝ) * ‖p‖ ^ 2)) using 1; ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖(B (y + t • p) - B y) p‖ ≤ (K : ℝ) * ‖p‖ ^ 2 * t :=
    fun t ht ↦ by
      have ht_cc := Set.Ico_subset_Icc_self ht
      have hdist := hLip.dist_le_mul (y + t • p) (segment_mem_ball' hy hStar ht_cc) y hy
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_cc.1] at hdist
      exact (ContinuousLinearMap.le_opNorm _ p).trans
        ((mul_le_mul_of_nonneg_right hdist (norm_nonneg p)).trans_eq (by ring))
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [φ, Ψ]) hΨ hbound (Set.right_mem_Icc.mpr zero_le_one)
  have h1 : φ 1 = G xStar - G y - B y (xStar - y) := by simp [φ, p]
  have h2 : Ψ 1 = (1 / 2 : ℝ) * (K : ℝ) * ‖y - xStar‖ ^ 2 := by
    dsimp [Ψ, p]; rw [norm_sub_rev, one_pow, mul_one]
  rwa [h1, h2] at hres

private lemma hbtr_accept_one_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ ι → ℝ} {G : EuclideanSpace ℝ ι → ι → ℝ}
    {H : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {xStar y : EuclideanSpace ℝ ι} {r μ Δ_min Δ : ℝ} {K : NNReal}
    {s d : ι → ℝ} (hr : 0 < r) (hμ : 0 < μ) (hCrit : G xStar = 0)
    (hDiff : ∀ z ∈ Metric.ball xStar r,
      HasGradientAt F (WithLp.toLp 2 (G z)) z ∧
        HasFDerivAt (fun z ↦ WithLp.toLp 2 (G z))
          ((Matrix.toEuclideanLin (H z)).toContinuousLinearMap) z)
    (hLip : LipschitzOnWith K
      (fun z ↦ (Matrix.toEuclideanLin (H z)).toContinuousLinearMap) (Metric.ball xStar r))
    (hCoerc : ∀ z ∈ Metric.ball xStar r, ∀ v : EuclideanSpace ℝ ι,
      μ * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin (H z) v⟫_ℝ)
    (hy : y ∈ Metric.ball xStar (min (min (r / 2) (μ / (3 * ((K : ℝ) + 1)))) ((2 / 3 : ℝ) * Δ_min)))
    (hΔ : Δ_min ≤ Δ) (hs : H y *ᵥ s = -G y)
    (hd_min : IsMinOn (Optimization.trQuadModel (H y) (G y)) (subspaceTrFeasible s (G y) Δ) d) :
    let δ : ℝ := min (min (r / 2) (μ / (3 * ((K : ℝ) + 1)))) ((2 / 3 : ℝ) * Δ_min)
    d = s ∧ y + WithLp.toLp 2 s ∈ Metric.ball xStar δ ∧
      (y ≠ xStar → F (y + WithLp.toLp 2 s) < F y) ∧
      (if F (y + WithLp.toLp 2 d) < F y then y + WithLp.toLp 2 d else y) =
        y + WithLp.toLp 2 s ∧
      ‖y + WithLp.toLp 2 s - xStar‖ ≤ (1 / 2 : ℝ) * ‖y - xStar‖ ∧
      ‖y + WithLp.toLp 2 s - xStar‖ ≤ ((K : ℝ) / (2 * μ)) * ‖y - xStar‖ ^ 2 := by
  let δ : ℝ := min (min (r / 2) (μ / (3 * ((K : ℝ) + 1)))) ((2 / 3 : ℝ) * Δ_min)
  let GLp : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ WithLp.toLp 2 (G z)
  let B : EuclideanSpace ℝ ι → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    fun z ↦ (Matrix.toEuclideanLin (H z)).toContinuousLinearMap
  have hδ_r : δ ≤ r := ((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith)
  have hδ_desc : δ ≤ μ / (3 * ((K : ℝ) + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_tr : δ ≤ (2 / 3 : ℝ) * Δ_min := min_le_right _ _
  have hy_r : y ∈ Metric.ball xStar r := Metric.ball_subset_ball hδ_r hy
  have hy_dist : ‖y - xStar‖ < δ := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hy
  have hgrad_eq : ∀ z ∈ Metric.ball xStar r, ∇ F z = GLp z := fun z hz ↦ (hDiff z hz).1.gradient
  have hfderiv_grad : ∀ z ∈ Metric.ball xStar r, HasFDerivAt (gradient F) (B z) z := fun z hz ↦
    (hDiff z hz).2.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦ hgrad_eq w hw)
  have hSymm : (B y : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).IsSymmetric := by
    rw [← Optimization.gradHessian_eq_of_hasFDerivAt (hfderiv_grad y hy_r)]
    exact Optimization.isSymmetric_gradHessian_of_eventually
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy_r)
        fun w hw ↦ (hDiff w hw).1.differentiableAt)
  have hnorm_inv : ∀ v : EuclideanSpace ℝ ι, μ * ‖v‖ ≤ ‖B y v‖ := fun v ↦ by
    by_cases hv : v = 0; · simp [hv]
    · have h1 := (hCoerc y hy_r v).trans ((le_abs_self _).trans (abs_real_inner_le_norm v _))
      change μ * ‖v‖ ^ 2 ≤ ‖v‖ * ‖B y v‖ at h1
      nlinarith [norm_pos_iff.mpr hv]
  let sLp : EuclideanSpace ℝ ι := WithLp.toLp 2 s
  have hsLp : B y sLp = -GLp y := by ext i; exact congrFun hs i
  have hCritLp : GLp xStar = 0 := by ext i; simp [GLp, hCrit]
  have hquad_step : ‖y + sLp - xStar‖ ≤ ((K : ℝ) / (2 * μ)) * ‖y - xStar‖ ^ 2 := by
    have hBy_eq : B y (y + sLp - xStar) = GLp xStar - GLp y - B y (xStar - y) := by
      rw [show y + sLp - xStar = sLp - (xStar - y) by abel, map_sub, hsLp, hCritLp]; abel
    have hrem := quadratic_newton_remainder_le' (Metric.mem_ball_self hr) hy_r
      (fun z hz ↦ (hDiff z hz).2) hLip
    have h1 : μ * ‖y + sLp - xStar‖ ≤ (1 / 2 : ℝ) * (K : ℝ) * ‖y - xStar‖ ^ 2 :=
      (hnorm_inv _).trans (by rw [hBy_eq]; exact hrem)
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos two_pos hμ)]; linarith
  have hK_le : 3 * ((K : ℝ) + 1) * ‖y - xStar‖ ≤ μ :=
    (le_div_iff₀' (by positivity)).mp (hy_dist.le.trans hδ_desc)
  have hhalf_step : ‖y + sLp - xStar‖ ≤ (1 / 2 : ℝ) * ‖y - xStar‖ := by
    have hfrac : ((K : ℝ) / (2 * μ)) * ‖y - xStar‖ ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos two_pos hμ) two_pos]
      nlinarith [K.coe_nonneg, norm_nonneg (y - xStar)]
    calc ‖y + sLp - xStar‖ ≤ ((K : ℝ) / (2 * μ)) * ‖y - xStar‖ ^ 2 := hquad_step
      _ = (((K : ℝ) / (2 * μ)) * ‖y - xStar‖) * ‖y - xStar‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖y - xStar‖ := mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)
  have hs_three_halves : ‖sLp‖ ≤ (3 / 2 : ℝ) * ‖y - xStar‖ := by
    linarith [show ‖sLp‖ ≤ ‖y + sLp - xStar‖ + ‖y - xStar‖ by
      simpa only [show (y + sLp - xStar) - (y - xStar) = sLp by abel] using
        norm_sub_le (y + sLp - xStar) (y - xStar)]
  have hs_le_Δ : ‖sLp‖ ≤ Δ := by linarith [hy_dist, hδ_tr, hΔ]
  have hys_ball : y + sLp ∈ Metric.ball xStar δ := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith [hy_dist, norm_nonneg (y - xStar)]
  have hds : d = s := by
    by_contra hne
    let dLp : EuclideanSpace ℝ ι := WithLp.toLp 2 d
    have hneLp : dLp ≠ sLp := fun heq ↦ hne (congrArg WithLp.ofLp heq)
    have hdiff_q := Optimization.quadraticModel_diff_eq 0 (GLp y) hSymm 0 dLp sLp
    rw [sub_zero, hsLp, add_neg_cancel, inner_zero_left, zero_add] at hdiff_q
    have hs_mem : s ∈ subspaceTrFeasible s (G y) Δ :=
      mem_subspaceTrFeasible_iff.mpr ⟨hs_le_Δ, Submodule.subset_span (by simp)⟩
    have hmin_le := isMinOn_iff.mp hd_min s hs_mem
    change Optimization.trQuadModel (H y) (G y) d ≤ Optimization.trQuadModel (H y) (G y) s
      at hmin_le
    rw [← quadraticModel_toEuclideanLin_eq', ← quadraticModel_toEuclideanLin_eq'] at hmin_le
    dsimp only [GLp, B, sLp, dLp] at hdiff_q
    rw [LinearMap.coe_toContinuousLinearMap'] at hdiff_q
    linarith [hmin_le, hdiff_q, lt_of_lt_of_le
      (mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hneLp))))
      (hCoerc y hy_r (dLp - sLp))]
  have hstrict_F : y ≠ xStar → F (y + sLp) < F y := fun hy_ne ↦ by
    have hs_ne : sLp ≠ 0 := fun hs0 ↦ hy_ne <| sub_eq_zero.mp <| norm_le_zero_iff.mp <| by
      have h0 := hhalf_step; rw [hs0, add_zero] at h0; linarith [norm_nonneg (y - xStar)]
    have hys_r := Metric.ball_subset_ball hδ_r hys_ball
    have hbdd := Optimization.bddAbove_image_segmentOscillation_of_convex
      (convex_ball xStar r) hy_r hys_r hLip.continuousOn
    have htaylor := Optimization.abs_sub_quadraticModel_le_half_segmentOscillation_of_bddAbove
      (L := F) (A := B) (x := y) (p := sLp) hbdd
      (fun τ hτ ↦ (hDiff _ (by simpa using segment_mem_ball' hy_r hys_r hτ)).1.differentiableAt)
      (fun τ hτ ↦ hfderiv_grad _ (by simpa using segment_mem_ball' hy_r hys_r hτ))
    have hosc_s := Optimization.segmentOscillation_le_of_lipschitzOnWith
      (convex_ball xStar r) hy_r hys_r hLip
    have hGs : ⟪GLp y, sLp⟫_ℝ = -⟪sLp, B y sLp⟫_ℝ := by
      rw [← neg_neg (GLp y), ← hsLp, inner_neg_left, real_inner_comm]
    rw [hgrad_eq y hy_r, Optimization.quadraticModel_add, hGs] at htaylor
    have hrem_F : F (y + sLp) - F y ≤
        -(1 / 2 : ℝ) * ⟪sLp, B y sLp⟫_ℝ + (1 / 2 : ℝ) * (K : ℝ) * ‖sLp‖ ^ 3 := by
      have h2 : (1 / 2 : ℝ) * Optimization.segmentOscillation B y sLp * ‖sLp‖ ^ 2 ≤
          (1 / 2 : ℝ) * ((K : ℝ) * ‖sLp‖) * ‖sLp‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hosc_s (by norm_num)) (sq_nonneg _)
      dsimp only [B, sLp] at hosc_s htaylor h2 ⊢
      linarith [(le_abs_self _).trans htaylor, h2, show (1 / 2 : ℝ) * ((K : ℝ) * ‖sLp‖) *
        ‖sLp‖ ^ 2 = (1 / 2 : ℝ) * (K : ℝ) * ‖sLp‖ ^ 3 by ring]
    have hs_small : (K : ℝ) * ‖sLp‖ ≤ μ / 2 := by nlinarith [K.coe_nonneg, norm_nonneg sLp]
    have hs_sq_pos : 0 < ‖sLp‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs_ne)
    have h3_le : (K : ℝ) * ‖sLp‖ ^ 3 ≤ (μ / 2) * ‖sLp‖ ^ 2 :=
      (show (K : ℝ) * ‖sLp‖ ^ 3 = ((K : ℝ) * ‖sLp‖) * ‖sLp‖ ^ 2 by ring) ▸
        mul_le_mul_of_nonneg_right hs_small hs_sq_pos.le
    have hcoerc_s : μ * ‖sLp‖ ^ 2 ≤ ⟪sLp, B y sLp⟫_ℝ := hCoerc y hy_r sLp
    nlinarith
  have haccept : (if F (y + WithLp.toLp 2 d) < F y then y + WithLp.toLp 2 d else y) = y + sLp := by
    rw [hds]; change (if F (y + sLp) < F y then y + sLp else y) = y + sLp
    by_cases hy_eq : y = xStar
    · have hG0 : GLp y = 0 := by rw [hy_eq, hCritLp]
      have hs0 : sLp = 0 := norm_le_zero_iff.mp <|
        nonpos_of_mul_nonpos_right
          ((hnorm_inv sLp).trans_eq (by rw [hsLp, hG0, neg_zero, norm_zero])) hμ
      simp [hs0]
    · split_ifs with hlt
      · rfl
      · exact absurd (hstrict_F hy_eq) hlt
  exact ⟨hds, hys_ball, hstrict_F, haccept, hhalf_step, hquad_step⟩

/-- Conditional-acceptance local Q-quadratic and Q-superlinear convergence for Algorithm 1
(`\label{alg:TR}`) and Algorithm 3 (`\label{alg:TRREG}`) energy-descent iterations
`x (k + 1) = if F (x k + WithLp.toLp 2 d) < F (x k) then x k + WithLp.toLp 2 d else x k`. -/
theorem hbtr_conditional_accept_local_qQuadratic_and_qSuperlinear
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : EuclideanSpace ℝ ι → ℝ} {G : EuclideanSpace ℝ ι → ι → ℝ}
    {H : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {xStar : EuclideanSpace ℝ ι} {r μ Δ_min : ℝ} {K : NNReal}
    (hr : 0 < r) (hμ : 0 < μ) (hΔ_min : 0 < Δ_min) (hCrit : G xStar = 0)
    (hDiff : ∀ y ∈ Metric.ball xStar r,
      HasGradientAt F (WithLp.toLp 2 (G y)) y ∧
        HasFDerivAt (fun z ↦ WithLp.toLp 2 (G z))
          ((Matrix.toEuclideanLin (H y)).toContinuousLinearMap) y)
    (hLip : LipschitzOnWith K
      (fun z ↦ (Matrix.toEuclideanLin (H z)).toContinuousLinearMap) (Metric.ball xStar r))
    (hCoerc : ∀ y ∈ Metric.ball xStar r, ∀ v : EuclideanSpace ℝ ι,
      μ * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin (H y) v⟫_ℝ) :
    ∃ δ > 0, δ ≤ r ∧
      (∀ y ∈ Metric.ball xStar δ, ∃! s : ι → ℝ, H y *ᵥ s = -G y) ∧
      ∀ (x : ℕ → EuclideanSpace ℝ ι) (s : ℕ → ι → ℝ) (Δ : ℕ → ℝ),
        x 0 ∈ Metric.ball xStar δ → (∀ k : ℕ, Δ_min ≤ Δ k) →
        (∀ k : ℕ, H (x k) *ᵥ s k = -G (x k)) →
        (∀ k : ℕ, ∃ d : ι → ℝ,
          d ∈ subspaceTrFeasible (s k) (G (x k)) (Δ k) ∧
          IsMinOn (Optimization.trQuadModel (H (x k)) (G (x k)))
            (subspaceTrFeasible (s k) (G (x k)) (Δ k)) d ∧
          x (k + 1) =
            if F (x k + WithLp.toLp 2 d) < F (x k) then x k + WithLp.toLp 2 d else x k) →
        (∀ k : ℕ, x (k + 1) = x k + WithLp.toLp 2 (s k)) ∧
        (∀ k : ℕ, x k ∈ Metric.ball xStar δ) ∧
        (∀ k : ℕ, x k ≠ xStar → F (x (k + 1)) < F (x k)) ∧
        (∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ ((K : ℝ) / (2 * μ)) * ‖x k - xStar‖ ^ 2) ∧
        Optimization.ConvergesQSuperlinearlyTo x xStar := by
  let δ : ℝ := min (min (r / 2) (μ / (3 * ((K : ℝ) + 1)))) ((2 / 3 : ℝ) * Δ_min)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hr) (div_pos hμ (by positivity))) (by positivity)
  have hδ_r : δ ≤ r := ((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith)
  have huniq : ∀ y ∈ Metric.ball xStar δ, ∃! s : ι → ℝ, H y *ᵥ s = -G y := by
    intro y hy
    have hBy_pos : ∀ v : EuclideanSpace ℝ ι, μ * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin (H y) v⟫_ℝ :=
      hCoerc y (Metric.ball_subset_ball hδ_r hy)
    have hbound : ∀ v : EuclideanSpace ℝ ι, μ * ‖v‖ ≤ ‖Matrix.toEuclideanLin (H y) v‖ := fun v ↦ by
      by_cases hv : v = 0; · simp [hv]
      · have h1 := (hBy_pos v).trans ((le_abs_self _).trans (abs_real_inner_le_norm v _))
        nlinarith [norm_pos_iff.mpr hv]
    have hinj : Function.Injective (Matrix.toEuclideanLin (H y)) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
      exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right
        ((hbound v).trans_eq (by rw [hv, norm_zero])) hμ)
    have hbij : Function.Bijective (Matrix.toEuclideanLin (H y)) :=
      ⟨hinj, LinearMap.surjective_of_injective hinj⟩
    obtain ⟨sLp, hsLp⟩ := hbij.2 (-WithLp.toLp 2 (G y))
    refine ⟨sLp.ofLp, ?_, fun s' hs' ↦ ?_⟩
    · ext i; exact congrFun (congrArg WithLp.ofLp hsLp) i
    · have hs'Lp : Matrix.toEuclideanLin (H y) (WithLp.toLp 2 s') = -WithLp.toLp 2 (G y) := by
        ext i; exact congrFun hs' i
      exact congrArg WithLp.ofLp (hbij.1 (hs'Lp.trans hsLp.symm))
  refine ⟨δ, hδ_pos, hδ_r, huniq, fun x s Δ hx0 hΔ hs hd_step ↦ ?_⟩
  have hball_step : ∀ k : ℕ, x k ∈ Metric.ball xStar δ ∧
      x (k + 1) = x k + WithLp.toLp 2 (s k) ∧
      (x k ≠ xStar → F (x (k + 1)) < F (x k)) ∧
      ‖x (k + 1) - xStar‖ ≤ (1 / 2 : ℝ) * ‖x k - xStar‖ ∧
      ‖x (k + 1) - xStar‖ ≤ ((K : ℝ) / (2 * μ)) * ‖x k - xStar‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      obtain ⟨d, -, hd_min, hxeq⟩ := hd_step 0
      obtain ⟨-, hnext_ball, hF, hacc, hhalf, hquad⟩ :=
        hbtr_accept_one_step hr hμ hCrit hDiff hLip hCoerc hx0 (hΔ 0) (hs 0) hd_min
      have h1 : x 1 = x 0 + WithLp.toLp 2 (s 0) := hxeq.trans hacc
      exact ⟨hx0, h1, fun hne ↦ h1 ▸ hF hne, h1 ▸ hhalf, h1 ▸ hquad⟩
    | succ k ih =>
      have hk : x (k + 1) ∈ Metric.ball xStar δ := by
        have hstep_b := (hbtr_accept_one_step hr hμ hCrit hDiff hLip hCoerc ih.1 (hΔ k)
          (hs k) (hd_step k).choose_spec.2.1).2.1
        rwa [ih.2.1]
      obtain ⟨d, -, hd_min, hxeq⟩ := hd_step (k + 1)
      obtain ⟨-, -, hF, hacc, hhalf, hquad⟩ :=
        hbtr_accept_one_step hr hμ hCrit hDiff hLip hCoerc hk (hΔ (k + 1)) (hs (k + 1))
          hd_min
      have hsucc : x (k + 2) = x (k + 1) + WithLp.toLp 2 (s (k + 1)) := hxeq.trans hacc
      exact ⟨hk, hsucc, fun hne ↦ hsucc ▸ hF hne, hsucc ▸ hhalf, hsucc ▸ hquad⟩
  have hlin : Optimization.ConvergesQLinearlyTo x xStar (1 / 2) :=
    ⟨by norm_num, by norm_num, Filter.Eventually.of_forall fun k ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact (hball_step k).2.2.2.1⟩
  exact ⟨fun k ↦ (hball_step k).2.1, fun k ↦ (hball_step k).1, fun k ↦ (hball_step k).2.2.1,
    fun k ↦ (hball_step k).2.2.2.2,
    Optimization.convergesQSuperlinearlyTo_of_eventually_le_mul_sq hlin.tendsto
      (Filter.Eventually.of_forall fun k ↦ by
        rw [dist_eq_norm, dist_eq_norm]; exact (hball_step k).2.2.2.2)⟩

end HBTRAlgorithm

end Papers.arxiv_2311_18474
