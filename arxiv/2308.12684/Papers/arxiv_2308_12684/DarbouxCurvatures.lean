module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Raffaelli, "Total torsion of
   three-dimensional lines of curvature", arXiv:2308.12684, https://arxiv.org/abs/2308.12684,
   DOI: https://doi.org/10.1007/s10711-023-00833-8. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12684.ParallelTransport

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric

/-!
# Darboux Curvatures and Curvature Vectors Along Curves

This module formalizes Section 3 of Matteo Raffaelli,
*Total torsion of three-dimensional lines of curvature* (`arXiv:2308.12684`), extending the
classical Darboux curvature invariants of curves on surfaces in $\mathbb{R}^3$ to unit-speed
curves equipped with a unit normal vector field in an $m$-dimensional Riemannian manifold $M$:

1. **Horizontal distribution $\mathcal{H}(N) = (\gamma' \oplus N)^\perp$**: `IsUnitSpeedCurve`,
   `IsUnitNormalAlong`, `horDistribution`, and its rank $m - 2$.
2. **Darboux curvature vectors and structure equations**: `geodesicCurvatureVec` ($K_g$),
   `normalCurvatureVec` ($K_n$), `geodesicTorsionVec` ($T_g$), their expansions in a smooth
   orthonormal frame $(H_1, \dots, H_{m-2})$ of $\mathcal{H}(N)$, and the moving-frame structure
   equations for $(E, H_1, \dots, H_{m-2}, N)$.
3. **Curvature functions, defining fields, and Frenet curves**: `normalCurvature` ($\kappa_n$),
   `IsCurvatureDefiningWith` / `geodesicCurvature` ($\kappa_g$),
   `IsTorsionDefiningWith` / `geodesicTorsion` ($\tau_g$), `ambientCurvature` ($\kappa$),
   `IsFrenetCurve`, `frenetPrincipalNormal` ($P$), `torsionVec`, `frenetCurveTorsion` ($\tau$),
   and Remark 3.1 ($\kappa_n(P) = \kappa$ and $K_g(P) = 0$).
4. **Oriented hypersurfaces, shape operator, lines of curvature, and higher-order geodesic
   torsion**: `ImmersedHypersurfaceAlong`, `OrientedHypersurface`, `shapeOpCurveVelocity`,
   `IsLineOfCurvature`, Lemma 3.2 (a curve on an oriented hypersurface is a line of curvature iff
   $T_g(N_S) = 0$), and Remark 3.3 (second geodesic torsion $T_{g,2}$ and $\tau_{g,2}$).

## Main declarations

* `IsUnitSpeedCurve`, `IsUnitNormalAlong`, `horDistribution`: unit-speed curves, unit normal
  fields along curves, and the rank-$(m-2)$ horizontal distribution $(\gamma' \oplus N)^\perp$.
* `geodesicCurvatureVec`, `normalCurvatureVec`, `geodesicTorsionVec`: the first geodesic
  curvature, normal curvature, and first geodesic torsion vectors with respect to $N$.
* `normalCurvature`, `IsCurvatureDefiningWith`, `geodesicCurvature`, `IsTorsionDefiningWith`,
  `geodesicTorsion`: the scalar Darboux curvature functions.
* `ambientCurvature`, `HasNonvanishingCurvature`, `IsFrenetCurveWith`, `IsFrenetCurve`,
  `frenetPrincipalNormal`, `torsionVec`, `frenetCurveTorsion`: Frenet curves in $M$, principal
  normal, torsion vector, and first torsion.
* `ImmersedHypersurfaceAlong`, `OrientedHypersurface`, `shapeOpCurveVelocity`,
  `IsLineOfCurvature`, `isLineOfCurvature_iff_geodesicTorsionVec_eq_zero`: oriented hypersurfaces,
  shape operator along a curve, and Lemma 3.2.

## Source correspondence

* `\label{DarbouxCurvatures}` (`arXiv:2308.12684`, Section 3): `horDistribution`,
  `geodesicCurvatureVec`, `normalCurvatureVec`, `geodesicTorsionVec`,
  `geodesicCurvatureVec_eq_sum`, `geodesicTorsionVec_eq_sum`, `alongCurve_curveVelocity_eq_sum`,
  `alongCurve_frame_eq`, `alongCurve_unitNormal_eq_sum`, `normalCurvature`,
  `IsCurvatureDefiningWith`, `geodesicCurvature`, `IsTorsionDefiningWith`, `geodesicTorsion`,
  `ambientCurvature`, `IsFrenetCurve`, `frenetPrincipalNormal`, `torsionVec`,
  `frenetCurveTorsion`, `normalCurvature_frenetPrincipalNormal_eq`,
  `geodesicCurvatureVec_frenetPrincipalNormal_eq_zero`,
  `isLineOfCurvature_iff_geodesicTorsionVec_eq_zero`, `secondHorDistribution`,
  `secondGeodesicTorsionVec`, `secondGeodesicTorsion`.
-/

public section

open Bundle CovariantDerivative Filter Function Metric Module Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2308_12684

section DarbouxSection

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-! ### 1. Unit-speed curves, unit normals, and the horizontal distribution $\mathcal{H}(N)$ -/

section UnitSpeedAndNormal

variable (I) in
/-- A smooth curve `γ : ℝ → M` parametrized by arc length (`‖γ'(t)‖ = 1` for all `t`). -/
def IsUnitSpeedCurve (γ : ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ ∀ t : ℝ, ‖curveVelocity I γ t‖ = 1

theorem isUnitSpeedCurve_def (γ : ℝ → M) :
    IsUnitSpeedCurve I γ ↔ ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ ∀ t : ℝ, ‖curveVelocity I γ t‖ = 1 :=
  Iff.rfl

theorem IsUnitSpeedCurve.contMDiff {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
  hγ.1

theorem IsUnitSpeedCurve.norm_curveVelocity {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ) (t : ℝ) :
    ‖curveVelocity I γ t‖ = 1 :=
  hγ.2 t

section SmoothNormalDefs

variable [IsManifold I ∞ M]

variable (I) in
/-- A smooth unit vector field `N` along `γ` orthogonal to the velocity `γ'`. -/
def IsUnitNormalAlong (γ : ℝ → M) (N : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  IsSmoothSectionAlong I γ N ∧ (∀ t : ℝ, ‖N t‖ = 1) ∧
    ∀ t : ℝ, ⟪N t, curveVelocity I γ t⟫_ℝ = 0

theorem isUnitNormalAlong_def (γ : ℝ → M) (N : ∀ t : ℝ, TangentSpace I (γ t)) :
    IsUnitNormalAlong I γ N ↔
      IsSmoothSectionAlong I γ N ∧ (∀ t : ℝ, ‖N t‖ = 1) ∧
        ∀ t : ℝ, ⟪N t, curveVelocity I γ t⟫_ℝ = 0 :=
  Iff.rfl

theorem IsUnitNormalAlong.smooth {γ : ℝ → M} {N : ∀ t : ℝ, TangentSpace I (γ t)}
    (hN : IsUnitNormalAlong I γ N) : IsSmoothSectionAlong I γ N :=
  hN.1

theorem IsUnitNormalAlong.norm_eq_one {γ : ℝ → M} {N : ∀ t : ℝ, TangentSpace I (γ t)}
    (hN : IsUnitNormalAlong I γ N) (t : ℝ) : ‖N t‖ = 1 :=
  hN.2.1 t

theorem IsUnitNormalAlong.inner_curveVelocity {γ : ℝ → M} {N : ∀ t : ℝ, TangentSpace I (γ t)}
    (hN : IsUnitNormalAlong I γ N) (t : ℝ) : ⟪N t, curveVelocity I γ t⟫_ℝ = 0 :=
  hN.2.2 t

theorem IsUnitNormalAlong.neg {γ : ℝ → M} {N : ∀ t : ℝ, TangentSpace I (γ t)}
    (hN : IsUnitNormalAlong I γ N) : IsUnitNormalAlong I γ (fun t ↦ -N t) :=
  ⟨hN.smooth.neg, fun t ↦ by rw [norm_neg, hN.norm_eq_one t],
    fun t ↦ by rw [inner_neg_left, hN.inner_curveVelocity t, neg_zero]⟩

end SmoothNormalDefs

section RiemannianDarboux

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Along a unit-speed curve `γ`, the covariant acceleration `D_t γ'` is orthogonal to `γ'`. -/
theorem IsUnitSpeedCurve.inner_alongCurve_curveVelocity {γ : ℝ → M}
    (hγ : IsUnitSpeedCurve I γ) (t : ℝ) :
    ⟪alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t, curveVelocity I γ t⟫_ℝ = 0 := by
  have hvel_s : IsSmoothSectionAlong I γ (curveVelocity I γ) :=
    isSmoothSectionAlong_curveVelocity hγ.contMDiff
  have h1 : (fun s ↦ ⟪curveVelocity I γ s, curveVelocity I γ s⟫_ℝ) = fun _ ↦ 1 :=
    funext fun s ↦ by rw [real_inner_self_eq_norm_sq, hγ.norm_curveVelocity s, one_pow]
  have hd := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).hasDerivAt_inner_alongCurve
    (hγ.contMDiff.mdifferentiable (by simp) t)
    (hvel_s.differentiableAt_sectionCoord t) (hvel_s.differentiableAt_sectionCoord t)
  have hconst : HasDerivAt (fun s ↦ ⟪curveVelocity I γ s, curveVelocity I γ s⟫_ℝ) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall (congrFun h1))
  have hsum := hd.unique hconst
  rw [← real_inner_comm (curveVelocity I γ t)
    (alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t)] at hsum
  linarith

/-- Along any curve `γ`, the covariant derivative `D_t N` of a smooth unit normal field is
orthogonal to `N`. -/
theorem IsUnitNormalAlong.inner_alongCurve_self {γ : ℝ → M} {N : ∀ t : ℝ, TangentSpace I (γ t)}
    (hN : IsUnitNormalAlong I γ N) (t : ℝ) :
    ⟪alongCurve (leviCivitaConnection I M) γ N t, N t⟫_ℝ = 0 := by
  have h1 : (fun s ↦ ⟪N s, N s⟫_ℝ) = fun _ ↦ 1 :=
    funext fun s ↦ by rw [real_inner_self_eq_norm_sq, hN.norm_eq_one s, one_pow]
  have hd := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).hasDerivAt_inner_alongCurve
    (hN.smooth.contMDiff_base.mdifferentiable (by simp) t)
    (hN.smooth.differentiableAt_sectionCoord t) (hN.smooth.differentiableAt_sectionCoord t)
  have hconst : HasDerivAt (fun s ↦ ⟪N s, N s⟫_ℝ) 0 t :=
    (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall (congrFun h1))
  have hsum := hd.unique hconst
  rw [← real_inner_comm (N t) (alongCurve (leviCivitaConnection I M) γ N t)] at hsum
  linarith

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem isSmoothSectionAlong_velocityNormalPair {γ : ℝ → M}
    (hγ : IsUnitSpeedCurve I γ) {N : ∀ t : ℝ, TangentSpace I (γ t)}
    (hN : IsUnitNormalAlong I γ N) (i : Fin 2) :
    IsSmoothSectionAlong I γ ((![curveVelocity I γ, N] : Fin 2 → _) i) := by
  fin_cases i
  · exact isSmoothSectionAlong_curveVelocity hγ.contMDiff
  · exact hN.smooth

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem orthonormal_velocityNormalPair {γ : ℝ → M}
    (hγ : IsUnitSpeedCurve I γ) {N : ∀ t : ℝ, TangentSpace I (γ t)}
    (hN : IsUnitNormalAlong I γ N) (t : ℝ) :
    Orthonormal ℝ (fun i : Fin 2 ↦ (![curveVelocity I γ, N] : Fin 2 → _) i t) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · simp [hγ.norm_curveVelocity t]
  · simp [real_inner_comm, hN.inner_curveVelocity t]
  · simp [hN.inner_curveVelocity t]
  · simp [hN.norm_eq_one t]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
variable (I) in
/-- The horizontal distribution $\mathcal{H}(N) = (\gamma' \oplus N)^\perp$ of rank $m - 2$ along
$\gamma$ with respect to a unit normal field $N$. -/
def horDistribution (γ : ℝ → M) (N : ∀ t : ℝ, TangentSpace I (γ t)) :
    ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)) :=
  orthoComplSpan ![curveVelocity I γ, N]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem horDistribution_def (γ : ℝ → M) (N : ∀ t : ℝ, TangentSpace I (γ t)) :
    horDistribution I γ N = orthoComplSpan ![curveVelocity I γ, N] := by
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem mem_horDistribution_iff {γ : ℝ → M} {N : ∀ t : ℝ, TangentSpace I (γ t)}
    {t : ℝ} {v : TangentSpace I (γ t)} :
    v ∈ horDistribution I γ N t ↔
      ⟪curveVelocity I γ t, v⟫_ℝ = 0 ∧ ⟪N t, v⟫_ℝ = 0 := by
  rw [horDistribution_def, mem_orthoComplSpan_iff]
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · exact h0
    · exact h1

/-- $\mathcal{H}(N) = (\gamma' \oplus N)^\perp$ is a smooth rank-$(m - 2)$ distribution along
`γ`. -/
theorem isDistributionAlong_horDistribution {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N) :
    IsDistributionAlong I γ (Module.finrank ℝ E - 2) (horDistribution I γ N) :=
  isDistributionAlong_orthoComplSpan hγ.contMDiff
    (isSmoothSectionAlong_velocityNormalPair hγ hN)
    (orthonormal_velocityNormalPair hγ hN)

theorem finrank_horDistribution {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N) (t : ℝ) :
    Module.finrank ℝ (horDistribution I γ N t) = Module.finrank ℝ E - 2 :=
  (isDistributionAlong_horDistribution hγ hN).finrank_eq t

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Explicit orthogonal projection onto $\mathcal{H}(N)$:
$\pi_{\mathcal{H}} X = X - \langle X, \gamma'\rangle \gamma' - \langle X, N\rangle N$. -/
theorem tangentialProj_horDistribution {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    (X : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    tangentialProj (horDistribution I γ N) X t =
      X t - ⟪X t, curveVelocity I γ t⟫_ℝ • curveVelocity I γ t -
        ⟪X t, N t⟫_ℝ • N t := by
  rw [horDistribution_def, tangentialProj_orthoComplSpan (orthonormal_velocityNormalPair hγ hN),
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  abel

/-! ### 2. Darboux curvature vectors and functions (Section 3) -/

variable (I) in
/-- The *(first) geodesic curvature vector* $K_g = \pi_{\mathcal{H}} D_t E$ of $\gamma$ with
respect to $N$. -/
def geodesicCurvatureVec (γ : ℝ → M) (N : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    TangentSpace I (γ t) :=
  tangentialProj (horDistribution I γ N)
    (alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ)) t

theorem geodesicCurvatureVec_def (γ : ℝ → M) (N : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    geodesicCurvatureVec I γ N t =
      tangentialProj (horDistribution I γ N)
        (alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ)) t := by
  rfl

variable (I) in
/-- The *normal curvature vector* $K_n = \pi_{\mathcal{N}} D_t E$ of $\gamma$ with respect to $N$,
where $\mathcal{N} = \mathrm{span}(N)$. -/
def normalCurvatureVec (γ : ℝ → M) (N : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    TangentSpace I (γ t) :=
  tangentialProj (orthoSpan ![N])
    (alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ)) t

theorem normalCurvatureVec_def (γ : ℝ → M) (N : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    normalCurvatureVec I γ N t =
      tangentialProj (orthoSpan ![N])
        (alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ)) t := by
  rfl

variable (I) in
/-- The *(first) geodesic torsion vector* $T_g = -\pi_{\mathcal{H}} D_t N$ of $\gamma$ with
respect to $N$. -/
def geodesicTorsionVec (γ : ℝ → M) (N : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    TangentSpace I (γ t) :=
  -tangentialProj (horDistribution I γ N)
    (alongCurve (leviCivitaConnection I M) γ N) t

theorem geodesicTorsionVec_def (γ : ℝ → M) (N : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    geodesicTorsionVec I γ N t =
      -tangentialProj (horDistribution I γ N)
        (alongCurve (leviCivitaConnection I M) γ N) t := by
  rfl

variable (I) in
/-- The *normal curvature* $\kappa_n = \langle D_t E, N \rangle$ of $\gamma$ with respect to
$N$. -/
def normalCurvature (γ : ℝ → M) (N : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) : ℝ :=
  ⟪alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t, N t⟫_ℝ

theorem normalCurvature_def (γ : ℝ → M) (N : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    normalCurvature I γ N t =
      ⟪alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t, N t⟫_ℝ := by
  rfl

theorem geodesicCurvatureVec_mem {γ : ℝ → M} (N : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    geodesicCurvatureVec I γ N t ∈ horDistribution I γ N t :=
  tangentialProj_mem _ _ t

theorem geodesicTorsionVec_mem {γ : ℝ → M} (N : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    geodesicTorsionVec I γ N t ∈ horDistribution I γ N t :=
  (horDistribution I γ N t).neg_mem (tangentialProj_mem _ _ t)

/-- $K_n = \kappa_n N$ when $\|N(t)\| = 1$. -/
theorem normalCurvatureVec_eq_smul {γ : ℝ → M} {N : ∀ t : ℝ, TangentSpace I (γ t)}
    (hN : IsUnitNormalAlong I γ N) (t : ℝ) :
    normalCurvatureVec I γ N t = normalCurvature I γ N t • N t := by
  have h1 : ∀ s, Orthonormal ℝ (fun i : Fin 1 ↦ (![N] : Fin 1 → _) i s) := fun s ↦ by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i; fin_cases j
    simp [hN.norm_eq_one s]
  rw [normalCurvatureVec_def, tangentialProj_orthoSpan h1]
  simp [normalCurvature_def]

/-- $D_t E = K_g + \kappa_n N$ along a unit-speed curve. -/
theorem alongCurve_curveVelocity_eq_add {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N) (t : ℝ) :
    alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t =
      geodesicCurvatureVec I γ N t + normalCurvature I γ N t • N t := by
  rw [geodesicCurvatureVec_def, tangentialProj_horDistribution hγ hN,
    hγ.inner_alongCurve_curveVelocity t, zero_smul, sub_zero, normalCurvature_def]
  abel

/-- $\langle D_t N, E\rangle = -\kappa_n$ along a unit-speed curve with unit normal $N$. -/
theorem inner_alongCurve_unitNormal_curveVelocity {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N) (t : ℝ) :
    ⟪alongCurve (leviCivitaConnection I M) γ N t, curveVelocity I γ t⟫_ℝ =
      -normalCurvature I γ N t := by
  have h0 : (fun s ↦ ⟪N s, curveVelocity I γ s⟫_ℝ) = fun _ ↦ 0 :=
    funext hN.inner_curveVelocity
  have hd := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).hasDerivAt_inner_alongCurve
    (hγ.contMDiff.mdifferentiable (by simp) t)
    (hN.smooth.differentiableAt_sectionCoord t)
    ((isSmoothSectionAlong_curveVelocity hγ.contMDiff).differentiableAt_sectionCoord t)
  have hconst : HasDerivAt (fun s ↦ ⟪N s, curveVelocity I γ s⟫_ℝ) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall (congrFun h0))
  have hsum := hd.unique hconst
  rw [real_inner_comm (alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t) (N t)] at hsum
  rw [normalCurvature_def]
  linarith

/-- $D_t N = -\kappa_n E - T_g$ along a unit-speed curve with unit normal $N$. -/
theorem alongCurve_unitNormal_eq_sub {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N) (t : ℝ) :
    alongCurve (leviCivitaConnection I M) γ N t =
      -(normalCurvature I γ N t • curveVelocity I γ t) - geodesicTorsionVec I γ N t := by
  rw [geodesicTorsionVec_def, tangentialProj_horDistribution hγ hN,
    inner_alongCurve_unitNormal_curveVelocity hγ hN t, hN.inner_alongCurve_self t,
    zero_smul, sub_zero, neg_smul, sub_neg_eq_add]
  abel

/-- Orthonormal basis of $\mathcal{H}(N)_t$ from a pointwise orthonormal frame of
$\mathcal{H}(N)$. -/
private noncomputable def horFrameBasis {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    {H_fr : Fin (Module.finrank ℝ E - 2) → ∀ t : ℝ, TangentSpace I (γ t)}
    (hHo : ∀ t, Orthonormal ℝ (fun j ↦ H_fr j t))
    (hHH : ∀ t j, H_fr j t ∈ horDistribution I γ N t) (t : ℝ) :
    OrthonormalBasis (Fin (Module.finrank ℝ E - 2)) ℝ (horDistribution I γ N t) := by
  let v : Fin (Module.finrank ℝ E - 2) → horDistribution I γ N t :=
    fun j ↦ ⟨H_fr j t, hHH t j⟩
  have hv_on : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp (hHo t) i j
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) :=
    (hv_on.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, finrank_horDistribution hγ hN t])).ge
  exact OrthonormalBasis.mk hv_on hspan

private theorem horFrameBasis_apply {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    {H_fr : Fin (Module.finrank ℝ E - 2) → ∀ t : ℝ, TangentSpace I (γ t)}
    (hHo : ∀ t, Orthonormal ℝ (fun j ↦ H_fr j t))
    (hHH : ∀ t j, H_fr j t ∈ horDistribution I γ N t) (t : ℝ)
    (j : Fin (Module.finrank ℝ E - 2)) :
    (horFrameBasis hγ hN hHo hHH t j : TangentSpace I (γ t)) = H_fr j t := by
  simp [horFrameBasis, OrthonormalBasis.coe_mk]

/-- Coordinate expansion of $K_g$, $T_g$, $D_t E$, and $D_t N$ in an orthonormal frame
$(H_1, \dots, H_{m-2})$ of $\mathcal{H}(N)$ (Section 3, lines 221–233). -/
theorem geodesicCurvatureVec_eq_sum {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    {H_fr : Fin (Module.finrank ℝ E - 2) → ∀ t : ℝ, TangentSpace I (γ t)}
    (hHo : ∀ t, Orthonormal ℝ (fun j ↦ H_fr j t))
    (hHH : ∀ t j, H_fr j t ∈ horDistribution I γ N t) (t : ℝ) :
    geodesicCurvatureVec I γ N t =
      ∑ j, ⟪alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t, H_fr j t⟫_ℝ •
        H_fr j t := by
  let b := horFrameBasis hγ hN hHo hHH t
  have hr := congrArg (horDistribution I γ N t).subtype
    (b.sum_repr' ⟨geodesicCurvatureVec I γ N t, geodesicCurvatureVec_mem N t⟩)
  rw [map_sum] at hr
  have hb_coe (j : Fin (Module.finrank ℝ E - 2)) : (b j : TangentSpace I (γ t)) = H_fr j t :=
    horFrameBasis_apply hγ hN hHo hHH t j
  have hproj (j : Fin (Module.finrank ℝ E - 2)) :
      ⟪b j, (⟨geodesicCurvatureVec I γ N t, geodesicCurvatureVec_mem N t⟩ :
        horDistribution I γ N t)⟫_ℝ =
        ⟪alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t, H_fr j t⟫_ℝ := by
    rw [Submodule.coe_inner, hb_coe j, real_inner_comm]
    dsimp only
    rw [geodesicCurvatureVec_def, inner_tangentialProj_eq_self_of_mem (hHH t j)]
  change (horDistribution I γ N t).subtype
      ⟨geodesicCurvatureVec I γ N t, geodesicCurvatureVec_mem N t⟩ = _
  rw [← hr]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, hproj j]
  exact congrArg (_ • ·) (hb_coe j)

theorem geodesicTorsionVec_eq_sum {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    {H_fr : Fin (Module.finrank ℝ E - 2) → ∀ t : ℝ, TangentSpace I (γ t)}
    (hHo : ∀ t, Orthonormal ℝ (fun j ↦ H_fr j t))
    (hHH : ∀ t j, H_fr j t ∈ horDistribution I γ N t) (t : ℝ) :
    geodesicTorsionVec I γ N t =
      ∑ j, ⟪geodesicTorsionVec I γ N t, H_fr j t⟫_ℝ • H_fr j t := by
  let b := horFrameBasis hγ hN hHo hHH t
  have hr := congrArg (horDistribution I γ N t).subtype
    (b.sum_repr' ⟨geodesicTorsionVec I γ N t, geodesicTorsionVec_mem N t⟩)
  rw [map_sum] at hr
  have hb_coe (j : Fin (Module.finrank ℝ E - 2)) : (b j : TangentSpace I (γ t)) = H_fr j t :=
    horFrameBasis_apply hγ hN hHo hHH t j
  change (horDistribution I γ N t).subtype
      ⟨geodesicTorsionVec I γ N t, geodesicTorsionVec_mem N t⟩ = _
  rw [← hr]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Submodule.coe_inner, hb_coe j, real_inner_comm]
  exact congrArg (_ • ·) (hb_coe j)

theorem alongCurve_curveVelocity_eq_sum {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    {H_fr : Fin (Module.finrank ℝ E - 2) → ∀ t : ℝ, TangentSpace I (γ t)}
    (hHo : ∀ t, Orthonormal ℝ (fun j ↦ H_fr j t))
    (hHH : ∀ t j, H_fr j t ∈ horDistribution I γ N t) (t : ℝ) :
    alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t =
      (∑ j, ⟪alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t, H_fr j t⟫_ℝ •
        H_fr j t) + normalCurvature I γ N t • N t := by
  calc alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t
      = geodesicCurvatureVec I γ N t + normalCurvature I γ N t • N t :=
        alongCurve_curveVelocity_eq_add hγ hN t
    _ = (∑ j, ⟪alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t, H_fr j t⟫_ℝ •
          H_fr j t) + normalCurvature I γ N t • N t := by
        rw [geodesicCurvatureVec_eq_sum hγ hN hHo hHH t]

theorem alongCurve_unitNormal_eq_sum {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    {H_fr : Fin (Module.finrank ℝ E - 2) → ∀ t : ℝ, TangentSpace I (γ t)}
    (hHo : ∀ t, Orthonormal ℝ (fun j ↦ H_fr j t))
    (hHH : ∀ t j, H_fr j t ∈ horDistribution I γ N t) (t : ℝ) :
    alongCurve (leviCivitaConnection I M) γ N t =
      -(normalCurvature I γ N t • curveVelocity I γ t) -
        ∑ j, ⟪geodesicTorsionVec I γ N t, H_fr j t⟫_ℝ • H_fr j t := by
  calc alongCurve (leviCivitaConnection I M) γ N t
      = -(normalCurvature I γ N t • curveVelocity I γ t) - geodesicTorsionVec I γ N t :=
        alongCurve_unitNormal_eq_sub hγ hN t
    _ = -(normalCurvature I γ N t • curveVelocity I γ t) -
          ∑ j, ⟪geodesicTorsionVec I γ N t, H_fr j t⟫_ℝ • H_fr j t :=
        congrArg _ (geodesicTorsionVec_eq_sum hγ hN hHo hHH t)

/-- Frame derivative structure equation
$D_t H_j = -\kappa_g^j E + \tau_g^j N + \pi_{\mathcal{H}} D_t H_j$ (Section 3, line 231). -/
theorem alongCurve_frame_eq {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    {H_fr : Fin (Module.finrank ℝ E - 2) → ∀ t : ℝ, TangentSpace I (γ t)}
    (hHs : ∀ j, IsSmoothSectionAlong I γ (H_fr j))
    (hHH : ∀ t j, H_fr j t ∈ horDistribution I γ N t)
    (j : Fin (Module.finrank ℝ E - 2)) (t : ℝ) :
    alongCurve (leviCivitaConnection I M) γ (H_fr j) t =
      -(⟪alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t, H_fr j t⟫_ℝ •
        curveVelocity I γ t) +
        ⟪geodesicTorsionVec I γ N t, H_fr j t⟫_ℝ • N t +
        tangentialProj (horDistribution I γ N)
          (alongCurve (leviCivitaConnection I M) γ (H_fr j)) t := by
  have hγd := hγ.contMDiff.mdifferentiable (by simp) t
  have hE : ⟪alongCurve (leviCivitaConnection I M) γ (H_fr j) t, curveVelocity I γ t⟫_ℝ =
      -⟪alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t, H_fr j t⟫_ℝ := by
    have h0 : (fun s ↦ ⟪H_fr j s, curveVelocity I γ s⟫_ℝ) = fun _ ↦ 0 := funext fun s ↦ by
      rw [real_inner_comm]
      exact ((mem_horDistribution_iff).mp (hHH s j)).1
    have hd := (isMetricCompatible_leviCivitaConnection (I := I)
      (M := M)).hasDerivAt_inner_alongCurve hγd
        ((hHs j).differentiableAt_sectionCoord t)
        ((isSmoothSectionAlong_curveVelocity hγ.contMDiff).differentiableAt_sectionCoord t)
    have hconst : HasDerivAt (fun s ↦ ⟪H_fr j s, curveVelocity I γ s⟫_ℝ) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall (congrFun h0))
    have hsum := hd.unique hconst
    rw [← real_inner_comm (H_fr j t)
      (alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t)] at hsum
    linarith
  have hN_in : ⟪alongCurve (leviCivitaConnection I M) γ (H_fr j) t, N t⟫_ℝ =
      ⟪geodesicTorsionVec I γ N t, H_fr j t⟫_ℝ := by
    have h0 : (fun s ↦ ⟪H_fr j s, N s⟫_ℝ) = fun _ ↦ 0 := funext fun s ↦ by
      rw [real_inner_comm]
      exact ((mem_horDistribution_iff).mp (hHH s j)).2
    have hd := (isMetricCompatible_leviCivitaConnection (I := I)
      (M := M)).hasDerivAt_inner_alongCurve hγd
        ((hHs j).differentiableAt_sectionCoord t) (hN.smooth.differentiableAt_sectionCoord t)
    have hconst : HasDerivAt (fun s ↦ ⟪H_fr j s, N s⟫_ℝ) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall (congrFun h0))
    have hsum := hd.unique hconst
    rw [← real_inner_comm (H_fr j t) (alongCurve (leviCivitaConnection I M) γ N t)] at hsum
    rw [geodesicTorsionVec_def, inner_neg_left, inner_tangentialProj_eq_self_of_mem (hHH t j)]
    linarith
  have hproj := tangentialProj_horDistribution hγ hN
    (alongCurve (leviCivitaConnection I M) γ (H_fr j)) t
  rw [hE, hN_in, neg_smul, sub_neg_eq_add] at hproj
  rw [hproj]
  abel

/-! ### 3. Curvature-defining & torsion-defining normals, and Frenet curves -/

variable (I) in
/-- `V` is a smooth unit vector field in $\mathcal{H}(N)$ everywhere parallel to $K_g$, witnessing
that $N$ is *curvature-defining*. -/
def IsCurvatureDefiningWith (γ : ℝ → M)
    (N V : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  IsSmoothSectionAlong I γ V ∧ (∀ t, ‖V t‖ = 1) ∧ (∀ t, V t ∈ horDistribution I γ N t) ∧
    ∀ t, ∃ c : ℝ, geodesicCurvatureVec I γ N t = c • V t

theorem isCurvatureDefiningWith_def (γ : ℝ → M) (N V : ∀ t : ℝ, TangentSpace I (γ t)) :
    IsCurvatureDefiningWith I γ N V ↔
      IsSmoothSectionAlong I γ V ∧ (∀ t, ‖V t‖ = 1) ∧ (∀ t, V t ∈ horDistribution I γ N t) ∧
        ∀ t, ∃ c : ℝ, geodesicCurvatureVec I γ N t = c • V t :=
  Iff.rfl

variable (I) in
/-- $N$ is *curvature-defining* along $\gamma$ (Section 3, line 237). -/
def IsCurvatureDefining (γ : ℝ → M) (N : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  ∃ V, IsCurvatureDefiningWith I γ N V

variable (I) in
/-- The *(first) geodesic curvature* $\kappa_g = \langle K_g, V(N)\rangle$ with respect to $N$ and
witness field $V$. -/
def geodesicCurvature (γ : ℝ → M) (N V : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) : ℝ :=
  ⟪geodesicCurvatureVec I γ N t, V t⟫_ℝ

theorem geodesicCurvature_def (γ : ℝ → M) (N V : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    geodesicCurvature I γ N V t = ⟪geodesicCurvatureVec I γ N t, V t⟫_ℝ := by
  rfl

variable (I) in
/-- `W` is a smooth unit vector field in $\mathcal{H}(N)$ everywhere parallel to $T_g$, witnessing
that $N$ is *torsion-defining*. -/
def IsTorsionDefiningWith (γ : ℝ → M)
    (N W : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  IsSmoothSectionAlong I γ W ∧ (∀ t, ‖W t‖ = 1) ∧ (∀ t, W t ∈ horDistribution I γ N t) ∧
    ∀ t, ∃ c : ℝ, geodesicTorsionVec I γ N t = c • W t

theorem isTorsionDefiningWith_def (γ : ℝ → M) (N W : ∀ t : ℝ, TangentSpace I (γ t)) :
    IsTorsionDefiningWith I γ N W ↔
      IsSmoothSectionAlong I γ W ∧ (∀ t, ‖W t‖ = 1) ∧ (∀ t, W t ∈ horDistribution I γ N t) ∧
        ∀ t, ∃ c : ℝ, geodesicTorsionVec I γ N t = c • W t :=
  Iff.rfl

variable (I) in
/-- $N$ is *torsion-defining* along $\gamma$ (Section 1, line 116; Section 3, line 239). -/
def IsTorsionDefining (γ : ℝ → M) (N : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  ∃ W, IsTorsionDefiningWith I γ N W

variable (I) in
/-- The *(first) geodesic torsion* $\tau_g = \langle T_g, W(N)\rangle$ with respect to $N$ and
witness field $W$. -/
def geodesicTorsion (γ : ℝ → M) (N W : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) : ℝ :=
  ⟪geodesicTorsionVec I γ N t, W t⟫_ℝ

theorem geodesicTorsion_def (γ : ℝ → M) (N W : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    geodesicTorsion I γ N W t = ⟪geodesicTorsionVec I γ N t, W t⟫_ℝ := by
  rfl

theorem geodesicTorsion_neg (γ : ℝ → M) (N W : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    geodesicTorsion I γ N (fun s ↦ -W s) t = -geodesicTorsion I γ N W t := by
  simp [geodesicTorsion_def]

theorem IsTorsionDefiningWith.geodesicTorsionVec_eq {γ : ℝ → M}
    {N W : ∀ t : ℝ, TangentSpace I (γ t)} (hW : IsTorsionDefiningWith I γ N W) (t : ℝ) :
    geodesicTorsionVec I γ N t = geodesicTorsion I γ N W t • W t := by
  obtain ⟨c, hc⟩ := hW.2.2.2 t
  have hinner : geodesicTorsion I γ N W t = c := by
    rw [geodesicTorsion_def, hc, real_inner_smul_left, real_inner_self_eq_norm_sq, hW.2.1 t,
      one_pow, mul_one]
  rw [hinner, hc]

theorem IsTorsionDefiningWith.neg {γ : ℝ → M}
    {N W : ∀ t : ℝ, TangentSpace I (γ t)} (hW : IsTorsionDefiningWith I γ N W) :
    IsTorsionDefiningWith I γ N (fun t ↦ -W t) :=
  ⟨hW.1.neg, fun t ↦ by rw [norm_neg, hW.2.1 t],
    fun t ↦ (horDistribution I γ N t).neg_mem (hW.2.2.1 t),
    fun t ↦ let ⟨c, hc⟩ := hW.2.2.2 t; ⟨-c, by rw [hc, neg_smul, smul_neg, neg_neg]⟩⟩

/-- When $T_g \equiv 0$, any smooth unit section $W \in \Gamma(\mathcal{H}(N))$ witnesses that
$N$ is torsion-defining with $\tau_g \equiv 0$. -/
theorem isTorsionDefiningWith_of_geodesicTorsionVec_eq_zero {γ : ℝ → M}
    {N W : ∀ t : ℝ, TangentSpace I (γ t)}
    (hWs : IsSmoothSectionAlong I γ W) (hW1 : ∀ t, ‖W t‖ = 1)
    (hWH : ∀ t, W t ∈ horDistribution I γ N t)
    (hTg : ∀ t, geodesicTorsionVec I γ N t = 0) :
    IsTorsionDefiningWith I γ N W :=
  ⟨hWs, hW1, hWH, fun t ↦ ⟨0, by rw [hTg t, zero_smul]⟩⟩

variable (I) in
/-- The ambient curvature $\kappa = \|D_t \gamma'\|$ of a curve $\gamma : \mathbb{R} \to M$. -/
def ambientCurvature (γ : ℝ → M) (t : ℝ) : ℝ :=
  ‖alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t‖

theorem ambientCurvature_def (γ : ℝ → M) (t : ℝ) :
    ambientCurvature I γ t =
      ‖alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t‖ := by
  rfl

variable (I) in
/-- A unit-speed curve $\gamma : \mathbb{R} \to M$ has *nonvanishing curvature* if
$\kappa = \|D_t \gamma'\|$ is nowhere zero, so the principal normal $P = D_t \gamma' / \kappa$ is
well-defined (Section 3, line 243). -/
def HasNonvanishingCurvature (γ : ℝ → M) : Prop :=
  IsUnitSpeedCurve I γ ∧ ∀ t : ℝ, ambientCurvature I γ t ≠ 0

theorem hasNonvanishingCurvature_def (γ : ℝ → M) :
    HasNonvanishingCurvature I γ ↔ IsUnitSpeedCurve I γ ∧ ∀ t : ℝ, ambientCurvature I γ t ≠ 0 :=
  Iff.rfl

variable (I) in
/-- The *principal normal* $P = D_t \gamma' / \kappa$ of a curve $\gamma : \mathbb{R} \to M$. -/
def frenetPrincipalNormal (γ : ℝ → M) (t : ℝ) : TangentSpace I (γ t) :=
  (ambientCurvature I γ t)⁻¹ • alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t

theorem frenetPrincipalNormal_def (γ : ℝ → M) (t : ℝ) :
    frenetPrincipalNormal I γ t =
      (ambientCurvature I γ t)⁻¹ •
        alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t := by
  rfl

variable (I) in
/-- A unit-speed curve $\gamma : \mathbb{R} \to M$ is a *Frenet curve* with torsion witness `W` if
its curvature $\kappa = \|D_t \gamma'\|$ is nowhere zero and its principal normal $P$ is
torsion-defining with witness $W = W(P)$ (Section 1, line 116; Section 3, line 243). -/
def IsFrenetCurveWith (γ : ℝ → M) (W : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  HasNonvanishingCurvature I γ ∧ IsTorsionDefiningWith I γ (frenetPrincipalNormal I γ) W

theorem isFrenetCurveWith_def (γ : ℝ → M) (W : ∀ t : ℝ, TangentSpace I (γ t)) :
    IsFrenetCurveWith I γ W ↔
      HasNonvanishingCurvature I γ ∧ IsTorsionDefiningWith I γ (frenetPrincipalNormal I γ) W :=
  Iff.rfl

variable (I) in
/-- A unit-speed curve $\gamma : \mathbb{R} \to M$ is a *Frenet curve* if its curvature
$\kappa = \|D_t \gamma'\|$ is nowhere zero and its principal normal $P$ is torsion-defining
(Section 1, line 116; Remark 1.5; Section 3, line 243). -/
def IsFrenetCurve (γ : ℝ → M) : Prop :=
  ∃ W, IsFrenetCurveWith I γ W

theorem isFrenetCurve_def (γ : ℝ → M) :
    IsFrenetCurve I γ ↔ ∃ W, IsFrenetCurveWith I γ W :=
  Iff.rfl

theorem IsFrenetCurveWith.hasNonvanishingCurvature {γ : ℝ → M}
    {W : ∀ t : ℝ, TangentSpace I (γ t)} (hF : IsFrenetCurveWith I γ W) :
    HasNonvanishingCurvature I γ :=
  hF.1

theorem IsFrenetCurveWith.isTorsionDefiningWith {γ : ℝ → M}
    {W : ∀ t : ℝ, TangentSpace I (γ t)} (hF : IsFrenetCurveWith I γ W) :
    IsTorsionDefiningWith I γ (frenetPrincipalNormal I γ) W :=
  hF.2

theorem HasNonvanishingCurvature.isUnitSpeedCurve {γ : ℝ → M}
    (hγ : HasNonvanishingCurvature I γ) : IsUnitSpeedCurve I γ :=
  hγ.1

theorem HasNonvanishingCurvature.ambientCurvature_ne_zero {γ : ℝ → M}
    (hγ : HasNonvanishingCurvature I γ) (t : ℝ) : ambientCurvature I γ t ≠ 0 :=
  hγ.2 t

theorem HasNonvanishingCurvature.ambientCurvature_pos {γ : ℝ → M}
    (hγ : HasNonvanishingCurvature I γ) (t : ℝ) :
    0 < ambientCurvature I γ t :=
  lt_of_le_of_ne (norm_nonneg _) (hγ.2 t).symm

theorem HasNonvanishingCurvature.alongCurve_curveVelocity_eq {γ : ℝ → M}
    (hγ : HasNonvanishingCurvature I γ) (t : ℝ) :
    alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t =
      ambientCurvature I γ t • frenetPrincipalNormal I γ t := by
  rw [frenetPrincipalNormal_def, smul_smul, mul_inv_cancel₀ (hγ.2 t), one_smul]

/-- The ambient curvature $\kappa(t)$ of a unit-speed curve with nonvanishing curvature is
$C^\infty$. -/
theorem HasNonvanishingCurvature.contDiff_ambientCurvature {γ : ℝ → M}
    (hγ : HasNonvanishingCurvature I γ) :
    ContDiff ℝ ∞ (ambientCurvature I γ) := by
  have hacc_s : IsSmoothSectionAlong I γ
      (alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ)) :=
    (isSmoothSectionAlong_curveVelocity hγ.1.contMDiff).alongCurve_leviCivita
  have hsq : ContDiff ℝ ∞ (fun t ↦ ⟪alongCurve (leviCivitaConnection I M) γ
      (curveVelocity I γ) t, alongCurve (leviCivitaConnection I M) γ
      (curveVelocity I γ) t⟫_ℝ) := hacc_s.contDiff_inner hacc_s
  have hpos : ∀ t, 0 < ⟪alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t,
      alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t⟫_ℝ := fun t ↦ by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (hγ.2 t)
  have hsqrt : ContDiff ℝ ∞ (fun t ↦ Real.sqrt (⟪alongCurve (leviCivitaConnection I M) γ
      (curveVelocity I γ) t, alongCurve (leviCivitaConnection I M) γ
      (curveVelocity I γ) t⟫_ℝ)) := hsq.sqrt fun t ↦ (hpos t).ne'
  have heq : ambientCurvature I γ = fun t ↦ Real.sqrt (⟪alongCurve (leviCivitaConnection I M) γ
      (curveVelocity I γ) t, alongCurve (leviCivitaConnection I M) γ
      (curveVelocity I γ) t⟫_ℝ) := funext fun t ↦ by
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), ambientCurvature_def]
  rw [heq]
  exact hsqrt

/-- The principal normal $P$ of a curve with nonvanishing curvature is a smooth unit normal
vector field along `γ`. -/
theorem HasNonvanishingCurvature.isUnitNormalAlong_frenetPrincipalNormal {γ : ℝ → M}
    (hγ : HasNonvanishingCurvature I γ) :
    IsUnitNormalAlong I γ (frenetPrincipalNormal I γ) := by
  have hacc_s : IsSmoothSectionAlong I γ
      (alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ)) :=
    (isSmoothSectionAlong_curveVelocity hγ.1.contMDiff).alongCurve_leviCivita
  have hkap_s : ContDiff ℝ ∞ (ambientCurvature I γ) := hγ.contDiff_ambientCurvature
  refine ⟨IsSmoothSectionAlong.smul (hkap_s.inv hγ.2) hacc_s, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [frenetPrincipalNormal_def, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (hγ.ambientCurvature_pos t), ← ambientCurvature_def, inv_mul_cancel₀ (hγ.2 t)]
  · rw [frenetPrincipalNormal_def, real_inner_smul_left,
      hγ.1.inner_alongCurve_curveVelocity t, mul_zero]

/-- If $\gamma$ is an $\ell$-periodic smooth unit-speed curve, then its ambient curvature $\kappa$
is $\ell$-periodic. -/
theorem periodic_ambientCurvature {γ : ℝ → M} {ℓ : ℝ}
    (hγ : IsUnitSpeedCurve I γ) (hγp : Function.Periodic γ ℓ) :
    Function.Periodic (ambientCurvature I γ) ℓ := by
  have hacc_p : IsPeriodicAlong I γ ℓ
      (alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ)) :=
    (isPeriodicAlong_curveVelocity hγ.contMDiff hγp).alongCurve_leviCivita
      (isSmoothSectionAlong_curveVelocity hγ.contMDiff)
  intro t
  have hsq := hacc_p.periodic_inner hacc_p t
  dsimp only at hsq
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- If $\gamma$ is an $\ell$-periodic curve with nonvanishing curvature, then its principal normal
$P = D_t \gamma' / \kappa$ is $\ell$-periodic along $\gamma$. -/
theorem HasNonvanishingCurvature.isPeriodicAlong_frenetPrincipalNormal {γ : ℝ → M} {ℓ : ℝ}
    (hγ : HasNonvanishingCurvature I γ) (hγp : Function.Periodic γ ℓ) :
    IsPeriodicAlong I γ ℓ (frenetPrincipalNormal I γ) := by
  have hacc_p : IsPeriodicAlong I γ ℓ
      (alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ)) :=
    (isPeriodicAlong_curveVelocity hγ.1.contMDiff hγp).alongCurve_leviCivita
      (isSmoothSectionAlong_curveVelocity hγ.1.contMDiff)
  have hinv_p : Function.Periodic (fun t ↦ (ambientCurvature I γ t)⁻¹) ℓ := fun t ↦
    congrArg Inv.inv (periodic_ambientCurvature hγ.1 hγp t)
  exact hacc_p.smul hinv_p

variable (I) in
/-- The *(first) torsion vector* of a curve $\gamma$: the geodesic torsion vector with respect to
the principal normal $P$ (Section 3, line 243). -/
def torsionVec (γ : ℝ → M) (t : ℝ) : TangentSpace I (γ t) :=
  geodesicTorsionVec I γ (frenetPrincipalNormal I γ) t

theorem torsionVec_def (γ : ℝ → M) (t : ℝ) :
    torsionVec I γ t = geodesicTorsionVec I γ (frenetPrincipalNormal I γ) t := by
  rfl

variable (I) in
/-- The *(first) torsion* $\tau$ of a Frenet curve $\gamma$ with respect to $W(P)$
(Section 3, line 243). -/
def frenetCurveTorsion (γ : ℝ → M) (W : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) : ℝ :=
  geodesicTorsion I γ (frenetPrincipalNormal I γ) W t

theorem frenetCurveTorsion_def (γ : ℝ → M) (W : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    frenetCurveTorsion I γ W t = geodesicTorsion I γ (frenetPrincipalNormal I γ) W t := by
  rfl

/-- **Remark 3.1**: If $P$ is well-defined, then $\kappa_n(P) = \kappa$ and $K_g(P) = 0$. -/
theorem normalCurvature_frenetPrincipalNormal_eq {γ : ℝ → M}
    (hγ : HasNonvanishingCurvature I γ) (t : ℝ) :
    normalCurvature I γ (frenetPrincipalNormal I γ) t = ambientCurvature I γ t := by
  rw [normalCurvature_def, hγ.alongCurve_curveVelocity_eq t, real_inner_smul_left,
    real_inner_self_eq_norm_sq,
    hγ.isUnitNormalAlong_frenetPrincipalNormal.norm_eq_one t, one_pow, mul_one]

theorem geodesicCurvatureVec_frenetPrincipalNormal_eq_zero {γ : ℝ → M}
    (hγ : HasNonvanishingCurvature I γ) (t : ℝ) :
    geodesicCurvatureVec I γ (frenetPrincipalNormal I γ) t = 0 := by
  have h := alongCurve_curveVelocity_eq_add hγ.1 hγ.isUnitNormalAlong_frenetPrincipalNormal t
  rw [hγ.alongCurve_curveVelocity_eq t, normalCurvature_frenetPrincipalNormal_eq hγ t] at h
  exact (add_eq_right.mp h.symm)

/-! ### 4. Oriented hypersurfaces, lines of curvature (Lemma 3.2), and Remark 3.3 -/

variable (I) in
/-- **Remark 3.3**: Second horizontal distribution $\mathcal{H}_2 = (E \oplus N \oplus T_g)^\perp$
along $\gamma$. -/
def secondHorDistribution (γ : ℝ → M) (N : ∀ t : ℝ, TangentSpace I (γ t)) :
    ∀ t : ℝ, Submodule ℝ (TangentSpace I (γ t)) :=
  orthoComplSpan ![curveVelocity I γ, N, geodesicTorsionVec I γ N]

variable (I) in
/-- **Remark 3.3**: Second geodesic torsion vector $T_{g,2} = -\pi_{\mathcal{H}_2} D_t T_g$. -/
def secondGeodesicTorsionVec (γ : ℝ → M) (N : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) :
    TangentSpace I (γ t) :=
  -tangentialProj (secondHorDistribution I γ N)
    (alongCurve (leviCivitaConnection I M) γ (geodesicTorsionVec I γ N)) t

variable (I) in
/-- **Remark 3.3**: Second geodesic torsion $\tau_{g,2} = \langle T_{g,2}, W_2\rangle$. -/
def secondGeodesicTorsion (γ : ℝ → M) (N W₂ : ∀ t : ℝ, TangentSpace I (γ t)) (t : ℝ) : ℝ :=
  ⟪secondGeodesicTorsionVec I γ N t, W₂ t⟫_ℝ

end RiemannianDarboux

end UnitSpeedAndNormal

end DarbouxSection

section HypersurfacesSection

/-- A smooth immersed hypersurface $f : S \to M$ together with a curve $\gamma_S : \mathbb{R} \to S$
lifting $\gamma = f \circ \gamma_S$ and a smooth unit normal field $N_S$ along $\gamma$ orthogonal
to $df_{\gamma_S(t)}(T_{\gamma_S(t)} S)$ at every parameter $t$. -/
structure ImmersedHypersurfaceAlong
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] (IS : ModelWithCorners ℝ FS HS)
    (S : Type*) [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (γ : ℝ → M) where
  /-- Underlying smooth immersion $f : S \to M$. -/
  toFun : S → M
  /-- Smoothness of the immersion $f$. -/
  contMDiff_toFun : ContMDiff IS I ∞ toFun
  /-- Injectivity of the differential $df_x$ at every point $x \in S$. -/
  injective_mfderiv : ∀ x : S, Function.Injective (mfderiv IS I toFun x)
  /-- Codimension-one dimension relation $\dim S + 1 = \dim M$. -/
  finrank_add_one : Module.finrank ℝ FS + 1 = Module.finrank ℝ E
  /-- Smooth lift $\gamma_S : \mathbb{R} \to S$ of $\gamma$ into the hypersurface $S$. -/
  curveIn : ℝ → S
  /-- Smoothness of the lifted curve $\gamma_S$. -/
  contMDiff_curveIn : ContMDiff 𝓘(ℝ, ℝ) IS ∞ curveIn
  /-- Factorization $f \circ \gamma_S = \gamma$. -/
  comp_curveIn : toFun ∘ curveIn = γ
  /-- Smooth unit normal vector field $N_S$ along $\gamma$. -/
  unitNormalAlong : ∀ t : ℝ, TangentSpace I (γ t)
  /-- Smoothness of $N_S$ as a section along $\gamma$. -/
  smooth_unitNormalAlong : IsSmoothSectionAlong I γ unitNormalAlong
  /-- Pointwise unit norm $\|N_S(t)\| = 1$. -/
  norm_unitNormalAlong : ∀ t : ℝ, ‖unitNormalAlong t‖ = 1
  /-- Orthogonality of $N_S(t)$ to $df_{\gamma_S(t)}(T_{\gamma_S(t)} S)$. -/
  inner_unitNormalAlong_mfderiv :
    ∀ (t : ℝ) (v : TangentSpace IS (curveIn t)),
      ⟪unitNormalAlong t,
        tangentSpaceCast I (toFun (curveIn t)) (γ t)
          (mfderiv IS I toFun (curveIn t) v)⟫_ℝ = 0

/-- An oriented smooth immersed hypersurface $f : S \to M$ equipped with a global smooth unit
normal vector field $\nu_S$ along $f$. -/
structure OrientedHypersurface
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] (IS : ModelWithCorners ℝ FS HS)
    (S : Type*) [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] where
  /-- Underlying smooth immersion $f : S \to M$. -/
  toFun : S → M
  /-- Smoothness of the immersion $f$. -/
  contMDiff_toFun : ContMDiff IS I ∞ toFun
  /-- Injectivity of the differential $df_x$ at every point $x \in S$. -/
  injective_mfderiv : ∀ x : S, Function.Injective (mfderiv IS I toFun x)
  /-- Codimension-one dimension relation $\dim S + 1 = \dim M$. -/
  finrank_add_one : Module.finrank ℝ FS + 1 = Module.finrank ℝ E
  /-- Global smooth unit normal vector field $\nu_S$ along $f$. -/
  unitNormal : ∀ x : S, TangentSpace I (toFun x)
  /-- Smoothness of the global unit normal field $\nu_S$. -/
  contMDiff_unitNormal :
    ContMDiff IS I.tangent ∞ (fun x : S ↦ TotalSpace.mk' E (toFun x) (unitNormal x))
  /-- Pointwise unit norm $\|\nu_S(x)\| = 1$. -/
  norm_unitNormal : ∀ x : S, ‖unitNormal x‖ = 1
  /-- Orthogonality of $\nu_S(x)$ to $df_x(T_x S)$. -/
  inner_unitNormal_mfderiv :
    ∀ (x : S) (v : TangentSpace IS x), ⟪unitNormal x, mfderiv IS I toFun x v⟫_ℝ = 0

section HypersurfaceOps

variable
  {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
  {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
  {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Restricting an `OrientedHypersurface` along a smooth curve `γ_S : ℝ → S` produces an
`ImmersedHypersurfaceAlong` for `γ = σ.toFun ∘ γ_S`. -/
def OrientedHypersurface.alongCurve (σ : OrientedHypersurface IS S I M)
    (γ_S : ℝ → S) (hγ_S : ContMDiff 𝓘(ℝ, ℝ) IS ∞ γ_S) :
    ImmersedHypersurfaceAlong IS S I M (σ.toFun ∘ γ_S) where
  toFun := σ.toFun
  contMDiff_toFun := σ.contMDiff_toFun
  injective_mfderiv := σ.injective_mfderiv
  finrank_add_one := σ.finrank_add_one
  curveIn := γ_S
  contMDiff_curveIn := hγ_S
  comp_curveIn := rfl
  unitNormalAlong t := σ.unitNormal (γ_S t)
  smooth_unitNormalAlong :=
    (isSmoothSectionAlong_def (σ.toFun ∘ γ_S) (fun t ↦ σ.unitNormal (γ_S t))).mpr
      (σ.contMDiff_unitNormal.comp hγ_S)
  norm_unitNormalAlong t := σ.norm_unitNormal (γ_S t)
  inner_unitNormalAlong_mfderiv t v := by
    have hid : tangentSpaceCast I (σ.toFun (γ_S t)) ((σ.toFun ∘ γ_S) t)
        (mfderiv IS I σ.toFun (γ_S t) v) = mfderiv IS I σ.toFun (γ_S t) v :=
      eq_of_heq (TauCeti.heq_tangentSpaceCast rfl _)
    rw [hid]
    exact σ.inner_unitNormal_mfderiv (γ_S t) v

@[simp]
theorem OrientedHypersurface.alongCurve_toFun (σ : OrientedHypersurface IS S I M)
    (γ_S : ℝ → S) (hγ_S : ContMDiff 𝓘(ℝ, ℝ) IS ∞ γ_S) :
    (σ.alongCurve γ_S hγ_S).toFun = σ.toFun := by
  rfl

@[simp]
theorem OrientedHypersurface.alongCurve_curveIn (σ : OrientedHypersurface IS S I M)
    (γ_S : ℝ → S) (hγ_S : ContMDiff 𝓘(ℝ, ℝ) IS ∞ γ_S) :
    (σ.alongCurve γ_S hγ_S).curveIn = γ_S := by
  rfl

@[simp]
theorem OrientedHypersurface.alongCurve_unitNormalAlong (σ : OrientedHypersurface IS S I M)
    (γ_S : ℝ → S) (hγ_S : ContMDiff 𝓘(ℝ, ℝ) IS ∞ γ_S) (t : ℝ) :
    (σ.alongCurve γ_S hγ_S).unitNormalAlong t = σ.unitNormal (γ_S t) := by
  rfl

/-- Along a curve `γ` on an immersed hypersurface `σ`, `σ.unitNormalAlong` is a unit normal
vector field along `γ`. -/
theorem ImmersedHypersurfaceAlong.isUnitNormalAlong
    {γ : ℝ → M} (σ : ImmersedHypersurfaceAlong IS S I M γ) :
    IsUnitNormalAlong I γ σ.unitNormalAlong := by
  refine ⟨σ.smooth_unitNormalAlong, σ.norm_unitNormalAlong, fun t ↦ ?_⟩
  have hcomp : γ = σ.toFun ∘ σ.curveIn := σ.comp_curveIn.symm
  have htm := tangentMap_curveVelocityLift
    (hf := σ.contMDiff_toFun.mdifferentiable (by simp) (σ.curveIn t))
    (hγ := σ.contMDiff_curveIn.mdifferentiable (by simp) t)
  have hheq : HEq (mfderiv IS I σ.toFun (σ.curveIn t) (curveVelocity IS σ.curveIn t))
      (curveVelocity I γ t) := by
    have h2 : HEq (tangentMap IS I σ.toFun (curveVelocityLift IS σ.curveIn t)).2
        (curveVelocityLift I (σ.toFun ∘ σ.curveIn) t).2 := (TotalSpace.ext_iff.mp htm).2
    have h1 : (tangentMap IS I σ.toFun (curveVelocityLift IS σ.curveIn t)).2 =
        mfderiv IS I σ.toFun (σ.curveIn t) (curveVelocity IS σ.curveIn t) := by
      rw [curveVelocityLift_apply]
      rfl
    have h3 : HEq (curveVelocityLift I (σ.toFun ∘ σ.curveIn) t).2 (curveVelocity I γ t) := by
      rw [curveVelocityLift_snd]
      have haux : ∀ (δ : ℝ → M), σ.toFun ∘ σ.curveIn = δ →
          HEq (curveVelocity I (σ.toFun ∘ σ.curveIn) t) (curveVelocity I δ t) := by
        rintro δ rfl
        exact HEq.rfl
      exact haux γ σ.comp_curveIn
    exact (heq_of_eq h1.symm).trans (h2.trans h3)
  have hv_eq : curveVelocity I γ t =
      tangentSpaceCast I (σ.toFun (σ.curveIn t)) (γ t)
        (mfderiv IS I σ.toFun (σ.curveIn t) (curveVelocity IS σ.curveIn t)) :=
    eq_of_heq (hheq.symm.trans (TauCeti.heq_tangentSpaceCast (congrFun σ.comp_curveIn t) _).symm)
  rw [hv_eq]
  exact σ.inner_unitNormalAlong_mfderiv t (curveVelocity IS σ.curveIn t)

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The tangential pushforward $df_{\gamma_S(t)}(A_{N_S} \gamma_S'(t)) = -\pi_{TS}(D_t N_S(t))$
of the shape operator applied to $\gamma_S'(t)$ along $\gamma$. -/
def shapeOpCurveVelocity {γ : ℝ → M} (σ : ImmersedHypersurfaceAlong IS S I M γ) (t : ℝ) :
    TangentSpace I (γ t) :=
  -tangentialProj (orthoComplSpan ![σ.unitNormalAlong])
    (alongCurve (leviCivitaConnection I M) γ σ.unitNormalAlong) t

theorem shapeOpCurveVelocity_def {γ : ℝ → M} (σ : ImmersedHypersurfaceAlong IS S I M γ) (t : ℝ) :
    shapeOpCurveVelocity σ t =
      -tangentialProj (orthoComplSpan ![σ.unitNormalAlong])
        (alongCurve (leviCivitaConnection I M) γ σ.unitNormalAlong) t := by
  rfl

/-- A curve $\gamma$ on a hypersurface $\sigma$ is a *line of curvature* if $\gamma'(t)$ is
everywhere a principal direction (eigenvector of the shape operator):
$df_{\gamma_S(t)}(A_{N_S} \gamma_S'(t)) \in \mathbb{R} \cdot \gamma'(t)$ for all $t$. -/
def IsLineOfCurvature {γ : ℝ → M} (σ : ImmersedHypersurfaceAlong IS S I M γ) : Prop :=
  ∀ t : ℝ, ∃ c : ℝ, shapeOpCurveVelocity σ t = c • curveVelocity I γ t

theorem isLineOfCurvature_def {γ : ℝ → M} (σ : ImmersedHypersurfaceAlong IS S I M γ) :
    IsLineOfCurvature σ ↔
      ∀ t : ℝ, ∃ c : ℝ, shapeOpCurveVelocity σ t = c • curveVelocity I γ t :=
  Iff.rfl

/-- **Lemma 3.2**: A unit-speed curve on an oriented hypersurface $S$ is a line of curvature if and
only if its geodesic torsion vector with respect to $N_S$ vanishes everywhere. -/
theorem isLineOfCurvature_iff_geodesicTorsionVec_eq_zero
    {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    (σ : ImmersedHypersurfaceAlong IS S I M γ) :
    IsLineOfCurvature σ ↔
      ∀ t : ℝ, geodesicTorsionVec I γ σ.unitNormalAlong t = 0 := by
  have hN := σ.isUnitNormalAlong
  have hshape (t : ℝ) :
      shapeOpCurveVelocity σ t =
        normalCurvature I γ σ.unitNormalAlong t • curveVelocity I γ t +
          geodesicTorsionVec I γ σ.unitNormalAlong t := by
    have h1 : ∀ s, Orthonormal ℝ (fun i : Fin 1 ↦ (![σ.unitNormalAlong] : Fin 1 → _) i s) :=
      fun s ↦ by
        rw [orthonormal_iff_ite]
        intro i j; fin_cases i; fin_cases j
        simp [hN.norm_eq_one s]
    rw [shapeOpCurveVelocity_def, tangentialProj_orthoComplSpan h1, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, hN.inner_alongCurve_self t, zero_smul, sub_zero]
    rw [alongCurve_unitNormal_eq_sub hγ hN t]
    abel
  constructor
  · intro hloc t
    obtain ⟨c, hc⟩ := hloc t
    rw [hshape t] at hc
    have hTg_mem := geodesicTorsionVec_mem σ.unitNormalAlong t
    have hTg_orth : ⟪curveVelocity I γ t, geodesicTorsionVec I γ σ.unitNormalAlong t⟫_ℝ = 0 :=
      ((mem_horDistribution_iff).mp hTg_mem).1
    have hinner := congrArg (fun v ↦ ⟪curveVelocity I γ t, v⟫_ℝ) hc
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hγ.norm_curveVelocity t, one_pow, mul_one, hTg_orth, add_zero] at hinner
    rw [hinner] at hc
    exact add_eq_left.mp hc
  · intro hTg t
    refine ⟨normalCurvature I γ σ.unitNormalAlong t, ?_⟩
    rw [hshape t, hTg t, add_zero]

end HypersurfaceOps

end HypersurfacesSection

end Papers.arxiv_2308_12684
