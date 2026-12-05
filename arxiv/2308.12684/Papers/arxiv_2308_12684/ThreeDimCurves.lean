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

public import PaperLib.Geometry.Riemannian.SecondFundamentalForm
public import Papers.arxiv_2308_12684.ParallelRotation

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric

/-!
# Three-Dimensional Curves, Convex Hypersurfaces, Theorem 1.3, and Corollary 1.4

This module formalizes Section 6, Definition 6.1,
Theorem 1.3, Corollary 1.4, Remark 1.5, and Remark 1.9 of Matteo Raffaelli,
*Total torsion of three-dimensional lines of curvature* (`arXiv:2308.12684`):

1. **Well-positioned Frenet curves and three-dimensional curves (Definition 6.1)**:
   - `IsWellPositioned`: $N_S$, $P$, and $W(P)$ are everywhere linearly dependent (coplanar).
   - `IsThreeDimensionalCurveWith` / `IsThreeDimensionalCurve`: Frenet curves admitting a parallel
     complementary frame $(H_2, \dots, H_{m-2})$ satisfying the four Frenet-type equations
     $D_t E = \kappa P$, $D_t H_1 = \tau P$, $D_t H_j = 0$, $D_t P = -\kappa E - \tau H_1$.
   - `isThreeDimensionalCurveWith_iff_isParallelInDistribution`: $\gamma$ is three-dimensional if
     and only if $W(P)$ is parallel in $\mathcal{H}(P)$.
2. **Dimension-3 characterizations (Remark 1.5, Section 1, Remark 1.9)**:
   - `isFrenetCurve_of_finrank_eq_three` (Remark 1.5): in dimension $3$, every smooth unit-speed
     curve with nonvanishing curvature is a Frenet curve.
   - `isThreeDimensionalCurveWith_of_finrank_eq_three` and `isWellPositioned_of_finrank_eq_three`:
     in dimension $3$, every Frenet curve is three-dimensional and well positioned on every
     hypersurface.
   - `exists_periodic_frenetWitness_dim_three_of_orientable`: on an orientable $3$-manifold, every
     closed curve with nonvanishing curvature admits a globally $\ell$-periodic torsion witness.
   - `isThreeDimensionalCurveWith_of_lineOfCurvature_of_parallelRotation` (Remark 1.9): if $\gamma$
     is a line of curvature of $S$ and $P$ is a parallel rotation of $N_S$, then $\gamma$ is
     three-dimensional.
3. **Convex hypersurfaces via the canonical second fundamental form**:
   - `IsConvexHypersurface`: positive definiteness of the scalar second fundamental form
     $\langle \mathrm{II}_\sigma(x)(v, v), \nu_S(x)\rangle > 0$ using
     `TauCeti.Manifold.manifoldSecondFundamentalForm`.
   - `normalCurvature_eq_inner_manifoldSecondFundamentalForm` and
     `normalCurvature_pos_of_isConvexHypersurface`: $\kappa_n(t) > 0$ along every unit-speed curve
     on a convex oriented hypersurface.
4. **Theorem 1.3 and Corollary 1.4**:
   - Forward (total torsion $\in 2\pi\mathbb{Z}$ and vanishing under convexity) and converse (open
     curves and closed curves on orientable manifolds or arbitrary $3$-manifolds) for
     three-dimensional well-positioned lines of curvature and for $3$-dimensional ambient manifolds.

## Main declarations

* `IsWellPositioned`, `IsThreeDimensionalCurveWith`, `IsThreeDimensionalCurve`: well-positioned
  Frenet curves and Definition 6.1.
* `isThreeDimensionalCurveWith_iff_isParallelInDistribution`: equivalence with parallelism of
  $W(P)$ in $\mathcal{H}(P)$.
* `isFrenetCurve_of_finrank_eq_three`, `isThreeDimensionalCurveWith_of_finrank_eq_three`,
  `isWellPositioned_of_finrank_eq_three`,
  `isThreeDimensionalCurveWith_of_lineOfCurvature_of_parallelRotation`: Remark 1.5, dimension-3
  specialization, and Remark 1.9.
* `IsConvexHypersurface`, `normalCurvature_eq_inner_manifoldSecondFundamentalForm`,
  `normalCurvature_pos_of_isConvexHypersurface`: convexity via positive-definite second fundamental
  form.
* `totalTorsion_eq_two_mul_int_mul_pi_of_wellPositioned_lineOfCurvature`,
  `totalTorsion_eq_zero_of_convex_wellPositioned_lineOfCurvature`,
  `exists_orientable_hypersurface_wellPositioned_lineOfCurvature_open`,
  `exists_orientable_hypersurface_wellPositioned_lineOfCurvature_closed`,
  `exists_orientable_hypersurface_wellPositioned_lineOfCurvature_closed_dim_three`:
  Theorem 1.3.
* `totalTorsion_eq_two_mul_int_mul_pi_dim_three`, `totalTorsion_eq_zero_of_convex_dim_three`,
  `exists_orientable_surface_lineOfCurvature_dim_three`: Corollary 1.4.

## Source correspondence

* `\label{3DcurveDEF}` (`arXiv:2308.12684`, Section 6, Definition 6.1):
  `IsThreeDimensionalCurveWith`, `IsThreeDimensionalCurve`,
  `isThreeDimensionalCurveWith_iff_isParallelInDistribution`.
* Remark 1.5 and Remark 1.9 (`arXiv:2308.12684`, Section 1):
  `isFrenetCurve_of_finrank_eq_three`,
  `isThreeDimensionalCurveWith_of_lineOfCurvature_of_parallelRotation`.
* `\label{mainCOR}` (`arXiv:2308.12684`, Theorem 1.3 and Section 6):
  `IsWellPositioned`, `IsConvexHypersurface`,
  `totalTorsion_eq_two_mul_int_mul_pi_of_wellPositioned_lineOfCurvature`,
  `totalTorsion_eq_zero_of_convex_wellPositioned_lineOfCurvature`,
  `exists_orientable_hypersurface_wellPositioned_lineOfCurvature_open`,
  `exists_orientable_hypersurface_wellPositioned_lineOfCurvature_closed`,
  `exists_orientable_hypersurface_wellPositioned_lineOfCurvature_closed_dim_three`.
* Corollary 1.4 (`arXiv:2308.12684`, Section 1):
  `totalTorsion_eq_two_mul_int_mul_pi_dim_three`, `totalTorsion_eq_zero_of_convex_dim_three`,
  `exists_orientable_surface_lineOfCurvature_dim_three`.

## Formalization notes

* **Ambient orientability for closed well-positioned realizations in $\dim M \ge 4$
  (`arXiv:2308.12684`, Theorem 1.3)**: on an orientable manifold $M$ of any dimension $m \ge 3$
  (`exists_orientable_hypersurface_wellPositioned_lineOfCurvature_closed`) or on any $3$-manifold
  without ambient orientability
  (`exists_orientable_hypersurface_wellPositioned_lineOfCurvature_closed_dim_three`), the
  closed-curve converse of Theorem 1.3 holds. For non-orientable ambient manifolds of dimension
  $m \ge 4$, the well-positioned closed-curve converse of Theorem 1.3 fails in general (see
  `NonOrientableCounterexample.lean` and `NonOrientableObstruction.lean`), whereas the unaugmented
  closed-curve converse of Theorem 1.8 still holds via one-sided orientable hypersurfaces
  (`exists_orientable_hypersurface_lineOfCurvature_closed`).
-/

public section

open Bundle CovariantDerivative Filter Function Metric Module Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2308_12684

section ThreeDimDefinitions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### 1. Well-positioned curves and Definition 6.1 -/

variable (I) in
/-- A Frenet curve $\gamma$ on a hypersurface with unit normal $N_S$ is *well positioned* with
respect to torsion witness $W = W(P)$ if $N_S$, the principal normal $P$, and $W$ are everywhere
coplanar (linearly dependent) (Section 1, line 120). -/
def IsWellPositioned (γ : ℝ → M)
    (N_S W : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  ∀ t : ℝ, ¬ LinearIndependent ℝ ![N_S t, frenetPrincipalNormal I γ t, W t]

theorem isWellPositioned_def (γ : ℝ → M)
    (N_S W : ∀ t : ℝ, TangentSpace I (γ t)) :
    IsWellPositioned I γ N_S W ↔
      ∀ t : ℝ, ¬ LinearIndependent ℝ ![N_S t, frenetPrincipalNormal I γ t, W t] :=
  Iff.rfl

/-- Linear dependence of `![N_S t, P t, W t]` is equivalent to linear dependence of
`![W t, P t, N_S t]`. -/
private lemma not_linearIndependent_swap_outer {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a b c : V} :
    ¬ LinearIndependent ℝ ![a, b, c] ↔ ¬ LinearIndependent ℝ ![c, b, a] := by
  let e : Fin 3 ≃ Fin 3 :=
    { toFun := ![2, 1, 0]
      invFun := ![2, 1, 0]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hcomp : ![a, b, c] ∘ e = ![c, b, a] := by
    ext i
    fin_cases i <;> rfl
  constructor <;> intro h hli
  · apply h
    have hli' := hli.comp e e.injective
    have heq : (![c, b, a] ∘ e) = ![a, b, c] := by
      ext i
      fin_cases i <;> rfl
    rwa [heq] at hli'
  · apply h
    rw [← hcomp]
    exact hli.comp e e.injective

/-- Any rotated normal `rotatedNormal I (frenetPrincipalNormal I γ) W φ` is well positioned with
respect to `W`. -/
theorem isWellPositioned_rotatedNormal {γ : ℝ → M}
    {W : ∀ t : ℝ, TangentSpace I (γ t)} (φ : ℝ → ℝ) :
    IsWellPositioned I γ (rotatedNormal I (frenetPrincipalNormal I γ) W φ) W := by
  intro t hli
  have h0 := Fintype.linearIndependent_iff.mp hli ![1, -Real.cos (φ t), Real.sin (φ t)] (by
    rw [Fin.sum_univ_three]
    change (1 : ℝ) • rotatedNormal I (frenetPrincipalNormal I γ) W φ t +
        (-Real.cos (φ t)) • frenetPrincipalNormal I γ t + Real.sin (φ t) • W t = 0
    rw [rotatedNormal_def]
    module) 0
  norm_num at h0

/-- A smooth unit normal $N_S$ is well positioned with respect to a Frenet curve `(γ, W)` if and
only if $N_S$ is a smooth rotation of $P$ with axis $W$. -/
theorem isWellPositioned_iff_exists_rotatedNormal {γ : ℝ → M}
    {W : ∀ t : ℝ, TangentSpace I (γ t)} (hF : IsFrenetCurveWith I γ W)
    {N_S : ∀ t : ℝ, TangentSpace I (γ t)} (hN_S : IsUnitNormalAlong I γ N_S) :
    IsWellPositioned I γ N_S W ↔
      ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
        ∀ t : ℝ, N_S t = rotatedNormal I (frenetPrincipalNormal I γ) W φ t := by
  constructor
  · intro hwp
    obtain ⟨hWs, hW1, hWH, _⟩ := (isTorsionDefiningWith_def γ _ W).mp hF.isTorsionDefiningWith
    have hdep : ∀ t, ¬ LinearIndependent ℝ ![W t, frenetPrincipalNormal I γ t, N_S t] :=
      fun t ↦ not_linearIndependent_swap_outer.mp (hwp t)
    exact exists_smooth_angle_of_isRotationOf
      hF.hasNonvanishingCurvature.isUnitNormalAlong_frenetPrincipalNormal hN_S hWs hW1 hWH hdep
  · rintro ⟨φ, _, hφ⟩
    have heq : N_S = rotatedNormal I (frenetPrincipalNormal I γ) W φ := funext hφ
    rw [heq]
    exact isWellPositioned_rotatedNormal φ

variable (I) in
/-- **Definition 6.1**: A Frenet curve $\gamma$ with torsion witness
$H_1 = W(P)$ is *three-dimensional* if there exists a smooth orthonormal frame
$(H_2, \dots, H_{m-2})$ of $(E \oplus P \oplus H_1)^\perp$ such that
$D_t E = \kappa P$, $D_t H_1 = \tau P$, $D_t H_j = 0$ ($j = 2, \dots, m-2$), and
$D_t P = -\kappa E - \tau H_1$. -/
def IsThreeDimensionalCurveWith (γ : ℝ → M)
    (H₁ : ∀ t : ℝ, TangentSpace I (γ t)) : Prop :=
  IsFrenetCurveWith I γ H₁ ∧
    ∃ H_rest : Fin (Module.finrank ℝ E - 3) → ∀ t : ℝ, TangentSpace I (γ t),
      (∀ j, IsSmoothSectionAlong I γ (H_rest j)) ∧
      (∀ t, Orthonormal ℝ (fun j ↦ H_rest j t)) ∧
      (∀ t j, H_rest j t ∈ orthoComplSpan ![curveVelocity I γ, frenetPrincipalNormal I γ, H₁] t) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t =
        ambientCurvature I γ t • frenetPrincipalNormal I γ t) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ H₁ t =
        frenetCurveTorsion I γ H₁ t • frenetPrincipalNormal I γ t) ∧
      (∀ j t, alongCurve (leviCivitaConnection I M) γ (H_rest j) t = 0) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ (frenetPrincipalNormal I γ) t =
        -(ambientCurvature I γ t • curveVelocity I γ t) -
          frenetCurveTorsion I γ H₁ t • H₁ t)

theorem isThreeDimensionalCurveWith_def (γ : ℝ → M)
    (H₁ : ∀ t : ℝ, TangentSpace I (γ t)) :
    IsThreeDimensionalCurveWith I γ H₁ ↔
      IsFrenetCurveWith I γ H₁ ∧
        ∃ H_rest : Fin (Module.finrank ℝ E - 3) → ∀ t : ℝ, TangentSpace I (γ t),
          (∀ j, IsSmoothSectionAlong I γ (H_rest j)) ∧
          (∀ t, Orthonormal ℝ (fun j ↦ H_rest j t)) ∧
          (∀ t j, H_rest j t ∈
            orthoComplSpan ![curveVelocity I γ, frenetPrincipalNormal I γ, H₁] t) ∧
          (∀ t, alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t =
            ambientCurvature I γ t • frenetPrincipalNormal I γ t) ∧
          (∀ t, alongCurve (leviCivitaConnection I M) γ H₁ t =
            frenetCurveTorsion I γ H₁ t • frenetPrincipalNormal I γ t) ∧
          (∀ j t, alongCurve (leviCivitaConnection I M) γ (H_rest j) t = 0) ∧
          (∀ t, alongCurve (leviCivitaConnection I M) γ (frenetPrincipalNormal I γ) t =
            -(ambientCurvature I γ t • curveVelocity I γ t) -
              frenetCurveTorsion I γ H₁ t • H₁ t) :=
  Iff.rfl

variable (I) in
/-- A curve $\gamma$ is *three-dimensional* if it is three-dimensional with respect to some
torsion witness $W(P)$ (Definition 6.1). -/
def IsThreeDimensionalCurve (γ : ℝ → M) : Prop :=
  ∃ H₁, IsThreeDimensionalCurveWith I γ H₁

theorem isThreeDimensionalCurve_def (γ : ℝ → M) :
    IsThreeDimensionalCurve I γ ↔ ∃ H₁, IsThreeDimensionalCurveWith I γ H₁ :=
  Iff.rfl

/-- Helper: metric-compatibility derivative of an identically zero inner product along `γ`. -/
private lemma inner_alongCurve_eq_neg_of_inner_zero {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    {X Y : ∀ t : ℝ, TangentSpace I (γ t)}
    (hXs : IsSmoothSectionAlong I γ X) (hYs : IsSmoothSectionAlong I γ Y)
    (horth : ∀ t, ⟪X t, Y t⟫_ℝ = 0) (t : ℝ) :
    ⟪alongCurve (leviCivitaConnection I M) γ X t, Y t⟫_ℝ =
      -⟪X t, alongCurve (leviCivitaConnection I M) γ Y t⟫_ℝ := by
  have hd := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).hasDerivAt_inner_alongCurve
    (hγ.mdifferentiable (by simp) t)
    (hXs.differentiableAt_sectionCoord t) (hYs.differentiableAt_sectionCoord t)
  have hconst : HasDerivAt (fun s ↦ ⟪X s, Y s⟫_ℝ) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall horth)
  have hsum := hd.unique hconst
  linarith

/-- **Section 6 equivalence (line 354)**: a Frenet curve $\gamma$ with witness $H_1 = W(P)$ is
three-dimensional (Definition 6.1) if and only if $H_1$ is parallel in $\mathcal{H}(P)$. -/
theorem isThreeDimensionalCurveWith_iff_isParallelInDistribution {γ : ℝ → M}
    {H₁ : ∀ t : ℝ, TangentSpace I (γ t)} :
    IsThreeDimensionalCurveWith I γ H₁ ↔
      IsFrenetCurveWith I γ H₁ ∧
        IsParallelInDistribution I (horDistribution I γ (frenetPrincipalNormal I γ)) H₁ := by
  constructor
  · rintro ⟨hF, _, _, _, _, _, hDH₁, _, _⟩
    have hγ := hF.hasNonvanishingCurvature
    have hP := hγ.isUnitNormalAlong_frenetPrincipalNormal
    obtain ⟨_, _, hH₁H, _⟩ := (isTorsionDefiningWith_def γ _ H₁).mp hF.isTorsionDefiningWith
    refine ⟨hF, (isParallelInDistribution_def _ _).mpr ⟨hH₁H, fun t ↦ ?_⟩⟩
    rw [inducedCovDeriv_def, tangentialProj_horDistribution hγ.isUnitSpeedCurve hP, hDH₁ t,
      real_inner_smul_left, hP.inner_curveVelocity t, mul_zero, zero_smul, sub_zero,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hP.norm_eq_one t, one_pow, mul_one,
      sub_self]
  · rintro ⟨hF, hpar⟩
    have hγ := hF.hasNonvanishingCurvature
    have hγus := hγ.isUnitSpeedCurve
    have hP := hγ.isUnitNormalAlong_frenetPrincipalNormal
    have htd := hF.isTorsionDefiningWith
    obtain ⟨hH₁s, hH₁1, hH₁H, _⟩ := (isTorsionDefiningWith_def γ _ H₁).mp htd
    have hDE (t : ℝ) :
        alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t =
          ambientCurvature I γ t • frenetPrincipalNormal I γ t :=
      hγ.alongCurve_curveVelocity_eq t
    have hDP (t : ℝ) :
        alongCurve (leviCivitaConnection I M) γ (frenetPrincipalNormal I γ) t =
          -(ambientCurvature I γ t • curveVelocity I γ t) -
            frenetCurveTorsion I γ H₁ t • H₁ t := by
      rw [alongCurve_unitNormal_eq_sub hγus hP t, normalCurvature_frenetPrincipalNormal_eq hγ t,
        htd.geodesicTorsionVec_eq t, frenetCurveTorsion_def]
    have hDH₁ (t : ℝ) :
        alongCurve (leviCivitaConnection I M) γ H₁ t =
          frenetCurveTorsion I γ H₁ t • frenetPrincipalNormal I γ t := by
      have hproj0 : tangentialProj (horDistribution I γ (frenetPrincipalNormal I γ))
          (alongCurve (leviCivitaConnection I M) γ H₁) t = 0 := by
        have hp := ((isParallelInDistribution_def _ _).mp hpar).2 t
        rwa [inducedCovDeriv_def] at hp
      rw [tangentialProj_horDistribution hγus hP] at hproj0
      have hH₁E : ⟪alongCurve (leviCivitaConnection I M) γ H₁ t, curveVelocity I γ t⟫_ℝ = 0 := by
        rw [inner_alongCurve_eq_neg_of_inner_zero hγus.contMDiff hH₁s
            (isSmoothSectionAlong_curveVelocity hγus.contMDiff)
            (fun s ↦ by rw [real_inner_comm]; exact ((mem_horDistribution_iff).mp (hH₁H s)).1) t,
          hDE t, real_inner_smul_right, real_inner_comm (frenetPrincipalNormal I γ t) (H₁ t),
          ((mem_horDistribution_iff).mp (hH₁H t)).2, mul_zero, neg_zero]
      have hH₁P : ⟪alongCurve (leviCivitaConnection I M) γ H₁ t, frenetPrincipalNormal I γ t⟫_ℝ =
          frenetCurveTorsion I γ H₁ t := by
        rw [inner_alongCurve_eq_neg_of_inner_zero hγus.contMDiff hH₁s hP.smooth
            (fun s ↦ by rw [real_inner_comm]; exact ((mem_horDistribution_iff).mp (hH₁H s)).2) t,
          hDP t, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm (curveVelocity I γ t) (H₁ t),
          ((mem_horDistribution_iff).mp (hH₁H t)).1, real_inner_self_eq_norm_sq, hH₁1 t]
        ring
      rw [hH₁E, zero_smul, sub_zero, hH₁P] at hproj0
      exact sub_eq_zero.mp hproj0
    let U3 : Fin 3 → ∀ s : ℝ, TangentSpace I (γ s) :=
      ![curveVelocity I γ, frenetPrincipalNormal I γ, H₁]
    have hU3s : ∀ i : Fin 3, IsSmoothSectionAlong I γ (U3 i) := fun i ↦ by
      fin_cases i
      · exact isSmoothSectionAlong_curveVelocity hγus.contMDiff
      · exact hP.smooth
      · exact hH₁s
    have hU3o (t : ℝ) : Orthonormal ℝ (fun i : Fin 3 ↦ U3 i t) := by
      have hEH : ⟪curveVelocity I γ t, H₁ t⟫_ℝ = 0 := ((mem_horDistribution_iff).mp (hH₁H t)).1
      have hPH : ⟪frenetPrincipalNormal I γ t, H₁ t⟫_ℝ = 0 :=
        ((mem_horDistribution_iff).mp (hH₁H t)).2
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j
      · simp [U3, hγus.norm_curveVelocity t]
      · simp [U3, real_inner_comm, hP.inner_curveVelocity t]
      · simp [U3, hEH]
      · simp [U3, hP.inner_curveVelocity t]
      · simp [U3, hP.norm_eq_one t]
      · simp [U3, hPH]
      · rw [real_inner_comm]; simp [U3, hEH]
      · rw [real_inner_comm]; simp [U3, hPH]
      · simp [U3, hH₁1 t]
    have hdim_U3 : Module.finrank ℝ (orthoComplSpan U3 0) = Module.finrank ℝ E - 3 :=
      (isDistributionAlong_orthoComplSpan hγus.contMDiff hU3s hU3o).finrank_eq 0
    let b₀ : OrthonormalBasis (Fin (Module.finrank ℝ E - 3)) ℝ (orthoComplSpan U3 0) :=
      (stdOrthonormalBasis ℝ (orthoComplSpan U3 0)).reindex (finCongr hdim_U3)
    obtain ⟨H_rest, hHrs, hHro, _, hHrp⟩ :=
      exists_parallel_orthonormalFrame_orthoComplSpan hγus.contMDiff hU3s hU3o 0 b₀
    have hHr_mem (t : ℝ) (j : Fin (Module.finrank ℝ E - 3)) :
        H_rest j t ∈ orthoComplSpan U3 t :=
      ((isParallelInDistribution_def (orthoComplSpan U3) (H_rest j)).mp (hHrp j)).1 t
    refine ⟨hF, H_rest, hHrs, hHro, hHr_mem, hDE, hDH₁, fun j t ↦ ?_, hDP⟩
    have hproj0 : tangentialProj (orthoComplSpan U3)
        (alongCurve (leviCivitaConnection I M) γ (H_rest j)) t = 0 := by
      have hp := ((isParallelInDistribution_def (orthoComplSpan U3) (H_rest j)).mp (hHrp j)).2 t
      rwa [inducedCovDeriv_def] at hp
    rw [tangentialProj_orthoComplSpan hU3o, Fin.sum_univ_three] at hproj0
    have hHrE_orth (s : ℝ) : ⟪H_rest j s, curveVelocity I γ s⟫_ℝ = 0 := by
      rw [real_inner_comm]
      simpa [U3] using (mem_orthoComplSpan_iff U3).mp (hHr_mem s j) 0
    have hHrP_orth (s : ℝ) : ⟪H_rest j s, frenetPrincipalNormal I γ s⟫_ℝ = 0 := by
      rw [real_inner_comm]
      simpa [U3] using (mem_orthoComplSpan_iff U3).mp (hHr_mem s j) 1
    have hHrH_orth (s : ℝ) : ⟪H_rest j s, H₁ s⟫_ℝ = 0 := by
      rw [real_inner_comm]
      simpa [U3] using (mem_orthoComplSpan_iff U3).mp (hHr_mem s j) 2
    have h0 : ⟪alongCurve (leviCivitaConnection I M) γ (H_rest j) t, U3 0 t⟫_ℝ = 0 := by
      change ⟪alongCurve (leviCivitaConnection I M) γ (H_rest j) t, curveVelocity I γ t⟫_ℝ = 0
      rw [inner_alongCurve_eq_neg_of_inner_zero hγus.contMDiff (hHrs j)
          (isSmoothSectionAlong_curveVelocity hγus.contMDiff) hHrE_orth t,
        hDE t, real_inner_smul_right, hHrP_orth t, mul_zero, neg_zero]
    have h1 : ⟪alongCurve (leviCivitaConnection I M) γ (H_rest j) t, U3 1 t⟫_ℝ = 0 := by
      change ⟪alongCurve (leviCivitaConnection I M) γ (H_rest j) t,
        frenetPrincipalNormal I γ t⟫_ℝ = 0
      rw [inner_alongCurve_eq_neg_of_inner_zero hγus.contMDiff (hHrs j) hP.smooth hHrP_orth t,
        hDP t, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right,
        hHrE_orth t, hHrH_orth t]
      ring
    have h2 : ⟪alongCurve (leviCivitaConnection I M) γ (H_rest j) t, U3 2 t⟫_ℝ = 0 := by
      change ⟪alongCurve (leviCivitaConnection I M) γ (H_rest j) t, H₁ t⟫_ℝ = 0
      rw [inner_alongCurve_eq_neg_of_inner_zero hγus.contMDiff (hHrs j) hH₁s hHrH_orth t,
        hDH₁ t, real_inner_smul_right, hHrP_orth t, mul_zero, neg_zero]
    rw [h0, h1, h2] at hproj0
    simpa using hproj0

/-! ### 2. Dimension 3 facts (Remark 1.5, Section 1) and Remark 1.9 -/

/-- In a 3-dimensional Riemannian manifold, any smooth unit section $W \in \Gamma(\mathcal{H}(N))$
is automatically torsion-defining for $N$ and parallel in $\mathcal{H}(N)$. -/
theorem isTorsionDefiningWith_and_parallel_of_finrank_eq_three
    (hm : Module.finrank ℝ E = 3)
    {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N W : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    (hWs : IsSmoothSectionAlong I γ W) (hW1 : ∀ t, ‖W t‖ = 1)
    (hWH : ∀ t, W t ∈ horDistribution I γ N t) :
    IsTorsionDefiningWith I γ N W ∧ IsParallelInDistribution I (horDistribution I γ N) W := by
  have hspan (t : ℝ) (v : TangentSpace I (γ t)) (hv : v ∈ horDistribution I γ N t) :
      v = ⟪v, W t⟫_ℝ • W t := by
    have hdim : Module.finrank ℝ (horDistribution I γ N t) = 1 := by
      rw [finrank_horDistribution hγ hN t, hm]
    let w : horDistribution I γ N t := ⟨W t, hWH t⟩
    have hw_on : Orthonormal ℝ (fun _ : Fin 1 ↦ w) := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i; fin_cases j
      change ⟪W t, W t⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, hW1 t, one_pow]
    have htop : ⊤ ≤ Submodule.span ℝ (Set.range fun _ : Fin 1 ↦ w) :=
      (hw_on.linearIndependent.span_eq_top_of_card_eq_finrank'
        (by rw [Fintype.card_fin, hdim])).ge
    let b : OrthonormalBasis (Fin 1) ℝ (horDistribution I γ N t) := OrthonormalBasis.mk hw_on htop
    have hrepr := congrArg (horDistribution I γ N t).subtype (b.sum_repr' ⟨v, hv⟩)
    rw [Fin.sum_univ_one] at hrepr
    have hb0 : (b 0 : TangentSpace I (γ t)) = W t := by simp [b, OrthonormalBasis.coe_mk, w]
    change (horDistribution I γ N t).subtype ⟨v, hv⟩ = _
    rw [← hrepr, map_smul, Submodule.subtype_apply, hb0, Submodule.coe_inner, hb0, real_inner_comm]
  have htd : IsTorsionDefiningWith I γ N W :=
    (isTorsionDefiningWith_def γ N W).mpr
      ⟨hWs, hW1, hWH, fun t ↦
        ⟨⟪geodesicTorsionVec I γ N t, W t⟫_ℝ, hspan t _ (geodesicTorsionVec_mem N t)⟩⟩
  have hpar : IsParallelInDistribution I (horDistribution I γ N) W := by
    rw [isParallelInDistribution_def]
    refine ⟨hWH, fun t ↦ ?_⟩
    rw [inducedCovDeriv_def]
    have hmem := tangentialProj_mem (horDistribution I γ N)
      (alongCurve (leviCivitaConnection I M) γ W) t
    have heq := hspan t _ hmem
    have hW_un : IsUnitNormalAlong I γ W :=
      (isUnitNormalAlong_def γ W).mpr
        ⟨hWs, hW1, fun s ↦ by rw [real_inner_comm]; exact ((mem_horDistribution_iff).mp (hWH s)).1⟩
    rw [inner_tangentialProj_eq_self_of_mem (hWH t), hW_un.inner_alongCurve_self t,
      zero_smul] at heq
    exact heq
  exact ⟨htd, hpar⟩

/-- **Remark 1.5**: If $\dim M = 3$, then every smooth unit-speed curve with nonvanishing curvature
is a Frenet curve (its principal normal $P$ is automatically torsion-defining). -/
theorem isFrenetCurve_of_finrank_eq_three (hm : Module.finrank ℝ E = 3)
    {γ : ℝ → M} (hγ : HasNonvanishingCurvature I γ) :
    IsFrenetCurve I γ := by
  have hP := hγ.isUnitNormalAlong_frenetPrincipalNormal
  obtain ⟨W, _, hWs, hW1, hWH, _, _, _⟩ :=
    isParallelRotation_of_finrank_eq_three hm hγ.isUnitSpeedCurve hP hP
  rw [isFrenetCurve_def]
  exact ⟨W, (isFrenetCurveWith_def γ W).mpr
    ⟨hγ, (isTorsionDefiningWith_and_parallel_of_finrank_eq_three hm hγ.isUnitSpeedCurve hP
      hWs hW1 hWH).1⟩⟩

/-- In a 3-dimensional Riemannian manifold, every Frenet curve is three-dimensional
(Section 1, line 126). -/
theorem isThreeDimensionalCurveWith_of_finrank_eq_three (hm : Module.finrank ℝ E = 3)
    {γ : ℝ → M} {W : ∀ t : ℝ, TangentSpace I (γ t)} (hF : IsFrenetCurveWith I γ W) :
    IsThreeDimensionalCurveWith I γ W := by
  rw [isThreeDimensionalCurveWith_iff_isParallelInDistribution]
  have hγ := hF.hasNonvanishingCurvature
  obtain ⟨hWs, hW1, hWH, _⟩ := (isTorsionDefiningWith_def γ _ W).mp hF.isTorsionDefiningWith
  exact ⟨hF, (isTorsionDefiningWith_and_parallel_of_finrank_eq_three hm hγ.isUnitSpeedCurve
    hγ.isUnitNormalAlong_frenetPrincipalNormal hWs hW1 hWH).2⟩

/-- In a 3-dimensional Riemannian manifold, every Frenet curve on a hypersurface is well
positioned (Section 1, line 126). -/
theorem isWellPositioned_of_finrank_eq_three (hm : Module.finrank ℝ E = 3)
    {γ : ℝ → M} {W : ∀ t : ℝ, TangentSpace I (γ t)} (hF : IsFrenetCurveWith I γ W)
    {N_S : ∀ t : ℝ, TangentSpace I (γ t)} (hN_S : IsUnitNormalAlong I γ N_S) :
    IsWellPositioned I γ N_S W := by
  have hγ := hF.hasNonvanishingCurvature
  have hγus := hγ.isUnitSpeedCurve
  have hP := hγ.isUnitNormalAlong_frenetPrincipalNormal
  obtain ⟨_, _, hWH, _⟩ := (isTorsionDefiningWith_def γ _ W).mp hF.isTorsionDefiningWith
  intro t hli
  let U1 : Fin 1 → ∀ s : ℝ, TangentSpace I (γ s) := ![curveVelocity I γ]
  have hU1s : ∀ i : Fin 1, IsSmoothSectionAlong I γ (U1 i) := fun i ↦ by
    fin_cases i
    exact isSmoothSectionAlong_curveVelocity hγus.contMDiff
  have hU1o : ∀ s, Orthonormal ℝ (fun i : Fin 1 ↦ U1 i s) := fun s ↦ by
    rw [orthonormal_iff_ite]
    intro i j; fin_cases i; fin_cases j
    simp [U1, hγus.norm_curveVelocity s]
  have hdim : Module.finrank ℝ (orthoComplSpan U1 t) = 2 := by
    have hd := (isDistributionAlong_orthoComplSpan hγus.contMDiff hU1s hU1o).finrank_eq t
    omega
  have hmem (i : Fin 3) : (![N_S t, frenetPrincipalNormal I γ t, W t] : Fin 3 → _) i ∈
      orthoComplSpan U1 t := by
    rw [mem_orthoComplSpan_iff]
    intro j; fin_cases j
    fin_cases i
    · rw [real_inner_comm]; exact hN_S.inner_curveVelocity t
    · rw [real_inner_comm]; exact hP.inner_curveVelocity t
    · exact ((mem_horDistribution_iff).mp (hWH t)).1
  let v : Fin 3 → orthoComplSpan U1 t :=
    fun i ↦ ⟨![N_S t, frenetPrincipalNormal I γ t, W t] i, hmem i⟩
  have hv_li : LinearIndependent ℝ v := by
    have hcomp : (orthoComplSpan U1 t).subtype ∘ v =
        ![N_S t, frenetPrincipalNormal I γ t, W t] := rfl
    exact LinearIndependent.of_comp (orthoComplSpan U1 t).subtype (hcomp ▸ hli)
  have hle := hv_li.fintype_card_le_finrank
  rw [Fintype.card_fin, hdim] at hle
  omega

/-- On an orientable $3$-manifold, every $\ell$-periodic ($\ell > 0$) unit-speed curve with
nonvanishing curvature admits a globally $\ell$-periodic smooth unit torsion witness $W$ parallel
in $\mathcal{H}(P)$. -/
theorem exists_periodic_frenetWitness_dim_three_of_orientable
    [Orientable I M] (hm : Module.finrank ℝ E = 3)
    {γ : ℝ → M} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hγ : HasNonvanishingCurvature I γ) (hγp : Function.Periodic γ ℓ) :
    ∃ W : ∀ t : ℝ, TangentSpace I (γ t),
      IsFrenetCurveWith I γ W ∧ IsPeriodicAlong I γ ℓ W ∧
      IsParallelInDistribution I (horDistribution I γ (frenetPrincipalNormal I γ)) W := by
  obtain ⟨oM⟩ := (inferInstance : Orientable I M).nonempty_orientation
  have hγus := hγ.isUnitSpeedCurve
  have hP := hγ.isUnitNormalAlong_frenetPrincipalNormal
  have hPp := hγ.isPeriodicAlong_frenetPrincipalNormal hγp
  let U2 : Fin 2 → ∀ s : ℝ, TangentSpace I (γ s) := ![curveVelocity I γ, frenetPrincipalNormal I γ]
  have hU2s : ∀ i : Fin 2, IsSmoothSectionAlong I γ (U2 i) := fun i ↦ by
    fin_cases i
    · exact isSmoothSectionAlong_curveVelocity hγus.contMDiff
    · exact hP.smooth
  have hU2o : ∀ s, Orthonormal ℝ (fun i : Fin 2 ↦ U2 i s) := fun s ↦ by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [U2, hγus.norm_curveVelocity s]
    · simp [U2, real_inner_comm, hP.inner_curveVelocity s]
    · simp [U2, hP.inner_curveVelocity s]
    · simp [U2, hP.norm_eq_one s]
  have hU2p : ∀ i : Fin 2, IsPeriodicAlong I γ ℓ (U2 i) := fun i ↦ by
    fin_cases i
    · exact isPeriodicAlong_curveVelocity hγus.contMDiff hγp
    · exact hPp
  have hdim : Module.finrank ℝ (orthoComplSpan U2 0) = Module.finrank ℝ E - 2 :=
    (isDistributionAlong_orthoComplSpan hγus.contMDiff hU2s hU2o).finrank_eq 0
  let b₀ : OrthonormalBasis (Fin (Module.finrank ℝ E - 2)) ℝ (orthoComplSpan U2 0) :=
    (stdOrthonormalBasis ℝ (orthoComplSpan U2 0)).reindex (finCongr hdim)
  obtain ⟨F, hFs, hFo, _, hFp⟩ :=
    exists_parallel_orthonormalFrame_orthoComplSpan hγus.contMDiff hU2s hU2o 0 b₀
  obtain ⟨Φ, hdet, hhol⟩ :=
    exists_holonomy_linearIsometryEquiv_det_one hℓ hγus.contMDiff hγp oM hU2s hU2o hU2p hFs hFo hFp
  let j₀ : Fin (Module.finrank ℝ E - 2) := ⟨0, by omega⟩
  let W := F j₀
  have hWH (t : ℝ) : W t ∈ horDistribution I γ (frenetPrincipalNormal I γ) t := by
    rw [horDistribution_def]
    exact ((isParallelInDistribution_def (orthoComplSpan U2) (F j₀)).mp (hFp j₀)).1 t
  obtain ⟨htd, hpar⟩ := isTorsionDefiningWith_and_parallel_of_finrank_eq_three hm hγus hP
    (hFs j₀) (fun t ↦ (hFo t).1 j₀) hWH
  have hWp : IsPeriodicAlong I γ ℓ W := by
    rw [isPeriodicAlong_iff_tangentSpaceCast]
    refine ⟨hγp, fun t ↦ ?_⟩
    let e0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) :=
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E - 2)) ℝ j₀
    have hΦ_eq : Φ e0 = e0 := by
      have huniq : ∀ j : Fin (Module.finrank ℝ E - 2), j = j₀ := fun j ↦ Fin.ext (by omega)
      have hdet_mat := LinearMap.det_toMatrix
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E - 2)) ℝ).toBasis Φ.toLinearMap
      rw [hdet] at hdet_mat
      have h1 : Matrix.det (LinearMap.toMatrix
          (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E - 2)) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E - 2)) ℝ).toBasis Φ.toLinearMap) =
          (Φ e0) j₀ := by
        let e1 : Fin (Module.finrank ℝ E - 2) ≃ Fin 1 := finCongr (by omega)
        rw [← Matrix.det_reindex_self e1]
        rw [Matrix.det_fin_one]
        have he0 : e1.symm 0 = j₀ := huniq _
        simp [he0, LinearMap.toMatrix_apply, e0]
      have hval : (Φ e0) j₀ = 1 := h1.symm.trans hdet_mat
      ext j
      rw [huniq j, hval]
      simp [e0, EuclideanSpace.basisFun_apply]
    have hsum_single (s : ℝ) : ∑ j : Fin (Module.finrank ℝ E - 2), e0 j • F j s = W s := by
      have huniq : Finset.univ = ({j₀} : Finset (Fin (Module.finrank ℝ E - 2))) := by
        ext j; simp [Fin.ext_iff]; omega
      rw [huniq, Finset.sum_singleton]
      simp [e0, EuclideanSpace.basisFun_apply, W]
    have h := hhol t e0
    rw [hΦ_eq, hsum_single (t + ℓ), hsum_single t] at h
    exact h
  exact ⟨W, (isFrenetCurveWith_def γ W).mpr ⟨hγ, htd⟩, hWp, hpar⟩

/-- **Remark 1.9**: If $\gamma$ is a curve with nonvanishing curvature that is a line of curvature
of $S$ and its principal normal $P = N_S(\theta)$ is a parallel rotation of $N_S$ along $H_1$, then
$\gamma$ is three-dimensional with torsion witness $H_1(\theta)$. -/
theorem isThreeDimensionalCurveWith_of_lineOfCurvature_of_parallelRotation
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    {γ : ℝ → M} (hγ : HasNonvanishingCurvature I γ)
    (σ : ImmersedHypersurfaceAlong IS S I M γ)
    (hloc : IsLineOfCurvature σ)
    {H₁ : ∀ t : ℝ, TangentSpace I (γ t)}
    (hH₁s : IsSmoothSectionAlong I γ H₁) (hH₁1 : ∀ t, ‖H₁ t‖ = 1)
    (hH₁H : ∀ t, H₁ t ∈ horDistribution I γ σ.unitNormalAlong t)
    (hH₁par : IsParallelRotationWith I γ σ.unitNormalAlong H₁)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hP_eq : frenetPrincipalNormal I γ = rotatedNormal I σ.unitNormalAlong H₁ θ) :
    IsThreeDimensionalCurveWith I γ (rotatedAxis I H₁ σ.unitNormalAlong θ) := by
  have hγus := hγ.isUnitSpeedCurve
  have hTg0 := (isLineOfCurvature_iff_geodesicTorsionVec_eq_zero hγus σ).mp hloc
  rw [isThreeDimensionalCurveWith_iff_isParallelInDistribution, isFrenetCurveWith_def, hP_eq]
  refine ⟨⟨hγ, (isTorsionDefiningWith_rotatedNormal_of_lineOfCurvature hγus
      σ.isUnitNormalAlong hH₁s hH₁1 hH₁H hH₁par hTg0 hθ).1⟩,
    isParallelInDistribution_rotatedAxis_of_lineOfCurvature hγus
      σ.isUnitNormalAlong hH₁s hH₁1 hH₁H hH₁par hTg0 hθ⟩

end ThreeDimDefinitions

/-! ### 3. Convex oriented hypersurfaces via `manifoldSecondFundamentalForm` -/

section ConvexHypersurfaceSection

variable
  {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
  {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
  {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
  [RiemannianBundle (fun x : S ↦ TangentSpace IS x)]
  [IsContMDiffRiemannianBundle IS ∞ FS (fun x : S ↦ TangentSpace IS x)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- An oriented immersed hypersurface $\sigma : S \to M$ is *convex* if its scalar second
fundamental form $\langle \mathrm{II}_\sigma(x)(v, v), N_S(x)\rangle$ is positive definite at every
point $x \in S$ (Theorem 1.3, line 123). -/
def IsConvexHypersurface (σ : OrientedHypersurface IS S I M) : Prop :=
  ∀ (x : S) (v : TangentSpace IS x), v ≠ 0 →
    0 < ⟪manifoldSecondFundamentalForm IS I σ.toFun x v v, σ.unitNormal x⟫_ℝ

theorem isConvexHypersurface_def (σ : OrientedHypersurface IS S I M) :
    IsConvexHypersurface σ ↔
      ∀ (x : S) (v : TangentSpace IS x), v ≠ 0 →
        0 < ⟪manifoldSecondFundamentalForm IS I σ.toFun x v v, σ.unitNormal x⟫_ℝ :=
  Iff.rfl

/-- Along any smooth curve $\gamma = \sigma \circ \gamma_S$ on an oriented hypersurface $\sigma$,
the normal curvature $\kappa_n$ equals the scalar second fundamental form
$\langle \mathrm{II}_\sigma(\gamma_S(t))(\gamma_S'(t), \gamma_S'(t)), N_S(\gamma_S(t))\rangle$. -/
theorem normalCurvature_eq_inner_manifoldSecondFundamentalForm
    [IS.Boundaryless] [T2Space S]
    (σ : OrientedHypersurface IS S I M)
    {γ_S : ℝ → S} (hγ_S : ContMDiff 𝓘(ℝ, ℝ) IS ∞ γ_S) (t : ℝ) :
    normalCurvature I (σ.toFun ∘ γ_S) (σ.alongCurve γ_S hγ_S).unitNormalAlong t =
      ⟪manifoldSecondFundamentalForm IS I σ.toFun (γ_S t)
          (curveVelocity IS γ_S t) (curveVelocity IS γ_S t),
        σ.unitNormal (γ_S t)⟫_ℝ := by
  have hφ : ContMDiffAt IS I 2 σ.toFun (γ_S t) :=
    (σ.contMDiff_toFun.of_le (by simp)).contMDiffAt
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) IS γ_S t := hγ_S.mdifferentiable (by simp) t
  have hW : DifferentiableAt ℝ
      (sectionCoord ℝ (F := FS) γ_S (curveVelocity IS γ_S) (γ_S t)) t :=
    (isSmoothSectionAlong_curveVelocity hγ_S).differentiableAt_sectionCoord t
  have hstar := starProjection_alongCurve_mfderiv_eq_secondFundamentalForm hφ hγd hW
  have hvel_eq : curveVelocity I (σ.toFun ∘ γ_S) =
      fun r ↦ mfderiv IS I σ.toFun (γ_S r) (curveVelocity IS γ_S r) := funext fun r ↦ by
    rw [curveVelocity_apply, curveVelocity_apply]
    exact mfderiv_comp_apply r (σ.contMDiff_toFun.mdifferentiable (by simp) (γ_S r))
      (hγ_S.mdifferentiable (by simp) r) (1 : ℝ)
  have hN_mem : σ.unitNormal (γ_S t) ∈
      (LinearMap.range (mfderiv IS I σ.toFun (γ_S t)).toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    rw [real_inner_comm]
    exact σ.inner_unitNormal_mfderiv (γ_S t) v
  rw [← hstar, ← hvel_eq, normalCurvature_def, σ.alongCurve_unitNormalAlong γ_S hγ_S t,
    Submodule.inner_starProjection_left_eq_right,
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero hN_mem (fun _ _ ↦ by simp)]

/-- Along any unit-speed curve on a convex oriented hypersurface, the normal curvature
$\kappa_n(t)$ is strictly positive everywhere. -/
theorem normalCurvature_pos_of_isConvexHypersurface
    [IS.Boundaryless] [T2Space S]
    (σ : OrientedHypersurface IS S I M) (hconv : IsConvexHypersurface σ)
    {γ_S : ℝ → S} (hγ_S : ContMDiff 𝓘(ℝ, ℝ) IS ∞ γ_S)
    (hγ : IsUnitSpeedCurve I (σ.toFun ∘ γ_S)) (t : ℝ) :
    0 < normalCurvature I (σ.toFun ∘ γ_S) (σ.alongCurve γ_S hγ_S).unitNormalAlong t := by
  rw [normalCurvature_eq_inner_manifoldSecondFundamentalForm σ hγ_S t]
  refine hconv (γ_S t) (curveVelocity IS γ_S t) fun hzero ↦ ?_
  have hvel : curveVelocity I (σ.toFun ∘ γ_S) t = 0 := by
    rw [curveVelocity_apply,
      mfderiv_comp_apply t (σ.contMDiff_toFun.mdifferentiable (by simp) (γ_S t))
        (hγ_S.mdifferentiable (by simp) t) (1 : ℝ),
      ← curveVelocity_apply, hzero, map_zero]
  have h1 := hγ.norm_curveVelocity t
  rw [hvel, norm_zero] at h1
  norm_num at h1

end ConvexHypersurfaceSection

/-! ### 4. Proof of Theorem 1.3 and Corollary 1.4 -/

section TheoremMainCor

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Core Section 6 reduction: if $\gamma$ is three-dimensional with witness $W$ and well positioned
with respect to a unit normal $N_S$, then $P$ is a parallel rotation of $N_S$ with axis
$H_1 \in \Gamma(\mathcal{H}(N_S))$ and smooth angle $\theta$ such that
$N_S(\theta) = P$, $H_1(\theta) = W$, and $\kappa_n(N_S) = \kappa \cos(\theta)$. -/
private lemma wellPositioned_parallelRotation_of_threeDim
    {γ : ℝ → M} {W : ∀ t : ℝ, TangentSpace I (γ t)}
    (h3d : IsThreeDimensionalCurveWith I γ W)
    {N_S : ∀ t : ℝ, TangentSpace I (γ t)} (hN_S : IsUnitNormalAlong I γ N_S)
    (hwp : IsWellPositioned I γ N_S W) :
    ∃ (H₁ : ∀ t : ℝ, TangentSpace I (γ t)) (θ : ℝ → ℝ),
      IsSmoothSectionAlong I γ H₁ ∧ (∀ t, ‖H₁ t‖ = 1) ∧
      (∀ t, H₁ t ∈ horDistribution I γ N_S t) ∧
      IsParallelRotationWith I γ N_S H₁ ∧
      ContDiff ℝ ∞ θ ∧
      (∀ t, N_S t = rotatedNormal I (frenetPrincipalNormal I γ) W (-θ) t) ∧
      (∀ t, rotatedNormal I N_S H₁ θ t = frenetPrincipalNormal I γ t) ∧
      (∀ t, rotatedAxis I H₁ N_S θ t = W t) ∧
      (∀ t, normalCurvature I γ N_S t = ambientCurvature I γ t * Real.cos (θ t)) := by
  obtain ⟨hF, _, _, _, _, hDE, hDW, _, hDP⟩ := (isThreeDimensionalCurveWith_def γ W).mp h3d
  have hγ := hF.hasNonvanishingCurvature
  have hγus := hγ.isUnitSpeedCurve
  have hP := hγ.isUnitNormalAlong_frenetPrincipalNormal
  obtain ⟨hWs, hW1, hWH, _⟩ := (isTorsionDefiningWith_def γ _ W).mp hF.isTorsionDefiningWith
  obtain ⟨φ, hφ_sm, hφ_eq⟩ := (isWellPositioned_iff_exists_rotatedNormal hF hN_S).mp hwp
  let θ : ℝ → ℝ := fun t ↦ -φ t
  have hθ_sm : ContDiff ℝ ∞ θ := hφ_sm.neg
  let H₁ : ∀ t : ℝ, TangentSpace I (γ t) := rotatedAxis I W (frenetPrincipalNormal I γ) φ
  have hH₁_eq : H₁ = fun t ↦ Real.cos (φ t) • W t + Real.sin (φ t) • frenetPrincipalNormal I γ t :=
    funext fun t ↦ rotatedAxis_def W (frenetPrincipalNormal I γ) φ t
  have hH₁s : IsSmoothSectionAlong I γ H₁ := by
    rw [hH₁_eq]
    exact (IsSmoothSectionAlong.smul (Real.contDiff_cos.comp hφ_sm) hWs).add
      (IsSmoothSectionAlong.smul (Real.contDiff_sin.comp hφ_sm) hP.smooth)
  have hH₁1 (t : ℝ) : ‖H₁ t‖ = 1 := norm_rotatedAxis hP.norm_eq_one hW1 hWH φ t
  have hPW (t : ℝ) : ⟪frenetPrincipalNormal I γ t, W t⟫_ℝ = 0 :=
    ((mem_horDistribution_iff).mp (hWH t)).2
  have hWP (t : ℝ) : ⟪W t, frenetPrincipalNormal I γ t⟫_ℝ = 0 := by rw [real_inner_comm, hPW t]
  have hH₁H (t : ℝ) : H₁ t ∈ horDistribution I γ N_S t := by
    rw [mem_horDistribution_iff, hφ_eq t]
    change ⟪curveVelocity I γ t, rotatedAxis I W (frenetPrincipalNormal I γ) φ t⟫_ℝ = 0 ∧
      ⟪rotatedNormal I (frenetPrincipalNormal I γ) W φ t,
        rotatedAxis I W (frenetPrincipalNormal I γ) φ t⟫_ℝ = 0
    rw [rotatedAxis_def, rotatedNormal_def]
    refine ⟨?_, ?_⟩
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        ((mem_horDistribution_iff).mp (hWH t)).1,
        real_inner_comm (frenetPrincipalNormal I γ t) (curveVelocity I γ t),
        hP.inner_curveVelocity t]
      ring
    · rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hW1 t, hP.norm_eq_one t, hWP t, hPW t]
      ring
  have hH₁par : IsParallelRotationWith I γ N_S H₁ := by
    rw [isParallelRotationWith_def, isParallelInDistribution_def]
    refine ⟨hH₁H, fun t ↦ ?_⟩
    rw [inducedCovDeriv_def, tangentialProj_horDistribution hγus hN_S]
    have hcos_d : HasDerivAt (fun s ↦ Real.cos (φ s)) (-(Real.sin (φ t) * deriv φ t)) t := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_cos (φ t)).comp t (hφ_sm.differentiable (by simp) t).hasDerivAt
    have hsin_d : HasDerivAt (fun s ↦ Real.sin (φ s)) (Real.cos (φ t) * deriv φ t) t := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_sin (φ t)).comp t (hφ_sm.differentiable (by simp) t).hasDerivAt
    have h1 := alongCurve_smul (leviCivitaConnection I M) γ W (fun s ↦ Real.cos (φ s))
      hcos_d.differentiableAt (hWs.differentiableAt_sectionCoord t)
    have h2 := alongCurve_smul (leviCivitaConnection I M) γ (frenetPrincipalNormal I γ)
      (fun s ↦ Real.sin (φ s)) hsin_d.differentiableAt (hP.smooth.differentiableAt_sectionCoord t)
    rw [hcos_d.deriv] at h1
    rw [hsin_d.deriv] at h2
    have h3 := alongCurve_add (leviCivitaConnection I M) γ
      (fun s ↦ Real.cos (φ s) • W s) (fun s ↦ Real.sin (φ s) • frenetPrincipalNormal I γ s)
      ((IsSmoothSectionAlong.smul (Real.contDiff_cos.comp hφ_sm) hWs).differentiableAt_sectionCoord
        t)
      ((IsSmoothSectionAlong.smul (Real.contDiff_sin.comp hφ_sm)
        hP.smooth).differentiableAt_sectionCoord t)
    have hDH₁ : alongCurve (leviCivitaConnection I M) γ H₁ t =
        -(Real.sin (φ t) * ambientCurvature I γ t) • curveVelocity I γ t +
          (deriv φ t + frenetCurveTorsion I γ W t) • N_S t := by
      calc alongCurve (leviCivitaConnection I M) γ H₁ t
          = alongCurve (leviCivitaConnection I M) γ
              (fun s ↦ Real.cos (φ s) • W s +
                Real.sin (φ s) • frenetPrincipalNormal I γ s) t := by
            rw [hH₁_eq]
        _ = _ := by
            rw [h3, h1, h2, hDW t, hDP t, hφ_eq t, rotatedNormal_def]
            simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul]
            module
    rw [hDH₁]
    have hEN : ⟪curveVelocity I γ t, N_S t⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact hN_S.inner_curveVelocity t
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hγus.norm_curveVelocity t, one_pow, mul_one, hN_S.inner_curveVelocity t, mul_zero, add_zero,
      hEN, mul_zero, zero_add, real_inner_self_eq_norm_sq, hN_S.norm_eq_one t, one_pow, mul_one]
    abel
  have hrotN (t : ℝ) : rotatedNormal I N_S H₁ θ t = frenetPrincipalNormal I γ t := by
    rw [rotatedNormal_def, hφ_eq t, rotatedNormal_def, hH₁_eq]
    dsimp only [θ]
    rw [Real.sin_neg, Real.cos_neg, neg_neg]
    have hsc := Real.sin_sq_add_cos_sq (φ t)
    calc Real.sin (φ t) • (Real.cos (φ t) • W t + Real.sin (φ t) • frenetPrincipalNormal I γ t) +
          Real.cos (φ t) • (-(Real.sin (φ t)) • W t + Real.cos (φ t) • frenetPrincipalNormal I γ t)
        = (Real.sin (φ t) ^ 2 + Real.cos (φ t) ^ 2) • frenetPrincipalNormal I γ t := by
          simp only [smul_add, smul_neg, neg_smul, add_smul, smul_smul]
          module
      _ = frenetPrincipalNormal I γ t := by rw [hsc, one_smul]
  have hrotA (t : ℝ) : rotatedAxis I H₁ N_S θ t = W t := by
    rw [rotatedAxis_def, hφ_eq t, rotatedNormal_def, hH₁_eq]
    dsimp only [θ]
    rw [Real.sin_neg, Real.cos_neg]
    have hsc := Real.sin_sq_add_cos_sq (φ t)
    calc Real.cos (φ t) • (Real.cos (φ t) • W t + Real.sin (φ t) • frenetPrincipalNormal I γ t) +
          -(Real.sin (φ t)) • (-(Real.sin (φ t)) • W t +
            Real.cos (φ t) • frenetPrincipalNormal I γ t)
        = (Real.sin (φ t) ^ 2 + Real.cos (φ t) ^ 2) • W t := by
          simp only [smul_add, smul_neg, neg_smul, add_smul, smul_smul]
          module
      _ = W t := by rw [hsc, one_smul]
  have hκn (t : ℝ) : normalCurvature I γ N_S t = ambientCurvature I γ t * Real.cos (θ t) := by
    rw [normalCurvature_def, hDE t, hφ_eq t, rotatedNormal_def, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      hPW t, real_inner_self_eq_norm_sq, hP.norm_eq_one t]
    simp [θ, Real.cos_neg]
  refine ⟨H₁, θ, hH₁s, hH₁1, hH₁H, hH₁par, hθ_sm, fun t ↦ ?_, hrotN, hrotA, hκn⟩
  have hneg : (-θ : ℝ → ℝ) = φ := funext fun s ↦ neg_neg (φ s)
  rw [hneg]
  exact hφ_eq t

/-- **Theorem 1.3 (`\label{mainCOR}`, forward — integer multiple of $2\pi$)**: if $\gamma$ is a
three-dimensional closed curve with $\ell$-periodic torsion witness $W$ that is a well-positioned
line of curvature of an immersed hypersurface $\sigma$ with $\ell$-periodic normal $N_S$, then
its total torsion satisfies $\int_0^\ell \tau(t)\,dt = 2n\pi$ for some $n \in \mathbb{Z}$. -/
theorem totalTorsion_eq_two_mul_int_mul_pi_of_wellPositioned_lineOfCurvature
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    {γ : ℝ → M} {ℓ : ℝ} (hγp : Function.Periodic γ ℓ)
    {W : ∀ t : ℝ, TangentSpace I (γ t)}
    (h3d : IsThreeDimensionalCurveWith I γ W) (hWp : IsPeriodicAlong I γ ℓ W)
    (σ : ImmersedHypersurfaceAlong IS S I M γ)
    (hNp : IsPeriodicAlong I γ ℓ σ.unitNormalAlong)
    (hwp : IsWellPositioned I γ σ.unitNormalAlong W)
    (hloc : IsLineOfCurvature σ) :
    ∃ n : ℤ, ∫ t in (0 : ℝ)..ℓ, frenetCurveTorsion I γ W t = 2 * (n : ℝ) * Real.pi := by
  have hF := h3d.1
  have hγ := hF.hasNonvanishingCurvature
  have hP := hγ.isUnitNormalAlong_frenetPrincipalNormal
  have hPp := hγ.isPeriodicAlong_frenetPrincipalNormal hγp
  obtain ⟨_, hW1, hWH, _⟩ := (isTorsionDefiningWith_def γ _ W).mp hF.isTorsionDefiningWith
  obtain ⟨H₁, θ, hH₁s, hH₁1, hH₁H, hH₁par, hθ_sm, hN_rot, hrotN, hrotA, _⟩ :=
    wellPositioned_parallelRotation_of_threeDim h3d σ.isUnitNormalAlong hwp
  have hclosed_neg : IsClosedRotationAngle ℓ (-θ) :=
    isClosedRotationAngle_of_periodic hPp hNp hWp hP.norm_eq_one hW1 hWH hN_rot
  have hclosed : IsClosedRotationAngle ℓ θ := by
    obtain ⟨m, hm⟩ := (isClosedRotationAngle_def ℓ (-θ)).mp hclosed_neg
    refine (isClosedRotationAngle_def ℓ θ).mpr ⟨-m, ?_⟩
    change -θ ℓ - -θ 0 = 2 * (m : ℝ) * Real.pi at hm
    push_cast
    linarith
  obtain ⟨_, n, hn⟩ := totalGeodesicTorsion_eq_two_mul_int_mul_pi_of_lineOfCurvature
    hγ.isUnitSpeedCurve σ hloc hH₁s hH₁1 hH₁H hH₁par hθ_sm hclosed
  refine ⟨n, ?_⟩
  have heq_N : rotatedNormal I σ.unitNormalAlong H₁ θ = frenetPrincipalNormal I γ := funext hrotN
  have heq_A : rotatedAxis I H₁ σ.unitNormalAlong θ = W := funext hrotA
  rw [heq_N, heq_A] at hn
  simpa only [frenetCurveTorsion_def] using hn

/-- **Theorem 1.3 (`\label{mainCOR}`, forward — vanishing under positive normal curvature)**:
under the hypotheses of Theorem 1.3, if in addition $\kappa_n(t) > 0$ along $\gamma$ (for
$\ell \ge 0$), then $\int_0^\ell \tau(t)\,dt = 0$. -/
theorem totalTorsion_eq_zero_of_normalCurvature_pos_of_wellPositioned_lineOfCurvature
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    {γ : ℝ → M} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hγp : Function.Periodic γ ℓ)
    {W : ∀ t : ℝ, TangentSpace I (γ t)}
    (h3d : IsThreeDimensionalCurveWith I γ W) (hWp : IsPeriodicAlong I γ ℓ W)
    (σ : ImmersedHypersurfaceAlong IS S I M γ)
    (hNp : IsPeriodicAlong I γ ℓ σ.unitNormalAlong)
    (hwp : IsWellPositioned I γ σ.unitNormalAlong W)
    (hloc : IsLineOfCurvature σ)
    (hκn_pos : ∀ t : ℝ, 0 < normalCurvature I γ σ.unitNormalAlong t) :
    ∫ t in (0 : ℝ)..ℓ, frenetCurveTorsion I γ W t = 0 := by
  have hF := h3d.1
  have hγ := hF.hasNonvanishingCurvature
  have hP := hγ.isUnitNormalAlong_frenetPrincipalNormal
  have hPp := hγ.isPeriodicAlong_frenetPrincipalNormal hγp
  obtain ⟨_, hW1, hWH, _⟩ := (isTorsionDefiningWith_def γ _ W).mp hF.isTorsionDefiningWith
  obtain ⟨H₁, θ, hH₁s, hH₁1, hH₁H, hH₁par, hθ_sm, hN_rot, hrotN, hrotA, hκn_eq⟩ :=
    wellPositioned_parallelRotation_of_threeDim h3d σ.isUnitNormalAlong hwp
  have hclosed_neg : IsClosedRotationAngle ℓ (-θ) :=
    isClosedRotationAngle_of_periodic hPp hNp hWp hP.norm_eq_one hW1 hWH hN_rot
  obtain ⟨m, hm⟩ := (isClosedRotationAngle_def ℓ (-θ)).mp hclosed_neg
  have hθ_sub : θ ℓ - θ 0 = 2 * ((-m : ℤ) : ℝ) * Real.pi := by
    change -θ ℓ - -θ 0 = 2 * (m : ℝ) * Real.pi at hm
    push_cast
    linarith
  have hcos_ne : ∀ t ∈ Icc (0 : ℝ) ℓ, Real.cos (θ t) ≠ 0 := fun t _ ↦ by
    have hpos := hκn_pos t
    rw [hκn_eq t] at hpos
    have hκpos := hγ.ambientCurvature_pos t
    have hcos_pos : 0 < Real.cos (θ t) := by nlinarith
    exact hcos_pos.ne'
  have hθ_eq : θ ℓ = θ 0 :=
    eq_of_continuousOn_Icc_cos_ne_zero_of_sub_eq_two_mul_int_mul_pi hℓ
      hθ_sm.continuous.continuousOn hcos_ne hθ_sub
  have hTg0 := (isLineOfCurvature_iff_geodesicTorsionVec_eq_zero hγ.isUnitSpeedCurve σ).mp hloc
  have hτ_eq := (isTorsionDefiningWith_rotatedNormal_of_lineOfCurvature hγ.isUnitSpeedCurve
    σ.isUnitNormalAlong hH₁s hH₁1 hH₁H hH₁par hTg0 hθ_sm).2
  have heq_N : rotatedNormal I σ.unitNormalAlong H₁ θ = frenetPrincipalNormal I γ := funext hrotN
  have heq_A : rotatedAxis I H₁ σ.unitNormalAlong θ = W := funext hrotA
  rw [heq_N, heq_A] at hτ_eq
  have hint : ∫ t in (0 : ℝ)..ℓ, deriv θ t = θ ℓ - θ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hθ_sm.differentiable (by simp) t).hasDerivAt)
      ((hθ_sm.continuous_deriv (by simp)).intervalIntegrable 0 ℓ)
  calc ∫ t in (0 : ℝ)..ℓ, frenetCurveTorsion I γ W t
      = ∫ t in (0 : ℝ)..ℓ, deriv θ t := intervalIntegral.integral_congr fun t _ ↦ by
          rw [frenetCurveTorsion_def, hτ_eq t]
    _ = θ ℓ - θ 0 := hint
    _ = 0 := sub_eq_zero.mpr hθ_eq

/-- **Theorem 1.3 (`\label{mainCOR}`, forward — convex oriented hypersurface)**: if $\gamma$ is a
three-dimensional closed well-positioned line of curvature of a convex oriented hypersurface
$\sigma : S \to M$ (meaning its second fundamental form is positive definite), then its total
torsion vanishes: $\int_0^\ell \tau(t)\,dt = 0$. -/
theorem totalTorsion_eq_zero_of_convex_wellPositioned_lineOfCurvature
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS} [IS.Boundaryless]
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S] [T2Space S]
    [RiemannianBundle (fun x : S ↦ TangentSpace IS x)]
    [IsContMDiffRiemannianBundle IS ∞ FS (fun x : S ↦ TangentSpace IS x)]
    (σ : OrientedHypersurface IS S I M) (hconv : IsConvexHypersurface σ)
    {γ_S : ℝ → S} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ_S : ContMDiff 𝓘(ℝ, ℝ) IS ∞ γ_S) (hγ_Sp : Function.Periodic γ_S ℓ)
    {W : ∀ t : ℝ, TangentSpace I ((σ.toFun ∘ γ_S) t)}
    (h3d : IsThreeDimensionalCurveWith I (σ.toFun ∘ γ_S) W)
    (hWp : IsPeriodicAlong I (σ.toFun ∘ γ_S) ℓ W)
    (hwp : IsWellPositioned I (σ.toFun ∘ γ_S) (σ.alongCurve γ_S hγ_S).unitNormalAlong W)
    (hloc : IsLineOfCurvature (σ.alongCurve γ_S hγ_S)) :
    ∫ t in (0 : ℝ)..ℓ, frenetCurveTorsion I (σ.toFun ∘ γ_S) W t = 0 := by
  have hγp : Function.Periodic (σ.toFun ∘ γ_S) ℓ := fun t ↦ congrArg σ.toFun (hγ_Sp t)
  have hNp : IsPeriodicAlong I (σ.toFun ∘ γ_S) ℓ (σ.alongCurve γ_S hγ_S).unitNormalAlong := by
    rw [isPeriodicAlong_def]
    intro t
    dsimp only
    rw [σ.alongCurve_unitNormalAlong γ_S hγ_S (t + ℓ), σ.alongCurve_unitNormalAlong γ_S hγ_S t]
    change TotalSpace.mk' E (σ.toFun (γ_S (t + ℓ))) (σ.unitNormal (γ_S (t + ℓ))) =
      TotalSpace.mk' E (σ.toFun (γ_S t)) (σ.unitNormal (γ_S t))
    rw [hγ_Sp t]
  exact totalTorsion_eq_zero_of_normalCurvature_pos_of_wellPositioned_lineOfCurvature
    hℓ hγp h3d hWp (σ.alongCurve γ_S hγ_S) hNp hwp hloc
    (normalCurvature_pos_of_isConvexHypersurface σ hconv hγ_S
      h3d.1.hasNonvanishingCurvature.isUnitSpeedCurve)

section ConverseMainCor

variable [I.Boundaryless] [T2Space M]

/-- **Theorem 1.3 (`\label{mainCOR}`, converse for open curves)**: if $\gamma$ is a
three-dimensional curve with witness $W$, then there exists an orientable hypersurface $\sigma$ in
which $\gamma$ is a well-positioned line of curvature. -/
theorem exists_orientable_hypersurface_wellPositioned_lineOfCurvature_open
    {γ : ℝ → M} {W : ∀ t : ℝ, TangentSpace I (γ t)}
    (h3d : IsThreeDimensionalCurveWith I γ W) :
    ∃ (Ω : TopologicalSpace.Opens (TubeCoord (Module.finrank ℝ E - 2))),
      Orientable (tubeModel (Module.finrank ℝ E - 2)) Ω ∧
      ∃ σ : ImmersedHypersurfaceAlong (tubeModel (Module.finrank ℝ E - 2)) Ω I M γ,
        IsLineOfCurvature σ ∧ IsWellPositioned I γ σ.unitNormalAlong W := by
  obtain ⟨hF, hWpar⟩ := isThreeDimensionalCurveWith_iff_isParallelInDistribution.mp h3d
  have hγ := hF.hasNonvanishingCurvature
  obtain ⟨Ω, hΩ, σ, hloc, hσN⟩ :=
    exists_orientable_hypersurface_lineOfCurvature_open hγ.isUnitSpeedCurve
      hγ.isUnitNormalAlong_frenetPrincipalNormal hF.isTorsionDefiningWith hWpar
  refine ⟨Ω, hΩ, σ, hloc, ?_⟩
  rw [hσN]
  exact isWellPositioned_rotatedNormal _

/-- **Theorem 1.3 (`\label{mainCOR}`, converse for closed curves on an orientable manifold)**:
if $M$ is orientable, $\gamma$ is a closed ($\ell$-periodic, $\ell > 0$) three-dimensional curve
with $\ell$-periodic torsion witness $W$ and $\int_0^\ell \tau(t)\,dt = 2n\pi$, then there exists
an orientable closed-base hypersurface $\sigma$ in which $\gamma$ is a closed well-positioned line
of curvature. -/
theorem exists_orientable_hypersurface_wellPositioned_lineOfCurvature_closed
    [Orientable I M] {γ : ℝ → M} {ℓ : ℝ} (hℓ : 0 < ℓ) (hγp : Function.Periodic γ ℓ)
    {W : ∀ t : ℝ, TangentSpace I (γ t)}
    (h3d : IsThreeDimensionalCurveWith I γ W) (hWp : IsPeriodicAlong I γ ℓ W)
    (htotal : ∃ n : ℤ, ∫ t in (0 : ℝ)..ℓ, frenetCurveTorsion I γ W t = 2 * (n : ℝ) * Real.pi) :
    let k := Module.finrank ℝ E - 2
    ∃ (φ : EuclideanSpace ℝ (Fin k) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin k))⟯ EuclideanSpace ℝ (Fin k))
      (Ω : TopologicalSpace.Opens (SmoothMappingTorus φ)),
      Orientable (tubeModel k) Ω ∧
      ∃ σ : ImmersedHypersurfaceAlong (tubeModel k) Ω I M γ,
        Function.Periodic σ.curveIn ℓ ∧ IsLineOfCurvature σ ∧
        IsWellPositioned I γ σ.unitNormalAlong W := by
  obtain ⟨hF, hWpar⟩ := isThreeDimensionalCurveWith_iff_isParallelInDistribution.mp h3d
  have hγ := hF.hasNonvanishingCurvature
  obtain ⟨φ, Ω, hΩ, σ, hper, hloc, hσN⟩ :=
    exists_orientable_hypersurface_lineOfCurvature_closed_of_orientable hℓ hγ.isUnitSpeedCurve hγp
      hγ.isUnitNormalAlong_frenetPrincipalNormal (hγ.isPeriodicAlong_frenetPrincipalNormal hγp)
      hF.isTorsionDefiningWith hWp hWpar (by simpa only [frenetCurveTorsion_def] using htotal)
  refine ⟨φ, Ω, hΩ, σ, hper, hloc, ?_⟩
  rw [hσN]
  exact isWellPositioned_rotatedNormal _

/-- **Theorem 1.3 (`\label{mainCOR}`, converse for closed curves in dimension $3$, without ambient
orientability)**: in any $3$-manifold $M$ (orientable or not), if $\gamma$ is a closed
($\ell$-periodic, $\ell > 0$) three-dimensional curve with $\ell$-periodic witness $W$ and
$\int_0^\ell \tau(t)\,dt = 2n\pi$, then there exists an orientable closed-base surface in which
$\gamma$ is a closed well-positioned line of curvature. -/
theorem exists_orientable_hypersurface_wellPositioned_lineOfCurvature_closed_dim_three
    (hm : Module.finrank ℝ E = 3)
    {γ : ℝ → M} {ℓ : ℝ} (hℓ : 0 < ℓ) (hγp : Function.Periodic γ ℓ)
    {W : ∀ t : ℝ, TangentSpace I (γ t)}
    (h3d : IsThreeDimensionalCurveWith I γ W) (hWp : IsPeriodicAlong I γ ℓ W)
    (htotal : ∃ n : ℤ, ∫ t in (0 : ℝ)..ℓ, frenetCurveTorsion I γ W t = 2 * (n : ℝ) * Real.pi) :
    let k := Module.finrank ℝ E - 2
    let φ : EuclideanSpace ℝ (Fin k) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin k))⟯ EuclideanSpace ℝ (Fin k) :=
      (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin k))).toContinuousLinearEquiv.toDiffeomorph
    ∃ (Ω : TopologicalSpace.Opens (SmoothMappingTorus φ)),
      Orientable (tubeModel k) Ω ∧
      ∃ σ : ImmersedHypersurfaceAlong (tubeModel k) Ω I M γ,
        Function.Periodic σ.curveIn ℓ ∧ IsLineOfCurvature σ ∧
        IsWellPositioned I γ σ.unitNormalAlong W := by
  obtain ⟨hF, hWpar⟩ := isThreeDimensionalCurveWith_iff_isParallelInDistribution.mp h3d
  have hγ := hF.hasNonvanishingCurvature
  obtain ⟨Ω, hΩ, σ, hper, hloc, hσN⟩ :=
    exists_orientable_hypersurface_lineOfCurvature_closed_dim_three hm hℓ hγ.isUnitSpeedCurve hγp
      hγ.isUnitNormalAlong_frenetPrincipalNormal (hγ.isPeriodicAlong_frenetPrincipalNormal hγp)
      hF.isTorsionDefiningWith hWp hWpar (by simpa only [frenetCurveTorsion_def] using htotal)
  refine ⟨Ω, hΩ, σ, hper, hloc, ?_⟩
  rw [hσN]
  exact isWellPositioned_rotatedNormal _

end ConverseMainCor

/-! ### 5. Corollary 1.4 ($\dim M = 3$) -/

/-- **Corollary 1.4 (forward — integer multiple of $2\pi$)**: if $\dim M = 3$ and $\gamma$ is a
closed Frenet curve (with $\ell$-periodic torsion witness $W$) that is a line of curvature of an
immersed surface $\sigma$ with $\ell$-periodic normal $N_S$, then its total torsion is an integer
multiple of $2\pi$. -/
theorem totalTorsion_eq_two_mul_int_mul_pi_dim_three
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    (hm : Module.finrank ℝ E = 3)
    {γ : ℝ → M} {ℓ : ℝ} (hγp : Function.Periodic γ ℓ)
    {W : ∀ t : ℝ, TangentSpace I (γ t)}
    (hF : IsFrenetCurveWith I γ W) (hWp : IsPeriodicAlong I γ ℓ W)
    (σ : ImmersedHypersurfaceAlong IS S I M γ)
    (hNp : IsPeriodicAlong I γ ℓ σ.unitNormalAlong)
    (hloc : IsLineOfCurvature σ) :
    ∃ n : ℤ, ∫ t in (0 : ℝ)..ℓ, frenetCurveTorsion I γ W t = 2 * (n : ℝ) * Real.pi :=
  totalTorsion_eq_two_mul_int_mul_pi_of_wellPositioned_lineOfCurvature hγp
    (isThreeDimensionalCurveWith_of_finrank_eq_three hm hF) hWp σ hNp
    (isWellPositioned_of_finrank_eq_three hm hF σ.isUnitNormalAlong) hloc

/-- **Corollary 1.4 (forward — convex surface)**: if $\dim M = 3$ and $\gamma$ is a closed Frenet
curve that is a line of curvature of a convex oriented surface $\sigma : S \to M$, then its total
torsion vanishes. -/
theorem totalTorsion_eq_zero_of_convex_dim_three
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS} [IS.Boundaryless]
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S] [T2Space S]
    [RiemannianBundle (fun x : S ↦ TangentSpace IS x)]
    [IsContMDiffRiemannianBundle IS ∞ FS (fun x : S ↦ TangentSpace IS x)]
    (hm : Module.finrank ℝ E = 3)
    (σ : OrientedHypersurface IS S I M) (hconv : IsConvexHypersurface σ)
    {γ_S : ℝ → S} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hγ_S : ContMDiff 𝓘(ℝ, ℝ) IS ∞ γ_S) (hγ_Sp : Function.Periodic γ_S ℓ)
    {W : ∀ t : ℝ, TangentSpace I ((σ.toFun ∘ γ_S) t)}
    (hF : IsFrenetCurveWith I (σ.toFun ∘ γ_S) W)
    (hWp : IsPeriodicAlong I (σ.toFun ∘ γ_S) ℓ W)
    (hloc : IsLineOfCurvature (σ.alongCurve γ_S hγ_S)) :
    ∫ t in (0 : ℝ)..ℓ, frenetCurveTorsion I (σ.toFun ∘ γ_S) W t = 0 :=
  totalTorsion_eq_zero_of_convex_wellPositioned_lineOfCurvature σ hconv hℓ hγ_S hγ_Sp
    (isThreeDimensionalCurveWith_of_finrank_eq_three hm hF) hWp
    (isWellPositioned_of_finrank_eq_three hm hF (σ.alongCurve γ_S hγ_S).isUnitNormalAlong) hloc

/-- **Corollary 1.4 (converse)**: if $\dim M = 3$ and $\gamma$ is a closed Frenet curve with
$\ell$-periodic torsion witness $W$ whose total torsion is an integer multiple of $2\pi$, then
there exists an orientable surface in which $\gamma$ is a closed line of curvature. -/
theorem exists_orientable_surface_lineOfCurvature_dim_three
    [I.Boundaryless] [T2Space M]
    (hm : Module.finrank ℝ E = 3)
    {γ : ℝ → M} {ℓ : ℝ} (hℓ : 0 < ℓ) (hγp : Function.Periodic γ ℓ)
    {W : ∀ t : ℝ, TangentSpace I (γ t)}
    (hF : IsFrenetCurveWith I γ W) (hWp : IsPeriodicAlong I γ ℓ W)
    (htotal : ∃ n : ℤ, ∫ t in (0 : ℝ)..ℓ, frenetCurveTorsion I γ W t = 2 * (n : ℝ) * Real.pi) :
    let k := Module.finrank ℝ E - 2
    let φ : EuclideanSpace ℝ (Fin k) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin k))⟯ EuclideanSpace ℝ (Fin k) :=
      (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin k))).toContinuousLinearEquiv.toDiffeomorph
    ∃ (Ω : TopologicalSpace.Opens (SmoothMappingTorus φ)),
      Orientable (tubeModel k) Ω ∧
      ∃ σ : ImmersedHypersurfaceAlong (tubeModel k) Ω I M γ,
        Function.Periodic σ.curveIn ℓ ∧ IsLineOfCurvature σ := by
  obtain ⟨Ω, hΩ, σ, hper, hloc, _⟩ :=
    exists_orientable_hypersurface_wellPositioned_lineOfCurvature_closed_dim_three hm hℓ hγp
      (isThreeDimensionalCurveWith_of_finrank_eq_three hm hF) hWp htotal
  exact ⟨Ω, hΩ, σ, hper, hloc⟩

end TheoremMainCor

end Papers.arxiv_2308_12684
