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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2308_12684.ClosedTube
public import Papers.arxiv_2308_12684.RotatingNormal

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Orientation.OpenSubset
import TauCeti.Geometry.Manifold.Orientation.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Proof of Theorem 1.8: Total Geodesic Torsion and Parallel Rotations

This module formalizes Section 5 and Theorem 1.8 of
Matteo Raffaelli, *Total torsion of three-dimensional lines of curvature* (`arXiv:2308.12684`):

1. **Forward direction of Theorem 1.8**
   (`totalGeodesicTorsion_eq_two_mul_int_mul_pi_of_lineOfCurvature`,
   `totalGeodesicTorsion_eq_two_mul_int_mul_pi_of_sign_witness`):
   if $\gamma$ is a unit-speed line of curvature of an immersed hypersurface $S$ with unit normal
   $N_S$, and $N_S(\theta) = -\sin(\theta) H_1 + \cos(\theta) N_S$ is a parallel rotation of $N_S$,
   then $N_S(\theta)$ is torsion-defining with $T_g(\theta) = \theta' H_1(\theta)$, so
   $\tau_g(\theta) = \pm \theta'$. In particular, when the rotation is closed
   ($\theta(\ell) - \theta(0) = 2n\pi$), the total geodesic torsion satisfies
   $$\int_0^\ell \tau_g(\theta)(t)\,dt = 2k\pi \quad \text{for some } k \in \mathbb{Z}.$$
2. **Converse of Theorem 1.8 — open curve**
   (`exists_orientable_hypersurface_lineOfCurvature_open`):
   if $N$ is torsion-defining along $\gamma$ with witness $W$ parallel in $\mathcal{H}(N)$, then
   setting $\theta(t) = -\int_0^t \tau_g(s)\,ds$ produces a smooth normal exponential tube
   $\sigma : \Omega \to M$ on an open orientable (`TauCeti.Orientable`) neighborhood
   $\Omega \subseteq \mathbb{R} \times \mathbb{R}^{m-2}$ of $\mathbb{R} \times \{0\}$ in which
   $\gamma$ is a line of curvature with unit normal $N(\theta)$.
3. **Converse of Theorem 1.8 — closed curve**
   (`exists_orientable_hypersurface_lineOfCurvature_closed`,
   `exists_orientable_hypersurface_lineOfCurvature_closed_of_orientable`,
   `exists_orientable_hypersurface_lineOfCurvature_closed_dim_three`):
   when $\gamma$ is $\ell$-periodic ($\ell > 0$), $N$ and $W$ are $\ell$-periodic along $\gamma$,
   $W$ is parallel in $\mathcal{H}(N)$, and $\int_0^\ell \tau_g(t)\,dt \in 2\pi\mathbb{Z}$:
   - on **any** Riemannian manifold $M$ (`exists_orientable_hypersurface_lineOfCurvature_closed`,
     without ambient orientability), the parallel-transport holonomy $\Phi_F$ of
     $(E \oplus N \oplus W)^\perp$ over $[0, \ell]$ has determinant $\pm 1$. When
     $\det \Phi_F = +1$, the rotated normal tube with $N(\theta)$ and
     $\theta(t) = -\int_0^t \tau_g(s)\,ds$ descends to an orientable mapping torus. When
     $\det \Phi_F = -1$, splitting off a unit $(-1)$-eigensection $G_0$ in
     $(E \oplus N \oplus W)^\perp$ yields an anti-periodic unit normal ($G_0(t+\ell) = -G_0(t)$)
     with $T_g(G_0) \equiv 0$, while the remaining frame $(N, W, G_{\mathrm{tail}})$ has holonomy
     of determinant $+1$, producing a one-sided orientable immersed hypersurface in $M$ realizing
     $\gamma$ as a closed line of curvature.
   - on any orientable Riemannian manifold $M$ (`TauCeti.Orientable I M`) of dimension $m \ge 3$
     (`exists_orientable_hypersurface_lineOfCurvature_closed_of_orientable`), we always have
     $\det \Phi_F = +1$, so the realized hypersurface additionally has unit normal $N(\theta)$.
   - when $\dim M = 3$ (`exists_orientable_hypersurface_lineOfCurvature_closed_dim_three`), the
     complementary rank is $0$, so no ambient orientability assumption is needed and the tube
     descends directly to an orientable open neighborhood of the zero section in
     `SmoothMappingTorus (Diffeomorph.refl _)` with unit normal $N(\theta)$.
4. **Flat $\mathbb{R}^4$ witness for Remark 1.7(2)**
   (`exists_closed_curve_nonclosed_rotation_fin_four`):
   constructs a unit-speed $2\pi$-periodic circle in flat $\mathbb{R}^4$ with $2\pi$-periodic unit
   normals $N, Z$ and a smooth unit axis $H \in \Gamma(\mathcal{H}(N))$ satisfying
   $H(t + 2\pi) = -H(t)$ and $Z(t) = -\sin(\theta(t)) H(t) + \cos(\theta(t)) N(t)$ with
   $\theta(t) = (\pi/2)\cos(t/2)$, so $\theta(2\pi) - \theta(0) = -\pi \notin 2\pi\mathbb{Z}$.

## Main declarations

* `geodesicTorsionVec_rotatedNormal_of_lineOfCurvature`: $T_g(\theta) = \theta' H_1(\theta)$.
* `totalGeodesicTorsion_eq_two_mul_int_mul_pi_of_lineOfCurvature`: Theorem 1.8 (forward).
* `geodesicTorsionVec_rotatedNormal_eq_zero_of_neg_integral`: $T_g(\theta) = 0$ for
  $\theta(t) = -\int_0^t \tau_g$.
* `exists_orientable_hypersurface_lineOfCurvature_open`: Theorem 1.8 (converse, open curve).
* `exists_orientable_hypersurface_lineOfCurvature_closed`: Theorem 1.8 (converse, closed curve on
  an arbitrary Riemannian manifold $M$).
* `exists_orientable_hypersurface_lineOfCurvature_closed_of_orientable`: Theorem 1.8 (converse,
  closed curve on an orientable ambient manifold $M$ with unit normal $N(\theta)$).
* `exists_orientable_hypersurface_lineOfCurvature_closed_dim_three`: Theorem 1.8 (converse, closed
  curve in dimension $3$ without ambient orientability).
* `exists_closed_curve_nonclosed_rotation_fin_four`: concrete counterexample in flat $\mathbb{R}^4$
  showing that periodicity of the axis $H(N, Z)$ is required in Remark 1.7(2).

## Source correspondence

* `\label{mainTHM}` and `\label{ProofTheorem}` (`arXiv:2308.12684`, Theorem 1.8 and Section 5):
  `geodesicTorsionVec_rotatedNormal_of_lineOfCurvature`,
  `totalGeodesicTorsion_eq_two_mul_int_mul_pi_of_lineOfCurvature`,
  `geodesicTorsionVec_rotatedNormal_eq_zero_of_neg_integral`,
  `exists_orientable_hypersurface_lineOfCurvature_open`,
  `exists_orientable_hypersurface_lineOfCurvature_closed`,
  `exists_orientable_hypersurface_lineOfCurvature_closed_of_orientable`,
  `exists_orientable_hypersurface_lineOfCurvature_closed_dim_three`.
* Remark 1.7(2) (`arXiv:2308.12684`, Section 1, p. 2):
  `exists_closed_curve_nonclosed_rotation_fin_four`.

## Formalization notes

* **Unconditional Theorem 1.8 vs. rotated-normal realizations in $\dim M \ge 4$
  (`arXiv:2308.12684`, Theorem 1.8 & Section 5)**: Theorem 1.8 holds unconditionally on any
  Riemannian manifold $M$ (`exists_orientable_hypersurface_lineOfCurvature_closed`), via one-sided
  orientable hypersurfaces when the parallel-transport holonomy in $(E \oplus N \oplus W)^\perp$
  has determinant $-1$. By contrast, realizations whose unit normal is the co-oriented rotated
  normal $N(\theta)$ (`exists_orientable_hypersurface_lineOfCurvature_closed_of_orientable`)
  require ambient orientability `[Orientable I M]` when $\dim M \ge 4$ (in dimension $3$,
  `exists_orientable_hypersurface_lineOfCurvature_closed_dim_three` gives $N(\theta)$ without
  ambient orientability).
* **Periodicity of the axis field in Remark 1.7(2) (`arXiv:2308.12684`, Section 1, p. 2)**:
  see `exists_closed_curve_nonclosed_rotation_fin_four` and `isClosedRotationAngle_of_periodic`.
-/

public section

open Bundle CovariantDerivative Filter Function Metric Module Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2308_12684

section TheoremMainForward

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma orthonormal_velocity_unitNormal {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N) (s : ℝ) :
    Orthonormal ℝ (fun i : Fin 2 ↦ (![curveVelocity I γ, N] : Fin 2 → _) i s) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · simp [hγ.norm_curveVelocity s]
  · simp [real_inner_comm, hN.inner_curveVelocity s]
  · simp [hN.inner_curveVelocity s]
  · simp [hN.norm_eq_one s]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma finrank_ge_three_of_unit_mem_horDistribution {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N W : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    (hW1 : ∀ t, ‖W t‖ = 1) (hWH : ∀ t, W t ∈ horDistribution I γ N t) :
    3 ≤ Module.finrank ℝ E := by
  have hE_orth : ⟪curveVelocity I γ 0, W 0⟫_ℝ = 0 := ((mem_horDistribution_iff).mp (hWH 0)).1
  have hN_orth : ⟪N 0, W 0⟫_ℝ = 0 := ((mem_horDistribution_iff).mp (hWH 0)).2
  have hon3 : Orthonormal ℝ ![curveVelocity I γ 0, N 0, W 0] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [hγ.norm_curveVelocity 0]
    · simp [real_inner_comm, hN.inner_curveVelocity 0]
    · simp [hE_orth]
    · simp [hN.inner_curveVelocity 0]
    · simp [hN.norm_eq_one 0]
    · simp [hN_orth]
    · rw [real_inner_comm]; simp [hE_orth]
    · rw [real_inner_comm]; simp [hN_orth]
    · simp [hW1 0]
  have hle := hon3.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin, TauCeti.finrank_tangentSpace (I := I) (γ 0)] at hle
  exact hle

/-- **Core identity in Section 5 (lines 303–305)**: if $T_g(N_S) \equiv 0$ and $H_1$ is parallel in
$\mathcal{H}(N_S)$, then the geodesic torsion vector of the rotated normal $N_S(\theta)$ equals
$\theta' H_1(\theta)$. -/
theorem geodesicTorsionVec_rotatedNormal_of_lineOfCurvature
    {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N_S H₁ : ∀ t : ℝ, TangentSpace I (γ t)} (hN_S : IsUnitNormalAlong I γ N_S)
    (hH₁s : IsSmoothSectionAlong I γ H₁) (hH₁1 : ∀ t, ‖H₁ t‖ = 1)
    (hH₁H : ∀ t, H₁ t ∈ horDistribution I γ N_S t)
    (hH₁par : IsParallelRotationWith I γ N_S H₁)
    (hTg0 : ∀ t, geodesicTorsionVec I γ N_S t = 0)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (t : ℝ) :
    geodesicTorsionVec I γ (rotatedNormal I N_S H₁ θ) t =
      deriv θ t • rotatedAxis I H₁ N_S θ t := by
  let U : Fin 2 → ∀ s : ℝ, TangentSpace I (γ s) := ![curveVelocity I γ, N_S]
  have hhor : horDistribution I γ N_S = orthoComplSpan U := horDistribution_def γ N_S
  have hUs : ∀ i : Fin 2, IsSmoothSectionAlong I γ (U i) := fun i ↦ by
    fin_cases i
    · exact isSmoothSectionAlong_curveVelocity hγ.contMDiff
    · exact hN_S.smooth
  have hUo : ∀ s, Orthonormal ℝ (fun i : Fin 2 ↦ U i s) :=
    orthonormal_velocity_unitNormal hγ hN_S
  have hH₁U : ∀ s, H₁ s ∈ orthoComplSpan U s := fun s ↦ by
    rw [← congrFun hhor s]
    exact hH₁H s
  have hm3 : 3 ≤ Module.finrank ℝ E :=
    finrank_ge_three_of_unit_mem_horDistribution hγ hN_S hH₁1 hH₁H
  obtain ⟨H_fr, hHs, hHo, hHU, hH0⟩ :=
    exists_orthonormalFrame_orthoComplSpan_cons hγ.contMDiff hUs hUo hH₁s hH₁1 hH₁U
  have hHH : ∀ s j, H_fr j s ∈ horDistribution I γ N_S s := fun s j ↦ by
    rw [congrFun hhor s]
    exact hHU s j
  let j₀ : Fin (Module.finrank ℝ E - 2) := ⟨0, by omega⟩
  have hfr0 : H_fr j₀ = H₁ := hH0 (by omega)
  have hrot := (frameRotation_curvatureVecs hγ hN_S hHs hHo hHH hθ hm3 t).2.2
  have hγd := hγ.contMDiff.mdifferentiable (by simp) t
  have hμ0 (j : Fin (Module.finrank ℝ E - 2)) (hj : j ≠ j₀) :
      ⟪alongCurve (leviCivitaConnection I M) γ (H_fr j) t, H_fr j₀ t⟫_ℝ = 0 := by
    have h0 : (fun s ↦ ⟪H_fr j s, H_fr j₀ s⟫_ℝ) = fun _ ↦ 0 :=
      funext fun s ↦ (hHo s).2 hj
    have hd := (isMetricCompatible_leviCivitaConnection (I := I)
      (M := M)).hasDerivAt_inner_alongCurve hγd
        ((hHs j).differentiableAt_sectionCoord t) ((hHs j₀).differentiableAt_sectionCoord t)
    have hconst : HasDerivAt (fun s ↦ ⟪H_fr j s, H_fr j₀ s⟫_ℝ) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall (congrFun h0))
    have hsum := hd.unique hconst
    have hDH1_par : tangentialProj (horDistribution I γ N_S)
        (alongCurve (leviCivitaConnection I M) γ (H_fr j₀)) t = 0 := by
      have hp := ((isParallelInDistribution_def (horDistribution I γ N_S) H₁).mp
        ((isParallelRotationWith_def γ N_S H₁).mp hH₁par)).2 t
      rw [inducedCovDeriv_def, ← hfr0] at hp
      exact hp
    have hD1_Hj : ⟪H_fr j t, alongCurve (leviCivitaConnection I M) γ (H_fr j₀) t⟫_ℝ = 0 := by
      rw [real_inner_comm, ← inner_tangentialProj_eq_self_of_mem (hHH t j), hDH1_par,
        inner_zero_left]
    linarith
  have hsum0 :
      ∑ j ∈ Finset.univ.erase j₀,
        (⟪geodesicTorsionVec I γ N_S t, H_fr j t⟫_ℝ * Real.cos (θ t) -
          ⟪alongCurve (leviCivitaConnection I M) γ (H_fr j) t, H_fr j₀ t⟫_ℝ *
            Real.sin (θ t)) • rotatedFrame I H_fr N_S θ hm3 j t = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hTg0 t, inner_zero_left, hμ0 j (Finset.ne_of_mem_erase hj)]
      simp
  rw [hfr0] at hrot
  dsimp only at hrot
  rw [hrot, hTg0 t, inner_zero_left, add_zero, show
      ∑ j ∈ Finset.univ.erase j₀,
        (⟪(0 : TangentSpace I (γ t)), H_fr j t⟫_ℝ * Real.cos (θ t) -
          ⟪alongCurve (leviCivitaConnection I M) γ (H_fr j) t, H₁ t⟫_ℝ *
            Real.sin (θ t)) • rotatedFrame I H_fr N_S θ hm3 j t = 0 by
      simpa only [hfr0, hTg0 t] using hsum0, add_zero, rotatedFrame_zero, hfr0]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The rotated axis $H_1(\theta) = \cos(\theta) H_1 + \sin(\theta) N$ has unit norm whenever
$H_1 \in \mathcal{H}(N)$ and $N$ are pointwise unit vectors. -/
theorem norm_rotatedAxis {γ : ℝ → M} {N H₁ : ∀ t : ℝ, TangentSpace I (γ t)}
    (hN1 : ∀ t, ‖N t‖ = 1) (hH₁1 : ∀ t, ‖H₁ t‖ = 1)
    (hH₁H : ∀ t, H₁ t ∈ horDistribution I γ N t) (θ : ℝ → ℝ) (t : ℝ) :
    ‖rotatedAxis I H₁ N θ t‖ = 1 := by
  have hNH : ⟪N t, H₁ t⟫_ℝ = 0 := ((mem_horDistribution_iff).mp (hH₁H t)).2
  have hHN : ⟪H₁ t, N t⟫_ℝ = 0 := by rw [real_inner_comm, hNH]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow, ← real_inner_self_eq_norm_sq, rotatedAxis_def, inner_add_left,
    inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hH₁1 t, hN1 t, hHN, hNH]
  nlinarith [Real.sin_sq_add_cos_sq (θ t)]

/-- When $T_g(\theta) = \theta' H_1(\theta)$, the rotated normal $N_S(\theta)$ is torsion-defining
with witness $H_1(\theta)$ and geodesic torsion $\theta'$. -/
theorem isTorsionDefiningWith_rotatedNormal_of_lineOfCurvature
    {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N_S H₁ : ∀ t : ℝ, TangentSpace I (γ t)} (hN_S : IsUnitNormalAlong I γ N_S)
    (hH₁s : IsSmoothSectionAlong I γ H₁) (hH₁1 : ∀ t, ‖H₁ t‖ = 1)
    (hH₁H : ∀ t, H₁ t ∈ horDistribution I γ N_S t)
    (hH₁par : IsParallelRotationWith I γ N_S H₁)
    (hTg0 : ∀ t, geodesicTorsionVec I γ N_S t = 0)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    IsTorsionDefiningWith I γ (rotatedNormal I N_S H₁ θ) (rotatedAxis I H₁ N_S θ) ∧
      ∀ t : ℝ, geodesicTorsion I γ (rotatedNormal I N_S H₁ θ) (rotatedAxis I H₁ N_S θ) t =
        deriv θ t := by
  have haxis_eq : rotatedAxis I H₁ N_S θ =
      fun t ↦ Real.cos (θ t) • H₁ t + Real.sin (θ t) • N_S t :=
    funext fun t ↦ rotatedAxis_def H₁ N_S θ t
  have haxis_s : IsSmoothSectionAlong I γ (rotatedAxis I H₁ N_S θ) := by
    rw [haxis_eq]
    exact (IsSmoothSectionAlong.smul (Real.contDiff_cos.comp hθ) hH₁s).add
      (IsSmoothSectionAlong.smul (Real.contDiff_sin.comp hθ) hN_S.smooth)
  have haxis_1 (t : ℝ) : ‖rotatedAxis I H₁ N_S θ t‖ = 1 :=
    norm_rotatedAxis hN_S.norm_eq_one hH₁1 hH₁H θ t
  have haxis_H (t : ℝ) :
      rotatedAxis I H₁ N_S θ t ∈ horDistribution I γ (rotatedNormal I N_S H₁ θ) t :=
    ((isParallelInDistribution_def _ _).mp
      (isParallelInDistribution_rotatedAxis_of_lineOfCurvature hγ hN_S hH₁s hH₁1 hH₁H hH₁par
        hTg0 hθ)).1 t
  refine ⟨(isTorsionDefiningWith_def γ _ _).mpr ⟨haxis_s, haxis_1, haxis_H, fun t ↦
      ⟨deriv θ t, geodesicTorsionVec_rotatedNormal_of_lineOfCurvature hγ hN_S hH₁s hH₁1 hH₁H
        hH₁par hTg0 hθ t⟩⟩, fun t ↦ ?_⟩
  rw [geodesicTorsion_def,
    geodesicTorsionVec_rotatedNormal_of_lineOfCurvature hγ hN_S hH₁s hH₁1 hH₁H hH₁par hTg0 hθ t,
    real_inner_smul_left, real_inner_self_eq_norm_sq, haxis_1 t, one_pow, mul_one]

/-- **Theorem 1.8 (`\label{mainTHM}`, forward direction)**: if $\gamma$ is a line of curvature of
an immersed hypersurface $\sigma$ with unit normal $N_S$, and $N_S(\theta)$ is a closed parallel
rotation of $N_S$ along $H_1$ over $[0, \ell]$, then $N_S(\theta)$ is torsion-defining and its
total geodesic torsion satisfies $\int_0^\ell \tau_g(\theta)\,dt = 2n\pi$ for some
$n \in \mathbb{Z}$ (for the canonical witness $H_1(\theta)$, and also for its opposite
$-H_1(\theta)$). -/
theorem totalGeodesicTorsion_eq_two_mul_int_mul_pi_of_lineOfCurvature
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    (σ : ImmersedHypersurfaceAlong IS S I M γ)
    (hloc : IsLineOfCurvature σ)
    {H₁ : ∀ t : ℝ, TangentSpace I (γ t)}
    (hH₁s : IsSmoothSectionAlong I γ H₁) (hH₁1 : ∀ t, ‖H₁ t‖ = 1)
    (hH₁H : ∀ t, H₁ t ∈ horDistribution I γ σ.unitNormalAlong t)
    (hH₁par : IsParallelRotationWith I γ σ.unitNormalAlong H₁)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {ℓ : ℝ} (hclosed : IsClosedRotationAngle ℓ θ) :
    IsTorsionDefiningWith I γ (rotatedNormal I σ.unitNormalAlong H₁ θ)
        (rotatedAxis I H₁ σ.unitNormalAlong θ) ∧
      ∃ n : ℤ,
        ∫ t in (0 : ℝ)..ℓ,
          geodesicTorsion I γ (rotatedNormal I σ.unitNormalAlong H₁ θ)
            (rotatedAxis I H₁ σ.unitNormalAlong θ) t =
        2 * (n : ℝ) * Real.pi := by
  have hTg0 : ∀ t, geodesicTorsionVec I γ σ.unitNormalAlong t = 0 :=
    (isLineOfCurvature_iff_geodesicTorsionVec_eq_zero hγ σ).mp hloc
  obtain ⟨htd, hτ⟩ := isTorsionDefiningWith_rotatedNormal_of_lineOfCurvature hγ
    σ.isUnitNormalAlong hH₁s hH₁1 hH₁H hH₁par hTg0 hθ
  obtain ⟨n, hn⟩ := (isClosedRotationAngle_def ℓ θ).mp hclosed
  refine ⟨htd, n, ?_⟩
  have hcont : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
  have hint : ∫ t in (0 : ℝ)..ℓ, deriv θ t = θ ℓ - θ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hθ.differentiable (by simp) t).hasDerivAt)
      (hcont.intervalIntegrable 0 ℓ)
  calc ∫ t in (0 : ℝ)..ℓ,
        geodesicTorsion I γ (rotatedNormal I σ.unitNormalAlong H₁ θ)
          (rotatedAxis I H₁ σ.unitNormalAlong θ) t
      = ∫ t in (0 : ℝ)..ℓ, deriv θ t := intervalIntegral.integral_congr fun t _ ↦ hτ t
    _ = θ ℓ - θ 0 := hint
    _ = 2 * (n : ℝ) * Real.pi := hn

/-- **Sign-invariant form of Theorem 1.8 (forward)**: for *any* smooth unit witness $W$ everywhere
collinear with $H_1(\theta)$ (i.e. $W = \pm H_1(\theta)$ on $\mathbb{R}$), the total geodesic
torsion with respect to $W$ is also an integer multiple of $2\pi$. -/
theorem totalGeodesicTorsion_eq_two_mul_int_mul_pi_of_sign_witness
    {FS : Type*} [NormedAddCommGroup FS] [NormedSpace ℝ FS] [FiniteDimensional ℝ FS]
    {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ FS HS}
    {S : Type*} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    (σ : ImmersedHypersurfaceAlong IS S I M γ)
    (hloc : IsLineOfCurvature σ)
    {H₁ : ∀ t : ℝ, TangentSpace I (γ t)}
    (hH₁s : IsSmoothSectionAlong I γ H₁) (hH₁1 : ∀ t, ‖H₁ t‖ = 1)
    (hH₁H : ∀ t, H₁ t ∈ horDistribution I γ σ.unitNormalAlong t)
    (hH₁par : IsParallelRotationWith I γ σ.unitNormalAlong H₁)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {ℓ : ℝ} (hclosed : IsClosedRotationAngle ℓ θ)
    {W : ∀ t : ℝ, TangentSpace I (γ t)}
    (hW : W = rotatedAxis I H₁ σ.unitNormalAlong θ ∨
      W = fun t ↦ -(rotatedAxis I H₁ σ.unitNormalAlong θ t)) :
    ∃ n : ℤ,
      ∫ t in (0 : ℝ)..ℓ,
        geodesicTorsion I γ (rotatedNormal I σ.unitNormalAlong H₁ θ) W t =
      2 * (n : ℝ) * Real.pi := by
  obtain ⟨_, n, hn⟩ := totalGeodesicTorsion_eq_two_mul_int_mul_pi_of_lineOfCurvature
    hγ σ hloc hH₁s hH₁1 hH₁H hH₁par hθ hclosed
  rcases hW with rfl | rfl
  · exact ⟨n, hn⟩
  · refine ⟨-n, ?_⟩
    have hneg : ∫ t in (0 : ℝ)..ℓ,
        geodesicTorsion I γ (rotatedNormal I σ.unitNormalAlong H₁ θ)
          (fun s ↦ -(rotatedAxis I H₁ σ.unitNormalAlong θ s)) t =
        -(∫ t in (0 : ℝ)..ℓ,
          geodesicTorsion I γ (rotatedNormal I σ.unitNormalAlong H₁ θ)
            (rotatedAxis I H₁ σ.unitNormalAlong θ) t) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ geodesicTorsion_neg _ _ _ t
    rw [hneg, hn]
    push_cast
    ring

/-! ### 2. Converse of Theorem 1.8: vanishing of $T_g(\theta)$ for $\theta(t) = -\int_0^t \tau_g$ -/

/-- **Smoothness of geodesic torsion**: if $N$ is a unit normal and $W$ is a smooth section along
$\gamma$, then $\tau_g(t) = \langle T_g(t), W(t)\rangle$ is $C^\infty$. -/
theorem contDiff_geodesicTorsion {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N W : ∀ t : ℝ, TangentSpace I (γ t)}
    (hN : IsUnitNormalAlong I γ N) (hWs : IsSmoothSectionAlong I γ W) :
    ContDiff ℝ ∞ (geodesicTorsion I γ N W) := by
  have hTg_eq : ∀ t, geodesicTorsionVec I γ N t =
      -(alongCurve (leviCivitaConnection I M) γ N t +
        normalCurvature I γ N t • curveVelocity I γ t) := fun t ↦ by
    have h := alongCurve_unitNormal_eq_sub hγ hN t
    have h1 : alongCurve (leviCivitaConnection I M) γ N t +
        normalCurvature I γ N t • curveVelocity I γ t =
        -geodesicTorsionVec I γ N t := by
      rw [h]; abel
    rw [h1, neg_neg]
  have hκn : ContDiff ℝ ∞ (normalCurvature I γ N) := by
    have heq : normalCurvature I γ N =
        fun t ↦ ⟪alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t, N t⟫_ℝ :=
      funext fun t ↦ normalCurvature_def γ N t
    rw [heq]
    exact (isSmoothSectionAlong_curveVelocity hγ.contMDiff).alongCurve_leviCivita.contDiff_inner
      hN.smooth
  have hTg_s : IsSmoothSectionAlong I γ (geodesicTorsionVec I γ N) := by
    have hsec : geodesicTorsionVec I γ N = fun t ↦
        -(alongCurve (leviCivitaConnection I M) γ N t +
          normalCurvature I γ N t • curveVelocity I γ t) := funext hTg_eq
    rw [hsec]
    exact (hN.smooth.alongCurve_leviCivita.add
      (IsSmoothSectionAlong.smul hκn (isSmoothSectionAlong_curveVelocity hγ.contMDiff))).neg
  have heq : geodesicTorsion I γ N W = fun t ↦ ⟪geodesicTorsionVec I γ N t, W t⟫_ℝ :=
    funext fun t ↦ geodesicTorsion_def γ N W t
  rw [heq]
  exact hTg_s.contDiff_inner hWs

/-- **Smoothness of the antiderivative $\theta(t) = -\int_0^t \tau_g(s)\,ds$** and its derivative
$\theta'(t) = -\tau_g(t)$. -/
theorem contDiff_neg_integral_and_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun t ↦ -(∫ s in (0 : ℝ)..t, f s)) ∧
      ∀ t : ℝ, HasDerivAt (fun r ↦ -(∫ s in (0 : ℝ)..r, f s)) (-f t) t := by
  have hd (t : ℝ) : HasDerivAt (fun r ↦ -(∫ s in (0 : ℝ)..r, f s)) (-f t) t :=
    (intervalIntegral.integral_hasDerivAt_right
      (hf.continuous.intervalIntegrable 0 t)
      (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt).neg
  have hsm : ContDiff ℝ ∞ (fun t ↦ -(∫ s in (0 : ℝ)..t, f s)) := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t ↦ (hd t).differentiableAt, ?_⟩
    have hdeq : deriv (fun r ↦ -(∫ s in (0 : ℝ)..r, f s)) = fun t ↦ -f t :=
      funext fun t ↦ (hd t).deriv
    rw [hdeq]
    exact hf.neg
  exact ⟨hsm, hd⟩

/-- **Section 5 cancellation (lines 335–339)**: if $N$ is torsion-defining with witness $W$
parallel in $\mathcal{H}(N)$ and $\theta(t) = -\int_0^t \tau_g(s)\,ds$, then the geodesic torsion
vector of $N(\theta)$ vanishes identically. -/
theorem geodesicTorsionVec_rotatedNormal_eq_zero_of_neg_integral
    {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N W : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    (hW : IsTorsionDefiningWith I γ N W)
    (hWpar : IsParallelInDistribution I (horDistribution I γ N) W)
    (t : ℝ) :
    geodesicTorsionVec I γ
      (rotatedNormal I N W (fun r ↦ -(∫ s in (0 : ℝ)..r, geodesicTorsion I γ N W s))) t = 0 := by
  obtain ⟨hWs, hW1, hWH, _⟩ := (isTorsionDefiningWith_def γ N W).mp hW
  let τ := geodesicTorsion I γ N W
  let θ : ℝ → ℝ := fun r ↦ -(∫ s in (0 : ℝ)..r, τ s)
  have hτ_sm : ContDiff ℝ ∞ τ := contDiff_geodesicTorsion hγ hN hWs
  obtain ⟨hθ_sm, hθ_deriv⟩ := contDiff_neg_integral_and_hasDerivAt hτ_sm
  let U : Fin 2 → ∀ s : ℝ, TangentSpace I (γ s) := ![curveVelocity I γ, N]
  have hhor : horDistribution I γ N = orthoComplSpan U := horDistribution_def γ N
  have hUs : ∀ i : Fin 2, IsSmoothSectionAlong I γ (U i) := fun i ↦ by
    fin_cases i
    · exact isSmoothSectionAlong_curveVelocity hγ.contMDiff
    · exact hN.smooth
  have hUo : ∀ s, Orthonormal ℝ (fun i : Fin 2 ↦ U i s) :=
    orthonormal_velocity_unitNormal hγ hN
  have hWU : ∀ s, W s ∈ orthoComplSpan U s := fun s ↦ by
    rw [← congrFun hhor s]
    exact hWH s
  have hm3 : 3 ≤ Module.finrank ℝ E :=
    finrank_ge_three_of_unit_mem_horDistribution hγ hN hW1 hWH
  obtain ⟨H_fr, hHs, hHo, hHU, hH0⟩ :=
    exists_orthonormalFrame_orthoComplSpan_cons hγ.contMDiff hUs hUo hWs hW1 hWU
  have hHH : ∀ s j, H_fr j s ∈ horDistribution I γ N s := fun s j ↦ by
    rw [congrFun hhor s]
    exact hHU s j
  let j₀ : Fin (Module.finrank ℝ E - 2) := ⟨0, by omega⟩
  have hfr0 : H_fr j₀ = W := hH0 (by omega)
  have hrot := (frameRotation_curvatureVecs hγ hN hHs hHo hHH hθ_sm hm3 t).2.2
  have hγd := hγ.contMDiff.mdifferentiable (by simp) t
  have hμ0 (j : Fin (Module.finrank ℝ E - 2)) (hj : j ≠ j₀) :
      ⟪alongCurve (leviCivitaConnection I M) γ (H_fr j) t, H_fr j₀ t⟫_ℝ = 0 := by
    have h0 : (fun s ↦ ⟪H_fr j s, H_fr j₀ s⟫_ℝ) = fun _ ↦ 0 :=
      funext fun s ↦ (hHo s).2 hj
    have hd := (isMetricCompatible_leviCivitaConnection (I := I)
      (M := M)).hasDerivAt_inner_alongCurve hγd
        ((hHs j).differentiableAt_sectionCoord t) ((hHs j₀).differentiableAt_sectionCoord t)
    have hconst : HasDerivAt (fun s ↦ ⟪H_fr j s, H_fr j₀ s⟫_ℝ) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall (congrFun h0))
    have hsum := hd.unique hconst
    have hDW_par : tangentialProj (horDistribution I γ N)
        (alongCurve (leviCivitaConnection I M) γ (H_fr j₀)) t = 0 := by
      have hp := ((isParallelInDistribution_def (horDistribution I γ N) W).mp hWpar).2 t
      rw [inducedCovDeriv_def, ← hfr0] at hp
      exact hp
    have hD1_Hj : ⟪H_fr j t, alongCurve (leviCivitaConnection I M) γ (H_fr j₀) t⟫_ℝ = 0 := by
      rw [real_inner_comm, ← inner_tangentialProj_eq_self_of_mem (hHH t j), hDW_par,
        inner_zero_left]
    linarith
  have hτj0 (j : Fin (Module.finrank ℝ E - 2)) (hj : j ≠ j₀) :
      ⟪geodesicTorsionVec I γ N t, H_fr j t⟫_ℝ = 0 := by
    rw [hW.geodesicTorsionVec_eq t, real_inner_smul_left, ← hfr0, (hHo t).2 (Ne.symm hj), mul_zero]
  have hτ0 : ⟪geodesicTorsionVec I γ N t, W t⟫_ℝ = τ t := (geodesicTorsion_def γ N W t).symm
  have hfr0' : H_fr ⟨0, by omega⟩ = W := hfr0
  dsimp only at hrot
  rw [hfr0'] at hrot
  change geodesicTorsionVec I γ (rotatedNormal I N W θ) t = 0
  rw [hrot, (hθ_deriv t).deriv, hτ0, neg_add_cancel, zero_smul, zero_add]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
  have hμj : ⟪alongCurve (leviCivitaConnection I M) γ (H_fr j) t, W t⟫_ℝ = 0 := by
    simpa [hfr0] using hμ0 j hne
  rw [hτj0 j hne, hμj]
  simp

end TheoremMainForward

section TheoremMainConverse

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- An open subset of `TubeCoord k` is canonically orientable. -/
private theorem orientable_opens_tubeCoord (k : ℕ)
    (Ω : TopologicalSpace.Opens (TubeCoord k)) :
    Orientable (tubeModel k) Ω := by
  let oR : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ (Fin 1) :=
    Manifold.Orientation.model (Module.Basis.singleton (Fin 1) ℝ).orientation (by simp)
  let oF : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
      (EuclideanSpace ℝ (Fin k)) (Fin k) :=
    Manifold.Orientation.model (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.orientation (by simp)
  have hdim : Module.finrank ℝ (TubeCoord k) = 1 + k := finrank_tubeCoord k
  let o : Manifold.Orientation (tubeModel k) (TubeCoord k)
      (Fin (Module.finrank ℝ (TubeCoord k))) :=
    (oR.prod oF).reindex (finCongr hdim.symm)
  exact ⟨⟨o.restrict Ω⟩⟩

/-- **Theorem 1.8 (`\label{mainTHM}`, converse for open curves)**: if $N$ is torsion-defining along
a unit-speed curve $\gamma$ with witness $W$ parallel in $\mathcal{H}(N)$, then there exists an
orientable (`TauCeti.Orientable`) immersed hypersurface $\sigma : \Omega \to M$ (defined on an open
neighborhood $\Omega \subseteq \mathbb{R} \times \mathbb{R}^{m-2}$ of $\mathbb{R} \times \{0\}$) in
which $\gamma$ is a line of curvature, with unit normal $N(\theta)$ for
$\theta(t) = -\int_0^t \tau_g(s)\,ds$. -/
theorem exists_orientable_hypersurface_lineOfCurvature_open
    {γ : ℝ → M} (hγ : IsUnitSpeedCurve I γ)
    {N W_f : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    (hW : IsTorsionDefiningWith I γ N W_f)
    (hWpar : IsParallelInDistribution I (horDistribution I γ N) W_f) :
    ∃ (Ω : TopologicalSpace.Opens (TubeCoord (Module.finrank ℝ E - 2))),
      Orientable (tubeModel (Module.finrank ℝ E - 2)) Ω ∧
      ∃ σ : ImmersedHypersurfaceAlong (tubeModel (Module.finrank ℝ E - 2)) Ω I M γ,
        IsLineOfCurvature σ ∧
        σ.unitNormalAlong =
          rotatedNormal I N W_f (fun r ↦ -(∫ s in (0 : ℝ)..r, geodesicTorsion I γ N W_f s)) := by
  obtain ⟨hWs, hW1, hWH, _⟩ := (isTorsionDefiningWith_def γ N W_f).mp hW
  let θ : ℝ → ℝ := fun r ↦ -(∫ s in (0 : ℝ)..r, geodesicTorsion I γ N W_f s)
  have hθ_sm : ContDiff ℝ ∞ θ :=
    (contDiff_neg_integral_and_hasDerivAt (contDiff_geodesicTorsion hγ hN hWs)).1
  let U : Fin 2 → ∀ s : ℝ, TangentSpace I (γ s) := ![curveVelocity I γ, N]
  have hhor : horDistribution I γ N = orthoComplSpan U := horDistribution_def γ N
  have hUs : ∀ i : Fin 2, IsSmoothSectionAlong I γ (U i) := fun i ↦ by
    fin_cases i
    · exact isSmoothSectionAlong_curveVelocity hγ.contMDiff
    · exact hN.smooth
  have hUo : ∀ s, Orthonormal ℝ (fun i : Fin 2 ↦ U i s) :=
    orthonormal_velocity_unitNormal hγ hN
  have hWU : ∀ s, W_f s ∈ orthoComplSpan U s := fun s ↦ by
    rw [← congrFun hhor s]
    exact hWH s
  have hm3 : 3 ≤ Module.finrank ℝ E :=
    finrank_ge_three_of_unit_mem_horDistribution hγ hN hW1 hWH
  obtain ⟨H_fr, hHs, hHo, hHU, hH0⟩ :=
    exists_orthonormalFrame_orthoComplSpan_cons hγ.contMDiff hUs hUo hWs hW1 hWU
  have hHH : ∀ s j, H_fr j s ∈ horDistribution I γ N s := fun s j ↦ by
    rw [congrFun hhor s]
    exact hHU s j
  let j₀ : Fin (Module.finrank ℝ E - 2) := ⟨0, by omega⟩
  have hfr0 : H_fr j₀ = W_f := hH0 (by omega)
  let Nθ := rotatedNormal I N W_f θ
  have hNθ : IsUnitNormalAlong I γ Nθ :=
    isUnitNormalAlong_rotatedNormal hN hWs hW1 hWH hθ_sm
  let V := rotatedFrame I H_fr N θ hm3
  obtain ⟨hVs, hVo, hVH_raw⟩ := rotatedFrame_properties hN hHs hHo hHH hθ_sm hm3
  have hVH : ∀ t j, V j t ∈ horDistribution I γ Nθ t := fun t j ↦ by
    simpa only [Nθ, ← hfr0] using hVH_raw t j
  obtain ⟨Ω, _, σ, _, _, hσN⟩ :=
    exists_immersedHypersurfaceAlong_normalExpTube hγ hNθ hVs hVo hVH (by omega)
  refine ⟨Ω, orientable_opens_tubeCoord _ Ω, σ, ?_, hσN⟩
  rw [isLineOfCurvature_iff_geodesicTorsionVec_eq_zero hγ σ, hσN]
  exact fun t ↦ geodesicTorsionVec_rotatedNormal_eq_zero_of_neg_integral hγ hN hW hWpar t

/-! ### 3. Closed-curve converse via orientable mapping-torus normal exponential tube -/

omit [I.Boundaryless] [T2Space M] in
/-- Periodicity of `geodesicTorsion` when `γ`, `N`, and `W` are `ℓ`-periodic. -/
private theorem periodic_geodesicTorsion {γ : ℝ → M} {ℓ : ℝ}
    (hγ : IsUnitSpeedCurve I γ) (hγp : Function.Periodic γ ℓ)
    {N W : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    (hNp : IsPeriodicAlong I γ ℓ N) (hWp : IsPeriodicAlong I γ ℓ W) :
    Function.Periodic (geodesicTorsion I γ N W) ℓ := by
  intro t
  have hEp : IsPeriodicAlong I γ ℓ (curveVelocity I γ) :=
    isPeriodicAlong_curveVelocity hγ.contMDiff hγp
  have hDNp : IsPeriodicAlong I γ ℓ (alongCurve (leviCivitaConnection I M) γ N) :=
    hNp.alongCurve_leviCivita hN.smooth
  have hDEp : IsPeriodicAlong I γ ℓ (alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ)) :=
    hEp.alongCurve_leviCivita (isSmoothSectionAlong_curveVelocity hγ.contMDiff)
  have hκn_per : Function.Periodic (normalCurvature I γ N) ℓ := fun s ↦ by
    rw [normalCurvature_def, normalCurvature_def]
    exact hDEp.periodic_inner hNp s
  have hTg_eq : ∀ s, geodesicTorsionVec I γ N s =
      -(alongCurve (leviCivitaConnection I M) γ N s +
        normalCurvature I γ N s • curveVelocity I γ s) := fun s ↦ by
    have h := alongCurve_unitNormal_eq_sub hγ hN s
    have h1 : alongCurve (leviCivitaConnection I M) γ N s +
        normalCurvature I γ N s • curveVelocity I γ s = -geodesicTorsionVec I γ N s := by
      rw [h]; abel
    rw [h1, neg_neg]
  have hTg_per : IsPeriodicAlong I γ ℓ (geodesicTorsionVec I γ N) := by
    have hfun : geodesicTorsionVec I γ N = fun s ↦
        -(alongCurve (leviCivitaConnection I M) γ N s +
          normalCurvature I γ N s • curveVelocity I γ s) := funext hTg_eq
    rw [hfun]
    exact (hDNp.add (hEp.smul hκn_per)).neg
  rw [geodesicTorsion_def, geodesicTorsion_def]
  exact hTg_per.periodic_inner hWp t

/-- Extend a linear isometry `Φ_F` of `ℝ^r` with `det = 1` by the identity on coordinate `0` to
`ℝ^k` (`k = r + 1`), preserving the Euclidean norm and determinant `1`. -/
private def extendIsometryById {k r : ℕ} (hk : k = r + 1)
    (Φ_F : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r)) :
    EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
  let eFin : Fin k ≃ Fin (r + 1) := finCongr hk
  let tail (u : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin r) :=
    WithLp.toLp 2 (fun j : Fin r ↦ u (eFin.symm j.succ))
  let toFun (u : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 (fun i : Fin k ↦
      Fin.cases (u (eFin.symm 0)) (fun j : Fin r ↦ Φ_F (tail u) j) (eFin i))
  let invFun (u : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 (fun i : Fin k ↦
      Fin.cases (u (eFin.symm 0)) (fun j : Fin r ↦ Φ_F.symm (tail u) j) (eFin i))
  have htail_to (u : EuclideanSpace ℝ (Fin k)) : tail (toFun u) = Φ_F (tail u) := by
    ext j; simp [tail, toFun]
  have htail_inv (u : EuclideanSpace ℝ (Fin k)) : tail (invFun u) = Φ_F.symm (tail u) := by
    ext j; simp [tail, invFun]
  { toLinearEquiv :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun u ↦ by
          ext i
          dsimp only [toFun, invFun, WithLp.ofLp_toLp]
          cases h : eFin i using Fin.cases with
          | zero =>
            have hi : i = eFin.symm 0 := by rw [← h, Equiv.symm_apply_apply]
            simp [hi]
          | succ j =>
            have hi : i = eFin.symm j.succ := by rw [← h, Equiv.symm_apply_apply]
            simp only [Fin.cases_succ]
            rw [htail_to, Φ_F.symm_apply_apply]
            simp [tail, hi]
        right_inv := fun u ↦ by
          ext i
          dsimp only [toFun, invFun, WithLp.ofLp_toLp]
          cases h : eFin i using Fin.cases with
          | zero =>
            have hi : i = eFin.symm 0 := by rw [← h, Equiv.symm_apply_apply]
            simp [hi]
          | succ j =>
            have hi : i = eFin.symm j.succ := by rw [← h, Equiv.symm_apply_apply]
            simp only [Fin.cases_succ]
            rw [htail_inv, Φ_F.apply_symm_apply]
            simp [tail, hi]
        map_add' := fun u v ↦ by
          ext i
          have ht : tail (u + v) = tail u + tail v := by ext j; simp [tail]
          dsimp only [toFun, PiLp.add_apply, WithLp.ofLp_toLp]
          cases h : eFin i using Fin.cases with
          | zero => simp
          | succ j => simp [ht, map_add]
        map_smul' := fun c u ↦ by
          ext i
          have ht : tail (c • u) = c • tail u := by ext j; simp [tail]
          dsimp only [toFun, PiLp.smul_apply, WithLp.ofLp_toLp, RingHom.id_apply]
          cases h : eFin i using Fin.cases with
          | zero => simp
          | succ j => simp [ht, map_smul] }
    norm_map' := fun u ↦ by
      change ‖toFun u‖ = ‖u‖
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hsplit (w : EuclideanSpace ℝ (Fin k)) :
          ∑ i : Fin k, ‖w i‖ ^ 2 = ‖w (eFin.symm 0)‖ ^ 2 + ‖tail w‖ ^ 2 := by
        rw [← Equiv.sum_comp eFin.symm, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
      have h0 : (toFun u) (eFin.symm 0) = u (eFin.symm 0) := by
        simp [toFun]
      rw [hsplit (toFun u), hsplit u, h0, htail_to, Φ_F.norm_map] }

private theorem det_extendIsometryById {k r : ℕ} (hk : k = r + 1)
    (Φ_F : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r))
    (hdet : LinearMap.det Φ_F.toLinearMap = 1) :
    LinearMap.det (extendIsometryById hk Φ_F).toLinearMap = 1 := by
  let eFin : Fin k ≃ Fin (r + 1) := finCongr hk
  let eProd : (ℝ × EuclideanSpace ℝ (Fin r)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    { toFun := fun p ↦ WithLp.toLp 2 (fun i : Fin k ↦
        Fin.cases p.1 (fun j : Fin r ↦ p.2 j) (eFin i))
      invFun := fun u ↦ (u (eFin.symm 0), WithLp.toLp 2 (fun j : Fin r ↦ u (eFin.symm j.succ)))
      left_inv := fun ⟨a, v⟩ ↦ by
        refine Prod.ext (by simp) ?_
        ext j; simp
      right_inv := fun u ↦ by
        ext i
        dsimp only [WithLp.ofLp_toLp]
        cases h : eFin i using Fin.cases with
        | zero =>
          have hi : i = eFin.symm 0 := by rw [← h, Equiv.symm_apply_apply]
          simp [hi]
        | succ j =>
          have hi : i = eFin.symm j.succ := by rw [← h, Equiv.symm_apply_apply]
          simp [hi]
      map_add' := fun p q ↦ by
        ext i
        dsimp only [PiLp.add_apply, WithLp.ofLp_toLp]
        cases eFin i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      map_smul' := fun c p ↦ by
        ext i
        dsimp only [PiLp.smul_apply, WithLp.ofLp_toLp, RingHom.id_apply]
        cases eFin i using Fin.cases with
        | zero => rfl
        | succ j => rfl }
  have hconj : (extendIsometryById hk Φ_F).toLinearMap =
      eProd.toLinearMap ∘ₗ (LinearMap.id.prodMap Φ_F.toLinearMap) ∘ₗ eProd.symm.toLinearMap := by
    ext u i
    simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.id_apply]
    rfl
  rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul, hdet]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma consFrame_smooth {r k : ℕ} (hk : k = r + 1) {γ : ℝ → M}
    {x : ∀ t : ℝ, TangentSpace I (γ t)} {Y : Fin r → ∀ t : ℝ, TangentSpace I (γ t)}
    (hx : IsSmoothSectionAlong I γ x) (hY : ∀ j : Fin r, IsSmoothSectionAlong I γ (Y j)) :
    ∀ j : Fin k, IsSmoothSectionAlong I γ
      (Fin.cons (α := fun _ ↦ ∀ t : ℝ, TangentSpace I (γ t)) x Y (finCongr hk j)) :=
  fun j ↦ Fin.cases (motive := fun i ↦ IsSmoothSectionAlong I γ
    (Fin.cons (α := fun _ ↦ ∀ t : ℝ, TangentSpace I (γ t)) x Y i)) hx hY (finCongr hk j)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma consFrame_orthonormal {r k : ℕ} (hk : k = r + 1) {γ : ℝ → M}
    {x : ∀ t : ℝ, TangentSpace I (γ t)} {Y : Fin r → ∀ t : ℝ, TangentSpace I (γ t)}
    (hx1 : ∀ t, ‖x t‖ = 1) (hYo : ∀ t, Orthonormal ℝ (fun j : Fin r ↦ Y j t))
    (hYx : ∀ t (j : Fin r), ⟪Y j t, x t⟫_ℝ = 0) :
    ∀ t : ℝ, Orthonormal ℝ (fun j : Fin k ↦
      Fin.cons (α := fun _ ↦ ∀ s : ℝ, TangentSpace I (γ s)) x Y (finCongr hk j) t) := by
  intro t
  let V_raw : Fin (r + 1) → ∀ s : ℝ, TangentSpace I (γ s) :=
    Fin.cons (α := fun _ ↦ ∀ s : ℝ, TangentSpace I (γ s)) x Y
  rw [orthonormal_iff_ite]
  intro a b
  have hcons : Orthonormal ℝ (fun l : Fin (r + 1) ↦ V_raw l t) := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [V_raw, hx1 t]
    · rw [real_inner_comm]; simpa [V_raw, (Fin.succ_ne_zero j').symm] using hYx t j'
    · simpa [V_raw, Fin.succ_ne_zero i'] using hYx t i'
    · simpa [V_raw] using orthonormal_iff_ite.mp (hYo t) i' j'
  convert orthonormal_iff_ite.mp hcons (finCongr hk a) (finCongr hk b) using 2
  exact (finCongr hk).apply_eq_iff_eq.symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma consFrame_holonomy {r k : ℕ} (hk : k = r + 1) {γ : ℝ → M} {ℓ : ℝ}
    {x : ∀ t : ℝ, TangentSpace I (γ t)} {Y : Fin r → ∀ t : ℝ, TangentSpace I (γ t)}
    (hxp : IsPeriodicAlong I γ ℓ x)
    (Φ_Y : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r))
    (hY_hol : ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin r)),
      tangentSpaceCast I (γ (t + ℓ)) (γ t) (∑ j : Fin r, u j • Y j (t + ℓ)) =
        ∑ j : Fin r, (Φ_Y u) j • Y j t) :
    let V : Fin k → ∀ t : ℝ, TangentSpace I (γ t) :=
      fun j ↦ Fin.cons (α := fun _ ↦ ∀ s : ℝ, TangentSpace I (γ s)) x Y (finCongr hk j)
    ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin k)),
      tangentSpaceCast I (γ (t + ℓ)) (γ t) (∑ j : Fin k, u j • V j (t + ℓ)) =
        ∑ j : Fin k, (extendIsometryById hk Φ_Y u) j • V j t := by
  intro V t u
  let eFin : Fin k ≃ Fin (r + 1) := finCongr hk
  let u_tail : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (fun j : Fin r ↦ u (eFin.symm j.succ))
  have hsplit (s : ℝ) (w : EuclideanSpace ℝ (Fin k)) :
      ∑ j : Fin k, w j • V j s =
        w (eFin.symm 0) • x s + ∑ j : Fin r, w (eFin.symm j.succ) • Y j s := by
    rw [← Equiv.sum_comp eFin.symm, Fin.sum_univ_succ]; simp [V, eFin]
  rw [hsplit (t + ℓ) u, map_add, map_smul, hxp.tangentSpaceCast_eq t,
    show ∑ j : Fin r, u (eFin.symm j.succ) • Y j (t + ℓ) =
        ∑ j : Fin r, u_tail j • Y j (t + ℓ) by rfl,
    hY_hol t u_tail, hsplit t (extendIsometryById hk Φ_Y u)]
  have h0 : (extendIsometryById hk Φ_Y u) (eFin.symm 0) = u (eFin.symm 0) := by
    simp [extendIsometryById, eFin]
  have hsucc (j : Fin r) :
      (extendIsometryById hk Φ_Y u) (eFin.symm j.succ) = (Φ_Y u_tail) j := by
    simp [extendIsometryById, u_tail, eFin]
  rw [h0]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ by rw [hsucc j])

omit [I.Boundaryless] [T2Space M] in
private lemma exists_parallel_frame_U3 {γ : ℝ → M} {ℓ : ℝ}
    (hγ : IsUnitSpeedCurve I γ) (hγp : Function.Periodic γ ℓ)
    {N W_f : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    (hNp : IsPeriodicAlong I γ ℓ N)
    (hW : IsTorsionDefiningWith I γ N W_f) (hWp : IsPeriodicAlong I γ ℓ W_f) :
    let U3 : Fin 3 → ∀ t : ℝ, TangentSpace I (γ t) := ![curveVelocity I γ, N, W_f]
    ∃ F : Fin (Module.finrank ℝ E - 3) → ∀ t : ℝ, TangentSpace I (γ t),
      (∀ i : Fin 3, IsSmoothSectionAlong I γ (U3 i)) ∧
      (∀ t : ℝ, Orthonormal ℝ (fun i : Fin 3 ↦ U3 i t)) ∧
      (∀ i : Fin 3, IsPeriodicAlong I γ ℓ (U3 i)) ∧
      (∀ j, IsSmoothSectionAlong I γ (F j)) ∧
      (∀ t, Orthonormal ℝ (fun j ↦ F j t)) ∧
      (∀ j, IsParallelInDistribution I (orthoComplSpan U3) (F j)) := by
  intro U3
  obtain ⟨hWs, hW1, hWH, _⟩ := (isTorsionDefiningWith_def γ N W_f).mp hW
  have hU3s : ∀ i : Fin 3, IsSmoothSectionAlong I γ (U3 i) := fun i ↦ by
    fin_cases i
    · exact isSmoothSectionAlong_curveVelocity hγ.contMDiff
    · exact hN.smooth
    · exact hWs
  have hU3o (t : ℝ) : Orthonormal ℝ (fun i : Fin 3 ↦ U3 i t) := by
    have hEW : ⟪curveVelocity I γ t, W_f t⟫_ℝ = 0 := ((mem_horDistribution_iff).mp (hWH t)).1
    have hNW : ⟪N t, W_f t⟫_ℝ = 0 := ((mem_horDistribution_iff).mp (hWH t)).2
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j
    · simp [U3, hγ.norm_curveVelocity t]
    · simp [U3, real_inner_comm, hN.inner_curveVelocity t]
    · simp [U3, hEW]
    · simp [U3, hN.inner_curveVelocity t]
    · simp [U3, hN.norm_eq_one t]
    · simp [U3, hNW]
    · rw [real_inner_comm]; simp [U3, hEW]
    · rw [real_inner_comm]; simp [U3, hNW]
    · simp [U3, hW1 t]
  have hU3p : ∀ i : Fin 3, IsPeriodicAlong I γ ℓ (U3 i) := fun i ↦ by
    fin_cases i
    · exact isPeriodicAlong_curveVelocity hγ.contMDiff hγp
    · exact hNp
    · exact hWp
  have hdim_U3 : Module.finrank ℝ (orthoComplSpan U3 0) = Module.finrank ℝ E - 3 :=
    (isDistributionAlong_orthoComplSpan hγ.contMDiff hU3s hU3o).finrank_eq 0
  let b₀ : OrthonormalBasis (Fin (Module.finrank ℝ E - 3)) ℝ (orthoComplSpan U3 0) :=
    (stdOrthonormalBasis ℝ (orthoComplSpan U3 0)).reindex (finCongr hdim_U3)
  obtain ⟨F, hFs, hFo, _, hFp⟩ :=
    exists_parallel_orthonormalFrame_orthoComplSpan hγ.contMDiff hU3s hU3o 0 b₀
  exact ⟨F, hU3s, hU3o, hU3p, hFs, hFo, hFp⟩

omit [I.Boundaryless] [T2Space M] in
private lemma rotatedData_closed_props {γ : ℝ → M} {ℓ : ℝ}
    (hγ : IsUnitSpeedCurve I γ) (hγp : Function.Periodic γ ℓ)
    {N W_f : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    (hNp : IsPeriodicAlong I γ ℓ N)
    (hW : IsTorsionDefiningWith I γ N W_f) (hWp : IsPeriodicAlong I γ ℓ W_f)
    (htotal : ∃ n : ℤ, ∫ t in (0 : ℝ)..ℓ, geodesicTorsion I γ N W_f t = 2 * (n : ℝ) * Real.pi) :
    let θ : ℝ → ℝ := fun r ↦ -(∫ s in (0 : ℝ)..r, geodesicTorsion I γ N W_f s)
    IsUnitNormalAlong I γ (rotatedNormal I N W_f θ) ∧
      IsPeriodicAlong I γ ℓ (rotatedAxis I W_f N θ) ∧
      IsSmoothSectionAlong I γ (rotatedAxis I W_f N θ) ∧
      (∀ t : ℝ, ‖rotatedAxis I W_f N θ t‖ = 1) ∧
      (∀ t : ℝ, rotatedAxis I W_f N θ t ∈
        horDistribution I γ (rotatedNormal I N W_f θ) t) := by
  intro θ
  obtain ⟨hWs, hW1, hWH, _⟩ := (isTorsionDefiningWith_def γ N W_f).mp hW
  let τ := geodesicTorsion I γ N W_f
  have hτ_sm : ContDiff ℝ ∞ τ := contDiff_geodesicTorsion hγ hN hWs
  have hτ_per : Function.Periodic τ ℓ := periodic_geodesicTorsion hγ hγp hN hNp hWp
  obtain ⟨hθ_sm, _⟩ := contDiff_neg_integral_and_hasDerivAt hτ_sm
  obtain ⟨n, hn⟩ := htotal
  have hθ_shift (t : ℝ) : θ (t + ℓ) = θ t - 2 * (n : ℝ) * Real.pi := by
    dsimp only [θ]
    have hsplit : ∫ s in (0 : ℝ)..(t + ℓ), τ s =
        (∫ s in (0 : ℝ)..t, τ s) + ∫ s in t..(t + ℓ), τ s :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hτ_sm.continuous.intervalIntegrable 0 t)
        (hτ_sm.continuous.intervalIntegrable t (t + ℓ))).symm
    have hper_int : ∫ s in t..(t + ℓ), τ s = ∫ s in (0 : ℝ)..ℓ, τ s := by
      simpa using hτ_per.intervalIntegral_add_eq t 0
    rw [hsplit, hper_int, hn]; ring
  have hcos_per : Function.Periodic (fun t ↦ Real.cos (θ t)) ℓ := fun t ↦ by
    dsimp only; rw [hθ_shift t, sub_eq_add_neg,
      show -(2 * (n : ℝ) * Real.pi) = ((-n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact Real.cos_periodic.int_mul (-n) (θ t)
  have hsin_per : Function.Periodic (fun t ↦ Real.sin (θ t)) ℓ := fun t ↦ by
    dsimp only; rw [hθ_shift t, sub_eq_add_neg,
      show -(2 * (n : ℝ) * Real.pi) = ((-n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact Real.sin_periodic.int_mul (-n) (θ t)
  have hH1θ_eq : rotatedAxis I W_f N θ =
      fun t ↦ Real.cos (θ t) • W_f t + Real.sin (θ t) • N t :=
    funext fun t ↦ rotatedAxis_def W_f N θ t
  refine ⟨isUnitNormalAlong_rotatedNormal hN hWs hW1 hWH hθ_sm, ?_, ?_,
    fun t ↦ norm_rotatedAxis hN.norm_eq_one hW1 hWH θ t, fun t ↦ ?_⟩
  · rw [hH1θ_eq]; exact (hWp.smul hcos_per).add (hNp.smul hsin_per)
  · rw [hH1θ_eq]
    exact (IsSmoothSectionAlong.smul (Real.contDiff_cos.comp hθ_sm) hWs).add
      (IsSmoothSectionAlong.smul (Real.contDiff_sin.comp hθ_sm) hN.smooth)
  · rw [mem_horDistribution_iff, rotatedAxis_def, rotatedNormal_def]
    have hNW : ⟪N t, W_f t⟫_ℝ = 0 := ((mem_horDistribution_iff).mp (hWH t)).2
    have hWN : ⟪W_f t, N t⟫_ℝ = 0 := by rw [real_inner_comm, hNW]
    refine ⟨?_, ?_⟩
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        ((mem_horDistribution_iff).mp (hWH t)).1,
        real_inner_comm (N t) (curveVelocity I γ t), hN.inner_curveVelocity t]; ring
    · rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hW1 t, hN.norm_eq_one t, hWN, hNW]; ring

/-- When parallel-transport holonomy `Φ_F` in `(E ⊕ N ⊕ W)^⊥` has determinant `+1`, the rotated
normal exponential tube with unit normal `N(θ)` descends to an orientable mapping torus. -/
private theorem exists_closed_hypersurface_of_det_one
    {γ : ℝ → M} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hγ : IsUnitSpeedCurve I γ) (hγp : Function.Periodic γ ℓ)
    {N W_f : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    (hNp : IsPeriodicAlong I γ ℓ N)
    (hW : IsTorsionDefiningWith I γ N W_f) (hWp : IsPeriodicAlong I γ ℓ W_f)
    (hWpar : IsParallelInDistribution I (horDistribution I γ N) W_f)
    (htotal : ∃ n : ℤ, ∫ t in (0 : ℝ)..ℓ, geodesicTorsion I γ N W_f t = 2 * (n : ℝ) * Real.pi)
    {F : Fin (Module.finrank ℝ E - 3) → ∀ t : ℝ, TangentSpace I (γ t)}
    (hFs : ∀ j, IsSmoothSectionAlong I γ (F j))
    (hFo : ∀ t, Orthonormal ℝ (fun j ↦ F j t))
    (hFp : ∀ j, IsParallelInDistribution I
      (orthoComplSpan ![curveVelocity I γ, N, W_f]) (F j))
    (Φ_F : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 3)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 3)))
    (hdetF : LinearMap.det Φ_F.toLinearMap = 1)
    (hF_hol : ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 3))),
      tangentSpaceCast I (γ (t + ℓ)) (γ t) (∑ j, u j • F j (t + ℓ)) =
        ∑ j, (Φ_F u) j • F j t) :
    let k := Module.finrank ℝ E - 2
    let θ : ℝ → ℝ := fun r ↦ -(∫ s in (0 : ℝ)..r, geodesicTorsion I γ N W_f s)
    ∃ (Φ : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
      (Ω : TopologicalSpace.Opens
        (SmoothMappingTorus Φ.toContinuousLinearEquiv.toDiffeomorph)),
      Orientable (tubeModel k) Ω ∧
      ∃ σ : ImmersedHypersurfaceAlong (tubeModel k) Ω I M γ,
        Function.Periodic σ.curveIn ℓ ∧ IsLineOfCurvature σ ∧
        σ.unitNormalAlong = rotatedNormal I N W_f θ := by
  intro k θ
  obtain ⟨_, hW1, hWH, _⟩ := (isTorsionDefiningWith_def γ N W_f).mp hW
  let Nθ := rotatedNormal I N W_f θ
  obtain ⟨hNθ, hH1θ_per, hH1θ_sm, hH1θ_norm, hH1θ_mem⟩ :=
    rotatedData_closed_props hγ hγp hN hNp hW hWp htotal
  let U3 : Fin 3 → ∀ t : ℝ, TangentSpace I (γ t) := ![curveVelocity I γ, N, W_f]
  have hm3 : 3 ≤ Module.finrank ℝ E :=
    finrank_ge_three_of_unit_mem_horDistribution hγ hN hW1 hWH
  let r := Module.finrank ℝ E - 3
  have hk_eq : k = r + 1 := by omega
  let V : Fin k → ∀ t : ℝ, TangentSpace I (γ t) := fun j ↦ Fin.cons
    (α := fun _ ↦ ∀ t : ℝ, TangentSpace I (γ t)) (rotatedAxis I W_f N θ) F (finCongr hk_eq j)
  have hF_orth (t : ℝ) (j : Fin r) (i : Fin 3) : ⟪U3 i t, F j t⟫_ℝ = 0 :=
    (mem_orthoComplSpan_iff U3).mp
      (((isParallelInDistribution_def (orthoComplSpan U3) (F j)).mp (hFp j)).1 t) i
  have hF_orth_H1θ (t : ℝ) (j : Fin r) : ⟪F j t, rotatedAxis I W_f N θ t⟫_ℝ = 0 := by
    rw [rotatedAxis_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (W_f t), show W_f t = U3 2 t from rfl, hF_orth t j 2,
      real_inner_comm (N t), show N t = U3 1 t from rfl, hF_orth t j 1]; ring
  have hVo := consFrame_orthonormal hk_eq hH1θ_norm hFo hF_orth_H1θ
  have hVH (t : ℝ) (j : Fin k) : V j t ∈ horDistribution I γ Nθ t := by
    change Fin.cons (α := fun _ ↦ ∀ s : ℝ, TangentSpace I (γ s)) (rotatedAxis I W_f N θ) F
      (finCongr hk_eq j) t ∈ horDistribution I γ Nθ t
    refine Fin.cases (hH1θ_mem t) (fun j' ↦ ?_) (finCongr hk_eq j)
    change F j' t ∈ horDistribution I γ (rotatedNormal I N W_f θ) t
    rw [mem_horDistribution_iff, rotatedNormal_def]
    refine ⟨show ⟪U3 0 t, F j' t⟫_ℝ = 0 from hF_orth t j' 0, ?_⟩
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      show W_f t = U3 2 t from rfl, hF_orth t j' 2,
      show N t = U3 1 t from rfl, hF_orth t j' 1]; ring
  obtain ⟨Ω, hΩ_or, σ, hσ_per, hσN⟩ := exists_closed_mappingTorus_hypersurface hℓ hγ hγp hNθ
    (consFrame_smooth hk_eq hH1θ_sm hFs) hVo hVH (by omega) (extendIsometryById hk_eq Φ_F)
    (det_extendIsometryById hk_eq Φ_F hdetF) (consFrame_holonomy hk_eq hH1θ_per Φ_F hF_hol)
  refine ⟨extendIsometryById hk_eq Φ_F, Ω, hΩ_or, σ, hσ_per, ?_, hσN⟩
  rw [isLineOfCurvature_iff_geodesicTorsionVec_eq_zero hγ σ, hσN]
  exact fun t ↦ geodesicTorsionVec_rotatedNormal_eq_zero_of_neg_integral hγ hN hW hWpar t

/-- When parallel-transport holonomy `Φ_F` in `(E ⊕ N ⊕ W)^⊥` has determinant `-1`, splitting off
a unit `(-1)`-eigenvector `u₀` produces an anti-periodic unit normal `G₀` along `γ` with vanishing
geodesic torsion vector, and the remaining directions `(N, W, G_tail)` have determinant `+1`
holonomy, yielding a one-sided orientable mapping-torus hypersurface. -/
private theorem exists_closed_hypersurface_of_det_neg_one
    {γ : ℝ → M} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hγ : IsUnitSpeedCurve I γ) (hγp : Function.Periodic γ ℓ)
    {N W_f : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    (hNp : IsPeriodicAlong I γ ℓ N)
    (hW : IsTorsionDefiningWith I γ N W_f) (hWp : IsPeriodicAlong I γ ℓ W_f)
    (hWpar : IsParallelInDistribution I (horDistribution I γ N) W_f)
    {F : Fin (Module.finrank ℝ E - 3) → ∀ t : ℝ, TangentSpace I (γ t)}
    (hFs : ∀ j, IsSmoothSectionAlong I γ (F j))
    (hFo : ∀ t, Orthonormal ℝ (fun j ↦ F j t))
    (hFp : ∀ j, IsParallelInDistribution I
      (orthoComplSpan ![curveVelocity I γ, N, W_f]) (F j))
    (Φ_F : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 3)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 3)))
    (hdetneg : LinearMap.det Φ_F.toLinearMap = -1)
    (hF_hol : ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 3))),
      tangentSpaceCast I (γ (t + ℓ)) (γ t) (∑ j, u j • F j (t + ℓ)) =
        ∑ j, (Φ_F u) j • F j t) :
    ∃ (Φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)))
      (Ω : TopologicalSpace.Opens
        (SmoothMappingTorus Φ.toContinuousLinearEquiv.toDiffeomorph)),
      Orientable (tubeModel (Module.finrank ℝ E - 2)) Ω ∧
      ∃ σ : ImmersedHypersurfaceAlong (tubeModel (Module.finrank ℝ E - 2)) Ω I M γ,
        Function.Periodic σ.curveIn ℓ ∧ IsLineOfCurvature σ := by
  let k := Module.finrank ℝ E - 2
  obtain ⟨hWs, hW1, hWH, _⟩ := (isTorsionDefiningWith_def γ N W_f).mp hW
  have hm3 : 3 ≤ Module.finrank ℝ E :=
    finrank_ge_three_of_unit_mem_horDistribution hγ hN hW1 hWH
  let r := Module.finrank ℝ E - 3
  let r' := r - 1
  let U3 : Fin 3 → ∀ t : ℝ, TangentSpace I (γ t) := ![curveVelocity I γ, N, W_f]
  obtain ⟨hr_pos, u₀, u_tail, Ψ, hu₀_norm, _, hu_tail_orth, hu_tail_ortho,
    _, hΨ_act, hΨ_det⟩ := exists_holonomy_split_of_det_neg_one Φ_F hdetneg
  have hr_eq : r = r' + 1 := by omega
  have hk_eq1 : k = r + 1 := by omega
  let G₀ : ∀ t : ℝ, TangentSpace I (γ t) := fun t ↦ ∑ a : Fin r, u₀ a • F a t
  let G_tail : Fin r' → ∀ t : ℝ, TangentSpace I (γ t) :=
    fun j t ↦ ∑ a : Fin r, u_tail j a • F a t
  have hF_inner (t : ℝ) (u v : EuclideanSpace ℝ (Fin r)) :
      ⟪∑ a : Fin r, u a • F a t, ∑ b : Fin r, v b • F b t⟫_ℝ = ⟪u, v⟫_ℝ := by
    rw [sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp (hFo t), mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
  have hF_lin_sm (w : EuclideanSpace ℝ (Fin r)) :
      IsSmoothSectionAlong I γ (fun t ↦ ∑ a : Fin r, w a • F a t) :=
    isSmoothSectionAlong_finset_sum Finset.univ hγ.contMDiff _ fun a _ ↦
      (hFs a).smul contDiff_const
  have hF_lin_mem (w : EuclideanSpace ℝ (Fin r)) (t : ℝ) :
      (∑ a : Fin r, w a • F a t) ∈ orthoComplSpan U3 t :=
    (orthoComplSpan U3 t).sum_mem fun a _ ↦ (orthoComplSpan U3 t).smul_mem _
      (((isParallelInDistribution_def (orthoComplSpan U3) (F a)).mp (hFp a)).1 t)
  have hU3_orth {X : ∀ t : ℝ, TangentSpace I (γ t)} (hX : ∀ t, X t ∈ orthoComplSpan U3 t)
      (i : Fin 3) (t : ℝ) : ⟪X t, U3 i t⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact (mem_orthoComplSpan_iff U3).mp (hX t) i
  have hG₀ : IsUnitNormalAlong I γ G₀ := (isUnitNormalAlong_def γ G₀).mpr ⟨hF_lin_sm u₀,
    fun t ↦ (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [one_pow, ← real_inner_self_eq_norm_sq, hF_inner t u₀ u₀, real_inner_self_eq_norm_sq,
        hu₀_norm, one_pow]),
    fun t ↦ hU3_orth (hF_lin_mem u₀) 0 t⟩
  have hG_tail_ortho (t : ℝ) : Orthonormal ℝ (fun j : Fin r' ↦ G_tail j t) :=
    orthonormal_iff_ite.mpr fun i j ↦ by
      rw [hF_inner t (u_tail i) (u_tail j)]; exact orthonormal_iff_ite.mp hu_tail_ortho i j
  let e1 : Fin r ≃ Fin (r' + 1) := finCongr hr_eq
  let e2 : Fin k ≃ Fin (r + 1) := finCongr hk_eq1
  let V₁ : Fin r → ∀ t : ℝ, TangentSpace I (γ t) :=
    fun j ↦ Fin.cons (α := fun _ ↦ ∀ s : ℝ, TangentSpace I (γ s)) W_f G_tail (e1 j)
  let V : Fin k → ∀ t : ℝ, TangentSpace I (γ t) :=
    fun j ↦ Fin.cons (α := fun _ ↦ ∀ s : ℝ, TangentSpace I (γ s)) N V₁ (e2 j)
  have hVs := consFrame_smooth hk_eq1 hN.smooth
    (consFrame_smooth hr_eq hWs fun j ↦ hF_lin_sm (u_tail j))
  have hV₁_orthN (t : ℝ) (j : Fin r) : ⟪V₁ j t, N t⟫_ℝ = 0 := by
    change ⟪Fin.cons (α := fun _ ↦ ∀ s : ℝ, TangentSpace I (γ s)) W_f G_tail (e1 j) t,
      N t⟫_ℝ = 0
    refine Fin.cases ?_ (fun l ↦ hU3_orth (hF_lin_mem (u_tail l)) 1 t) (e1 j)
    rw [real_inner_comm]; exact ((mem_horDistribution_iff).mp (hWH t)).2
  have hVo := consFrame_orthonormal hk_eq1 hN.norm_eq_one
    (consFrame_orthonormal hr_eq hW1 hG_tail_ortho
      (fun t j ↦ hU3_orth (hF_lin_mem (u_tail j)) 2 t)) hV₁_orthN
  have hVH (t : ℝ) (j : Fin k) : V j t ∈ horDistribution I γ G₀ t := by
    change Fin.cons (α := fun _ ↦ ∀ s : ℝ, TangentSpace I (γ s)) N V₁ (e2 j) t ∈
      horDistribution I γ G₀ t
    rw [mem_horDistribution_iff]
    refine Fin.cases ?_ (fun i ↦ ?_) (e2 j)
    · exact ⟨by rw [real_inner_comm]; exact hN.inner_curveVelocity t, hU3_orth (hF_lin_mem u₀) 1 t⟩
    · change ⟪curveVelocity I γ t,
        Fin.cons (α := fun _ ↦ ∀ s : ℝ, TangentSpace I (γ s)) W_f G_tail (e1 i) t⟫_ℝ = 0 ∧
        ⟪G₀ t, Fin.cons (α := fun _ ↦ ∀ s : ℝ, TangentSpace I (γ s)) W_f G_tail (e1 i) t⟫_ℝ = 0
      refine Fin.cases ?_ (fun l ↦ ?_) (e1 i)
      · exact ⟨((mem_horDistribution_iff).mp (hWH t)).1, hU3_orth (hF_lin_mem u₀) 2 t⟩
      · exact ⟨by rw [real_inner_comm]; exact hU3_orth (hF_lin_mem (u_tail l)) 0 t,
          by rw [real_inner_comm, Fin.cons_succ, hF_inner t (u_tail l) u₀,
            real_inner_comm, hu_tail_orth l]⟩
  have hG_tail_hol (t : ℝ) (v : EuclideanSpace ℝ (Fin r')) :
      tangentSpaceCast I (γ (t + ℓ)) (γ t) (∑ j : Fin r', v j • G_tail j (t + ℓ)) =
        ∑ j : Fin r', (Ψ v) j • G_tail j t := by
    have hsum_G (w : EuclideanSpace ℝ (Fin r')) (s : ℝ) :
        ∑ j : Fin r', w j • G_tail j s =
          ∑ a : Fin r, (∑ j : Fin r', w j • u_tail j) a • F a s := by
      simp_rw [G_tail, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← Finset.sum_smul]; congr 1
      simp only [Finset.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsum_G v (t + ℓ), hF_hol t (∑ j : Fin r', v j • u_tail j), hΨ_act v, ← hsum_G (Ψ v) t]
  let Φ₁ := extendIsometryById hr_eq Ψ
  let Φ := extendIsometryById hk_eq1 Φ₁
  obtain ⟨Ω, hΩ_or, σ, hσ_per, hσN⟩ := exists_closed_mappingTorus_hypersurface hℓ hγ hγp hG₀
    hVs hVo hVH (by omega) Φ
    (det_extendIsometryById hk_eq1 Φ₁ (det_extendIsometryById hr_eq Ψ hΨ_det))
    (consFrame_holonomy hk_eq1 hNp Φ₁ (consFrame_holonomy hr_eq hWp Ψ hG_tail_hol))
  refine ⟨Φ, Ω, hΩ_or, σ, hσ_per, ?_⟩
  rw [isLineOfCurvature_iff_geodesicTorsionVec_eq_zero hγ σ, hσN]
  intro t
  rw [geodesicTorsionVec_eq_sum hγ hG₀ hVo hVH t]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  suffices hzero : ⟪alongCurve (leviCivitaConnection I M) γ G₀ t, V j t⟫_ℝ = 0 by
    rw [geodesicTorsionVec_def, inner_neg_left, inner_tangentialProj_eq_self_of_mem (hVH t j),
      hzero, neg_zero, zero_smul]
  have hγd := hγ.contMDiff.mdifferentiable (by simp) t
  have hdiff_orth {Y : ∀ s : ℝ, TangentSpace I (γ s)} (hYs : IsSmoothSectionAlong I γ Y)
      (h0 : ∀ s, ⟪G₀ s, Y s⟫_ℝ = 0)
      (hDY : ⟪G₀ t, alongCurve (leviCivitaConnection I M) γ Y t⟫_ℝ = 0) :
      ⟪alongCurve (leviCivitaConnection I M) γ G₀ t, Y t⟫_ℝ = 0 := by
    have hd := (isMetricCompatible_leviCivitaConnection (I := I)
      (M := M)).hasDerivAt_inner_alongCurve hγd
        ((hF_lin_sm u₀).differentiableAt_sectionCoord t) (hYs.differentiableAt_sectionCoord t)
    linarith [hd.unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall h0))]
  have hDG₀_N : ⟪alongCurve (leviCivitaConnection I M) γ G₀ t, N t⟫_ℝ = 0 :=
    hdiff_orth hN.smooth (hU3_orth (hF_lin_mem u₀) 1) <| by
      rw [alongCurve_unitNormal_eq_sub hγ hN t, hW.geodesicTorsionVec_eq t, inner_sub_right,
        inner_neg_right, real_inner_smul_right, real_inner_smul_right,
        show ⟪G₀ t, curveVelocity I γ t⟫_ℝ = 0 from hU3_orth (hF_lin_mem u₀) 0 t,
        show ⟪G₀ t, W_f t⟫_ℝ = 0 from hU3_orth (hF_lin_mem u₀) 2 t,
        mul_zero, neg_zero, mul_zero, sub_zero]
  have hDG₀_W : ⟪alongCurve (leviCivitaConnection I M) γ G₀ t, W_f t⟫_ℝ = 0 :=
    hdiff_orth hWs (hU3_orth (hF_lin_mem u₀) 2) <| by
      have hG₀_H : G₀ t ∈ horDistribution I γ N t := mem_horDistribution_iff.mpr
        ⟨by rw [real_inner_comm]; exact hU3_orth (hF_lin_mem u₀) 0 t,
         by rw [real_inner_comm]; exact hU3_orth (hF_lin_mem u₀) 1 t⟩
      have hDW_par := ((isParallelInDistribution_def (horDistribution I γ N) W_f).mp hWpar).2 t
      rw [inducedCovDeriv_def] at hDW_par
      rw [real_inner_comm, ← inner_tangentialProj_eq_self_of_mem hG₀_H, hDW_par, inner_zero_left]
  have hG₀_par : IsParallelInDistribution I (orthoComplSpan U3) G₀ := by
    refine (isParallelInDistribution_def (orthoComplSpan U3) G₀).mpr ⟨hF_lin_mem u₀, fun s ↦ ?_⟩
    rw [inducedCovDeriv_def, tangentialProj_def,
      show G₀ = fun x ↦ ∑ a : Fin r, u₀ a • F a x from rfl,
      alongCurve_sum (leviCivitaConnection I M) γ Finset.univ _ fun a _ ↦
        ((hFs a).smul contDiff_const).differentiableAt_sectionCoord s, map_sum]
    exact Finset.sum_eq_zero fun a _ ↦ by
      rw [alongCurve_const_smul, map_smul, ← tangentialProj_def, ← inducedCovDeriv_def,
        ((isParallelInDistribution_def (orthoComplSpan U3) (F a)).mp (hFp a)).2 s, smul_zero]
  have hDG₀_tail (l : Fin r') :
      ⟪alongCurve (leviCivitaConnection I M) γ G₀ t, G_tail l t⟫_ℝ = 0 := by
    have hpar0 := ((isParallelInDistribution_def (orthoComplSpan U3) G₀).mp hG₀_par).2 t
    rw [inducedCovDeriv_def] at hpar0
    rw [← inner_tangentialProj_eq_self_of_mem (hF_lin_mem (u_tail l) t), hpar0, inner_zero_left]
  change ⟪alongCurve (leviCivitaConnection I M) γ G₀ t,
    Fin.cons (α := fun _ ↦ ∀ s : ℝ, TangentSpace I (γ s)) N V₁ (e2 j) t⟫_ℝ = 0
  refine Fin.cases hDG₀_N (fun i ↦ ?_) (e2 j)
  change ⟪alongCurve (leviCivitaConnection I M) γ G₀ t,
    Fin.cons (α := fun _ ↦ ∀ s : ℝ, TangentSpace I (γ s)) W_f G_tail (e1 i) t⟫_ℝ = 0
  exact Fin.cases hDG₀_W hDG₀_tail (e1 i)

/-- **Theorem 1.8 (`\label{mainTHM}`, converse for closed curves on an orientable manifold $M$)**:
suppose $M$ is orientable, $\gamma$ is an $\ell$-periodic ($\ell > 0$) unit-speed curve, $N$ is an
$\ell$-periodic torsion-defining unit normal along $\gamma$ with $\ell$-periodic witness $W$
parallel in $\mathcal{H}(N)$, and $\int_0^\ell \tau_g(t)\,dt = 2n\pi$ for some $n \in \mathbb{Z}$.
Then there exists an orientation-preserving orthogonal diffeomorphism $\varphi$ of
$\mathbb{R}^{m-2}$, an orientable open neighborhood $\Omega$ of the zero section in
`SmoothMappingTorus φ`, and an `ImmersedHypersurfaceAlong` on $\Omega$ with $\ell$-periodic lift
`curveIn` in which $\gamma$ is a line of curvature with unit normal $N(\theta)$ for
$\theta(t) = -\int_0^t \tau_g(s)\,ds$. -/
theorem exists_orientable_hypersurface_lineOfCurvature_closed_of_orientable
    [Orientable I M] {γ : ℝ → M} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hγ : IsUnitSpeedCurve I γ) (hγp : Function.Periodic γ ℓ)
    {N W_f : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    (hNp : IsPeriodicAlong I γ ℓ N)
    (hW : IsTorsionDefiningWith I γ N W_f) (hWp : IsPeriodicAlong I γ ℓ W_f)
    (hWpar : IsParallelInDistribution I (horDistribution I γ N) W_f)
    (htotal : ∃ n : ℤ, ∫ t in (0 : ℝ)..ℓ, geodesicTorsion I γ N W_f t = 2 * (n : ℝ) * Real.pi) :
    let k := Module.finrank ℝ E - 2
    ∃ (φ : EuclideanSpace ℝ (Fin k) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin k))⟯ EuclideanSpace ℝ (Fin k))
      (Ω : TopologicalSpace.Opens (SmoothMappingTorus φ)),
      Orientable (tubeModel k) Ω ∧
      ∃ σ : ImmersedHypersurfaceAlong (tubeModel k) Ω I M γ,
        Function.Periodic σ.curveIn ℓ ∧ IsLineOfCurvature σ ∧
        σ.unitNormalAlong =
          rotatedNormal I N W_f (fun r ↦ -(∫ s in (0 : ℝ)..r, geodesicTorsion I γ N W_f s)) := by
  obtain ⟨oM⟩ := (inferInstance : Orientable I M).nonempty_orientation
  obtain ⟨F, hU3s, hU3o, hU3p, hFs, hFo, hFp⟩ :=
    exists_parallel_frame_U3 hγ hγp hN hNp hW hWp
  obtain ⟨Φ_F, hdetF, hF_hol⟩ :=
    exists_holonomy_linearIsometryEquiv_det_one hℓ hγ.contMDiff hγp oM hU3s hU3o hU3p hFs hFo hFp
  obtain ⟨Φ, Ω, hΩ_or, σ, hσ_per, hloc, hσN⟩ :=
    exists_closed_hypersurface_of_det_one hℓ hγ hγp hN hNp hW hWp hWpar htotal
      hFs hFo hFp Φ_F hdetF hF_hol
  exact ⟨Φ.toContinuousLinearEquiv.toDiffeomorph, Ω, hΩ_or, σ, hσ_per, hloc, hσN⟩

/-- **Theorem 1.8 (`\label{mainTHM}`, converse for closed curves on an arbitrary Riemannian
manifold $M$)**: suppose $\gamma$ is an $\ell$-periodic ($\ell > 0$) unit-speed curve, $N$ is an
$\ell$-periodic torsion-defining unit normal along $\gamma$ with $\ell$-periodic witness $W$
parallel in $\mathcal{H}(N)$, and $\int_0^\ell \tau_g(t)\,dt = 2n\pi$ for some $n \in \mathbb{Z}$.
Then there exists an orientation-preserving orthogonal diffeomorphism $\varphi$ of
$\mathbb{R}^{m-2}$, an orientable open neighborhood $\Omega$ of the zero section in
`SmoothMappingTorus φ`, and an `ImmersedHypersurfaceAlong` on $\Omega$ with $\ell$-periodic lift
`curveIn` in which $\gamma$ is a closed line of curvature. -/
theorem exists_orientable_hypersurface_lineOfCurvature_closed
    {γ : ℝ → M} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hγ : IsUnitSpeedCurve I γ) (hγp : Function.Periodic γ ℓ)
    {N W_f : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    (hNp : IsPeriodicAlong I γ ℓ N)
    (hW : IsTorsionDefiningWith I γ N W_f) (hWp : IsPeriodicAlong I γ ℓ W_f)
    (hWpar : IsParallelInDistribution I (horDistribution I γ N) W_f)
    (htotal : ∃ n : ℤ, ∫ t in (0 : ℝ)..ℓ, geodesicTorsion I γ N W_f t = 2 * (n : ℝ) * Real.pi) :
    let k := Module.finrank ℝ E - 2
    ∃ (φ : EuclideanSpace ℝ (Fin k) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin k))⟯ EuclideanSpace ℝ (Fin k))
      (Ω : TopologicalSpace.Opens (SmoothMappingTorus φ)),
      Orientable (tubeModel k) Ω ∧
      ∃ σ : ImmersedHypersurfaceAlong (tubeModel k) Ω I M γ,
        Function.Periodic σ.curveIn ℓ ∧ IsLineOfCurvature σ := by
  obtain ⟨F, hU3s, hU3o, hU3p, hFs, hFo, hFp⟩ :=
    exists_parallel_frame_U3 hγ hγp hN hNp hW hWp
  obtain ⟨Φ_F, hdet_pm, hF_hol⟩ :=
    exists_holonomy_linearIsometryEquiv hγ.contMDiff hγp hU3s hU3o hU3p hFs hFo hFp
  rcases hdet_pm with hdet1 | hdetneg
  · obtain ⟨Φ, Ω, hΩ_or, σ, hσ_per, hloc, _⟩ :=
      exists_closed_hypersurface_of_det_one hℓ hγ hγp hN hNp hW hWp hWpar htotal
        hFs hFo hFp Φ_F hdet1 hF_hol
    exact ⟨Φ.toContinuousLinearEquiv.toDiffeomorph, Ω, hΩ_or, σ, hσ_per, hloc⟩
  · obtain ⟨Φ, Ω, hΩ_or, σ, hσ_per, hloc⟩ :=
      exists_closed_hypersurface_of_det_neg_one hℓ hγ hγp hN hNp hW hWp hWpar
        hFs hFo hFp Φ_F hdetneg hF_hol
    exact ⟨Φ.toContinuousLinearEquiv.toDiffeomorph, Ω, hΩ_or, σ, hσ_per, hloc⟩

/-- **Theorem 1.8 (`\label{mainTHM}`, converse for closed curves in dimension 3, without ambient
orientability)**: when $\dim M = 3$, the complementary distribution $(E \oplus N \oplus W)^\perp$
has rank $0$, so the rotated axis $H_1(\theta)$ alone forms an $\ell$-periodic orthonormal frame of
$\mathcal{H}(N(\theta))$, and the closed normal exponential tube descends directly to an orientable
open neighborhood of the zero section in `SmoothMappingTorus (Diffeomorph.refl _)` without any
orientability assumption on $M$. -/
theorem exists_orientable_hypersurface_lineOfCurvature_closed_dim_three
    (hdim : Module.finrank ℝ E = 3)
    {γ : ℝ → M} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hγ : IsUnitSpeedCurve I γ) (hγp : Function.Periodic γ ℓ)
    {N W_f : ∀ t : ℝ, TangentSpace I (γ t)} (hN : IsUnitNormalAlong I γ N)
    (hNp : IsPeriodicAlong I γ ℓ N)
    (hW : IsTorsionDefiningWith I γ N W_f) (hWp : IsPeriodicAlong I γ ℓ W_f)
    (hWpar : IsParallelInDistribution I (horDistribution I γ N) W_f)
    (htotal : ∃ n : ℤ, ∫ t in (0 : ℝ)..ℓ, geodesicTorsion I γ N W_f t = 2 * (n : ℝ) * Real.pi) :
    let k := Module.finrank ℝ E - 2
    let φ : EuclideanSpace ℝ (Fin k) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin k)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin k))⟯ EuclideanSpace ℝ (Fin k) :=
      (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin k))).toContinuousLinearEquiv.toDiffeomorph
    ∃ (Ω : TopologicalSpace.Opens (SmoothMappingTorus φ)),
      Orientable (tubeModel k) Ω ∧
      ∃ σ : ImmersedHypersurfaceAlong (tubeModel k) Ω I M γ,
        Function.Periodic σ.curveIn ℓ ∧ IsLineOfCurvature σ ∧
        σ.unitNormalAlong =
          rotatedNormal I N W_f (fun r ↦ -(∫ s in (0 : ℝ)..r, geodesicTorsion I γ N W_f s)) := by
  intro k φ
  let θ : ℝ → ℝ := fun r ↦ -(∫ s in (0 : ℝ)..r, geodesicTorsion I γ N W_f s)
  let Nθ := rotatedNormal I N W_f θ
  obtain ⟨hNθ, hH1θ_per, hH1θ_sm, hH1θ_norm, hH1θ_mem⟩ :=
    rotatedData_closed_props hγ hγp hN hNp hW hWp htotal
  let V : Fin k → ∀ t : ℝ, TangentSpace I (γ t) := fun _ ↦ rotatedAxis I W_f N θ
  have hVs : ∀ j : Fin k, IsSmoothSectionAlong I γ (V j) := fun _ ↦ hH1θ_sm
  have hVo (t : ℝ) : Orthonormal ℝ (fun j : Fin k ↦ V j t) := by
    rw [orthonormal_iff_ite]; intro a b
    have hab : a = b := Fin.ext (by omega)
    subst hab
    have h1 : ‖V a t‖ = 1 := hH1θ_norm t
    simp [h1]
  have hVH (t : ℝ) (j : Fin k) : V j t ∈ horDistribution I γ Nθ t := hH1θ_mem t
  have hV_hol (t : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
      tangentSpaceCast I (γ (t + ℓ)) (γ t) (∑ j : Fin k, u j • V j (t + ℓ)) =
        ∑ j : Fin k, (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin k)) u) j • V j t := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]; exact congrArg (u j • ·) (hH1θ_per.tangentSpaceCast_eq t)
  obtain ⟨Ω, hΩ_or, σ, hσ_per, hσN⟩ :=
    exists_closed_mappingTorus_hypersurface hℓ hγ hγp hNθ hVs hVo hVH (by omega)
      (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin k))) (by simp) hV_hol
  refine ⟨Ω, hΩ_or, σ, hσ_per, ?_, hσN⟩
  rw [isLineOfCurvature_iff_geodesicTorsionVec_eq_zero hγ σ, hσN]
  exact fun t ↦ geodesicTorsionVec_rotatedNormal_eq_zero_of_neg_integral hγ hN hW hWpar t

end TheoremMainConverse

/-! ### 4. Counterexample in flat $\mathbb{R}^4$ for Remark 1.7(2) without axis periodicity -/

section Remark172Counterexample

/-- **Counterexample to Remark 1.7(2) without periodicity of the axis field $H$**:
in flat Euclidean space $\mathbb{R}^4$ (`EuclideanSpace ℝ (Fin 4)`), along the closed unit-speed
circle $\gamma(t) = (\cos t, \sin t, 0, 0)$ of period $\ell = 2\pi$, take the $2\pi$-periodic unit
normal $N(t) = (\cos t, \sin t, 0, 0)$, the smooth unit axis
$H(t) = (0, 0, \cos(t/2), \sin(t/2)) \in \Gamma(\mathcal{H}(N))$ satisfying $H(t + 2\pi) = -H(t)$,
and the smooth rotation angle $\theta(t) = (\pi/2)\cos(t/2)$. Then
$Z(t) = -\sin(\theta(t)) H(t) + \cos(\theta(t)) N(t)$ is a smooth $2\pi$-periodic unit normal along
$\gamma$ that is a rotation of $N$ with axis $H$, yet $\theta(2\pi) - \theta(0) = -\pi$, so
$\theta$ is **not** closed ($\neg \mathrm{IsClosedRotationAngle}\,(2\pi)\,\theta$). -/
theorem exists_closed_curve_nonclosed_rotation_fin_four :
    let E4 := EuclideanSpace ℝ (Fin 4)
    let I4 := 𝓘(ℝ, E4)
    ∃ (γ : ℝ → E4) (N Z H : ∀ t : ℝ, TangentSpace I4 (γ t)) (θ : ℝ → ℝ),
      IsUnitSpeedCurve I4 γ ∧ Function.Periodic γ (2 * Real.pi) ∧
      IsUnitNormalAlong I4 γ N ∧ IsPeriodicAlong I4 γ (2 * Real.pi) N ∧
      IsUnitNormalAlong I4 γ Z ∧ IsPeriodicAlong I4 γ (2 * Real.pi) Z ∧
      IsSmoothSectionAlong I4 γ H ∧ (∀ t, ‖H t‖ = 1) ∧
      (∀ t, H t ∈ horDistribution I4 γ N t) ∧
      ContDiff ℝ ∞ θ ∧
      (∀ t, Z t = rotatedNormal I4 N H θ t) ∧
      ¬ IsClosedRotationAngle (2 * Real.pi) θ := by
  intro E4 I4
  let mk4 : ℝ → ℝ → ℝ → ℝ → E4 := fun a b c d ↦ WithLp.toLp 2 ![a, b, c, d]
  have hmk4_smooth {f₀ f₁ f₂ f₃ : ℝ → ℝ} (h0 : ContDiff ℝ ∞ f₀) (h1 : ContDiff ℝ ∞ f₁)
      (h2 : ContDiff ℝ ∞ f₂) (h3 : ContDiff ℝ ∞ f₃) :
      ContDiff ℝ ∞ (fun t ↦ mk4 (f₀ t) (f₁ t) (f₂ t) (f₃ t)) := by
    rw [show (fun t ↦ mk4 (f₀ t) (f₁ t) (f₂ t) (f₃ t)) =
        (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv ∘
          fun t ↦ ![f₀ t, f₁ t, f₂ t, f₃ t] from rfl]
    refine ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.contDiff).comp ?_
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hmk4_inner (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
      ⟪mk4 a₁ b₁ c₁ d₁, mk4 a₂ b₂ c₂ d₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ + d₁ * d₂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [mk4, dotProduct, Fin.sum_univ_four]
    ring
  have hmk4_norm_one {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
      ‖mk4 a b c d‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow, ← real_inner_self_eq_norm_sq, hmk4_inner]
    linarith
  let toTS (x : E4) (v : E4) : TangentSpace I4 x := (tangentSpaceCastModel I4 x).symm v
  have htoTS_inner (x : E4) (u v : E4) : ⟪toTS x u, toTS x v⟫_ℝ = ⟪u, v⟫_ℝ := rfl
  have htoTS_norm (x : E4) (u : E4) : ‖toTS x u‖ = ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, htoTS_inner]
  let γ : ℝ → E4 := fun t ↦ mk4 (Real.cos t) (Real.sin t) 0 0
  let N : ∀ t : ℝ, TangentSpace I4 (γ t) := fun t ↦ toTS (γ t) (mk4 (Real.cos t) (Real.sin t) 0 0)
  let H : ∀ t : ℝ, TangentSpace I4 (γ t) :=
    fun t ↦ toTS (γ t) (mk4 0 0 (Real.cos (t / 2)) (Real.sin (t / 2)))
  let θ : ℝ → ℝ := fun t ↦ (Real.pi / 2) * Real.cos (t / 2)
  let Z : ∀ t : ℝ, TangentSpace I4 (γ t) := rotatedNormal I4 N H θ
  have hγ_cd : ContDiff ℝ ∞ γ :=
    hmk4_smooth Real.contDiff_cos Real.contDiff_sin contDiff_const contDiff_const
  have hγ_vel (t : ℝ) : curveVelocity I4 γ t = toTS (γ t) (mk4 (-Real.sin t) (Real.cos t) 0 0) := by
    have hhd : HasDerivAt γ (mk4 (-Real.sin t) (Real.cos t) 0 0) t := by
      have hpi : HasDerivAt (fun s ↦ ![Real.cos s, Real.sin s, (0 : ℝ), (0 : ℝ)])
          ![-Real.sin t, Real.cos t, (0 : ℝ), (0 : ℝ)] t := by
        rw [hasDerivAt_pi]
        intro i
        fin_cases i
        · exact Real.hasDerivAt_cos t
        · exact Real.hasDerivAt_sin t
        · exact hasDerivAt_const t (0 : ℝ)
        · exact hasDerivAt_const t (0 : ℝ)
      exact (WithLp.linearEquiv 2 ℝ
        (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t hpi
    rw [curveVelocity_eq_deriv, hhd.deriv]
    rfl
  have hγ_us : IsUnitSpeedCurve I4 γ :=
    (isUnitSpeedCurve_def γ).mpr
      ⟨hγ_cd.contMDiff, fun t ↦ by
        rw [hγ_vel t, htoTS_norm]
        refine hmk4_norm_one (a := -Real.sin t) (b := Real.cos t) (c := 0) (d := 0) ?_
        have hsc := Real.sin_sq_add_cos_sq t
        rw [neg_sq]
        linarith⟩
  have hγ_per : Function.Periodic γ (2 * Real.pi) := fun t ↦ by
    simp [γ, mk4, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hconst_sm (w : E4) :
      IsSmoothSectionAlong I4 γ (fun t ↦ toTS (γ t) w) := by
    rw [isSmoothSectionAlong_def]
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const I4 w ∞).comp
      hγ_cd.contMDiff
  have hmk_smooth {v : ℝ → E4} (hv : ContDiff ℝ ∞ v) :
      IsSmoothSectionAlong I4 γ (fun t ↦ toTS (γ t) (v t)) := by
    let b4 := EuclideanSpace.basisFun (Fin 4) ℝ
    have hcoord (i : Fin 4) : ContDiff ℝ ∞ (fun t ↦ (v t).ofLp i) := by
      have hlp : ContDiff ℝ ∞ (fun t ↦ (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)) (v t)) :=
        (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toContinuousLinearEquiv.contDiff.comp hv
      exact (contDiff_pi.mp hlp) i
    have hV_eq : (fun t ↦ toTS (γ t) (v t)) =
        fun t ↦ ∑ i : Fin 4, ((v t).ofLp i) • toTS (γ t) (b4 i) := by
      funext t
      apply (tangentSpaceCastModel I4 (γ t)).injective
      have hb : v t = ∑ i : Fin 4, ((v t).ofLp i) • b4 i := by
        ext i
        simp [b4, EuclideanSpace.basisFun_apply, Finset.sum_apply, Pi.single_apply]
      simpa [toTS, map_sum, map_smul] using hb
    rw [hV_eq]
    exact isSmoothSectionAlong_finset_sum Finset.univ hγ_cd.contMDiff _ fun i _ ↦
      (hconst_sm (b4 i)).smul (hcoord i)
  have hN_sm : IsSmoothSectionAlong I4 γ N := hmk_smooth hγ_cd
  have hN_un : IsUnitNormalAlong I4 γ N :=
    (isUnitNormalAlong_def γ N).mpr
      ⟨hN_sm,
        fun t ↦ by
          rw [htoTS_norm]
          exact hmk4_norm_one (a := Real.cos t) (b := Real.sin t) (c := 0) (d := 0) (by
            have hsc := Real.sin_sq_add_cos_sq t
            linarith),
        fun t ↦ by
          rw [hγ_vel t, htoTS_inner, hmk4_inner]; ring⟩
  have hN_per : IsPeriodicAlong I4 γ (2 * Real.pi) N := by
    rw [isPeriodicAlong_iff_tangentSpaceCast]
    refine ⟨hγ_per, fun t ↦ ?_⟩
    apply (tangentSpaceCastModel I4 (γ t)).injective
    have h1 : tangentSpaceCastModel I4 (γ t)
        (tangentSpaceCast I4 (γ (t + 2 * Real.pi)) (γ t) (N (t + 2 * Real.pi))) =
        mk4 (Real.cos (t + 2 * Real.pi)) (Real.sin (t + 2 * Real.pi)) 0 0 := by
      have hheq := TauCeti.heq_tangentSpaceCast (hγ_per t) (N (t + 2 * Real.pi))
      have hsub : ∀ (p q : E4) (hpq : p = q) (u : TangentSpace I4 p) (w : TangentSpace I4 q),
          HEq u w → tangentSpaceCastModel I4 p u = tangentSpaceCastModel I4 q w := by
        rintro p q rfl u w hu; cases eq_of_heq hu; rfl
      rw [hsub _ _ (hγ_per t).symm _ _ hheq]
      simp [N, toTS]
    rw [h1]
    simp [N, toTS, mk4, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hH_cd : ContDiff ℝ ∞ (fun t ↦ mk4 0 0 (Real.cos (t / 2)) (Real.sin (t / 2))) :=
    hmk4_smooth contDiff_const contDiff_const
      (Real.contDiff_cos.comp (contDiff_id.div_const 2))
      (Real.contDiff_sin.comp (contDiff_id.div_const 2))
  have hH_sm : IsSmoothSectionAlong I4 γ H := hmk_smooth hH_cd
  have hH_norm (t : ℝ) : ‖H t‖ = 1 := by
    rw [htoTS_norm]
    exact hmk4_norm_one (a := 0) (b := 0) (c := Real.cos (t / 2)) (d := Real.sin (t / 2)) (by
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      linarith)
  have hH_mem (t : ℝ) : H t ∈ horDistribution I4 γ N t := by
    rw [mem_horDistribution_iff, hγ_vel t, htoTS_inner, htoTS_inner, hmk4_inner, hmk4_inner]
    exact ⟨by ring, by ring⟩
  have hθ_cd : ContDiff ℝ ∞ θ :=
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.div_const 2))
  have hZ_un : IsUnitNormalAlong I4 γ Z :=
    isUnitNormalAlong_rotatedNormal hN_un hH_sm hH_norm hH_mem hθ_cd
  have hZ_per : IsPeriodicAlong I4 γ (2 * Real.pi) Z := by
    rw [isPeriodicAlong_iff_tangentSpaceCast]
    refine ⟨hγ_per, fun t ↦ ?_⟩
    apply (tangentSpaceCastModel I4 (γ t)).injective
    have hhalf : (t + 2 * Real.pi) / 2 = t / 2 + Real.pi := by ring
    have hθ_neg : θ (t + 2 * Real.pi) = -θ t := by
      simp only [θ, hhalf, Real.cos_add_pi]; ring
    have hH_neg : mk4 0 0 (Real.cos ((t + 2 * Real.pi) / 2)) (Real.sin ((t + 2 * Real.pi) / 2)) =
        -mk4 0 0 (Real.cos (t / 2)) (Real.sin (t / 2)) := by
      apply (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).injective
      rw [map_neg]
      ext i
      fin_cases i <;> simp [mk4, hhalf, Real.cos_add_pi, Real.sin_add_pi]
    have hN_eq : mk4 (Real.cos (t + 2 * Real.pi)) (Real.sin (t + 2 * Real.pi)) 0 0 =
        mk4 (Real.cos t) (Real.sin t) 0 0 := by
      simp [mk4, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have hsub : ∀ (p q : E4) (hpq : p = q) (u : TangentSpace I4 p) (w : TangentSpace I4 q),
        HEq u w → tangentSpaceCastModel I4 p u = tangentSpaceCastModel I4 q w := by
      rintro p q rfl u w hu; cases eq_of_heq hu; rfl
    have hheq := TauCeti.heq_tangentSpaceCast (hγ_per t) (Z (t + 2 * Real.pi))
    rw [hsub _ _ (hγ_per t).symm _ _ hheq]
    simp only [Z, rotatedNormal_def, map_add, map_smul, N, H, toTS,
      ContinuousLinearEquiv.apply_symm_apply]
    rw [hθ_neg, Real.sin_neg, Real.cos_neg, hH_neg, hN_eq, smul_neg, neg_neg, neg_smul]
  have hnot_closed : ¬ IsClosedRotationAngle (2 * Real.pi) θ := by
    intro hcl
    obtain ⟨n, hn⟩ := (isClosedRotationAngle_def (2 * Real.pi) θ).mp hcl
    have h0 : θ 0 = Real.pi / 2 := by simp [θ]
    have h2pi : θ (2 * Real.pi) = -(Real.pi / 2) := by
      have hdiv : 2 * Real.pi / 2 = Real.pi := by ring
      simp [θ, hdiv]
    rw [h2pi, h0] at hn
    have hcast : (2 * (n : ℝ) + 1) * Real.pi = 0 := by linarith
    have hzero : 2 * (n : ℝ) + 1 = 0 := (mul_eq_zero.mp hcast).resolve_right Real.pi_ne_zero
    have hint : (2 * n + 1 : ℤ) = 0 := by
      exact_mod_cast hzero
    omega
  exact ⟨γ, N, Z, H, θ, hγ_us, hγ_per, hN_un, hN_per, hZ_un, hZ_per, hH_sm, hH_norm, hH_mem,
    hθ_cd, fun _ ↦ rfl, hnot_closed⟩

end Remark172Counterexample

end Papers.arxiv_2308_12684
