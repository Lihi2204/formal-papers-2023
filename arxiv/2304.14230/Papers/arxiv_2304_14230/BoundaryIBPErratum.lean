module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Frachon, Erik Nilsson, Sara Zahedi,
   "Divergence-free cut finite element methods for Stokes flow", arXiv:2304.14230 (v1),
   https://arxiv.org/abs/2304.14230, DOI: https://doi.org/10.1007/s10543-024-01040-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14230.CutMesh

/-!
# Vorticity-Velocity Integration by Parts Sign Correction

This module formalizes (under standard Lean axioms) the repaired integration-by-parts identity for
the 2D vorticity-velocity equation in `NumericalMethods.tex` (`eqs. (73)-(74)` and `(79)`) and
refutes the unnegated boundary sign printed in the paper.

In `Mesh.tex:66-80`, the paper defines `\mathrm{curl}\,\mathbf{u} = \partial_2 u_1 -
\partial_1 u_2`, `\mathrm{curl}\,\phi = (-\partial_2 \phi, \partial_1 \phi)^T`, and the boundary
tangent `\mathbf{t} = \mathrm{rot}_{\pi/2}(\mathbf{n}) = (-n_2, n_1)^T` obtained by
counterclockwise quarter-turn rotation of the outward unit normal `\mathbf{n}`. Applying the
Gauss–Green divergence theorem (`TauCeti.PDE.gaussGreen_outward`) to the rotated vector field
`\mathbf{F}(\mathbf{y}) = \phi(\mathbf{y})\,\mathrm{rot}_{\pi/2}(\mathbf{u}(\mathbf{y})) =
(-\phi u_2, \phi u_1)^T` gives
`\mathrm{div}\,\mathbf{F} = (\mathrm{curl}\,\mathbf{u})\,\phi - \mathbf{u} \cdot
\mathrm{curl}\,\phi` in `\Omega` and `\mathbf{F} \cdot \mathbf{n} = -(\mathbf{u} \cdot
\mathbf{t})\,\phi` on `\partial\Omega`. Hence
`\int_\Omega (\mu^{-1} \omega \phi - \mathbf{u} \cdot \mathrm{curl}\,\phi)\,\mathrm{d}x =
-\int_{\partial\Omega} (\mathbf{g} \cdot \mathbf{t})\,\phi\,\mathrm{d}s`,
whereas `NumericalMethods.tex:73-74` and `79` (as well as the downstream weak forms in
`eqs. (98)`, `(130)`, and `(168)`) display a `+` sign on the boundary term.

## Main declarations

* `divVec_smul_rotQuarterFinTwoₗᵢ`: pointwise divergence of `\phi\,\mathrm{rot}_{\pi/2}(\mathbf{u})`
  expressed as `\mathrm{curl}\,\mathbf{u} \cdot \phi -
  \langle \mathbf{u}, \mathrm{curl}\,\phi \rangle`.
* `inner_smul_rotQuarterFinTwoₗᵢ`: pointwise boundary normal contraction identity
  `\langle \phi\,\mathrm{rot}_{\pi/2}(\mathbf{u}), \mathbf{n} \rangle = -\langle \mathbf{u},
  \mathbf{t} \rangle \phi`.
* `vorticityIBP_repaired`: exact integration-by-parts identity on any compact smooth-boundary
  domain `\Omega \subseteq \mathbb{R}^2`.
* `vorticityStokesIBP_repaired`: vorticity-velocity boundary integration-by-parts identity under
  `\mu^{-1}\omega - \mathrm{curl}\,\mathbf{u} = 0` in `\Omega` and `\mathbf{u} = \mathbf{g}` on
  `\partial\Omega`.
* `vorticityIBP_paper_witness_disproof`: explicit unit-disk counterexample
  `\Omega = \overline{B(0, 1)}`, `\mathbf{u}(x) = (-x_2, x_1)`, `\mu = 1`, `\omega = -2`,
  `\phi = 1`, `\mathbf{g} = \mathbf{u}` witnessing failure of the paper's `+` boundary sign and
  validity of the repaired `-` boundary sign.
* `not_vorticityIBP_paper_identity`: formal refutation of the universally quantified paper identity.

## Source correspondence

* `NumericalMethods.tex:71-83` (`eqs. (73)-(74), (79)`), `Mesh.tex:66-80`:
  `divVec_smul_rotQuarterFinTwoₗᵢ`, `inner_smul_rotQuarterFinTwoₗᵢ`, `vorticityIBP_repaired`,
  `vorticityStokesIBP_repaired`, `vorticityIBP_paper_witness_disproof`,
  `not_vorticityIBP_paper_identity`.
-/

public section

namespace Papers.arxiv_2304_14230

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### 1. Pointwise Divergence and Normal-Trace Rotation Identities -/

private lemma partialDeriv2_mul_coord {phi : Vec2 → ℝ} {u : Vec2 → Vec2} {x : Vec2}
    (hphi : DifferentiableAt ℝ phi x) (hu : DifferentiableAt ℝ u x)
    (i j : Fin 2) :
    partialDeriv2 j (fun y ↦ phi y * u y i) x =
      phi x * partialDeriv2 j (fun y ↦ u y i) x + u x i * partialDeriv2 j phi x := by
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
    (EuclideanSpace.proj i : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu
  have hmul : HasFDerivAt (fun y ↦ phi y * u y i)
      (phi x • fderiv ℝ (fun y ↦ u y i) x + u x i • fderiv ℝ phi x) x :=
    hphi.hasFDerivAt.mul hui.hasFDerivAt
  rw [partialDeriv2_def, partialDeriv2_def, partialDeriv2_def, hmul.fderiv]
  simp [smul_eq_mul]

private lemma partialDeriv2_neg_mul_coord {phi : Vec2 → ℝ} {u : Vec2 → Vec2} {x : Vec2}
    (hphi : DifferentiableAt ℝ phi x) (hu : DifferentiableAt ℝ u x)
    (i j : Fin 2) :
    partialDeriv2 j (fun y ↦ -(phi y * u y i)) x =
      -(phi x * partialDeriv2 j (fun y ↦ u y i) x + u x i * partialDeriv2 j phi x) := by
  have hdiff : DifferentiableAt ℝ (fun y ↦ phi y * u y i) x :=
    hphi.mul ((EuclideanSpace.proj i : Vec2 →L[ℝ] ℝ).differentiableAt.comp x hu)
  have hneg : HasFDerivAt (fun y ↦ -(phi y * u y i))
      (-fderiv ℝ (fun y ↦ phi y * u y i) x) x :=
    hdiff.hasFDerivAt.neg
  rw [partialDeriv2_def, hneg.fderiv, neg_apply,
    ← partialDeriv2_def, partialDeriv2_mul_coord hphi hu i j]

/-- Pointwise divergence identity for the quarter-turn rotated product field
`\mathbf{F}(\mathbf{y}) = \phi(\mathbf{y})\,\mathrm{rot}_{\pi/2}(\mathbf{u}(\mathbf{y}))`:
`\mathrm{div}\,\mathbf{F}(x) = \mathrm{curl}\,\mathbf{u}(x)\,\phi(x) -
\langle \mathbf{u}(x), \mathrm{curl}\,\phi(x) \rangle`. -/
theorem divVec_smul_rotQuarterFinTwoₗᵢ {phi : Vec2 → ℝ} {u : Vec2 → Vec2} {x : Vec2}
    (hphi : DifferentiableAt ℝ phi x) (hu : DifferentiableAt ℝ u x) :
    TauCeti.PDE.divVec (fun y ↦ phi y • EuclideanSpace.rotQuarterFinTwoₗᵢ (u y)) x =
      curlVec2D u x * phi x - ⟪u x, curlScalar2D phi x⟫_ℝ := by
  let rotCLM : Vec2 →L[ℝ] Vec2 :=
    EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearEquiv.toContinuousLinearMap
  have hF : DifferentiableAt ℝ
      (fun y ↦ phi y • EuclideanSpace.rotQuarterFinTwoₗᵢ (u y)) x :=
    hphi.smul (rotCLM.differentiableAt.comp x hu)
  rw [TauCeti.PDE.divVec_eq_sum_single hF, Fin.sum_univ_two]
  have h0 : (fun y ↦ ((phi y • EuclideanSpace.rotQuarterFinTwoₗᵢ (u y)).ofLp 0)) =
      fun y ↦ -(phi y * u y 1) := by
    ext y
    change phi y * (EuclideanSpace.rotQuarterFinTwoₗᵢ (u y)) 0 = -(phi y * u y 1)
    rw [EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero]
    ring
  have h1 : (fun y ↦ ((phi y • EuclideanSpace.rotQuarterFinTwoₗᵢ (u y)).ofLp 1)) =
      fun y ↦ phi y * u y 0 := by
    ext y
    change phi y * (EuclideanSpace.rotQuarterFinTwoₗᵢ (u y)) 1 = phi y * u y 0
    rw [EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one]
  rw [h0, h1, ← partialDeriv2_def, ← partialDeriv2_def,
    partialDeriv2_neg_mul_coord hphi hu 1 0, partialDeriv2_mul_coord hphi hu 0 1,
    curlVec2D_def, inner_vec2_eq, curlScalar2D_zero, curlScalar2D_one]
  ring

/-- Pointwise inner product of `\phi\,\mathrm{rot}_{\pi/2}(\mathbf{u})` with a normal field
`\mathbf{n}` in terms of the counterclockwise boundary tangent
`\mathbf{t} = \mathrm{rot}_{\pi/2}(\mathbf{n})`:
`\langle \phi\,\mathrm{rot}_{\pi/2}(\mathbf{u}), \mathbf{n} \rangle =
-\langle \mathbf{u}, \mathbf{t} \rangle \phi`. -/
theorem inner_smul_rotQuarterFinTwoₗᵢ (phi : Vec2 → ℝ) (u n : Vec2 → Vec2) (x : Vec2) :
    ⟪phi x • EuclideanSpace.rotQuarterFinTwoₗᵢ (u x), n x⟫_ℝ =
      -⟪u x, bdryTangent n x⟫_ℝ * phi x := by
  rw [real_inner_smul_left, EuclideanSpace.inner_rotQuarterFinTwoₗᵢ_left, ← bdryTangent_def]
  ring

/-! ### 2. Repaired Vorticity-Velocity Integration by Parts -/

/-- Repaired vorticity-velocity integration-by-parts identity on any compact smooth-boundary
domain `\Omega \subseteq \mathbb{R}^2`:
`\int_\Omega (\mathrm{curl}\,\mathbf{u} \cdot \phi - \mathbf{u} \cdot \mathrm{curl}\,\phi)
= -\int_{\partial\Omega} (\mathbf{u} \cdot \mathbf{t})\,\phi\,\mathrm{d}s`. -/
theorem vorticityIBP_repaired {Ω W : Set Vec2} (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω)
    (hW : IsOpen W) (hsub : Ω ⊆ W) {u : Vec2 → Vec2} {phi : Vec2 → ℝ}
    (hu : ContDiffOn ℝ 1 u W) (hphi : ContDiffOn ℝ 1 phi W) :
    ∫ x in Ω, (curlVec2D u x * phi x - ⟪u x, curlScalar2D phi x⟫_ℝ) =
      - ∫ x, ⟪u x, bdryTangent (TauCeti.PDE.boundaryOutwardUnitNormal Ω) x⟫_ℝ * phi x
        ∂TauCeti.PDE.surfaceMeasure Ω := by
  let rotCLM : Vec2 →L[ℝ] Vec2 :=
    EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearEquiv.toContinuousLinearMap
  let F : Vec2 → Vec2 := fun y ↦ phi y • EuclideanSpace.rotQuarterFinTwoₗᵢ (u y)
  have hF_cd : ContDiffOn ℝ 1 F W := by
    change ContDiffOn ℝ 1 (fun y ↦ phi y • rotCLM (u y)) W
    exact hphi.smul (rotCLM.contDiff.comp_contDiffOn hu)
  have hgg := TauCeti.PDE.gaussGreen_outward (by norm_num : 2 ≤ 2) hΩ hW hsub hF_cd
  have hLHS :
      ∫ x in Ω, (curlVec2D u x * phi x - ⟪u x, curlScalar2D phi x⟫_ℝ) =
        ∫ x in Ω, TauCeti.PDE.divVec F x := by
    refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ ?_
    have hxW : W ∈ 𝓝 x := hW.mem_nhds (hsub hx)
    have hphi_at : DifferentiableAt ℝ phi x := (hphi.contDiffAt hxW).differentiableAt (by simp)
    have hu_at : DifferentiableAt ℝ u x := (hu.contDiffAt hxW).differentiableAt (by simp)
    exact (divVec_smul_rotQuarterFinTwoₗᵢ hphi_at hu_at).symm
  have hRHS :
      ∫ x, ⟪F x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ ∂TauCeti.PDE.surfaceMeasure Ω =
        - ∫ x, ⟪u x, bdryTangent (TauCeti.PDE.boundaryOutwardUnitNormal Ω) x⟫_ℝ * phi x
          ∂TauCeti.PDE.surfaceMeasure Ω := by
    have heq :
        (fun x ↦ ⟪F x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ) =
          fun x ↦ -(⟪u x, bdryTangent (TauCeti.PDE.boundaryOutwardUnitNormal Ω) x⟫_ℝ * phi x) := by
      ext x
      simpa [F, neg_mul] using
        inner_smul_rotQuarterFinTwoₗᵢ phi u (TauCeti.PDE.boundaryOutwardUnitNormal Ω) x
    rw [heq, integral_neg]
  exact hLHS.trans (hgg.trans hRHS)

/-- Repaired vorticity-velocity integration-by-parts identity under the Stokes vorticity relation
`\mu^{-1}\omega - \mathrm{curl}\,\mathbf{u} = 0` in `\Omega` and Dirichlet boundary condition
`\mathbf{u} = \mathbf{g}` on `\partial\Omega` (correcting `NumericalMethods.tex:73-74, 79`). -/
theorem vorticityStokesIBP_repaired {Ω W : Set Vec2} (hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω)
    (hW : IsOpen W) (hsub : Ω ⊆ W) {mu : ℝ} {omega phi : Vec2 → ℝ} {u g : Vec2 → Vec2}
    (hu : ContDiffOn ℝ 1 u W) (hphi : ContDiffOn ℝ 1 phi W)
    (homega : ∀ x ∈ Ω, mu⁻¹ * omega x - curlVec2D u x = 0)
    (hbc : ∀ x ∈ frontier Ω, u x = g x) :
    ∫ x in Ω, (mu⁻¹ * omega x * phi x - ⟪u x, curlScalar2D phi x⟫_ℝ) =
      - ∫ x, ⟪g x, bdryTangent (TauCeti.PDE.boundaryOutwardUnitNormal Ω) x⟫_ℝ * phi x
        ∂TauCeti.PDE.surfaceMeasure Ω := by
  have hLHS :
      ∫ x in Ω, (mu⁻¹ * omega x * phi x - ⟪u x, curlScalar2D phi x⟫_ℝ) =
        ∫ x in Ω, (curlVec2D u x * phi x - ⟪u x, curlScalar2D phi x⟫_ℝ) := by
    refine setIntegral_congr_fun hΩ.isClosed.measurableSet fun x hx ↦ ?_
    rw [sub_eq_zero.mp (homega x hx)]
  have hRHS :
      ∫ x, ⟪u x, bdryTangent (TauCeti.PDE.boundaryOutwardUnitNormal Ω) x⟫_ℝ * phi x
          ∂TauCeti.PDE.surfaceMeasure Ω =
        ∫ x, ⟪g x, bdryTangent (TauCeti.PDE.boundaryOutwardUnitNormal Ω) x⟫_ℝ * phi x
          ∂TauCeti.PDE.surfaceMeasure Ω := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
    rw [hbc x hx]
  rw [hLHS, vorticityIBP_repaired hΩ hW hsub hu hphi, hRHS]

/-! ### 3. Explicit Unit-Disk Counterexample and Refutation of the Paper Identity -/

private lemma rotWitness_eq_rotQuarterFinTwoₗᵢ :
    (fun y : Vec2 ↦ vec2 (-y 1) (y 0)) = EuclideanSpace.rotQuarterFinTwoₗᵢ := by
  ext y i
  fin_cases i <;> simp

private lemma rotWitness_contDiffOn :
    ContDiffOn ℝ 1 (fun y : Vec2 ↦ vec2 (-y 1) (y 0)) Set.univ := by
  rw [rotWitness_eq_rotQuarterFinTwoₗᵢ]
  exact EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearEquiv.toContinuousLinearMap
    |>.contDiff.contDiffOn

private lemma curlVec2D_rotWitness (x : Vec2) :
    curlVec2D (fun y : Vec2 ↦ vec2 (-y 1) (y 0)) x = -2 := by
  let p0 : Vec2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : Vec2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hc0 : (fun y : Vec2 ↦ vec2 (-y 1) (y 0) 0) = fun y ↦ -(p1 y) := by
    ext y
    simp [p1]
  have hc1 : (fun y : Vec2 ↦ vec2 (-y 1) (y 0) 1) = (p0 : Vec2 → ℝ) := by
    ext y
    simp [p0]
  rw [curlVec2D_def, partialDeriv2_def, partialDeriv2_def, hc0, hc1,
    fderiv_fun_neg, p1.hasFDerivAt.fderiv, p0.hasFDerivAt.fderiv]
  simp [p1, p0]
  norm_num

private lemma unitDisk_bdryIntegral_pos :
    0 < ∫ x, ⟪vec2 (-x 1) (x 0),
        bdryTangent (TauCeti.PDE.boundaryOutwardUnitNormal (Metric.closedBall (0 : Vec2) 1)) x⟫_ℝ *
      1 ∂TauCeti.PDE.surfaceMeasure (Metric.closedBall (0 : Vec2) 1) := by
  let Ω : Set Vec2 := Metric.closedBall (0 : Vec2) 1
  have hae :
      (fun x ↦ ⟪vec2 (-x 1) (x 0),
          bdryTangent (TauCeti.PDE.boundaryOutwardUnitNormal Ω) x⟫_ℝ * 1) =ᵐ[
        TauCeti.PDE.surfaceMeasure Ω]
        fun _ ↦ (1 : ℝ) := by
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier Ω] with x hx
    have hx_sph : x ∈ Metric.sphere (0 : Vec2) 1 := by
      rwa [TauCeti.PDE.frontier_closedBall_eq_sphere (by norm_num) 0 zero_lt_one] at hx
    have hn : TauCeti.PDE.boundaryOutwardUnitNormal Ω x = x := by
      rw [TauCeti.PDE.boundaryOutwardUnitNormal_closedBall (by norm_num) zero_lt_one hx_sph]
      simp
    have htan : bdryTangent (TauCeti.PDE.boundaryOutwardUnitNormal Ω) x = vec2 (-x 1) (x 0) := by
      rw [bdryTangent_def, hn, ← rotWitness_eq_rotQuarterFinTwoₗᵢ]
    have hux : vec2 (-x 1) (x 0) = EuclideanSpace.rotQuarterFinTwoₗᵢ x :=
      congrFun rotWitness_eq_rotQuarterFinTwoₗᵢ x
    rw [htan, hux, LinearIsometryEquiv.inner_map_map, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp hx_sph]
    norm_num
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, Measure.real_def]
  exact TauCeti.PDE.surfaceMeasure_closedBall_toReal_pos (by norm_num) 0 zero_lt_one

/-- Explicit unit-disk counterexample on `\Omega = \overline{B(0, 1)}` with
`\mathbf{u}(\mathbf{x}) = \mathbf{g}(\mathbf{x}) = (-x_2, x_1)`, `\mu = 1`, `\omega = -2`,
and `\phi = 1`: `\mu^{-1}\omega - \mathrm{curl}\,\mathbf{u} = 0` holds everywhere on `\Omega`,
the paper's `+` sign boundary identity fails strictly, and the repaired `-` sign boundary identity
holds. -/
theorem vorticityIBP_paper_witness_disproof :
    (∀ x ∈ Metric.closedBall (0 : Vec2) 1,
      (1 : ℝ)⁻¹ * (-2 : ℝ) - curlVec2D (fun y : Vec2 ↦ vec2 (-y 1) (y 0)) x = 0) ∧
    (∫ x in Metric.closedBall (0 : Vec2) 1,
        ((1 : ℝ)⁻¹ * (-2 : ℝ) * 1 -
          ⟪vec2 (-x 1) (x 0), curlScalar2D (fun _ ↦ (1 : ℝ)) x⟫_ℝ) ≠
      ∫ x, ⟪vec2 (-x 1) (x 0),
          bdryTangent
            (TauCeti.PDE.boundaryOutwardUnitNormal (Metric.closedBall (0 : Vec2) 1)) x⟫_ℝ *
        1 ∂TauCeti.PDE.surfaceMeasure (Metric.closedBall (0 : Vec2) 1)) ∧
    (∫ x in Metric.closedBall (0 : Vec2) 1,
        ((1 : ℝ)⁻¹ * (-2 : ℝ) * 1 -
          ⟪vec2 (-x 1) (x 0), curlScalar2D (fun _ ↦ (1 : ℝ)) x⟫_ℝ) =
      - ∫ x, ⟪vec2 (-x 1) (x 0),
          bdryTangent
            (TauCeti.PDE.boundaryOutwardUnitNormal (Metric.closedBall (0 : Vec2) 1)) x⟫_ℝ *
        1 ∂TauCeti.PDE.surfaceMeasure (Metric.closedBall (0 : Vec2) 1)) := by
  have homega : ∀ x ∈ Metric.closedBall (0 : Vec2) 1,
      (1 : ℝ)⁻¹ * (-2 : ℝ) - curlVec2D (fun y : Vec2 ↦ vec2 (-y 1) (y 0)) x = 0 := by
    intro x _
    rw [curlVec2D_rotWitness x]
    norm_num
  have hrep :
      ∫ x in Metric.closedBall (0 : Vec2) 1,
          ((1 : ℝ)⁻¹ * (-2 : ℝ) * 1 -
            ⟪vec2 (-x 1) (x 0), curlScalar2D (fun _ ↦ (1 : ℝ)) x⟫_ℝ) =
        - ∫ x, ⟪vec2 (-x 1) (x 0),
            bdryTangent
              (TauCeti.PDE.boundaryOutwardUnitNormal (Metric.closedBall (0 : Vec2) 1)) x⟫_ℝ *
          1 ∂TauCeti.PDE.surfaceMeasure (Metric.closedBall (0 : Vec2) 1) :=
    vorticityStokesIBP_repaired (TauCeti.PDE.isCompactSmoothDomain_closedBall 0 zero_lt_one)
      isOpen_univ (subset_univ _) rotWitness_contDiffOn contDiffOn_const homega (fun _ _ ↦ rfl)
  have hpos := unitDisk_bdryIntegral_pos
  have hne :
      ∫ x in Metric.closedBall (0 : Vec2) 1,
          ((1 : ℝ)⁻¹ * (-2 : ℝ) * 1 -
            ⟪vec2 (-x 1) (x 0), curlScalar2D (fun _ ↦ (1 : ℝ)) x⟫_ℝ) ≠
        ∫ x, ⟪vec2 (-x 1) (x 0),
            bdryTangent
              (TauCeti.PDE.boundaryOutwardUnitNormal (Metric.closedBall (0 : Vec2) 1)) x⟫_ℝ *
          1 ∂TauCeti.PDE.surfaceMeasure (Metric.closedBall (0 : Vec2) 1) := by
    intro heq
    linarith
  exact ⟨homega, hne, hrep⟩

/-- Formal refutation of the universally quantified vorticity integration-by-parts identity printed
in `NumericalMethods.tex:73-74` and `79` with a `+` sign on the boundary integral. -/
theorem not_vorticityIBP_paper_identity :
    ¬ (∀ (Ω W : Set Vec2) (_hΩ : TauCeti.PDE.IsCompactSmoothDomain Ω) (_hW : IsOpen W)
        (_hsub : Ω ⊆ W) (mu : ℝ) (omega phi : Vec2 → ℝ) (u g : Vec2 → Vec2),
      ContDiffOn ℝ 1 u W → ContDiffOn ℝ 1 phi W →
      (∀ x ∈ Ω, mu⁻¹ * omega x - curlVec2D u x = 0) →
      (∀ x ∈ frontier Ω, u x = g x) →
      ∫ x in Ω, (mu⁻¹ * omega x * phi x - ⟪u x, curlScalar2D phi x⟫_ℝ) =
        ∫ x, ⟪g x, bdryTangent (TauCeti.PDE.boundaryOutwardUnitNormal Ω) x⟫_ℝ * phi x
          ∂TauCeti.PDE.surfaceMeasure Ω) := by
  intro hfor
  rcases vorticityIBP_paper_witness_disproof with ⟨homega, hne, _⟩
  exact hne (hfor (Metric.closedBall (0 : Vec2) 1) Set.univ
    (TauCeti.PDE.isCompactSmoothDomain_closedBall 0 zero_lt_one) isOpen_univ (subset_univ _)
    1 (fun _ ↦ -2) (fun _ ↦ 1) (fun y ↦ vec2 (-y 1) (y 0)) (fun y ↦ vec2 (-y 1) (y 0))
    rotWitness_contDiffOn contDiffOn_const homega (fun _ _ ↦ rfl))

end Papers.arxiv_2304_14230
