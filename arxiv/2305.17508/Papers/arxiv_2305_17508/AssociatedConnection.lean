module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, "Pairs of associated Yamabe
   almost solitons with vertical potential on almost contact complex Riemannian manifolds",
   arXiv:2305.17508 (v1), https://arxiv.org/abs/2305.17508, DOI:
   https://doi.org/10.3390/math11132870. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17508.Defs

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Associated Connection, Fundamental Tensor, and Class `𝓕₅` Curvature Identities

General comparison formulas between the Levi-Civita connections `∇` and `∇̃` and the fundamental
`(0, 3)`-tensors `F` and `F̃` of an almost contact complex Riemannian (B-metric) manifold
`(M, φ, ξ, η, g)` and its associated B-metric `g̃`, together with the specialization to class
`𝓕₅` and its closed-Lee-form subclass `𝓕₅⁰`, including curvature, Ricci, and scalar curvature
relations.

## Main declarations

- **General connection comparison (`[GaMiGr]`)**:
  `two_associatedMetric_cov_sub`, `two_metric_associatedCov_eq`, `two_metric_associatedCov_ξ_eq`.
- **Associated fundamental tensor comparison (`[ManA]`)**:
  `two_associatedTensorF_eq`, `two_associatedMetric_associatedCov_ξ_eq`.
- **Class `𝓕₅`, `𝓕₅⁰`, and torse-forming Reeb identities**:
  `tensorF_ξ_eq_zero_of_isF5`, `leeFormOmega_eq_zero_of_isF5`, `leeFormThetaStar_eq_of_isF5`,
  `divVec_ξ_eq_leeFormThetaStar_ξ_of_isF5`, `contMDiff_leeFormThetaStar_ξ_of_isF5`,
  `extDerivEta_eq_zero_of_isTorseFormingReeb`, `isF5Zero_iff_mvfderiv`,
  `associatedCov_eq_of_isF5`, `associatedCov_ξ_eq_cov_ξ_of_isF5`.
- **Curvature, Ricci, and associated scalar curvature (`[Man3]`)**:
  `curvatureTensor_ξ_of_isTorseFormingReeb`, `ricciTensor_ξ_right_of_isTorseFormingReeb`,
  `ricciTensor_ξ_ξ_of_isTorseFormingReeb`, `associatedCurvatureTensor_eq_of_isF5`,
  `associatedRicciTensor_eq_of_isF5`, `associatedScalarCurvature_eq_of_isF5`,
  `associatedScalarCurvature_eq_of_isF5Zero`.

## Source correspondence

- `main.tex` (`arXiv:2305.17508v1`):
  - Section 4, `\eqref{tFF}`, `\eqref{tFF-xi}`:
    `two_associatedTensorF_eq`, `two_associatedMetric_associatedCov_ξ_eq`.
  - Section 5, `\eqref{R-tf}`, `\eqref{rho-tf}`, `\eqref{F5}`, `\eqref{ntn}`, `\eqref{ntn-xi}`,
    `\eqref{tt-F5}`, `\eqref{F50cond}`:
    `curvatureTensor_ξ_of_isTorseFormingReeb`, `ricciTensor_ξ_right_of_isTorseFormingReeb`,
    `ricciTensor_ξ_ξ_of_isTorseFormingReeb`, `tensorF_ξ_eq_zero_of_isF5`,
    `leeFormOmega_eq_zero_of_isF5`, `leeFormThetaStar_eq_of_isF5`,
    `two_metric_associatedCov_eq`, `two_metric_associatedCov_ξ_eq`,
    `associatedScalarCurvature_eq_of_isF5`, `associatedScalarCurvature_eq_of_isF5Zero`,
    `isF5Zero_iff_mvfderiv`.
  - Section 6, connection comparison on `𝓕₅` (`[GNKG93]`):
    `associatedCov_eq_of_isF5`, `associatedCov_ξ_eq_cov_ξ_of_isF5`.

## Formalization notes

None for these general and `𝓕₅` identities (in fact `\eqref{tt-F5}` holds on all of `𝓕₅`,
specializing immediately to `𝓕₅⁰`).
-/

public section

namespace Papers.arxiv_2305_17508

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. General Koszul Difference and Associated Connection Formulas -/

section GeneralAssociated

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- General Koszul difference formula between the Levi-Civita connection `∇̃` of `g̃` and the
Levi-Civita connection `∇` of `g`:
`2 g̃(∇̃_u Y - ∇_u Y, w) = (∇_u g̃)(Y, w) + (∇_Y g̃)(u, w) - (∇_w g̃)(u, Y)`. -/
theorem two_associatedMetric_cov_sub {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u w : TangentSpace I x) :
    2 * S.associatedMetric x (S.associatedCov Y x u - S.cov Y x u) w =
      S.cov.derivBilinearTensor S.associatedMetric x (Y x) w u +
        S.cov.derivBilinearTensor S.associatedMetric x u w (Y x) -
        S.cov.derivBilinearTensor S.associatedMetric x u (Y x) w := by
  let X := extend E u
  let Z := extend E w
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E u
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E w
  have hu : X x = u := extend_apply_self ..
  have hw : Z x = w := extend_apply_self ..
  have hBdiff : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ S.associatedMetric y (σ y) (τ y)) x :=
    fun _ _ hσ hτ ↦ S.associatedMetric.mdifferentiableAt_apply hσ hτ
  have hkos := S.associatedMetric.two_apply_leviCivitaConnection_eq_koszul hX hY hZ
  rw [S.associatedMetric.koszul_apply, ← S.associatedCov_def, hu, hw] at hkos
  have hd1 := S.cov.derivBilinearTensor_apply hBdiff hY hZ (X x)
  have hd2 := S.cov.derivBilinearTensor_apply hBdiff hZ hX (Y x)
  have hd3 := S.cov.derivBilinearTensor_apply hBdiff hX hY (Z x)
  rw [hu, hw] at hd1 hd2 hd3
  have hcomm2 : S.cov.derivBilinearTensor S.associatedMetric x w u (Y x) =
      S.cov.derivBilinearTensor S.associatedMetric x u w (Y x) :=
    congrFun (congrArg DFunLike.coe
      (S.cov.derivBilinearTensor_apply_comm (fun y a b ↦ S.associatedMetric.apply_comm y a b) w u))
      (Y x)
  rw [hcomm2] at hd2
  have htXY := (S.cov.torsion_eq_zero_iff.1 S.isLeviCivitaConnection.torsion) hX hY
  have htXZ := (S.cov.torsion_eq_zero_iff.1 S.isLeviCivitaConnection.torsion) hX hZ
  have htYZ := (S.cov.torsion_eq_zero_iff.1 S.isLeviCivitaConnection.torsion) hY hZ
  rw [hu] at htXY htXZ
  rw [hw] at htXZ htYZ
  rw [← htXY, ← htXZ, ← htYZ] at hkos
  simp only [map_sub, sub_apply] at hkos ⊢
  have hs1 := S.associatedMetric.apply_comm x (Y x) (S.cov Z x u)
  have hs2 := S.associatedMetric.apply_comm x w (S.cov X x (Y x))
  have hs3 := S.associatedMetric.apply_comm x u (S.cov Y x w)
  have hs4 := S.associatedMetric.apply_comm x (S.cov X x w) (Y x)
  have hs5 := S.associatedMetric.apply_comm x (S.cov Z x (Y x)) u
  linarith

private lemma metric_eq_associatedMetric_associatedEndo (x : M) (v w : TangentSpace I x) :
    S.metric x v w = S.associatedMetric x v (-S.φ x w + S.η x w • S.ξ x) := by
  simp only [S.associatedMetric_apply, map_add, map_neg, map_smul, S.φ_apply_φ, S.φ_ξ, S.η_φ,
    S.η_ξ, smul_zero, add_zero, zero_add, neg_zero, smul_eq_mul, mul_one, S.metric_apply_ξ]
  ring

private lemma derivBilinearTensor_associatedMetric_eq_tensorF (x : M)
    (u v w : TangentSpace I x) :
    S.cov.derivBilinearTensor S.associatedMetric x v w u =
      S.tensorF x u v w +
        S.tensorF x u (S.φ x v) (S.ξ x) * S.η x w +
        S.tensorF x u (S.φ x w) (S.ξ x) * S.η x v := by
  rw [S.derivBilinearTensor_associatedMetric x u v w, S.tensorF_φ_left_ξ, S.tensorF_φ_left_ξ]

/-- Ganchev–Mihova–Gribachev comparison formula expressing `2 g(∇̃_u Y, w)` in terms of
`2 g(∇_u Y, w)`, `F`, and `ω` (`\eqref{ntn}`). -/
theorem two_metric_associatedCov_eq {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (u w : TangentSpace I x) :
    2 * S.metric x (S.associatedCov Y x u) w =
      2 * S.metric x (S.cov Y x u) w -
        S.tensorF x u (Y x) (S.φ x w) - S.tensorF x (Y x) u (S.φ x w) +
        S.tensorF x (S.φ x w) u (Y x) +
        (S.tensorF x (Y x) w (S.ξ x) + S.tensorF x (S.φ x w) (S.φ x (Y x)) (S.ξ x) -
          S.leeFormOmega x (S.φ x (Y x)) * S.η x w) * S.η x u +
        (S.tensorF x u w (S.ξ x) + S.tensorF x (S.φ x w) (S.φ x u) (S.ξ x) -
          S.leeFormOmega x (S.φ x u) * S.η x w) * S.η x (Y x) -
        (S.tensorF x (S.ξ x) u (Y x) - S.tensorF x (Y x) u (S.ξ x) -
          S.tensorF x u (S.φ x (Y x)) (S.ξ x) - S.tensorF x u (Y x) (S.ξ x) -
          S.tensorF x (Y x) (S.φ x u) (S.ξ x)) * S.η x w := by
  have hsub : 2 * S.metric x (S.associatedCov Y x u - S.cov Y x u) w =
      -(2 * S.associatedMetric x (S.associatedCov Y x u - S.cov Y x u) (S.φ x w)) +
        S.η x w * (2 * S.associatedMetric x (S.associatedCov Y x u - S.cov Y x u) (S.ξ x)) := by
    rw [metric_eq_associatedMetric_associatedEndo S x _ w]
    simp only [map_add, map_neg, map_smul, smul_eq_mul]
    ring
  rw [two_associatedMetric_cov_sub S hY u (S.φ x w),
    two_associatedMetric_cov_sub S hY u (S.ξ x),
    derivBilinearTensor_associatedMetric_eq_tensorF,
    derivBilinearTensor_associatedMetric_eq_tensorF,
    derivBilinearTensor_associatedMetric_eq_tensorF,
    derivBilinearTensor_associatedMetric_eq_tensorF,
    derivBilinearTensor_associatedMetric_eq_tensorF,
    derivBilinearTensor_associatedMetric_eq_tensorF] at hsub
  simp only [map_sub, sub_apply, S.φ_apply_φ, S.φ_ξ, S.η_φ, S.η_ξ, map_add, map_neg, map_smul,
    map_zero, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.zero_apply,
    smul_eq_mul, S.tensorF_ξ_ξ, mul_zero, zero_mul, add_zero, mul_one] at hsub
  have hω1 : S.tensorF x (S.ξ x) (S.φ x (Y x)) (S.ξ x) = S.leeFormOmega x (S.φ x (Y x)) := by
    rw [S.leeFormOmega_apply, S.tensorF_comm_right]
  have hω2 : S.tensorF x (S.ξ x) (S.φ x u) (S.ξ x) = S.leeFormOmega x (S.φ x u) := by
    rw [S.leeFormOmega_apply, S.tensorF_comm_right]
  have hf1 := S.tensorF_comm_right x u (Y x) (S.φ x w)
  have hf2 := S.tensorF_comm_right x (Y x) u (S.φ x w)
  have hf3 := S.tensorF_comm_right x u (Y x) (S.ξ x)
  have hf4 := S.tensorF_comm_right x (Y x) u (S.ξ x)
  rw [hω1, hω2] at hsub
  linarith

/-- Specialization of `\eqref{ntn}` to `Y = ξ` (`\eqref{ntn-xi}`). -/
theorem two_metric_associatedCov_ξ_eq (x : M) (u w : TangentSpace I x) :
    2 * S.metric x (S.associatedCov S.ξ x u) w =
      2 * S.metric x (S.cov S.ξ x u) w - S.tensorF x u (S.φ x w) (S.ξ x) -
        S.tensorF x (S.ξ x) u (S.φ x w) + S.tensorF x (S.φ x w) u (S.ξ x) +
        S.leeFormOmega x w * S.η x u + S.tensorF x u w (S.ξ x) +
        S.tensorF x (S.φ x w) (S.φ x u) (S.ξ x) := by
  have h := two_metric_associatedCov_eq S (S.mdifferentiableAt_ξ x) u w
  simp only [S.φ_ξ, S.η_ξ, map_zero, LinearMap.zero_apply, S.tensorF_ξ_ξ, zero_mul,
    add_zero, sub_zero, mul_one] at h
  have hc1 := S.tensorF_comm_right x u (S.ξ x) (S.φ x w)
  have hc2 : S.tensorF x (S.ξ x) w (S.ξ x) = S.leeFormOmega x w := by
    rw [S.leeFormOmega_apply, S.tensorF_comm_right]
  have hc3 : S.tensorF x (S.ξ x) (S.φ x u) (S.ξ x) = S.leeFormOmega x (S.φ x u) := by
    rw [S.leeFormOmega_apply, S.tensorF_comm_right]
  rw [hc1, hc2, hc3] at h
  linarith

/-! ### 2. General Associated Fundamental Tensor Formulas (`[ManA]`) -/

/-- Manev's general relation expressing `2 F̃(u, v, w)` solely in terms of `F`, `φ`, and `η`
(`\eqref{tFF}`). -/
theorem two_associatedTensorF_eq (x : M) (u v w : TangentSpace I x) :
    2 * associatedTensorF S x u v w =
      S.tensorF x (S.φ x v) w u - S.tensorF x v (S.φ x w) u +
        S.tensorF x (S.φ x w) v u - S.tensorF x w (S.φ x v) u +
        (S.tensorF x u v (S.ξ x) + S.tensorF x (S.φ x v) (S.φ x u) (S.ξ x) +
          S.tensorF x u (S.φ x v) (S.ξ x)) * S.η x w +
        (S.tensorF x u w (S.ξ x) + S.tensorF x (S.φ x w) (S.φ x u) (S.ξ x) +
          S.tensorF x u (S.φ x w) (S.ξ x)) * S.η x v +
        (S.tensorF x v w (S.ξ x) + S.tensorF x (S.φ x w) (S.φ x v) (S.ξ x) +
          S.tensorF x w v (S.ξ x) + S.tensorF x (S.φ x v) (S.φ x w) (S.ξ x)) * S.η x u := by
  let Y := extend E v
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E v
  have hφY : MDiffAt (T% fun y ↦ S.φ y (Y y)) x := S.mdifferentiableAt_φ_apply hY
  have hv : Y x = v := extend_apply_self ..
  have hφ_eq : (fun y ↦ S.toAssociatedStructure.φ y (Y y)) = fun y ↦ S.φ y (Y y) :=
    funext fun y ↦ by rw [toAssociatedStructure_φ]
  have hdiff : S.toAssociatedStructure.covDerivPhi x u v =
      S.covDerivPhi x u v +
        (S.associatedCov (fun y ↦ S.φ y (Y y)) x u - S.cov (fun y ↦ S.φ y (Y y)) x u) -
        S.φ x (S.associatedCov Y x u - S.cov Y x u) := by
    have h1 := S.toAssociatedStructure.covDerivPhi_apply hY u
    have h2 := S.covDerivPhi_apply hY u
    rw [hv, hφ_eq, toAssociatedStructure_cov, toAssociatedStructure_φ] at h1
    rw [hv] at h2
    rw [h1, h2, map_sub]
    abel
  have hφ_symm : ∀ a b : TangentSpace I x,
      S.associatedMetric x (S.φ x a) b = S.associatedMetric x a (S.φ x b) := fun a b ↦ by
    have h := (S.associatedMetric_isBMetric x).apply_φ_left a b
    simpa only [ContinuousLinearMap.toBilinForm_apply, S.φ_def] using h
  have hF0 : S.associatedMetric x (S.covDerivPhi x u v) w =
      S.tensorF x u v (S.φ x w) + S.tensorF x u v (S.ξ x) * S.η x w := by
    rw [S.associatedMetric_apply, ← S.tensorF_apply_eq, ← S.metric_apply_ξ, ← S.tensorF_apply_eq]
  have hFsum : S.tensorF x u (S.φ x v) w + S.tensorF x u v (S.φ x w) =
      S.tensorF x u (S.φ x v) (S.ξ x) * S.η x w + S.tensorF x u (S.φ x w) (S.ξ x) * S.η x v := by
    have h := congrArg (fun a ↦ S.metric x a w) (S.covDerivPhi_φ_add_φ_covDerivPhi x u v)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, S.metric_ξ_apply,
      ← S.tensorF_apply_eq, S.metric_φ_apply] at h
    have h2 : S.metric x (S.cov S.ξ x u) w = S.tensorF x u (S.φ x w) (S.ξ x) :=
      (S.tensorF_φ_left_ξ x u w).symm
    have h1 : S.metric x (S.cov S.ξ x u) v = S.tensorF x u (S.φ x v) (S.ξ x) :=
      (S.tensorF_φ_left_ξ x u v).symm
    rw [h1, h2] at h
    linarith
  have h1 := two_associatedMetric_cov_sub S hφY u w
  have h2 := two_associatedMetric_cov_sub S hY u (S.φ x w)
  rw [hv] at h1 h2
  rw [derivBilinearTensor_associatedMetric_eq_tensorF,
    derivBilinearTensor_associatedMetric_eq_tensorF,
    derivBilinearTensor_associatedMetric_eq_tensorF] at h1 h2
  simp only [S.φ_apply_φ, S.η_φ, map_add, map_neg, map_smul, LinearMap.add_apply,
    LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, S.tensorF_ξ_ξ, mul_zero,
    add_zero] at h1 h2
  have hmain : 2 * associatedTensorF S x u v w =
      2 * S.associatedMetric x (S.covDerivPhi x u v) w +
        2 * S.associatedMetric x
          (S.associatedCov (fun y ↦ S.φ y (Y y)) x u - S.cov (fun y ↦ S.φ y (Y y)) x u) w -
        2 * S.associatedMetric x (S.associatedCov Y x u - S.cov Y x u) (S.φ x w) := by
    rw [associatedTensorF_apply_eq, hdiff]
    simp only [map_sub, map_add, sub_apply, add_apply, hφ_symm]
    ring
  rw [hmain, hF0, h1, h2]
  have hc1 := S.tensorF_comm_right x (S.φ x v) u w
  have hc2 := S.tensorF_comm_right x w u (S.φ x v)
  have hc3 := S.tensorF_comm_right x v u (S.φ x w)
  have hc4 := S.tensorF_comm_right x (S.φ x w) u v
  linarith

/-- Specialization of `\eqref{tFF}` giving `2 g̃(∇̃_u ξ, v)` (`\eqref{tFF-xi}`). -/
theorem two_associatedMetric_associatedCov_ξ_eq (x : M) (u v : TangentSpace I x) :
    2 * S.associatedMetric x (S.associatedCov S.ξ x u) v =
      S.tensorF x (S.φ x (S.φ x v)) (S.ξ x) u - S.tensorF x (S.ξ x) (S.φ x (S.φ x v)) u +
        (S.tensorF x (S.φ x v) (S.ξ x) (S.ξ x) + S.tensorF x (S.ξ x) (S.φ x v) (S.ξ x)) * S.η x u +
        S.tensorF x u (S.φ x v) (S.ξ x) + S.tensorF x (S.φ x (S.φ x v)) (S.φ x u) (S.ξ x) +
        S.tensorF x u (S.φ x (S.φ x v)) (S.ξ x) := by
  rw [← associatedTensorF_φ_left_ξ S x u v, two_associatedTensorF_eq S x u (S.φ x v) (S.ξ x)]
  simp only [S.φ_ξ, S.η_ξ, S.η_φ, map_zero, LinearMap.zero_apply, mul_zero, add_zero,
    sub_zero, mul_one]
  ring

end GeneralAssociated

/-! ### 3. Class `𝓕₅`, `𝓕₅⁰`, and Torse-Forming Reeb Identities -/

section ClassF5Basic

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- On an `𝓕₅`-manifold, `F(ξ, v, w) = 0` (`\eqref{F5}`). -/
theorem tensorF_ξ_eq_zero_of_isF5 {S : AlmostContactBMetricStructure I M} (h5 : S.IsF5)
    (x : M) (v w : TangentSpace I x) :
    S.tensorF x (S.ξ x) v w = 0 := by
  rw [(S.isF5_iff.1 h5) x (S.ξ x) v w, S.gmgComponent_four, S.metric_ξ_apply, S.metric_ξ_apply,
    S.η_φ, S.η_φ]
  ring

/-- On an `𝓕₅`-manifold, the Lee `1`-form `ω` vanishes identically (`\eqref{F5}`). -/
theorem leeFormOmega_eq_zero_of_isF5 {S : AlmostContactBMetricStructure I M} (h5 : S.IsF5)
    (x : M) : S.leeFormOmega x = 0 := by
  ext z
  rw [LinearMap.zero_apply, S.leeFormOmega_apply, tensorF_ξ_eq_zero_of_isF5 h5]

/-- On an `𝓕₅`-manifold with `halfDim ≥ 1`, the associated Lee form satisfies
`θ^*(z) = θ^*(ξ) η(z)`. -/
theorem leeFormThetaStar_eq_of_isF5 {S : AlmostContactBMetricStructure I M} (h5 : S.IsF5)
    (hn : 1 ≤ S.halfDim) (x : M) (z : TangentSpace I x) :
    S.leeFormThetaStar x z = S.leeFormThetaStar x (S.ξ x) * S.η x z := by
  have : Nonempty M := ⟨x⟩
  have hn0 : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  rw [S.leeFormThetaStar_def]
  have hbil : LinearMap.BilinForm.compRight
      (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (S.φ x) =
      (S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ)) * S.η x z) •
        ((S.metric x).toBilinForm - (S.η x).smulRight (S.η x)) := by
    ext u v
    change S.tensorF x u (S.φ x v) z =
      (S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ)) * S.η x z) *
        (S.metric x u v - S.η x u * S.η x v)
    rw [(S.isF5_iff.1 h5) x u (S.φ x v) z, S.gmgComponent_four, S.η_φ, mul_zero, add_zero,
      S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul, S.metric_apply_ξ]
    ring
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = 2 * (S.halfDim : ℝ) + 1 := by
    change (Module.finrank ℝ E : ℝ) = 2 * (S.halfDim : ℝ) + 1
    exact_mod_cast S.finrank_eq_two_mul_halfDim_add_one
  rw [hbil, LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_sub,
    LinearMap.BilinForm.metricTrace_self, S.η_def, (S.isBMetric x).metricTrace_etaMulEta, hdim]
  field_simp [hn0]
  ring

private lemma isTorseFormingReeb_of_isF5 {S : AlmostContactBMetricStructure I M} (h5 : S.IsF5) :
    S.IsTorseFormingReeb (fun y ↦ S.leeFormThetaStar y (S.ξ y) / (2 * (S.halfDim : ℝ))) :=
  (S.isTorseFormingReeb_iff _).2 fun x u ↦ S.cov_ξ_of_isF5 h5 x u

/-- On an `𝓕₅`-manifold with `halfDim ≥ 1`, `div ξ = θ^*(ξ)`. -/
theorem divVec_ξ_eq_leeFormThetaStar_ξ_of_isF5 {S : AlmostContactBMetricStructure I M}
    (h5 : S.IsF5) (hn : 1 ≤ S.halfDim) (x : M) :
    divVec S.cov S.ξ x = S.leeFormThetaStar x (S.ξ x) := by
  have hn0 : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  rw [(isTorseFormingReeb_of_isF5 h5).divVec_ξ x]
  field_simp [hn0]

private lemma contMDiff_divVec_ξ (S : AlmostContactBMetricStructure I M) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ divVec S.cov S.ξ y) := by
  intro x
  have hcov_sec : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S.cov S.ξ y)) Set.univ :=
    S.instContMDiffCovariantDerivative.contMDiff.contMDiff (contMDiffOn_univ.mpr S.contMDiff_ξ)
  have hloc : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y ↦ (trivializationAt (E →L[ℝ] E)
        (fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) x ⟨y, S.cov S.ξ y⟩).2) x :=
    (contMDiffAt_section_iff (s := fun z ↦ S.cov S.ξ z) x).mp ((contMDiffOn_univ.mp hcov_sec) x)
  let traceL : (E →L[ℝ] E) →ₗ[ℝ] ℝ :=
    (LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)
  have htr : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ traceL.toContinuousLinearMap
        ((trivializationAt (E →L[ℝ] E)
          (fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) x ⟨y, S.cov S.ξ y⟩).2)) x :=
    traceL.toContinuousLinearMap.contDiff.comp_contMDiffAt hloc
  refine htr.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)] with y hy
  change divVec S.cov S.ξ y =
    LinearMap.trace ℝ E ((trivializationAt (E →L[ℝ] E)
      (fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) x ⟨y, S.cov S.ξ y⟩).2).toLinearMap
  rw [divVec_def, hom_trivializationAt_apply]
  let e := trivializationAt E (TangentSpace I) x
  have hcomp :
      (ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x y x y
        (S.cov S.ξ y)).toLinearMap =
      ((e.continuousLinearMapAt ℝ y).toLinearMap.comp (S.cov S.ξ y).toLinearMap).comp
        (e.symmL ℝ y).toLinearMap := by
    ext v
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, LinearMap.comp_apply, e]
  have hid : (e.symmL ℝ y).toLinearMap.comp (e.continuousLinearMapAt ℝ y).toLinearMap =
      LinearMap.id := by
    ext v
    exact e.symmL_continuousLinearMapAt hy v
  rw [hcomp, ← LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, hid, LinearMap.id_comp]

/-- On an `𝓕₅`-manifold with `halfDim ≥ 1`, the scalar function `x ↦ θ^*_x(ξ_x)` is smooth. -/
theorem contMDiff_leeFormThetaStar_ξ_of_isF5 {S : AlmostContactBMetricStructure I M}
    (h5 : S.IsF5) (hn : 1 ≤ S.halfDim) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.leeFormThetaStar y (S.ξ y)) := by
  have heq : (fun y ↦ S.leeFormThetaStar y (S.ξ y)) = fun y ↦ divVec S.cov S.ξ y :=
    funext fun y ↦ (divVec_ξ_eq_leeFormThetaStar_ξ_of_isF5 h5 hn y).symm
  rw [heq]
  exact contMDiff_divVec_ξ S

/-- For any torse-forming Reeb vector field, the contact `1`-form `η` is closed (`dη = 0`). -/
theorem extDerivEta_eq_zero_of_isTorseFormingReeb {S : AlmostContactBMetricStructure I M}
    {f : M → ℝ} (hf : S.IsTorseFormingReeb f)
    {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
      mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) -
      S.η x (mlieBracket I X Y x) = 0 := by
  have h1 := (S.isTorseFormingReeb_iff_covDerivEta f).1 hf Y x (X x) hY
  have h2 := (S.isTorseFormingReeb_iff_covDerivEta f).1 hf X x (Y x) hX
  have ht := (S.cov.torsion_eq_zero_iff.1 S.isLeviCivitaConnection.torsion) hX hY
  rw [S.metric.apply_comm x (S.φ x (X x)) (S.φ x (Y x))] at h1
  rw [← ht, map_sub]
  linarith

/-- Characterization of the closed-Lee-form subclass `𝓕₅⁰ ⊂ 𝓕₅` (`\eqref{F50cond}`):
`dθ^* = 0 ↔ d(θ^*(ξ)) = ξ(θ^*(ξ)) η`. -/
theorem isF5Zero_iff_mvfderiv {S : AlmostContactBMetricStructure I M}
    (h5 : S.IsF5) (hn : 1 ≤ S.halfDim) :
    IsF5Zero S ↔
      ∀ (x : M) (u : TangentSpace I x),
        mvfderiv I (fun y ↦ S.leeFormThetaStar y (S.ξ y)) x u =
          mvfderiv I (fun y ↦ S.leeFormThetaStar y (S.ξ y)) x (S.ξ x) * S.η x u := by
  let a : M → ℝ := fun y ↦ S.leeFormThetaStar y (S.ξ y)
  have ha_diff : ∀ x : M, MDiffAt a x := fun x ↦
    ((contMDiff_leeFormThetaStar_ξ_of_isF5 h5 hn) x).mdifferentiableAt (by simp)
  have hdθ : ∀ (X Y : Π y : M, TangentSpace I y) (x : M),
      MDiffAt (T% X) x → MDiffAt (T% Y) x →
        mvfderiv I (fun y ↦ S.leeFormThetaStar y (Y y)) x (X x) -
          mvfderiv I (fun y ↦ S.leeFormThetaStar y (X y)) x (Y x) -
          S.leeFormThetaStar x (mlieBracket I X Y x) =
        mvfderiv I a x (X x) * S.η x (Y x) - mvfderiv I a x (Y x) * S.η x (X x) := by
    intro X Y x hX hY
    have hYeq : (fun y ↦ S.leeFormThetaStar y (Y y)) = fun y ↦ a y * S.η y (Y y) :=
      funext fun y ↦ leeFormThetaStar_eq_of_isF5 h5 hn y (Y y)
    have hXeq : (fun y ↦ S.leeFormThetaStar y (X y)) = fun y ↦ a y * S.η y (X y) :=
      funext fun y ↦ leeFormThetaStar_eq_of_isF5 h5 hn y (X y)
    have hdη := extDerivEta_eq_zero_of_isTorseFormingReeb (isTorseFormingReeb_of_isF5 h5) hX hY
    have hzero : a x * (mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
        mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) - S.η x (mlieBracket I X Y x)) = 0 := by
      rw [hdη, mul_zero]
    rw [hYeq, hXeq, leeFormThetaStar_eq_of_isF5 h5 hn x (mlieBracket I X Y x),
      mvfderiv_fun_mul (ha_diff x) (S.mdifferentiableAt_η_apply hY),
      mvfderiv_fun_mul (ha_diff x) (S.mdifferentiableAt_η_apply hX)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hax : S.leeFormThetaStar x (S.ξ x) = a x := rfl
    rw [hax]
    linarith
  rw [isF5Zero_iff]
  constructor
  · rintro ⟨_, hclosed⟩ x u
    let X := extend E u
    have hX : MDiffAt (T% X) x := mdifferentiableAt_extend I E u
    have hXu : X x = u := extend_apply_self ..
    have h0 := hclosed X S.ξ x hX (S.mdifferentiableAt_ξ x)
    rw [hdθ X S.ξ x hX (S.mdifferentiableAt_ξ x), hXu, S.η_ξ, mul_one] at h0
    dsimp only [a] at h0
    linarith
  · intro hgrad
    refine ⟨h5, fun X Y x hX hY ↦ ?_⟩
    rw [hdθ X Y x hX hY, hgrad x (X x), hgrad x (Y x)]
    ring

/-! ### 4. Connection Difference on `𝓕₅` (`[GNKG93]`) -/

private lemma associatedMetric_sub_metric_eq (S : AlmostContactBMetricStructure I M)
    (x : M) (u v : TangentSpace I x) :
    S.associatedMetric x u v - S.metric x u v =
      S.metric x u (S.φ x v) + S.metric x (S.φ x u) (S.φ x v) := by
  rw [S.associatedMetric_apply, S.metric_φ_φ']
  ring

/-- Ganchev–Mihova–Gribachev / `[GNKG93]` relation between `∇̃` and `∇` on an `𝓕₅`-manifold with
`halfDim ≥ 1`: `∇̃_u Y = ∇_u Y - (θ^*(ξ) / (2n)) (g(u, φ Y) + g(φ u, φ Y)) ξ`. -/
theorem associatedCov_eq_of_isF5 {S : AlmostContactBMetricStructure I M} (h5 : S.IsF5)
    (hn : 1 ≤ S.halfDim) {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    S.associatedCov Y x u =
      S.cov Y x u -
        (S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) •
          ((S.metric x u (S.φ x (Y x)) + S.metric x (S.φ x u) (S.φ x (Y x))) • S.ξ x) := by
  have hnpos : (0 : ℝ) < 2 * (S.halfDim : ℝ) := by positivity
  refine sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun w ↦ ?_)
  change S.metric x (S.associatedCov Y x u -
      (S.cov Y x u -
        (S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) •
          ((S.metric x u (S.φ x (Y x)) + S.metric x (S.φ x u) (S.φ x (Y x))) • S.ξ x))) w = 0
  have h := two_metric_associatedCov_eq S hY u w
  have hF : ∀ a b c : TangentSpace I x,
      2 * (S.halfDim : ℝ) * S.tensorF x a b c =
        -S.leeFormThetaStar x (S.ξ x) *
          (S.metric x a (S.φ x b) * S.η x c + S.metric x a (S.φ x c) * S.η x b) := fun a b c ↦ by
    rw [(S.isF5_iff.1 h5) x a b c, S.gmgComponent_four]
    field_simp [hnpos.ne']
  have hF' : ∀ a b c : TangentSpace I x,
      S.tensorF x a b c =
        -(S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
          (S.metric x a (S.φ x b) * S.η x c + S.metric x a (S.φ x c) * S.η x b) := fun a b c ↦ by
    have := hF a b c
    field_simp [hnpos.ne'] at this ⊢
    linarith
  simp only [hF', leeFormOmega_eq_zero_of_isF5 h5, LinearMap.zero_apply, S.η_φ, S.η_ξ, S.φ_ξ,
    S.φ_apply_φ, S.metric_ξ_apply, S.metric_apply_ξ, map_add, map_neg, map_smul, map_zero,
    smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add, mul_one, S.metric_φ_φ'] at h
  have hcomm1 : S.metric x (S.φ x w) (Y x) = S.metric x (Y x) (S.φ x w) :=
    S.metric.apply_comm x _ _
  have hcomm2 : S.metric x (S.φ x w) u = S.metric x u (S.φ x w) := S.metric.apply_comm x _ _
  have hcomm3 : S.metric x (Y x) (S.φ x u) = S.metric x u (S.φ x (Y x)) := by
    rw [S.metric.apply_comm, S.metric_φ_apply]
  have hcomm4 : S.metric x w u = S.metric x u w := S.metric.apply_comm x _ _
  have hcomm5 : S.metric x w (Y x) = S.metric x (Y x) w := S.metric.apply_comm x _ _
  have hcomm6 : S.metric x (Y x) u = S.metric x u (Y x) := S.metric.apply_comm x _ _
  rw [hcomm1, hcomm2, hcomm3, hcomm4, hcomm5, hcomm6] at h
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, S.metric_ξ_apply, S.metric_φ_φ']
  linarith

/-- On an `𝓕₅`-manifold with `halfDim ≥ 1`, the associated and base covariant derivatives of `ξ`
coincide: `∇̃_u ξ = ∇_u ξ`. -/
theorem associatedCov_ξ_eq_cov_ξ_of_isF5 {S : AlmostContactBMetricStructure I M} (h5 : S.IsF5)
    (hn : 1 ≤ S.halfDim) (x : M) (u : TangentSpace I x) :
    S.associatedCov S.ξ x u = S.cov S.ξ x u := by
  rw [associatedCov_eq_of_isF5 h5 hn (S.mdifferentiableAt_ξ x) u]
  simp [S.φ_ξ]

end ClassF5Basic

/-! ### 5. Curvature, Ricci, and Associated Scalar Curvature (`𝓕₅` & Torse-Forming `ξ`) -/

section CurvatureF5

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma contMDiff_ξ_sec (S : AlmostContactBMetricStructure I M) :
    CMDiff ∞ (T% S.ξ) := by
  have heq : (T% S.ξ) = fun y ↦ TotalSpace.mk' E y (S.toAlmostContact y).ξ :=
    funext fun y ↦ congrArg (TotalSpace.mk' E y) (S.ξ_def y)
  rw [heq]
  exact S.contMDiff_ξ

private lemma cov_smul_fun (S : AlmostContactBMetricStructure I M)
    {f : M → ℝ} {Z : Π y : M, TangentSpace I y} {x : M}
    (hf : MDiffAt f x) (hZ : MDiffAt (T% Z) x) (w : TangentSpace I x) :
    S.cov (fun y ↦ f y • Z y) x w = mvfderiv I f x w • Z x + f x • S.cov Z x w := by
  have h := S.cov.isCovariantDerivativeOnUniv.leibniz hZ hf (Set.mem_univ x)
  have hfun : (fun y ↦ f y • Z y) = f • Z := rfl
  rw [hfun, h, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, add_comm]

private lemma cov_sub (S : AlmostContactBMetricStructure I M)
    {Z₁ Z₂ : Π y : M, TangentSpace I y} {x : M}
    (h₁ : MDiffAt (T% Z₁) x) (h₂ : MDiffAt (T% Z₂) x) (w : TangentSpace I x) :
    S.cov (fun y ↦ Z₁ y - Z₂ y) x w = S.cov Z₁ x w - S.cov Z₂ x w := by
  have hneg : MDiffAt (T% fun y ↦ -Z₂ y) x := by
    have heq : (T% fun y ↦ -Z₂ y) = (T% ((fun _ : M ↦ (-1 : ℝ)) • Z₂)) :=
      funext fun y ↦ congrArg (TotalSpace.mk' E y) (by simp)
    rw [heq]
    exact (mdifferentiableAt_const (c := (-1 : ℝ))).smul_section h₂
  have hcov_neg : S.cov (fun y ↦ -Z₂ y) x w = -S.cov Z₂ x w := by
    have heq : (fun y ↦ -Z₂ y) = fun y ↦ (-1 : ℝ) • Z₂ y := funext fun y ↦ by simp
    rw [heq, cov_smul_fun S (mdifferentiableAt_const (c := (-1 : ℝ))) h₂ w, mvfderiv_const,
      zero_apply, zero_smul, zero_add, neg_one_smul]
  have hfun : (fun y ↦ Z₁ y - Z₂ y) = Z₁ + fun y ↦ -Z₂ y := funext fun y ↦ sub_eq_add_neg _ _
  rw [hfun, S.cov.isCovariantDerivativeOnUniv.add h₁ hneg (Set.mem_univ x), add_apply,
    hcov_neg, sub_eq_add_neg]

private def f5DiffFormLin (S : AlmostContactBMetricStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  LinearMap.mk₂ ℝ
    (fun v u ↦
      (-(S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
        (S.associatedMetric x u v - S.metric x u v)) • S.ξ x)
    (fun _ _ _ ↦ by simp [mul_sub]; module)
    (fun _ _ _ ↦ by simp; module)
    (fun _ _ _ ↦ by simp [mul_sub]; module)
    (fun _ _ _ ↦ by simp; module)

private def f5DiffForm (S : AlmostContactBMetricStructure I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  (LinearMap.mk (AddHom.mk
      (fun v ↦ (f5DiffFormLin S x v).toContinuousLinearMap)
      (fun _ _ ↦ by ext; simp))
    (fun _ _ ↦ by ext; simp)).toContinuousLinearMap

private lemma f5DiffForm_apply (S : AlmostContactBMetricStructure I M) (x : M)
    (v u : TangentSpace I x) :
    f5DiffForm S x v u =
      (-(S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) *
        (S.associatedMetric x u v - S.metric x u v)) • S.ξ x := rfl

private lemma f5DiffForm_ξ_left (S : AlmostContactBMetricStructure I M) (x : M)
    (u : TangentSpace I x) :
    f5DiffForm S x (S.ξ x) u = 0 := by
  rw [f5DiffForm_apply, S.associatedMetric_apply, S.φ_ξ, map_zero, zero_add, S.η_ξ, mul_one,
    S.metric_apply_ξ, sub_self, mul_zero, zero_smul]

private lemma contMDiff_cov_apply (S : AlmostContactBMetricStructure I M)
    {U V : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) :
    CMDiff ∞ (T% fun y ↦ S.cov V y (U y)) := by
  have h1 : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S.cov V y)) Set.univ :=
    S.instContMDiffCovariantDerivative.contMDiff.contMDiff (contMDiffOn_univ.mpr hV)
  exact (contMDiffOn_univ.mp h1).clm_bundle_apply hU

variable [T2Space M]

/-- Curvature tensor along a torse-forming Reeb vector field with differentiable generator `f`
(`\eqref{R-tf}`):
`R(u, v) ξ = -(df(u) + f² η(u)) φ² v + (df(v) + f² η(v)) φ² u`. -/
theorem curvatureTensor_ξ_of_isTorseFormingReeb {S : AlmostContactBMetricStructure I M}
    {f : M → ℝ} (hf : S.IsTorseFormingReeb f) {x : M} (hf_diff : MDiffAt f x)
    (u v : TangentSpace I x) :
    S.cov.curvatureTensor x u v (S.ξ x) =
      -(mvfderiv I f x u + (f x) ^ 2 * S.η x u) • S.φ x (S.φ x v) +
        (mvfderiv I f x v + (f x) ^ 2 * S.η x v) • S.φ x (S.φ x u) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hXm : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hYm : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  have hstep : ∀ {Z : Π y : M, TangentSpace I y}, MDiffAt (T% Z) x → ∀ w : TangentSpace I x,
      S.cov (fun y ↦ S.cov S.ξ y (Z y)) x w =
        mvfderiv I f x w • Z x + f x • S.cov Z x w -
          (mvfderiv I f x w * S.η x (Z x) +
            f x * mvfderiv I (fun y ↦ S.η y (Z y)) x w) • S.ξ x -
          (f x * S.η x (Z x)) • (f x • w - (f x * S.η x w) • S.ξ x) := fun {Z} hZ w ↦ by
    have hηZ : MDiffAt (fun y ↦ S.η y (Z y)) x := S.mdifferentiableAt_η_apply hZ
    have hfZ : MDiffAt (fun y ↦ f y * S.η y (Z y)) x := hf_diff.mul hηZ
    have heq : (fun y ↦ S.cov S.ξ y (Z y)) =
        fun y ↦ f y • Z y - (f y * S.η y (Z y)) • S.ξ y := funext fun y ↦ hf.cov_ξ_apply y (Z y)
    have h1 : MDiffAt (T% fun y ↦ f y • Z y) x := hf_diff.smul_section hZ
    have h2 : MDiffAt (T% fun y ↦ (f y * S.η y (Z y)) • S.ξ y) x :=
      hfZ.smul_section (S.mdifferentiableAt_ξ x)
    have hmv : mvfderiv I (fun y ↦ f y * S.η y (Z y)) x w =
        f x * mvfderiv I (fun y ↦ S.η y (Z y)) x w + mvfderiv I f x w * S.η x (Z x) := by
      rw [mvfderiv_fun_mul hf_diff hηZ, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        mul_comm (S.η x (Z x))]
    rw [heq, cov_sub S h1 h2 w, cov_smul_fun S hf_diff hZ w,
      cov_smul_fun S hfZ (S.mdifferentiableAt_ξ x) w, hmv, hf.cov_ξ_apply x w]
    module
  rw [S.cov.curvatureTensor_apply x hX hY (contMDiff_ξ_sec S), curvatureOperator_apply,
    hstep hYm (X x), hstep hXm (Y x), hf.cov_ξ_apply x (mlieBracket I X Y x)]
  have ht := (S.cov.torsion_eq_zero_iff.1 S.isLeviCivitaConnection.torsion) hXm hYm
  have hdη := extDerivEta_eq_zero_of_isTorseFormingReeb hf hXm hYm
  have hmvY : mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) =
      mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) + S.η x (mlieBracket I X Y x) := by linarith
  rw [hmvY, ← ht, map_sub, S.φ_apply_φ, S.φ_apply_φ]
  module

/-- Ricci tensor `Ric(v, ξ)` along a torse-forming Reeb vector field with differentiable
generator `f`: `Ric(v, ξ) = -(2n - 1) df(v) - (df(ξ) + 2n f²) η(v)`. -/
theorem ricciTensor_ξ_right_of_isTorseFormingReeb {S : AlmostContactBMetricStructure I M}
    {f : M → ℝ} (hf : S.IsTorseFormingReeb f) {x : M} (hf_diff : MDiffAt f x)
    (v : TangentSpace I x) :
    S.cov.ricciTensor x v (S.ξ x) =
      -(2 * (S.halfDim : ℝ) - 1) * mvfderiv I f x v -
        (mvfderiv I f x (S.ξ x) + 2 * (S.halfDim : ℝ) * (f x) ^ 2) * S.η x v := by
  have : Nonempty M := ⟨x⟩
  rw [S.cov.ricciTensor_apply]
  let α : Module.Dual ℝ (TangentSpace I x) :=
    (mvfderiv I f x).toLinearMap + (f x) ^ 2 • S.η x
  let c : ℝ := mvfderiv I f x v + (f x) ^ 2 * S.η x v
  have hlin : (((S.cov.curvatureTensor x).flip v).flip (S.ξ x)) =
      α.smulRight (v - S.η x v • S.ξ x) - c • (LinearMap.id - (S.η x).smulRight (S.ξ x)) := by
    ext u
    simp only [LinearMap.flip_apply, curvatureTensor_ξ_of_isTorseFormingReeb hf hf_diff u v,
      LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.add_apply, ContinuousLinearMap.coe_coe, S.φ_apply_φ, α, c]
    module
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = 2 * (S.halfDim : ℝ) + 1 := by
    change (Module.finrank ℝ E : ℝ) = 2 * (S.halfDim : ℝ) + 1
    exact_mod_cast S.finrank_eq_two_mul_halfDim_add_one
  rw [hlin, map_sub, map_smul, map_sub, LinearMap.trace_smulRight, LinearMap.trace_id,
    LinearMap.trace_smulRight, S.η_ξ, smul_eq_mul, hdim]
  simp only [α, c, LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    map_sub, map_smul, smul_eq_mul, S.η_ξ]
  ring

/-- Ricci curvature `Ric(ξ, ξ) = -2n (df(ξ) + f²)` along a torse-forming Reeb vector field with
differentiable generator `f`. -/
theorem ricciTensor_ξ_ξ_of_isTorseFormingReeb {S : AlmostContactBMetricStructure I M}
    {f : M → ℝ} (hf : S.IsTorseFormingReeb f) {x : M} (hf_diff : MDiffAt f x) :
    S.cov.ricciTensor x (S.ξ x) (S.ξ x) =
      -(2 * (S.halfDim : ℝ)) * (mvfderiv I f x (S.ξ x) + (f x) ^ 2) := by
  rw [ricciTensor_ξ_right_of_isTorseFormingReeb hf hf_diff (S.ξ x), S.η_ξ]
  ring

/-- Curvature tensor relation between `R̃` and `R` on an `𝓕₅`-manifold with `halfDim ≥ 1`. -/
theorem associatedCurvatureTensor_eq_of_isF5 {S : AlmostContactBMetricStructure I M}
    (h5 : S.IsF5) (hn : 1 ≤ S.halfDim) (x : M) (u v w : TangentSpace I x) :
    S.associatedCurvatureTensor x u v w =
      S.cov.curvatureTensor x u v w +
        (mvfderiv I (fun y ↦ S.leeFormThetaStar y (S.ξ y) / (2 * (S.halfDim : ℝ))) x v *
            (S.associatedMetric x u w - S.metric x u w) -
          mvfderiv I (fun y ↦ S.leeFormThetaStar y (S.ξ y) / (2 * (S.halfDim : ℝ))) x u *
            (S.associatedMetric x v w - S.metric x v w)) • S.ξ x +
        (S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) ^ 2 •
          ((S.associatedMetric x u w - S.metric x u w) • v -
            (S.associatedMetric x v w - S.metric x v w) • u) := by
  let h : M → ℝ := fun y ↦ S.leeFormThetaStar y (S.ξ y) / (2 * (S.halfDim : ℝ))
  let A := f5DiffForm S
  have hh_cmd : ContMDiff I 𝓘(ℝ) ∞ h :=
    (contMDiff_leeFormThetaStar_ξ_of_isF5 h5 hn).div_const (2 * (S.halfDim : ℝ))
  have hh_diff : MDiffAt h x := (hh_cmd x).mdifferentiableAt (by simp)
  have hcov_add : ∀ {Z : Π y : M, TangentSpace I y} {y : M}, MDiffAt (T% Z) y →
      ∀ d : TangentSpace I y, S.associatedCov Z y d = (S.cov.addOneForm A) Z y d := by
    intro Z y hZ d
    rw [associatedCov_eq_of_isF5 h5 hn hZ d, ← associatedMetric_sub_metric_eq S y d (Z y),
      CovariantDerivative.addOneForm_apply, add_apply, f5DiffForm_apply]
    module
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hUm : MDiffAt (T% U) x := (hU x).mdifferentiableAt (by simp)
  have hVm : MDiffAt (T% V) x := (hV x).mdifferentiableAt (by simp)
  have hWm : MDiffAt (T% W) x := (hW x).mdifferentiableAt (by simp)
  have hUW_cmd : CMDiff ∞ (T% fun y ↦ S.cov W y (U y)) := contMDiff_cov_apply S hU hW
  have hVW_cmd : CMDiff ∞ (T% fun y ↦ S.cov W y (V y)) := contMDiff_cov_apply S hV hW
  have hA_cmd : ∀ {Z : Π y : M, TangentSpace I y}, CMDiff ∞ (T% Z) →
      CMDiff ∞ (T% fun y ↦ A y (W y) (Z y)) := fun {Z} hZ ↦ by
    have heq : (T% fun y ↦ A y (W y) (Z y)) =
        (T% ((fun y ↦ -h y *
          (S.associatedMetric y (Z y) (W y) - S.metric y (Z y) (W y))) • S.ξ)) :=
      funext fun y ↦ congrArg (TotalSpace.mk' E y) (f5DiffForm_apply S y (W y) (Z y))
    rw [heq]
    have hm1 : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.associatedMetric y (Z y) (W y)) := fun y ↦ by
      simpa [contMDiffAt_section_iff] using
        ((S.associatedMetric.contMDiff.clm_bundle_apply hZ).clm_bundle_apply hW) y
    have hm2 : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.metric y (Z y) (W y)) := fun y ↦ by
      simpa [contMDiffAt_section_iff] using
        ((S.metric.contMDiff.clm_bundle_apply hZ).clm_bundle_apply hW) y
    exact (hh_cmd.neg.mul (hm1.sub hm2)).smul_section (contMDiff_ξ_sec S)
  have hAUW_cmd := hA_cmd hU
  have hAVW_cmd := hA_cmd hV
  have hAUW : MDiffAt (T% fun y ↦ A y (W y) (U y)) x := (hAUW_cmd x).mdifferentiableAt (by simp)
  have hAVW : MDiffAt (T% fun y ↦ A y (W y) (V y)) x := (hAVW_cmd x).mdifferentiableAt (by simp)
  have hUW : MDiffAt (T% fun y ↦ S.cov W y (U y)) x := (hUW_cmd x).mdifferentiableAt (by simp)
  have hVW : MDiffAt (T% fun y ↦ S.cov W y (V y)) x := (hVW_cmd x).mdifferentiableAt (by simp)
  have hsumU : MDiffAt (T% fun y ↦ (S.cov.addOneForm A) W y (U y)) x :=
    ((hUW_cmd.add_section hAUW_cmd) x).mdifferentiableAt (by simp)
  have hsumV : MDiffAt (T% fun y ↦ (S.cov.addOneForm A) W y (V y)) x :=
    ((hVW_cmd.add_section hAVW_cmd) x).mdifferentiableAt (by simp)
  have h1 : (fun y ↦ S.associatedCov W y (V y)) = fun y ↦ (S.cov.addOneForm A) W y (V y) :=
    funext fun y ↦ hcov_add ((hW y).mdifferentiableAt (by simp)) (V y)
  have h2 : (fun y ↦ S.associatedCov W y (U y)) = fun y ↦ (S.cov.addOneForm A) W y (U y) :=
    funext fun y ↦ hcov_add ((hW y).mdifferentiableAt (by simp)) (U y)
  have hcurv_eq : S.associatedCurvatureTensor x (U x) (V x) (W x) =
      curvatureOperator (S.cov.addOneForm A) U V W x := by
    rw [S.associatedCurvatureTensor_def, S.associatedCov.curvatureTensor_apply x hU hV hW,
      curvatureOperator_apply, curvatureOperator_apply, h1, h2, hcov_add hsumV (U x),
      hcov_add hsumU (V x), hcov_add hWm (mlieBracket I U V x)]
  rw [hcurv_eq,
    CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero S.cov
      S.isLeviCivitaConnection.torsion A hUm hVm hUW hVW hAUW hAVW,
    ← S.cov.curvatureTensor_apply x hU hV hW]
  have hcovA : ∀ {Z : Π y : M, TangentSpace I y}, MDiffAt (T% Z) x → ∀ d : TangentSpace I x,
      S.cov (fun y ↦ A y (W y) (Z y)) x d - A x (S.cov W x d) (Z x) - A x (W x) (S.cov Z x d) =
        (-mvfderiv I h x d * (S.associatedMetric x (Z x) (W x) - S.metric x (Z x) (W x)) +
          (h x) ^ 2 *
            ((S.associatedMetric x d (Z x) - S.metric x d (Z x)) * S.η x (W x) +
              (S.associatedMetric x d (W x) - S.metric x d (W x)) * S.η x (Z x) +
              (S.associatedMetric x (Z x) (W x) - S.metric x (Z x) (W x)) * S.η x d)) • S.ξ x -
          ((h x) ^ 2 * (S.associatedMetric x (Z x) (W x) - S.metric x (Z x) (W x))) • d := by
    intro Z hZ d
    let Bz : M → ℝ := fun y ↦ S.associatedMetric y (Z y) (W y) - S.metric y (Z y) (W y)
    have hgm1 : MDiffAt (fun y ↦ S.associatedMetric y (Z y) (W y)) x :=
      S.associatedMetric.mdifferentiableAt_apply hZ hWm
    have hgm2 : MDiffAt (fun y ↦ S.metric y (Z y) (W y)) x :=
      S.metric.mdifferentiableAt_apply hZ hWm
    have hBz_diff : MDiffAt Bz x := hgm1.sub hgm2
    have hneg_h : MDiffAt (fun y ↦ -h y) x := hh_diff.neg
    have hprod_diff : MDiffAt (fun y ↦ -h y * Bz y) x := hneg_h.mul hBz_diff
    have hfun : (fun y ↦ A y (W y) (Z y)) = fun y ↦ (-h y * Bz y) • S.ξ y :=
      funext fun y ↦ f5DiffForm_apply S y (W y) (Z y)
    have hdB : mvfderiv I Bz x d -
        (S.associatedMetric x (S.cov Z x d) (W x) - S.metric x (S.cov Z x d) (W x)) -
        (S.associatedMetric x (Z x) (S.cov W x d) - S.metric x (Z x) (S.cov W x d)) =
        -h x * ((S.associatedMetric x d (Z x) - S.metric x d (Z x)) * S.η x (W x) +
          (S.associatedMetric x d (W x) - S.metric x d (W x)) * S.η x (Z x)) := by
      have hm1 := S.cov.derivBilinearTensor_apply
        (fun _ _ hσ hτ ↦ S.associatedMetric.mdifferentiableAt_apply hσ hτ) hZ hWm d
      rw [S.derivBilinearTensor_associatedMetric x d (Z x) (W x),
        (S.isF5_iff.1 h5) x d (Z x) (W x), S.gmgComponent_four,
        (isTorseFormingReeb_of_isF5 h5).cov_ξ_apply x d] at hm1
      have hm2 := S.isMetricCompatible.mvfderiv_eq hZ hWm d
      have hmvB : mvfderiv I Bz x d =
          mvfderiv I (fun y ↦ S.associatedMetric y (Z y) (W y)) x d -
            mvfderiv I (fun y ↦ S.metric y (Z y) (W y)) x d := by
        rw [mvfderiv_fun_sub hgm1 hgm2]; rfl
      have hsub_eq : mvfderiv I Bz x d -
          (S.associatedMetric x (S.cov Z x d) (W x) - S.metric x (S.cov Z x d) (W x)) -
          (S.associatedMetric x (Z x) (S.cov W x d) - S.metric x (Z x) (S.cov W x d)) =
          mvfderiv I (fun y ↦ S.associatedMetric y (Z y) (W y)) x d -
            S.associatedMetric x (S.cov Z x d) (W x) -
            S.associatedMetric x (Z x) (S.cov W x d) := by linarith
      rw [hsub_eq, ← hm1]
      dsimp only [h]
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, S.metric_ξ_apply,
        associatedMetric_sub_metric_eq S x, S.metric_φ_φ']
      ring
    have hmvP : mvfderiv I (fun y ↦ -h y * Bz y) x d =
        -h x * mvfderiv I Bz x d - mvfderiv I h x d * Bz x := by
      rw [mvfderiv_fun_mul hneg_h hBz_diff, mvfderiv_fun_neg]
      simp only [add_apply, smul_apply, neg_apply, smul_eq_mul]
      ring
    rw [hfun, cov_smul_fun S hprod_diff (S.mdifferentiableAt_ξ x) d, hmvP,
      (isTorseFormingReeb_of_isF5 h5).cov_ξ_apply x d, f5DiffForm_apply, f5DiffForm_apply]
    have hmvBz : mvfderiv I Bz x d =
        (S.associatedMetric x (S.cov Z x d) (W x) - S.metric x (S.cov Z x d) (W x)) +
          (S.associatedMetric x (Z x) (S.cov W x d) - S.metric x (Z x) (S.cov W x d)) -
          h x * ((S.associatedMetric x d (Z x) - S.metric x d (Z x)) * S.η x (W x) +
            (S.associatedMetric x d (W x) - S.metric x d (W x)) * S.η x (Z x)) := by linarith
    rw [hmvBz]
    simp only [Bz]
    module
  rw [hcovA hVm (U x), hcovA hUm (V x)]
  simp only [A, f5DiffForm_apply S x (W x) (V x), f5DiffForm_apply S x (W x) (U x),
    map_smul, smul_apply, f5DiffForm_ξ_left, smul_zero, sub_self, add_zero,
    S.associatedMetric.apply_comm x (U x) (V x), S.metric.apply_comm x (U x) (V x)]
  module

/-- Ricci tensor relation between `ρ̃` and `ρ` on an `𝓕₅`-manifold with `halfDim ≥ 1`:
`ρ̃(v, w) = ρ(v, w) - (dh(ξ) + 2n h²) (g̃(v, w) - g(v, w))`, where `h = θ^*(ξ) / (2n)`. -/
theorem associatedRicciTensor_eq_of_isF5 {S : AlmostContactBMetricStructure I M}
    (h5 : S.IsF5) (hn : 1 ≤ S.halfDim) (x : M) (v w : TangentSpace I x) :
    S.associatedRicciTensor x v w =
      S.cov.ricciTensor x v w -
        (mvfderiv I (fun y ↦ S.leeFormThetaStar y (S.ξ y) / (2 * (S.halfDim : ℝ))) x (S.ξ x) +
          2 * (S.halfDim : ℝ) *
            (S.leeFormThetaStar x (S.ξ x) / (2 * (S.halfDim : ℝ))) ^ 2) *
        (S.associatedMetric x v w - S.metric x v w) := by
  have : Nonempty M := ⟨x⟩
  let h : M → ℝ := fun y ↦ S.leeFormThetaStar y (S.ξ y) / (2 * (S.halfDim : ℝ))
  let Bw : Module.Dual ℝ (TangentSpace I x) :=
    ((S.associatedMetric x).toBilinForm - (S.metric x).toBilinForm).flip w
  have hBw_apply : ∀ u : TangentSpace I x,
      Bw u = S.associatedMetric x u w - S.metric x u w := fun u ↦ rfl
  have hBw_ξ : Bw (S.ξ x) = 0 := by
    rw [hBw_apply, S.associatedMetric_apply, S.metric_ξ_apply, S.metric_ξ_apply, S.η_φ, S.η_ξ]
    ring
  rw [S.associatedRicciTensor_def, S.associatedCov.ricciTensor_apply, S.cov.ricciTensor_apply]
  have hlin : (((S.associatedCov.curvatureTensor x).flip v).flip w) =
      (((S.cov.curvatureTensor x).flip v).flip w) +
        (mvfderiv I h x v • Bw).smulRight (S.ξ x) -
        (Bw v • (mvfderiv I h x).toLinearMap).smulRight (S.ξ x) +
        ((h x) ^ 2 • Bw).smulRight v -
        ((h x) ^ 2 * Bw v) • LinearMap.id := by
    ext u
    simp only [LinearMap.flip_apply, ← S.associatedCurvatureTensor_def,
      associatedCurvatureTensor_eq_of_isF5 h5 hn x u v w, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.id_apply,
      ContinuousLinearMap.coe_coe, hBw_apply]
    module
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = 2 * (S.halfDim : ℝ) + 1 := by
    change (Module.finrank ℝ E : ℝ) = 2 * (S.halfDim : ℝ) + 1
    exact_mod_cast S.finrank_eq_two_mul_halfDim_add_one
  rw [hlin, map_sub, map_add, map_sub, map_add, LinearMap.trace_smulRight,
    LinearMap.trace_smulRight, LinearMap.trace_smulRight, map_smul, LinearMap.trace_id]
  simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul, hBw_ξ, hBw_apply,
    hdim]
  ring

/-- Associated scalar curvature identity `[Man3]` `\eqref{tt-F5}` on any `𝓕₅`-manifold with
`halfDim ≥ 1`:
`τ̃ = -τ^* - ((2n + 1) / (2n)) (θ^*(ξ))² - 2 ξ(θ^*(ξ))`. -/
theorem associatedScalarCurvature_eq_of_isF5 {S : AlmostContactBMetricStructure I M}
    (h5 : S.IsF5) (hn : 1 ≤ S.halfDim) (x : M) :
    S.associatedScalarCurvature x =
      -S.starScalarCurvature x -
        ((2 * (S.halfDim : ℝ) + 1) / (2 * (S.halfDim : ℝ))) *
          (S.leeFormThetaStar x (S.ξ x)) ^ 2 -
        2 * mvfderiv I (fun y ↦ S.leeFormThetaStar y (S.ξ y)) x (S.ξ x) := by
  have : Nonempty M := ⟨x⟩
  have hn0 : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  let h : M → ℝ := fun y ↦ S.leeFormThetaStar y (S.ξ y) / (2 * (S.halfDim : ℝ))
  let c : ℝ := mvfderiv I h x (S.ξ x) + 2 * (S.halfDim : ℝ) * (h x) ^ 2
  have hθ_diff : MDiffAt (fun y ↦ S.leeFormThetaStar y (S.ξ y)) x :=
    ((contMDiff_leeFormThetaStar_ξ_of_isF5 h5 hn) x).mdifferentiableAt (by simp)
  have hh_diff : MDiffAt h x :=
    (((contMDiff_leeFormThetaStar_ξ_of_isF5 h5 hn).div_const (2 * (S.halfDim : ℝ)))
      x).mdifferentiableAt (by simp)
  have hdh : mvfderiv I h x (S.ξ x) =
      mvfderiv I (fun y ↦ S.leeFormThetaStar y (S.ξ y)) x (S.ξ x) / (2 * (S.halfDim : ℝ)) := by
    have heq : h = fun y ↦ (1 / (2 * (S.halfDim : ℝ))) * S.leeFormThetaStar y (S.ξ y) :=
      funext fun y ↦ by simp [h, div_eq_inv_mul]
    rw [heq, mvfderiv_fun_mul (mdifferentiableAt_const (c := 1 / (2 * (S.halfDim : ℝ)))) hθ_diff]
    simp only [smul_apply, mvfderiv_const, smul_zero, add_zero, smul_eq_mul]
    ring
  have hric_eq : S.associatedCov.ricciTensor x =
      S.cov.ricciTensor x -
        c • ((S.associatedMetric x).toBilinForm - (S.metric x).toBilinForm) := by
    ext v w
    rw [← S.associatedRicciTensor_def, associatedRicciTensor_eq_of_isF5 h5 hn x v w]
    rfl
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = 2 * (S.halfDim : ℝ) + 1 := by
    change (Module.finrank ℝ E : ℝ) = 2 * (S.halfDim : ℝ) + 1
    exact_mod_cast S.finrank_eq_two_mul_halfDim_add_one
  have htr_g : (S.associatedMetric x).toBilinForm.metricTrace (S.associatedMetric.nondegenerate x)
      (S.metric x).toBilinForm = 1 := by
    rw [associatedMetric_metricTrace_eq S x, metricTrace_metric_compRight_φ S x]
    simp only [neg_zero, zero_add, ContinuousLinearMap.toBilinForm_apply, S.metric_ξ_ξ]
  have htr_ρ : (S.associatedMetric x).toBilinForm.metricTrace (S.associatedMetric.nondegenerate x)
      (S.cov.ricciTensor x) =
      -S.starScalarCurvature x - 2 * (S.halfDim : ℝ) * (mvfderiv I h x (S.ξ x) + (h x) ^ 2) := by
    rw [associatedMetric_metricTrace_eq S x, ← S.starScalarCurvature_def,
      ricciTensor_ξ_ξ_of_isTorseFormingReeb (isTorseFormingReeb_of_isF5 h5) hh_diff]
    ring
  rw [S.associatedScalarCurvature_def, S.associatedMetric.scalarCurvature_def, hric_eq,
    LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_self, htr_g, htr_ρ, hdim]
  dsimp only [c]
  rw [hdh]
  dsimp only [h]
  field_simp [hn0]
  ring

/-- Corollary of `associatedScalarCurvature_eq_of_isF5` for the subclass `𝓕₅⁰ ⊂ 𝓕₅`
(`\eqref{tt-F5}`). -/
theorem associatedScalarCurvature_eq_of_isF5Zero {S : AlmostContactBMetricStructure I M}
    (h50 : IsF5Zero S) (hn : 1 ≤ S.halfDim) (x : M) :
    S.associatedScalarCurvature x =
      -S.starScalarCurvature x -
        ((2 * (S.halfDim : ℝ) + 1) / (2 * (S.halfDim : ℝ))) *
          (S.leeFormThetaStar x (S.ξ x)) ^ 2 -
        2 * mvfderiv I (fun y ↦ S.leeFormThetaStar y (S.ξ y)) x (S.ξ x) :=
  associatedScalarCurvature_eq_of_isF5 h50.isF5 hn x

end CurvatureF5

end

end Papers.arxiv_2305_17508
