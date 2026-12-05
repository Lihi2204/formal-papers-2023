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

public import PaperLib.Geometry.Lorentzian.WickMetric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2305_17508.AssociatedConnection

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Torse-Forming Vertical Potentials and Associated Yamabe Almost Solitons

Formalization of Section 5 of Manev (`arXiv:2305.17508v1`), establishing the structural,
curvature, fundamental-tensor, soliton, and `𝓕₅`-compatibility identities for Yamabe almost
solitons with vertical torse-forming potentials on almost contact complex Riemannian (B-metric)
manifolds `(M, φ, ξ, η, g)` and their associated structures `(M, φ, ξ, η, g̃)`.

## Main declarations

- **Vertical torse-forming potential and fundamental tensor identities**:
  `mvfderiv_k_eq_of_torseForming_vertical`, `generatingForm_eq_of_torseForming_vertical`,
  `cov_vertical_eq_of_torseForming`, `isTorseFormingReeb_of_torseForming_vertical`,
  `tensorF_φ_left_ξ_of_torseForming_vertical`, `tensorF_apply_ξ_of_torseForming_vertical`.
- **Curvature and Ricci identities for torse-forming vertical potentials**:
  `curvatureTensor_ξ_of_torseForming_vertical`,
  `curvatureTensor_ξ_left_of_isTorseFormingReeb`,
  `curvatureTensor_ξ_left_of_torseForming_vertical`,
  `ricciTensor_ξ_right_of_torseForming_vertical`,
  `ricciTensor_ξ_ξ_of_torseForming_vertical`.
- **Base Yamabe almost soliton results**:
  `yamabeEq_of_torseForming_vertical`, `mvfderiv_k_ξ_add_dim_f_eq`,
  `mvfderiv_k_ξ_eq_of_torseForming_yamabe`, `conformalScalar_eq_sub_of_torseForming_yamabe`,
  `scalarCurvature_eq_add_of_torseForming_yamabe`, `conformalScalar_eq_mvfderiv_ξ`,
  `ratio_eq_mvfderiv_log_ξ`, `ratio_eq_mvfderiv_log_ξ'`,
  `generatingForm_ξ_eq_zero_of_torseForming_yamabe`,
  `isTorquedField_of_torseForming_yamabe`, `generatingForm_eq_zero_of_torseForming_yamabe`,
  `isConcircularField_of_torseForming_yamabe`.
- **Associated Yamabe almost soliton results**:
  `associatedCov_vertical_eq_of_torseForming`,
  `isTorseFormingReeb_associated_of_torseForming_vertical`,
  `associatedConformalScalar_eq_sub_of_torseForming_yamabe`,
  `associatedScalarCurvature_eq_add_of_torseForming_yamabe`,
  `associatedConformalScalar_eq_mvfderiv_ξ`, `associatedRatio_eq_mvfderiv_log_ξ`,
  `associatedRatio_eq_mvfderiv_log_ξ'`,
  `isTorquedField_associated_of_torseForming_yamabe`,
  `generatingForm_associated_eq_zero_of_torseForming_yamabe`,
  `isConcircularField_associated_of_torseForming_yamabe`.
- **Compatibility and `𝓕₅` associated scalar curvature**:
  `two_sub_ratio_mul_metric_φ_φ_eq`, `ratio_eq_of_isF5_torseForming`,
  `isInGMGClassSet_of_torseForming_vertical`,
  `eq_four_of_isGMGBasicClass_of_torseForming_vertical`,
  `leeFormThetaStar_ξ_eq_of_torseForming_vertical`,
  `mvfderiv_leeFormThetaStar_ξ_eq_of_torseForming_vertical`,
  `associatedScalarCurvature_eq_of_isF5_torseForming`,
  `associatedScalarCurvature_eq_of_isF5Zero_torseForming`.

## Source correspondence

- `main.tex` (`arXiv:2305.17508v1`), Section 5:
  - `\eqref{tf-vv2}`, `\eqref{tf-gm}`, `\eqref{tf-v3}`, `\eqref{tf-nxi}`:
    `mvfderiv_k_eq_of_torseForming_vertical`, `generatingForm_eq_of_torseForming_vertical`,
    `cov_vertical_eq_of_torseForming`, `isTorseFormingReeb_of_torseForming_vertical`.
  - `\eqref{R-tf}`, `\eqref{rho-tf}`:
    `curvatureTensor_ξ_of_torseForming_vertical`,
    `curvatureTensor_ξ_left_of_isTorseFormingReeb`,
    `curvatureTensor_ξ_left_of_torseForming_vertical`,
    `ricciTensor_ξ_right_of_torseForming_vertical`,
    `ricciTensor_ξ_ξ_of_torseForming_vertical`.
  - `\eqref{tf-Fxi}`, `\eqref{tf-Fxi2}`:
    `tensorF_φ_left_ξ_of_torseForming_vertical`, `tensorF_apply_ξ_of_torseForming_vertical`.
  - `\eqref{Lg-tf}`–`\eqref{Lg-tf-f}`, Theorem `\ref{thm:tau}`, `\eqref{f-dk}`, `\eqref{h-dk}`,
    Corollary `\ref{cor:1}`:
    `yamabeEq_of_torseForming_vertical`, `mvfderiv_k_ξ_add_dim_f_eq`,
    `mvfderiv_k_ξ_eq_of_torseForming_yamabe`, `conformalScalar_eq_sub_of_torseForming_yamabe`,
    `scalarCurvature_eq_add_of_torseForming_yamabe`, `conformalScalar_eq_mvfderiv_ξ`,
    `ratio_eq_mvfderiv_log_ξ`, `ratio_eq_mvfderiv_log_ξ'`,
    `generatingForm_ξ_eq_zero_of_torseForming_yamabe`,
    `isTorquedField_of_torseForming_yamabe` (plus the concircular strengthening
    `generatingForm_eq_zero_of_torseForming_yamabe`, `isConcircularField_of_torseForming_yamabe`).
  - `\eqref{tf-v3-t}`, `\eqref{tf-nxi-t}`, Theorem `\ref{thm:ttau}`, Corollary `\ref{cor:2}`:
    `associatedCov_vertical_eq_of_torseForming`,
    `isTorseFormingReeb_associated_of_torseForming_vertical`,
    `associatedConformalScalar_eq_sub_of_torseForming_yamabe`,
    `associatedScalarCurvature_eq_add_of_torseForming_yamabe`,
    `associatedConformalScalar_eq_mvfderiv_ξ`, `associatedRatio_eq_mvfderiv_log_ξ`,
    `associatedRatio_eq_mvfderiv_log_ξ'`,
    `isTorquedField_associated_of_torseForming_yamabe` (and its concircular strengthening).
  - `\eqref{ntn-xi2}`, `\eqref{fk-fk2}`, `\eqref{tt-F5-}`:
    `two_sub_ratio_mul_metric_φ_φ_eq`, `ratio_eq_of_isF5_torseForming`,
    `isInGMGClassSet_of_torseForming_vertical`,
    `eq_four_of_isGMGBasicClass_of_torseForming_vertical`,
    `leeFormThetaStar_ξ_eq_of_torseForming_vertical`,
    `mvfderiv_leeFormThetaStar_ξ_eq_of_torseForming_vertical`,
    `associatedScalarCurvature_eq_of_isF5_torseForming`,
    `associatedScalarCurvature_eq_of_isF5Zero_torseForming`.

## Formalization notes

None for Section 5 (moreover, the generating `1`-form of a torse-forming vertical potential of a
Yamabe almost soliton vanishes identically when `halfDim ≥ 1`, strengthening the torqued conclusion
to concircularity).
-/

public section

namespace Papers.arxiv_2305_17508

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

section Helpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma mdiffAt_div {f k : M → ℝ} {x : M}
    (hf : MDiffAt f x) (hk : MDiffAt k x) (hk0 : k x ≠ 0) :
    MDiffAt (fun y ↦ f y / k y) x :=
  hf.div hk hk0

private lemma mvfderiv_log_abs_comp {k : M → ℝ} {x : M} (hk : MDiffAt k x) (hk0 : k x ≠ 0)
    (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ Real.log |k y|) x u = mvfderiv I k x u / k x := by
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log |t|) (k x)⁻¹ (k x) := by
    simpa [Real.log_abs] using Real.hasDerivAt_log hk0
  change mvfderiv I ((fun t : ℝ ↦ Real.log |t|) ∘ k) x u = mvfderiv I k x u / k x
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hlog.differentiableAt hk u,
    hlog.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, div_eq_mul_inv]

end Helpers

/-! ### 1. Vertical Torse-Forming Potential and Fundamental Tensor Identities -/

section VerticalBasic

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {S : AlmostContactBMetricStructure I M}
  {V : Π y : M, TangentSpace I y} {k f : M → ℝ}
  {γ : ∀ y : M, Module.Dual ℝ (TangentSpace I y)}

private lemma cov_vertical_eq_expand
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    (x : M) (u : TangentSpace I x) :
    mvfderiv I k x u • S.ξ x + k x • S.cov S.ξ x u =
      f x • u + (k x * γ x u) • S.ξ x := by
  have h1 := (S.isTorseFormingField_iff V f γ).1 htf x u
  rw [hV.fun_eq, cov_smul_ξ S (hV.mdiffAt x) u] at h1
  rw [h1, smul_smul, mul_comm]

/-- For a torse-forming vertical potential `V = k • ξ` with conformal scalar `f` and generating
`1`-form `γ`, the differential of `k` satisfies `dk(u) = f η(u) + k γ(u)`. -/
theorem mvfderiv_k_eq_of_torseForming_vertical
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    (x : M) (u : TangentSpace I x) :
    mvfderiv I k x u = f x * S.η x u + k x * γ x u := by
  have h := congrArg (S.η x) (cov_vertical_eq_expand hV htf x u)
  simp only [map_add, map_smul, smul_eq_mul, S.η_ξ, S.η_cov_ξ, mul_one, mul_zero, add_zero] at h
  exact h

/-- Explicit formula for the generating `1`-form of a torse-forming vertical potential `V = k • ξ`:
`γ(u) = (1 / k) (dk(u) - f η(u))`. -/
theorem generatingForm_eq_of_torseForming_vertical
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    (x : M) (u : TangentSpace I x) :
    γ x u = (1 / k x) * (mvfderiv I k x u - f x * S.η x u) := by
  have h := mvfderiv_k_eq_of_torseForming_vertical hV htf x u
  have hk0 : k x ≠ 0 := hV.ne_zero x
  field_simp [hk0]
  linarith

/-- Covariant derivative of a torse-forming vertical potential `V = k • ξ` expressed via `f` and
`dk`: `∇_u V = -f • φ² u + dk(u) • ξ`. -/
theorem cov_vertical_eq_of_torseForming
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    (x : M) (u : TangentSpace I x) :
    S.cov V x u = -f x • S.φ x (S.φ x u) + mvfderiv I k x u • S.ξ x := by
  rw [(S.isTorseFormingField_iff V f γ).1 htf x u, hV.apply_eq x,
    mvfderiv_k_eq_of_torseForming_vertical hV htf x u, S.φ_apply_φ]
  module

/-- If `V = k • ξ` is a torse-forming vertical potential with conformal scalar `f`, then the Reeb
vector field `ξ` is torse-forming with generator `h = f / k`: `∇_u ξ = -(f / k) • φ² u`. -/
theorem isTorseFormingReeb_of_torseForming_vertical
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ) :
    S.IsTorseFormingReeb (fun y ↦ f y / k y) := by
  rw [S.isTorseFormingReeb_iff]
  intro x u
  have h1 := cov_vertical_eq_of_torseForming hV htf x u
  rw [hV.fun_eq, cov_smul_ξ S (hV.mdiffAt x) u] at h1
  have h2 : k x • S.cov S.ξ x u = -f x • S.φ x (S.φ x u) := by
    have := congrArg (fun v ↦ v - mvfderiv I k x u • S.ξ x) h1
    simpa [add_sub_cancel_left, add_sub_cancel_right] using this
  have hk0 : k x ≠ 0 := hV.ne_zero x
  have h3 := congrArg ((k x)⁻¹ • ·) h2
  rw [inv_smul_smul₀ hk0, smul_smul] at h3
  rw [h3]
  congr 1
  field_simp [hk0]

/-- Fundamental tensor evaluation `F(u, φ v, ξ) = -(f / k) g(φ u, φ v)` for a torse-forming
vertical potential `V = k • ξ`. -/
theorem tensorF_φ_left_ξ_of_torseForming_vertical
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    (x : M) (u v : TangentSpace I x) :
    S.tensorF x u (S.φ x v) (S.ξ x) = -(f x / k x) * S.metric x (S.φ x u) (S.φ x v) := by
  rw [S.tensorF_φ_left_ξ,
    (S.isTorseFormingReeb_iff _).1 (isTorseFormingReeb_of_torseForming_vertical hV htf) x u,
    map_smul, smul_apply, smul_eq_mul, S.metric_φ_apply]

/-- Fundamental tensor evaluation `F(u, v, ξ) = -(f / k) g(u, φ v)` for a torse-forming vertical
potential `V = k • ξ`. -/
theorem tensorF_apply_ξ_of_torseForming_vertical
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    (x : M) (u v : TangentSpace I x) :
    S.tensorF x u v (S.ξ x) = -(f x / k x) * S.metric x u (S.φ x v) := by
  have h := tensorF_φ_left_ξ_of_torseForming_vertical hV htf x u (S.φ x v)
  rw [S.φ_apply_φ, map_add, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, S.tensorF_ξ_ξ, smul_zero, add_zero, map_add, map_neg, map_smul,
    smul_eq_mul, S.metric_apply_ξ, S.η_φ, mul_zero, add_zero, S.metric_φ_apply] at h
  linarith

end VerticalBasic

/-! ### 2. Curvature and Ricci Identities for Torse-Forming Vertical Potentials -/

section VerticalCurvature

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {S : AlmostContactBMetricStructure I M}
  {V : Π y : M, TangentSpace I y} {k f : M → ℝ}
  {γ : ∀ y : M, Module.Dual ℝ (TangentSpace I y)}

/-- Curvature tensor `R(u, v) ξ` for a torse-forming vertical potential `V = k • ξ` with
differentiable conformal scalar `f` (writing `h = f / k`):
`R(u, v) ξ = -(dh(u) + h² η(u)) φ² v + (dh(v) + h² η(v)) φ² u`. -/
theorem curvatureTensor_ξ_of_torseForming_vertical
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    {x : M} (hf : MDiffAt f x) (u v : TangentSpace I x) :
    S.cov.curvatureTensor x u v (S.ξ x) =
      -(mvfderiv I (fun y ↦ f y / k y) x u + (f x / k x) ^ 2 * S.η x u) • S.φ x (S.φ x v) +
        (mvfderiv I (fun y ↦ f y / k y) x v + (f x / k x) ^ 2 * S.η x v) • S.φ x (S.φ x u) :=
  curvatureTensor_ξ_of_isTorseFormingReeb (isTorseFormingReeb_of_torseForming_vertical hV htf)
    (mdiffAt_div hf (hV.mdiffAt x) (hV.ne_zero x)) u v

/-- Curvature tensor with `ξ` in the first slot along a torse-forming Reeb vector field with
differentiable generator `h`:
`R(ξ, u) v = g(φ u, φ v) grad h - dh(v) φ² u + h² (η(v) u - g(u, v) ξ)`. -/
theorem curvatureTensor_ξ_left_of_isTorseFormingReeb
    {h : M → ℝ} (hre : S.IsTorseFormingReeb h) {x : M} (hh : MDiffAt h x)
    (u v : TangentSpace I x) :
    S.cov.curvatureTensor x (S.ξ x) u v =
      S.metric x (S.φ x u) (S.φ x v) • lorentzGrad S.metric h x -
        mvfderiv I h x v • S.φ x (S.φ x u) +
        (h x) ^ 2 • (S.η x v • u - S.metric x u v • S.ξ x) := by
  refine sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun w ↦ ?_)
  change S.metric x (S.cov.curvatureTensor x (S.ξ x) u v -
    (S.metric x (S.φ x u) (S.φ x v) • lorentzGrad S.metric h x -
      mvfderiv I h x v • S.φ x (S.φ x u) +
      (h x) ^ 2 • (S.η x v • u - S.metric x u v • S.ξ x))) w = 0
  rw [map_sub, sub_apply, S.isLeviCivitaConnection.apply_curvatureTensor_swap_pairs,
    curvatureTensor_ξ_of_isTorseFormingReeb hre hh v w]
  simp only [map_add, map_sub, map_neg, map_smul, add_apply, sub_apply, neg_apply, smul_apply,
    smul_eq_mul, apply_lorentzGrad_apply, S.metric_ξ_apply, S.metric_φ_apply, S.φ_apply_φ,
    S.metric_apply_ξ]
  rw [S.metric.apply_comm x w u, S.metric.apply_comm x v u]
  ring

/-- Curvature tensor `R(ξ, u) v` for a torse-forming vertical potential `V = k • ξ` with
differentiable conformal scalar `f`, setting `h = f / k`. -/
theorem curvatureTensor_ξ_left_of_torseForming_vertical
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    {x : M} (hf : MDiffAt f x) (u v : TangentSpace I x) :
    S.cov.curvatureTensor x (S.ξ x) u v =
      S.metric x (S.φ x u) (S.φ x v) • lorentzGrad S.metric (fun y ↦ f y / k y) x -
        mvfderiv I (fun y ↦ f y / k y) x v • S.φ x (S.φ x u) +
        (f x / k x) ^ 2 • (S.η x v • u - S.metric x u v • S.ξ x) :=
  curvatureTensor_ξ_left_of_isTorseFormingReeb (isTorseFormingReeb_of_torseForming_vertical hV htf)
    (mdiffAt_div hf (hV.mdiffAt x) (hV.ne_zero x)) u v

/-- Ricci tensor `Ric(u, ξ)` for a torse-forming vertical potential `V = k • ξ` with differentiable
conformal scalar `f`, where `h = f / k`:
`Ric(u, ξ) = -(2n - 1) dh(u) - (dh(ξ) + 2n h²) η(u)`. -/
theorem ricciTensor_ξ_right_of_torseForming_vertical
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    {x : M} (hf : MDiffAt f x) (u : TangentSpace I x) :
    S.cov.ricciTensor x u (S.ξ x) =
      -(2 * (S.halfDim : ℝ) - 1) * mvfderiv I (fun y ↦ f y / k y) x u -
        (mvfderiv I (fun y ↦ f y / k y) x (S.ξ x) +
          2 * (S.halfDim : ℝ) * (f x / k x) ^ 2) * S.η x u :=
  ricciTensor_ξ_right_of_isTorseFormingReeb (isTorseFormingReeb_of_torseForming_vertical hV htf)
    (mdiffAt_div hf (hV.mdiffAt x) (hV.ne_zero x)) u

/-- Ricci curvature `Ric(ξ, ξ) = -2n (dh(ξ) + h²)` for a torse-forming vertical potential
`V = k • ξ` with differentiable conformal scalar `f`, where `h = f / k`. -/
theorem ricciTensor_ξ_ξ_of_torseForming_vertical
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    {x : M} (hf : MDiffAt f x) :
    S.cov.ricciTensor x (S.ξ x) (S.ξ x) =
      -2 * (S.halfDim : ℝ) *
        (mvfderiv I (fun y ↦ f y / k y) x (S.ξ x) + (f x / k x) ^ 2) := by
  rw [ricciTensor_ξ_ξ_of_isTorseFormingReeb (isTorseFormingReeb_of_torseForming_vertical hV htf)
    (mdiffAt_div hf (hV.mdiffAt x) (hV.ne_zero x))]
  ring

end VerticalCurvature

/-! ### 3. Base Yamabe Almost Solitons with Torse-Forming Vertical Potential -/

section BaseSoliton

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {S : AlmostContactBMetricStructure I M}
  {V : Π y : M, TangentSpace I y} {k f lm : M → ℝ}
  {γ : ∀ y : M, Module.Dual ℝ (TangentSpace I y)}

/-- Soliton equation specialized to a torse-forming vertical potential `V = k • ξ`:
`(1 / 2) (dk(u) η(v) + dk(v) η(u)) - f g(φ u, φ v) = (τ - λ) g(u, v)`. -/
theorem yamabeEq_of_torseForming_vertical
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    (hsol : IsYamabeAlmostSoliton S.metric V lm) (x : M) (u v : TangentSpace I x) :
    (1 / 2 : ℝ) * (mvfderiv I k x u * S.η x v + mvfderiv I k x v * S.η x u) -
      f x * S.metric x (S.φ x u) (S.φ x v) =
      (S.scalarCurvature x - lm x) * S.metric x u v := by
  have h := (isYamabeAlmostSoliton_metric_iff S V lm).1 hsol x u v
  have hre := (S.isTorseFormingReeb_iff _).1 (isTorseFormingReeb_of_torseForming_vertical hV htf)
  rw [lieDerivMetric_vertical S hV x u v, hre x u, hre x v,
    map_smul, smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
    S.metric_φ_apply, ← S.metric_φ_apply x u (S.φ x v)] at h
  have hk0 : k x ≠ 0 := hV.ne_zero x
  have hprod : k x * (-(f x / k x) * S.metric x (S.φ x u) (S.φ x v) +
      -(f x / k x) * S.metric x (S.φ x u) (S.φ x v)) =
      -2 * f x * S.metric x (S.φ x u) (S.φ x v) := by
    field_simp [hk0]
    ring
  rw [hprod] at h
  linarith

/-- Trace contraction of the Yamabe almost soliton equation for a torse-forming vertical potential:
`dk(ξ) + 2n f = (2n + 1)(τ - λ)`. -/
theorem mvfderiv_k_ξ_add_dim_f_eq
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    (hsol : IsYamabeAlmostSoliton S.metric V lm) (x : M) :
    mvfderiv I k x (S.ξ x) + 2 * (S.halfDim : ℝ) * f x =
      (2 * (S.halfDim : ℝ) + 1) * (S.scalarCurvature x - lm x) := by
  have : Nonempty M := ⟨x⟩
  let dk : Module.Dual ℝ (TangentSpace I x) := (mvfderiv I k x).toLinearMap
  have hbil :
      (1 / 2 : ℝ) • (dk.smulRight (S.η x) + (S.η x).smulRight dk) -
        f x • LinearMap.BilinForm.comp (S.metric x).toBilinForm (S.φ x) (S.φ x) =
      (S.scalarCurvature x - lm x) • (S.metric x).toBilinForm := by
    ext u v
    have h := yamabeEq_of_torseForming_vertical hV htf hsol x u v
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.smulRight_apply, LinearMap.BilinForm.comp_apply,
      ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.coe_coe, smul_eq_mul, dk]
    linarith
  have htr := congrArg ((S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)) hbil
  have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = 2 * (S.halfDim : ℝ) + 1 := by
    change (Module.finrank ℝ E : ℝ) = 2 * (S.halfDim : ℝ) + 1
    exact_mod_cast S.finrank_eq_two_mul_halfDim_add_one
  rw [LinearMap.BilinForm.metricTrace_sub, metricTrace_symm_mul_η S x dk,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    metricTrace_metric_φ_φ S x, LinearMap.BilinForm.metricTrace_self, hdim] at htr
  change mvfderiv I k x (S.ξ x) - f x * -(2 * (S.halfDim : ℝ)) =
      (S.scalarCurvature x - lm x) * (2 * (S.halfDim : ℝ) + 1) at htr
  linarith

/-- Evaluating the Yamabe almost soliton equation along `(ξ, ξ)` yields `dk(ξ) = τ - λ`. -/
theorem mvfderiv_k_ξ_eq_of_torseForming_yamabe
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    (hsol : IsYamabeAlmostSoliton S.metric V lm) (x : M) :
    mvfderiv I k x (S.ξ x) = S.scalarCurvature x - lm x := by
  have h := yamabeEq_of_torseForming_vertical hV htf hsol x (S.ξ x) (S.ξ x)
  simp only [S.η_ξ, S.φ_ξ, map_zero, S.metric_ξ_ξ, mul_one, mul_zero, sub_zero] at h
  linarith

/-- On an almost contact B-metric manifold with `halfDim ≥ 1` admitting a Yamabe almost soliton
`(g; V, λ)` with torse-forming vertical potential `V = k • ξ` and conformal scalar `f`, one has
`f = τ - λ`. -/
theorem conformalScalar_eq_sub_of_torseForming_yamabe (hn : 1 ≤ S.halfDim)
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    (hsol : IsYamabeAlmostSoliton S.metric V lm) (x : M) :
    f x = S.scalarCurvature x - lm x := by
  have htr := mvfderiv_k_ξ_add_dim_f_eq hV htf hsol x
  have hξ := mvfderiv_k_ξ_eq_of_torseForming_yamabe hV htf hsol x
  have hnpos : (0 : ℝ) < S.halfDim := by exact_mod_cast hn
  nlinarith

/-- On an almost contact B-metric manifold with `halfDim ≥ 1` equipped with a Yamabe almost
soliton `(g; V, λ)` whose potential `V = k • ξ` is vertical and torse-forming with conformal scalar
`f`, the scalar curvature satisfies `τ = f + λ`. -/
theorem scalarCurvature_eq_add_of_torseForming_yamabe (hn : 1 ≤ S.halfDim)
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    (hsol : IsYamabeAlmostSoliton S.metric V lm) (x : M) :
    S.scalarCurvature x = f x + lm x := by
  linarith [conformalScalar_eq_sub_of_torseForming_yamabe hn hV htf hsol x]

/-- For a Yamabe almost soliton with torse-forming vertical potential `V = k • ξ` on a manifold
with `halfDim ≥ 1`, the conformal scalar satisfies `f = dk(ξ)`. -/
theorem conformalScalar_eq_mvfderiv_ξ (hn : 1 ≤ S.halfDim)
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    (hsol : IsYamabeAlmostSoliton S.metric V lm) (x : M) :
    f x = mvfderiv I k x (S.ξ x) := by
  rw [conformalScalar_eq_sub_of_torseForming_yamabe hn hV htf hsol x,
    mvfderiv_k_ξ_eq_of_torseForming_yamabe hV htf hsol x]

/-- For a Yamabe almost soliton with torse-forming vertical potential `V = k • ξ` on a manifold
with `halfDim ≥ 1`, the ratio `h = f / k` satisfies `f / k = d(log |k|)(ξ)` (evaluating `Real.log`
strictly on `(0, ∞)` since `k` is nowhere vanishing). -/
theorem ratio_eq_mvfderiv_log_ξ (hn : 1 ≤ S.halfDim)
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    (hsol : IsYamabeAlmostSoliton S.metric V lm) (x : M) :
    f x / k x = mvfderiv I (fun y ↦ Real.log |k y|) x (S.ξ x) := by
  rw [conformalScalar_eq_mvfderiv_ξ hn hV htf hsol x,
    mvfderiv_log_abs_comp (hV.mdiffAt x) (hV.ne_zero x)]

/-- Direct `Real.log` form of `ratio_eq_mvfderiv_log_ξ`: for a Yamabe almost soliton with
torse-forming vertical potential `V = k • ξ` on a manifold with `halfDim ≥ 1` and `k x > 0`,
`f / k = d(log k)(ξ)`. -/
theorem ratio_eq_mvfderiv_log_ξ' (hn : 1 ≤ S.halfDim)
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    (hsol : IsYamabeAlmostSoliton S.metric V lm) {x : M} (hkpos : 0 < k x) :
    f x / k x = mvfderiv I (fun y ↦ Real.log (k y)) x (S.ξ x) := by
  have hev : (fun y ↦ Real.log (k y)) =ᶠ[𝓝 x] fun y ↦ Real.log |k y| := by
    filter_upwards [(hV.mdiffAt x).continuousAt.eventually (Ioi_mem_nhds hkpos)] with y hy
    rw [abs_of_pos hy]
  rw [hev.mvfderiv_eq]
  exact ratio_eq_mvfderiv_log_ξ hn hV htf hsol x

/-- For a Yamabe almost soliton with torse-forming vertical potential `V = k • ξ` on a manifold
with `halfDim ≥ 1`, the generating `1`-form vanishes on `ξ`: `γ(ξ) = 0`. -/
theorem generatingForm_ξ_eq_zero_of_torseForming_yamabe (hn : 1 ≤ S.halfDim)
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    (hsol : IsYamabeAlmostSoliton S.metric V lm) (x : M) :
    γ x (S.ξ x) = 0 := by
  rw [generatingForm_eq_of_torseForming_vertical hV htf x (S.ξ x), S.η_ξ, mul_one,
    conformalScalar_eq_mvfderiv_ξ hn hV htf hsol x, sub_self, mul_zero]

/-- Any torse-forming vertical potential `V = k • ξ` of a Yamabe almost soliton `(g; V, λ)` on an
almost contact B-metric manifold with `halfDim ≥ 1` is a torqued vector field. -/
theorem isTorquedField_of_torseForming_yamabe (hn : 1 ≤ S.halfDim)
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    (hsol : IsYamabeAlmostSoliton S.metric V lm) :
    IsTorquedField S V f γ := by
  rw [isTorquedField_iff]
  refine ⟨htf, fun x ↦ ?_⟩
  rw [hV.apply_eq x, map_smul, generatingForm_ξ_eq_zero_of_torseForming_yamabe hn hV htf hsol x,
    smul_zero]

/-- Stronger vanishing of the generating `1`-form: for a Yamabe almost soliton with torse-forming
vertical potential `V = k • ξ` on a manifold with `halfDim ≥ 1`, evaluating the soliton equation at
`v = ξ` gives `dk = f η`, and hence `γ = 0` everywhere. -/
theorem generatingForm_eq_zero_of_torseForming_yamabe (hn : 1 ≤ S.halfDim)
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    (hsol : IsYamabeAlmostSoliton S.metric V lm) (x : M) :
    γ x = 0 := by
  ext u
  rw [LinearMap.zero_apply, generatingForm_eq_of_torseForming_vertical hV htf x u]
  have h := yamabeEq_of_torseForming_vertical hV htf hsol x u (S.ξ x)
  rw [S.η_ξ, S.φ_ξ, map_zero, mul_zero, sub_zero, S.metric_apply_ξ, mul_one,
    mvfderiv_k_ξ_eq_of_torseForming_yamabe hV htf hsol x,
    ← conformalScalar_eq_sub_of_torseForming_yamabe hn hV htf hsol x] at h
  have hdk : mvfderiv I k x u = f x * S.η x u := by linarith
  rw [hdk, sub_self, mul_zero]

/-- Any torse-forming vertical potential `V = k • ξ` of a Yamabe almost soliton `(g; V, λ)` on an
almost contact B-metric manifold with `halfDim ≥ 1` is in fact concircular (`∇_u V = f • u`). -/
theorem isConcircularField_of_torseForming_yamabe (hn : 1 ≤ S.halfDim)
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    (hsol : IsYamabeAlmostSoliton S.metric V lm) :
    IsConcircularField S V f := by
  rw [isConcircularField_iff]
  intro x u
  rw [(S.isTorseFormingField_iff V f γ).1 htf x u,
    generatingForm_eq_zero_of_torseForming_yamabe hn hV htf hsol x,
    LinearMap.zero_apply, zero_smul, add_zero]

end BaseSoliton

/-! ### 4. Associated Yamabe Almost Solitons with Torse-Forming Vertical Potential -/

section AssociatedSolitonBasic

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {S : AlmostContactBMetricStructure I M}
  {Vtilde : Π y : M, TangentSpace I y} {ktilde ftilde : M → ℝ}
  {γtilde : ∀ y : M, Module.Dual ℝ (TangentSpace I y)}

/-- Associated covariant derivative of a vertical potential `Ṽ = k̃ • ξ` that is torse-forming with
respect to `∇̃`: `∇̃_u Ṽ = -f̃ • φ² u + dk̃(u) • ξ`. -/
theorem associatedCov_vertical_eq_of_torseForming
    (hVt : IsVerticalPotential S Vtilde ktilde)
    (htft : S.toAssociatedStructure.IsTorseFormingField Vtilde ftilde γtilde)
    (x : M) (u : TangentSpace I x) :
    S.associatedCov Vtilde x u =
      -ftilde x • S.φ x (S.φ x u) + mvfderiv I ktilde x u • S.ξ x := by
  have h := cov_vertical_eq_of_torseForming
    ((isVerticalPotential_toAssociatedStructure_iff S Vtilde ktilde).2 hVt) htft x u
  simpa only [toAssociatedStructure_cov, toAssociatedStructure_φ, toAssociatedStructure_ξ] using h

/-- If a vertical potential `Ṽ = k̃ • ξ` is torse-forming with respect to `∇̃`, then `ξ` is
torse-forming for the associated structure with generator `h̃ = f̃ / k̃`. -/
theorem isTorseFormingReeb_associated_of_torseForming_vertical
    (hVt : IsVerticalPotential S Vtilde ktilde)
    (htft : S.toAssociatedStructure.IsTorseFormingField Vtilde ftilde γtilde) :
    S.toAssociatedStructure.IsTorseFormingReeb (fun y ↦ ftilde y / ktilde y) :=
  isTorseFormingReeb_of_torseForming_vertical
    ((isVerticalPotential_toAssociatedStructure_iff S Vtilde ktilde).2 hVt) htft

end AssociatedSolitonBasic

section AssociatedSoliton

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {S : AlmostContactBMetricStructure I M}
  {Vtilde : Π y : M, TangentSpace I y} {ktilde ftilde lmtilde : M → ℝ}
  {γtilde : ∀ y : M, Module.Dual ℝ (TangentSpace I y)}

/-- On an almost contact B-metric manifold with `halfDim ≥ 1` admitting an associated Yamabe
almost soliton `(g̃; Ṽ, λ̃)` whose potential `Ṽ = k̃ • ξ` is vertical and `∇̃`-torse-forming with
conformal scalar `f̃`, one has `f̃ = τ̃ - λ̃`. -/
theorem associatedConformalScalar_eq_sub_of_torseForming_yamabe (hn : 1 ≤ S.halfDim)
    (hVt : IsVerticalPotential S Vtilde ktilde)
    (htft : S.toAssociatedStructure.IsTorseFormingField Vtilde ftilde γtilde)
    (hsolt : IsYamabeAlmostSoliton S.associatedMetric Vtilde lmtilde) (x : M) :
    ftilde x = S.associatedScalarCurvature x - lmtilde x := by
  have hn' : 1 ≤ S.toAssociatedStructure.halfDim := by rwa [toAssociatedStructure_halfDim]
  have h := conformalScalar_eq_sub_of_torseForming_yamabe hn'
    ((isVerticalPotential_toAssociatedStructure_iff S Vtilde ktilde).2 hVt) htft
    ((isYamabeAlmostSoliton_toAssociatedStructure_iff S Vtilde lmtilde).2 hsolt) x
  simpa only [toAssociatedStructure_scalarCurvature] using h

/-- On an almost contact B-metric manifold with `halfDim ≥ 1` equipped with an associated Yamabe
almost soliton `(g̃; Ṽ, λ̃)` whose potential `Ṽ = k̃ • ξ` is vertical and `∇̃`-torse-forming with
conformal scalar `f̃`, the associated scalar curvature satisfies `τ̃ = f̃ + λ̃`. -/
theorem associatedScalarCurvature_eq_add_of_torseForming_yamabe (hn : 1 ≤ S.halfDim)
    (hVt : IsVerticalPotential S Vtilde ktilde)
    (htft : S.toAssociatedStructure.IsTorseFormingField Vtilde ftilde γtilde)
    (hsolt : IsYamabeAlmostSoliton S.associatedMetric Vtilde lmtilde) (x : M) :
    S.associatedScalarCurvature x = ftilde x + lmtilde x := by
  have hn' : 1 ≤ S.toAssociatedStructure.halfDim := by rwa [toAssociatedStructure_halfDim]
  have h := scalarCurvature_eq_add_of_torseForming_yamabe hn'
    ((isVerticalPotential_toAssociatedStructure_iff S Vtilde ktilde).2 hVt) htft
    ((isYamabeAlmostSoliton_toAssociatedStructure_iff S Vtilde lmtilde).2 hsolt) x
  simpa only [toAssociatedStructure_scalarCurvature] using h

/-- For an associated Yamabe almost soliton `(g̃; Ṽ, λ̃)` with `∇̃`-torse-forming vertical
potential `Ṽ = k̃ • ξ` on a manifold with `halfDim ≥ 1`, the conformal scalar satisfies
`f̃ = dk̃(ξ)`. -/
theorem associatedConformalScalar_eq_mvfderiv_ξ (hn : 1 ≤ S.halfDim)
    (hVt : IsVerticalPotential S Vtilde ktilde)
    (htft : S.toAssociatedStructure.IsTorseFormingField Vtilde ftilde γtilde)
    (hsolt : IsYamabeAlmostSoliton S.associatedMetric Vtilde lmtilde) (x : M) :
    ftilde x = mvfderiv I ktilde x (S.ξ x) := by
  have hn' : 1 ≤ S.toAssociatedStructure.halfDim := by rwa [toAssociatedStructure_halfDim]
  have h := conformalScalar_eq_mvfderiv_ξ hn'
    ((isVerticalPotential_toAssociatedStructure_iff S Vtilde ktilde).2 hVt) htft
    ((isYamabeAlmostSoliton_toAssociatedStructure_iff S Vtilde lmtilde).2 hsolt) x
  simpa only [toAssociatedStructure_ξ] using h

/-- For an associated Yamabe almost soliton `(g̃; Ṽ, λ̃)` with `∇̃`-torse-forming vertical
potential `Ṽ = k̃ • ξ` on a manifold with `halfDim ≥ 1`, one has `f̃ / k̃ = d(log |k̃|)(ξ)`
(evaluating `Real.log` strictly on `(0, ∞)` since `k̃` is nowhere vanishing). -/
theorem associatedRatio_eq_mvfderiv_log_ξ (hn : 1 ≤ S.halfDim)
    (hVt : IsVerticalPotential S Vtilde ktilde)
    (htft : S.toAssociatedStructure.IsTorseFormingField Vtilde ftilde γtilde)
    (hsolt : IsYamabeAlmostSoliton S.associatedMetric Vtilde lmtilde) (x : M) :
    ftilde x / ktilde x = mvfderiv I (fun y ↦ Real.log |ktilde y|) x (S.ξ x) := by
  have hn' : 1 ≤ S.toAssociatedStructure.halfDim := by rwa [toAssociatedStructure_halfDim]
  have h := ratio_eq_mvfderiv_log_ξ hn'
    ((isVerticalPotential_toAssociatedStructure_iff S Vtilde ktilde).2 hVt) htft
    ((isYamabeAlmostSoliton_toAssociatedStructure_iff S Vtilde lmtilde).2 hsolt) x
  simpa only [toAssociatedStructure_ξ] using h

/-- Direct `Real.log` form of `associatedRatio_eq_mvfderiv_log_ξ`: for an associated Yamabe
almost soliton `(g̃; Ṽ, λ̃)` with `∇̃`-torse-forming vertical potential `Ṽ = k̃ • ξ` on a manifold
with `halfDim ≥ 1` and `k̃ x > 0`, `f̃ / k̃ = d(log k̃)(ξ)`. -/
theorem associatedRatio_eq_mvfderiv_log_ξ' (hn : 1 ≤ S.halfDim)
    (hVt : IsVerticalPotential S Vtilde ktilde)
    (htft : S.toAssociatedStructure.IsTorseFormingField Vtilde ftilde γtilde)
    (hsolt : IsYamabeAlmostSoliton S.associatedMetric Vtilde lmtilde) {x : M}
    (hktpos : 0 < ktilde x) :
    ftilde x / ktilde x = mvfderiv I (fun y ↦ Real.log (ktilde y)) x (S.ξ x) := by
  have hev : (fun y ↦ Real.log (ktilde y)) =ᶠ[𝓝 x] fun y ↦ Real.log |ktilde y| := by
    filter_upwards [(hVt.mdiffAt x).continuousAt.eventually (Ioi_mem_nhds hktpos)] with y hy
    rw [abs_of_pos hy]
  rw [hev.mvfderiv_eq]
  exact associatedRatio_eq_mvfderiv_log_ξ hn hVt htft hsolt x

/-- Any `∇̃`-torse-forming vertical potential `Ṽ = k̃ • ξ` of an associated Yamabe almost soliton
`(g̃; Ṽ, λ̃)` on an almost contact B-metric manifold with `halfDim ≥ 1` is torqued for `∇̃`. -/
theorem isTorquedField_associated_of_torseForming_yamabe (hn : 1 ≤ S.halfDim)
    (hVt : IsVerticalPotential S Vtilde ktilde)
    (htft : S.toAssociatedStructure.IsTorseFormingField Vtilde ftilde γtilde)
    (hsolt : IsYamabeAlmostSoliton S.associatedMetric Vtilde lmtilde) :
    IsTorquedField S.toAssociatedStructure Vtilde ftilde γtilde := by
  have hn' : 1 ≤ S.toAssociatedStructure.halfDim := by rwa [toAssociatedStructure_halfDim]
  exact isTorquedField_of_torseForming_yamabe hn'
    ((isVerticalPotential_toAssociatedStructure_iff S Vtilde ktilde).2 hVt) htft
    ((isYamabeAlmostSoliton_toAssociatedStructure_iff S Vtilde lmtilde).2 hsolt)

/-- Stronger vanishing of the associated generating `1`-form: `γ̃ = 0` everywhere for an associated
Yamabe almost soliton with `∇̃`-torse-forming vertical potential when `halfDim ≥ 1`. -/
theorem generatingForm_associated_eq_zero_of_torseForming_yamabe (hn : 1 ≤ S.halfDim)
    (hVt : IsVerticalPotential S Vtilde ktilde)
    (htft : S.toAssociatedStructure.IsTorseFormingField Vtilde ftilde γtilde)
    (hsolt : IsYamabeAlmostSoliton S.associatedMetric Vtilde lmtilde) (x : M) :
    γtilde x = 0 := by
  have hn' : 1 ≤ S.toAssociatedStructure.halfDim := by rwa [toAssociatedStructure_halfDim]
  exact generatingForm_eq_zero_of_torseForming_yamabe hn'
    ((isVerticalPotential_toAssociatedStructure_iff S Vtilde ktilde).2 hVt) htft
    ((isYamabeAlmostSoliton_toAssociatedStructure_iff S Vtilde lmtilde).2 hsolt) x

/-- Any `∇̃`-torse-forming vertical potential `Ṽ = k̃ • ξ` of an associated Yamabe almost soliton
`(g̃; Ṽ, λ̃)` on an almost contact B-metric manifold with `halfDim ≥ 1` is concircular for `∇̃`. -/
theorem isConcircularField_associated_of_torseForming_yamabe (hn : 1 ≤ S.halfDim)
    (hVt : IsVerticalPotential S Vtilde ktilde)
    (htft : S.toAssociatedStructure.IsTorseFormingField Vtilde ftilde γtilde)
    (hsolt : IsYamabeAlmostSoliton S.associatedMetric Vtilde lmtilde) :
    IsConcircularField S.toAssociatedStructure Vtilde ftilde := by
  have hn' : 1 ≤ S.toAssociatedStructure.halfDim := by rwa [toAssociatedStructure_halfDim]
  exact isConcircularField_of_torseForming_yamabe hn'
    ((isVerticalPotential_toAssociatedStructure_iff S Vtilde ktilde).2 hVt) htft
    ((isYamabeAlmostSoliton_toAssociatedStructure_iff S Vtilde lmtilde).2 hsolt)

end AssociatedSoliton

/-! ### 5. Compatibility Relation and `𝓕₅` Associated Scalar Curvature -/

section CompatibilityF5

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {S : AlmostContactBMetricStructure I M}
  {V : Π y : M, TangentSpace I y} {k f : M → ℝ}
  {γ : ∀ y : M, Module.Dual ℝ (TangentSpace I y)}
  {Vtilde : Π y : M, TangentSpace I y} {ktilde ftilde : M → ℝ}
  {γtilde : ∀ y : M, Module.Dual ℝ (TangentSpace I y)}

/-- Compatibility relation between the base and associated torse-forming ratios `h = f / k` and
`h̃ = f̃ / k̃` on an arbitrary almost contact B-metric manifold:
`2 (h̃ - h) g(φ u, φ w) = F(ξ, u, φ w) - η(u) ω(w)`. -/
theorem two_sub_ratio_mul_metric_φ_φ_eq
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    (hVt : IsVerticalPotential S Vtilde ktilde)
    (htft : S.toAssociatedStructure.IsTorseFormingField Vtilde ftilde γtilde)
    (x : M) (u w : TangentSpace I x) :
    2 * (ftilde x / ktilde x - f x / k x) * S.metric x (S.φ x u) (S.φ x w) =
      S.tensorF x (S.ξ x) u (S.φ x w) - S.η x u * S.leeFormOmega x w := by
  have h := two_metric_associatedCov_ξ_eq S x u w
  have hξ_eq : S.associatedCov S.ξ x u = -(ftilde x / ktilde x) • S.φ x (S.φ x u) := by
    have hre := (S.toAssociatedStructure.isTorseFormingReeb_iff _).1
      (isTorseFormingReeb_associated_of_torseForming_vertical hVt htft) x u
    have hξfun : S.toAssociatedStructure.ξ = S.ξ := funext (toAssociatedStructure_ξ S)
    simpa only [toAssociatedStructure_cov, toAssociatedStructure_φ, hξfun] using hre
  rw [hξ_eq,
    (S.isTorseFormingReeb_iff _).1 (isTorseFormingReeb_of_torseForming_vertical hV htf) x u,
    tensorF_φ_left_ξ_of_torseForming_vertical hV htf x u w,
    tensorF_apply_ξ_of_torseForming_vertical hV htf x (S.φ x w) u,
    tensorF_apply_ξ_of_torseForming_vertical hV htf x u w,
    tensorF_apply_ξ_of_torseForming_vertical hV htf x (S.φ x w) (S.φ x u)] at h
  simp only [map_smul, smul_apply, smul_eq_mul, S.metric_φ_apply, S.φ_apply_φ, S.φ_ξ, map_add,
    map_neg, map_zero, add_apply, neg_apply, S.metric_ξ_apply, S.metric_apply_ξ, mul_zero,
    add_zero] at h
  have hc1 : S.metric x w u = S.metric x u w := S.metric.apply_comm x w u
  have hc2 : S.metric x w (S.φ x u) = S.metric x u (S.φ x w) := by
    rw [S.metric.apply_comm, S.metric_φ_apply]
  rw [hc1, hc2] at h
  rw [S.metric_φ_φ']
  linarith

/-- On an `𝓕₅`-manifold with `halfDim ≥ 1`, any pair of vertical potentials `V = k • ξ`
(`∇`-torse-forming with conformal scalar `f`) and `Ṽ = k̃ • ξ` (`∇̃`-torse-forming with conformal
scalar `f̃`) satisfies `f / k = f̃ / k̃`. -/
theorem ratio_eq_of_isF5_torseForming (h5 : S.IsF5) (hn : 1 ≤ S.halfDim)
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    (hVt : IsVerticalPotential S Vtilde ktilde)
    (htft : S.toAssociatedStructure.IsTorseFormingField Vtilde ftilde γtilde) (x : M) :
    f x / k x = ftilde x / ktilde x := by
  obtain ⟨u, huη, hguu⟩ := exists_ker_η_metric_ne_zero S hn x
  have h := two_sub_ratio_mul_metric_φ_φ_eq hV htf hVt htft x u u
  rw [tensorF_ξ_eq_zero_of_isF5 h5, leeFormOmega_eq_zero_of_isF5 h5, LinearMap.zero_apply,
    mul_zero, sub_zero, S.metric_φ_φ', huη, mul_zero, add_zero] at h
  have hneg : -S.metric x u u ≠ 0 := neg_ne_zero.mpr hguu
  have hdiff : ftilde x / ktilde x - f x / k x = 0 := by
    have hmul : (2 * (ftilde x / ktilde x - f x / k x)) * (-S.metric x u u) = 0 := h
    have h2 : 2 * (ftilde x / ktilde x - f x / k x) = 0 := (mul_eq_zero.mp hmul).resolve_right hneg
    linarith
  linarith

/-- An almost contact B-metric manifold admitting a torse-forming vertical potential `V = k • ξ`
belongs to the direct sum `𝓕₁ ⊕ 𝓕₂ ⊕ 𝓕₃ ⊕ 𝓕₅ ⊕ 𝓕₁₀` (0-indexed `{0, 1, 2, 4, 9}`) of
Ganchev–Mihova–Gribachev classes. -/
theorem isInGMGClassSet_of_torseForming_vertical
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ) :
    S.IsInGMGClassSet {0, 1, 2, 4, 9} :=
  S.isInGMGClassSet_of_torseForming
    ((S.isTorseFormingReeb_iff _).1 (isTorseFormingReeb_of_torseForming_vertical hV htf))

/-- If an almost contact B-metric manifold with `halfDim ≥ 1` belongs to a single basic
Ganchev–Mihova–Gribachev class `𝓕_{j + 1}` and admits a torse-forming vertical potential
`V = k • ξ` whose conformal scalar `f` does not vanish identically, then `j = 4` (i.e., the
manifold lies in `𝓕₅`). -/
theorem eq_four_of_isGMGBasicClass_of_torseForming_vertical (hn : 1 ≤ S.halfDim)
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    {j : Fin 11} (hj : S.IsGMGBasicClass j) (hf : ∃ x : M, f x ≠ 0) :
    j = 4 := by
  obtain ⟨x, hfx⟩ := hf
  exact S.eq_four_of_isGMGBasicClass_of_torseForming hn
    ((S.isTorseFormingReeb_iff _).1 (isTorseFormingReeb_of_torseForming_vertical hV htf))
    hj ⟨x, div_ne_zero hfx (hV.ne_zero x)⟩

/-- For a torse-forming vertical potential `V = k • ξ` with conformal scalar `f`, the associated
Lee form evaluated on `ξ` equals `θ^*(ξ) = 2n (f / k)`. -/
theorem leeFormThetaStar_ξ_eq_of_torseForming_vertical
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ) (x : M) :
    S.leeFormThetaStar x (S.ξ x) = 2 * (S.halfDim : ℝ) * (f x / k x) :=
  (isTorseFormingReeb_of_torseForming_vertical hV htf).leeFormThetaStar_ξ_eq x

/-- Directional derivative along `ξ` of `θ^*(ξ)` for a torse-forming vertical potential `V = k • ξ`
whose ratio `h = f / k` is differentiable at `x`: `ξ(θ^*(ξ)) = 2n dh(ξ)`. -/
theorem mvfderiv_leeFormThetaStar_ξ_eq_of_torseForming_vertical
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ)
    {x : M} (hh : MDiffAt (fun y ↦ f y / k y) x) :
    mvfderiv I (fun y ↦ S.leeFormThetaStar y (S.ξ y)) x (S.ξ x) =
      2 * (S.halfDim : ℝ) * mvfderiv I (fun y ↦ f y / k y) x (S.ξ x) := by
  have heq : (fun y ↦ S.leeFormThetaStar y (S.ξ y)) =
      fun y ↦ (2 * (S.halfDim : ℝ)) * (f y / k y) :=
    funext fun y ↦ leeFormThetaStar_ξ_eq_of_torseForming_vertical hV htf y
  rw [heq, mvfderiv_fun_mul (mdifferentiableAt_const (c := 2 * (S.halfDim : ℝ))) hh]
  simp only [smul_apply, mvfderiv_const, smul_zero, add_zero, smul_eq_mul]

/-- Associated scalar curvature identity on an `𝓕₅`-manifold with `halfDim ≥ 1` admitting a
torse-forming vertical potential `V = k • ξ` with ratio `h = f / k`:
`τ̃ = -τ^* - 2n(2n + 1) h² - 4n dh(ξ)`. -/
theorem associatedScalarCurvature_eq_of_isF5_torseForming [T2Space M]
    (h5 : S.IsF5) (hn : 1 ≤ S.halfDim)
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ) (x : M) :
    S.associatedScalarCurvature x =
      -S.starScalarCurvature x -
        2 * (S.halfDim : ℝ) * (2 * (S.halfDim : ℝ) + 1) * (f x / k x) ^ 2 -
        4 * (S.halfDim : ℝ) * mvfderiv I (fun y ↦ f y / k y) x (S.ξ x) := by
  have hn0 : (2 * (S.halfDim : ℝ)) ≠ 0 := by positivity
  have hratio_eq : (fun y ↦ f y / k y) =
      fun y ↦ S.leeFormThetaStar y (S.ξ y) / (2 * (S.halfDim : ℝ)) := by
    ext y
    rw [leeFormThetaStar_ξ_eq_of_torseForming_vertical hV htf y]
    field_simp [hn0]
  have hh : MDiffAt (fun y ↦ f y / k y) x := by
    rw [hratio_eq]
    exact (((contMDiff_leeFormThetaStar_ξ_of_isF5 h5 hn).div_const (2 * (S.halfDim : ℝ)))
      x).mdifferentiableAt (by simp)
  rw [associatedScalarCurvature_eq_of_isF5 h5 hn x,
    leeFormThetaStar_ξ_eq_of_torseForming_vertical hV htf x,
    mvfderiv_leeFormThetaStar_ξ_eq_of_torseForming_vertical hV htf hh]
  field_simp [hn0]
  ring

/-- Associated scalar curvature identity `\eqref{tt-F5-}` specialized to the subclass
`𝓕₅⁰ ⊂ 𝓕₅`. -/
theorem associatedScalarCurvature_eq_of_isF5Zero_torseForming [T2Space M]
    (h50 : IsF5Zero S) (hn : 1 ≤ S.halfDim)
    (hV : IsVerticalPotential S V k) (htf : S.IsTorseFormingField V f γ) (x : M) :
    S.associatedScalarCurvature x =
      -S.starScalarCurvature x -
        2 * (S.halfDim : ℝ) * (2 * (S.halfDim : ℝ) + 1) * (f x / k x) ^ 2 -
        4 * (S.halfDim : ℝ) * mvfderiv I (fun y ↦ f y / k y) x (S.ξ x) :=
  associatedScalarCurvature_eq_of_isF5_torseForming h50.isF5 hn hV htf x

end CompatibilityF5

end

end Papers.arxiv_2305_17508
