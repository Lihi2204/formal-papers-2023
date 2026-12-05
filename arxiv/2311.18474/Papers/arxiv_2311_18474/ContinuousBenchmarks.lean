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

public import Papers.arxiv_2311_18474.ContinuousConformal

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Curved Spherical and Non-Conformal Continuous Benchmark Witnesses

This module constructs concrete smooth benchmark surfaces in $\mathbb{R}^3$ under standard Lean
axioms verifying the non-vacuity and sharpness of the continuous conformal energy theory in
`ContinuousConformal.lean`:

1. **Flat planar disk chart (`planarDiskChart`)**: isometric embedding $(u, v) \mapsto (u, v, 0)$
   with identity first fundamental form $I = I_2$ and unit area density.
2. **Curved spherical stereographic patch (`invStereographic`)**: inverse stereographic
   parameterization from the open unit disk $B(0, 1) \subset \mathbb{R}^2$ onto the open southern
   hemisphere of $\mathbb{S}^2$ with conformal factor $\eta(u, v) = 4 / (1 + u^2 + v^2)^2 > 0$,
   vanishing continuous conformal energy $E_C = 0$ in both directions, and strictly positive
   spherical image area $\mathcal{A} > 0$.
3. **Non-conformal immersion (`anisotropicShear`)**: regular shear immersion
   $(u, v) \mapsto (2u + v, v, 0)$ with $\det I = 4 > 0$, non-conformality to `planarDiskChart`,
   and strictly positive continuous conformal energy $E_C > 0$.

## Main declarations

- `planarDiskChart`, `firstFundamentalForm_planarDiskChart`,
  `isRegularParamSurface_planarDiskChart`.
- `invStereographic`, `norm_invStereographic`, `injective_invStereographic`,
  `firstFundamentalForm_invStereographic`, `isRegularParamSurface_invStereographic`,
  `isConformalSurfaceMap_planarDiskChart_invStereographic`,
  `isConformalSurfaceMap_invStereographic_planarDiskChart`,
  `continuousConformalEnergy_planarDiskChart_invStereographic`,
  `continuousConformalEnergy_invStereographic_planarDiskChart`,
  `continuousImageArea_invStereographic_pos`.
- `anisotropicShear`, `not_isConformalSurfaceMap_planarDiskChart_anisotropicShear`,
  `continuousConformalEnergy_planarDiskChart_anisotropicShear_pos`.

## Source correspondence

Corresponds to Section 2 (`\label{sec:conformal}`, lines 87–124) of `arXiv:2311.18474v1`,
providing curved spherical and non-conformal immersions witnessing
`\label{def: continuous conformal energy}`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory Matrix Set WithLp
open scoped ComplexOrder ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2311_18474

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem ext_fin2 {x y : ℝ²} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

private theorem ext_fin3 {x y : ℝ³} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

private theorem ext_mat2 {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

section BenchmarkWitnesses

private theorem fderiv_single_coord_eq {r : ℝ² → ℝ³} {p : ℝ²} (hr : DifferentiableAt ℝ r p)
    (i : Fin 2) (k : Fin 3) {f : ℝ → ℝ} {c : ℝ} (hf : HasDerivAt f c 0)
    (heq : ∀ t : ℝ, (r (p + t • EuclideanSpace.single i 1)) k = f t) :
    (fderiv ℝ r p (EuclideanSpace.single i 1)) k = c := by
  have hγ : HasDerivAt (fun t : ℝ ↦ p + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add p
  have hr0 : HasFDerivAt r (fderiv ℝ r p) (p + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa using hr.hasFDerivAt
  have hproj : HasDerivAt (fun t : ℝ ↦ (r (p + t • EuclideanSpace.single i 1)) k)
      ((fderiv ℝ r p (EuclideanSpace.single i 1)) k) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt 0 (hr0.comp_hasDerivAt 0 hγ)
  exact hproj.unique (hf.congr_of_eventuallyEq (Filter.Eventually.of_forall heq))

private theorem contDiff_toLp_fin3 {g₀ g₁ g₂ : ℝ² → ℝ}
    (h₀ : ContDiff ℝ ∞ g₀) (h₁ : ContDiff ℝ ∞ g₁) (h₂ : ContDiff ℝ ∞ g₂) :
    ContDiff ℝ ∞ (fun q ↦ toLp 2 ![g₀ q, g₁ q, g₂ q]) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · simpa using h₀
  · simpa using h₁
  · simpa using h₂

private theorem contDiff_coord0 : ContDiff ℝ ∞ (fun p : ℝ² ↦ p 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
private theorem contDiff_coord1 : ContDiff ℝ ∞ (fun p : ℝ² ↦ p 1) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

/-- Canonical isometric embedding $(u, v) \mapsto (u, v, 0)$ of the parameter plane into
$\mathbb{R}^3$. -/
def planarDiskChart (p : ℝ²) : ℝ³ := toLp 2 ![p 0, p 1, 0]
theorem planarDiskChart_def (p : ℝ²) : planarDiskChart p = toLp 2 ![p 0, p 1, 0] := rfl
/-- Smoothness of `planarDiskChart`. -/
theorem contDiff_planarDiskChart : ContDiff ℝ ∞ planarDiskChart :=
  contDiff_toLp_fin3 contDiff_coord0 contDiff_coord1 contDiff_const
@[simp, grind =] theorem partialU_planarDiskChart (p : ℝ²) :
    ParametricSurface.paramTangent planarDiskChart p 0 = toLp 2 ![1, 0, 0] := by
  have hd : DifferentiableAt ℝ planarDiskChart p :=
    (contDiff_planarDiskChart.differentiable (by simp)) p
  exact ext_fin3
    (fderiv_single_coord_eq hd 0 0 ((hasDerivAt_id (0 : ℝ)).const_add (p 0)) fun t ↦ by
      simp [planarDiskChart_def, add_comm])
    (fderiv_single_coord_eq hd 0 1 (hasDerivAt_const (0 : ℝ) (p 1)) fun t ↦ by
      simp [planarDiskChart_def])
    (fderiv_single_coord_eq hd 0 2 (hasDerivAt_const (0 : ℝ) (0 : ℝ)) fun t ↦ by
      simp [planarDiskChart_def])
@[simp, grind =] theorem partialV_planarDiskChart (p : ℝ²) :
    ParametricSurface.paramTangent planarDiskChart p 1 = toLp 2 ![0, 1, 0] := by
  have hd : DifferentiableAt ℝ planarDiskChart p :=
    (contDiff_planarDiskChart.differentiable (by simp)) p
  exact ext_fin3
    (fderiv_single_coord_eq hd 1 0 (hasDerivAt_const (0 : ℝ) (p 0)) fun t ↦ by
      simp [planarDiskChart_def])
    (fderiv_single_coord_eq hd 1 1 ((hasDerivAt_id (0 : ℝ)).const_add (p 1)) fun t ↦ by
      simp [planarDiskChart_def, add_comm])
    (fderiv_single_coord_eq hd 1 2 (hasDerivAt_const (0 : ℝ) (0 : ℝ)) fun t ↦ by
      simp [planarDiskChart_def])
/-- `planarDiskChart` has the $2 \times 2$ identity matrix as its first fundamental form. -/
@[simp, grind =] theorem firstFundamentalForm_planarDiskChart (p : ℝ²) :
    ParametricSurface.firstFundForm planarDiskChart p = 1 :=
  ext_mat2
    (by simp [ParametricSurface.firstFundForm_apply, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three])
    (by simp [ParametricSurface.firstFundForm_apply, PiLp.inner_apply, Fin.sum_univ_three])
    (by simp [ParametricSurface.firstFundForm_apply, PiLp.inner_apply, Fin.sum_univ_three])
    (by simp [ParametricSurface.firstFundForm_apply, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three])
@[simp, grind =] theorem areaDensity_planarDiskChart (p : ℝ²) :
    ParametricSurface.areaElement planarDiskChart p = 1 := by
  simp [ParametricSurface.areaElement_def]

/-- `planarDiskChart` is a regular parametric surface on the open unit disk $B(0, 1)$. -/
theorem isRegularParamSurface_planarDiskChart :
    IsRegularParamSurface (Metric.ball 0 1) planarDiskChart :=
  ⟨Metric.isOpen_ball.measurableSet,
    (contDiff_planarDiskChart.differentiable (by simp)).differentiableOn,
    fun p _ ↦ by simp⟩

/-- Inverse stereographic projection from the north pole $(0, 0, 1) \in \mathbb{S}^2$:
$(u, v) \mapsto \left(\frac{2u}{1+u^2+v^2}, \frac{2v}{1+u^2+v^2},
\frac{u^2+v^2-1}{1+u^2+v^2}\right)$, mapping $B(0, 1) \subset \mathbb{R}^2$ conformally onto the
open southern hemisphere of $\mathbb{S}^2$. -/
def invStereographic (p : ℝ²) : ℝ³ :=
  let s := 1 + p 0 ^ 2 + p 1 ^ 2
  toLp 2 ![2 * p 0 / s, 2 * p 1 / s, (p 0 ^ 2 + p 1 ^ 2 - 1) / s]

theorem invStereographic_def (p : ℝ²) :
    invStereographic p =
      toLp 2 ![2 * p 0 / (1 + p 0 ^ 2 + p 1 ^ 2),
        2 * p 1 / (1 + p 0 ^ 2 + p 1 ^ 2),
        (p 0 ^ 2 + p 1 ^ 2 - 1) / (1 + p 0 ^ 2 + p 1 ^ 2)] := rfl

private theorem invStereographic_denom_pos (p : ℝ²) : 0 < 1 + p 0 ^ 2 + p 1 ^ 2 := by positivity

/-- Every image point of `invStereographic` lies on the unit sphere $\mathbb{S}^2 \subset
\mathbb{R}^3$. -/
@[simp, grind =]
theorem norm_invStereographic (p : ℝ²) : ‖invStereographic p‖ = 1 := by
  have hs : 0 < 1 + p 0 ^ 2 + p 1 ^ 2 := invStereographic_denom_pos p
  have hsq : ‖invStereographic p‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [invStereographic_def, ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp [hs.ne']; ring
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (invStereographic p)])

/-- On the open unit disk $B(0, 1)$, `invStereographic` lands strictly in the southern hemisphere
($z < 0$). -/
theorem invStereographic_third_coord_neg {p : ℝ²} (hp : p ∈ Metric.ball (0 : ℝ²) 1) :
    invStereographic p 2 < 0 := by
  have hs : 0 < 1 + p 0 ^ 2 + p 1 ^ 2 := invStereographic_denom_pos p
  have hlt : ‖p‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ (by simpa using hp) (norm_nonneg p) two_ne_zero
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hlt
  simp only [invStereographic_def, ofLp_toLp, Matrix.cons_val]
  exact div_neg_of_neg_of_pos (by linarith) hs

/-- Global injectivity of `invStereographic : ℝ² → ℝ³`. -/
theorem injective_invStereographic : Function.Injective invStereographic := by
  intro p q hpq
  have hps := invStereographic_denom_pos p; have hqs := invStereographic_denom_pos q
  have h0 : 2 * p 0 / (1 + p 0 ^ 2 + p 1 ^ 2) = 2 * q 0 / (1 + q 0 ^ 2 + q 1 ^ 2) := by
    simpa [invStereographic_def] using congr_arg (fun v : ℝ³ ↦ v 0) hpq
  have h1 : 2 * p 1 / (1 + p 0 ^ 2 + p 1 ^ 2) = 2 * q 1 / (1 + q 0 ^ 2 + q 1 ^ 2) := by
    simpa [invStereographic_def] using congr_arg (fun v : ℝ³ ↦ v 1) hpq
  have h2 : (p 0 ^ 2 + p 1 ^ 2 - 1) / (1 + p 0 ^ 2 + p 1 ^ 2) =
      (q 0 ^ 2 + q 1 ^ 2 - 1) / (1 + q 0 ^ 2 + q 1 ^ 2) := by
    simpa [invStereographic_def] using congr_arg (fun v : ℝ³ ↦ v 2) hpq
  have hdenom : 1 + p 0 ^ 2 + p 1 ^ 2 = 1 + q 0 ^ 2 + q 1 ^ 2 := by
    field_simp [hps.ne', hqs.ne'] at h2; linarith
  rw [hdenom, div_left_inj₀ hqs.ne'] at h0 h1
  exact ext_fin2 (by linarith) (by linarith)

/-- Global $C^\infty$ smoothness of `invStereographic`. -/
theorem contDiff_invStereographic : ContDiff ℝ ∞ invStereographic := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ² ↦ 1 + p 0 ^ 2 + p 1 ^ 2) :=
    (contDiff_const.add (contDiff_coord0.pow 2)).add (contDiff_coord1.pow 2)
  have hs_ne : ∀ p : ℝ², 1 + p 0 ^ 2 + p 1 ^ 2 ≠ 0 := fun p ↦ (invStereographic_denom_pos p).ne'
  exact contDiff_toLp_fin3
    ((contDiff_const.mul contDiff_coord0).div hs hs_ne)
    ((contDiff_const.mul contDiff_coord1).div hs hs_ne)
    ((((contDiff_coord0.pow 2).add (contDiff_coord1.pow 2)).sub contDiff_const).div hs hs_ne)

/-- Explicit $\partial_u$ derivative of `invStereographic`. -/
theorem partialU_invStereographic (p : ℝ²) :
    ParametricSurface.paramTangent invStereographic p 0 =
      let s := 1 + p 0 ^ 2 + p 1 ^ 2
      toLp 2 ![2 * (1 - p 0 ^ 2 + p 1 ^ 2) / s ^ 2, -4 * p 0 * p 1 / s ^ 2, 4 * p 0 / s ^ 2] := by
  have hd : DifferentiableAt ℝ invStereographic p :=
    (contDiff_invStereographic.differentiable (by simp)) p
  have hs : 1 + p 0 ^ 2 + p 1 ^ 2 ≠ 0 := (invStereographic_denom_pos p).ne'
  have hut := (hasDerivAt_id (0 : ℝ)).const_add (p 0)
  have hut2 := hut.pow 2
  have hst := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add hut2).add (hasDerivAt_const (0 : ℝ) (p 1 ^ 2))
  have hs0 : (1 + (p 0 + 0) ^ 2 + p 1 ^ 2 : ℝ) ≠ 0 := by simpa using hs
  refine ext_fin3 ?_ ?_ ?_
  · rw [ParametricSurface.paramTangent_def, fderiv_single_coord_eq hd 0 0
      ((hut.const_mul (2 : ℝ)).fun_div hst hs0)
      (fun t ↦ by simp [invStereographic_def, add_comm])]
    dsimp only [Matrix.cons_val_zero, Pi.add_apply, Pi.pow_apply, id_eq]
    push_cast; field_simp [hs]; ring
  · rw [ParametricSurface.paramTangent_def, fderiv_single_coord_eq hd 0 1
      ((hasDerivAt_const (0 : ℝ) (2 * p 1)).fun_div hst hs0)
      (fun t ↦ by simp [invStereographic_def, add_comm])]
    dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Pi.pow_apply, id_eq]
    push_cast; field_simp [hs]; ring
  · rw [ParametricSurface.paramTangent_def, fderiv_single_coord_eq hd 0 2
      (((hut2.add (hasDerivAt_const (0 : ℝ) (p 1 ^ 2))).sub
        (hasDerivAt_const (0 : ℝ) (1 : ℝ))).fun_div hst hs0)
      (fun t ↦ by simp [invStereographic_def, add_comm])]
    dsimp only [Matrix.cons_val, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
    push_cast; field_simp [hs]; ring

/-- Explicit $\partial_v$ derivative of `invStereographic`. -/
theorem partialV_invStereographic (p : ℝ²) :
    ParametricSurface.paramTangent invStereographic p 1 =
      let s := 1 + p 0 ^ 2 + p 1 ^ 2
      toLp 2 ![-4 * p 0 * p 1 / s ^ 2, 2 * (1 + p 0 ^ 2 - p 1 ^ 2) / s ^ 2, 4 * p 1 / s ^ 2] := by
  have hd : DifferentiableAt ℝ invStereographic p :=
    (contDiff_invStereographic.differentiable (by simp)) p
  have hs : 1 + p 0 ^ 2 + p 1 ^ 2 ≠ 0 := (invStereographic_denom_pos p).ne'
  have hvt := (hasDerivAt_id (0 : ℝ)).const_add (p 1)
  have hvt2 := hvt.pow 2
  have hst := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_const (0 : ℝ) (p 0 ^ 2))).add hvt2
  have hs0 : (1 + p 0 ^ 2 + (p 1 + 0) ^ 2 : ℝ) ≠ 0 := by simpa using hs
  refine ext_fin3 ?_ ?_ ?_
  · rw [ParametricSurface.paramTangent_def, fderiv_single_coord_eq hd 1 0
      ((hasDerivAt_const (0 : ℝ) (2 * p 0)).fun_div hst hs0)
      (fun t ↦ by simp [invStereographic_def, add_comm])]
    dsimp only [Matrix.cons_val_zero, Pi.add_apply, Pi.pow_apply, id_eq]
    push_cast; field_simp [hs]; ring
  · rw [ParametricSurface.paramTangent_def, fderiv_single_coord_eq hd 1 1
      ((hvt.const_mul (2 : ℝ)).fun_div hst hs0)
      (fun t ↦ by simp [invStereographic_def, add_comm])]
    dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Pi.pow_apply, id_eq]
    push_cast; field_simp [hs]; ring
  · rw [ParametricSurface.paramTangent_def, fderiv_single_coord_eq hd 1 2
      ((((hasDerivAt_const (0 : ℝ) (p 0 ^ 2)).add hvt2).sub
        (hasDerivAt_const (0 : ℝ) (1 : ℝ))).fun_div hst hs0)
      (fun t ↦ by simp [invStereographic_def, add_comm])]
    dsimp only [Matrix.cons_val, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
    push_cast; field_simp [hs]; ring

/-- The first fundamental form of `invStereographic` is the round conformal metric
$\frac{4}{(1 + u^2 + v^2)^2} I_2$. -/
theorem firstFundamentalForm_invStereographic (p : ℝ²) :
    ParametricSurface.firstFundForm invStereographic p =
      (4 / (1 + p 0 ^ 2 + p 1 ^ 2) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hs : 1 + p 0 ^ 2 + p 1 ^ 2 ≠ 0 := (invStereographic_denom_pos p).ne'
  refine ext_mat2 ?_ ?_ ?_ ?_
  · simp only [ParametricSurface.firstFundForm_apply, real_inner_self_eq_norm_sq,
      EuclideanSpace.real_norm_sq_eq, partialU_invStereographic, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    field_simp [hs]; ring
  · simp only [ParametricSurface.firstFundForm_apply, PiLp.inner_apply, partialU_invStereographic,
      partialV_invStereographic, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial, Matrix.smul_apply,
      ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, smul_eq_mul, mul_zero]
    field_simp [hs]; ring
  · simp only [ParametricSurface.firstFundForm_apply, PiLp.inner_apply, partialU_invStereographic,
      partialV_invStereographic, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial, Matrix.smul_apply,
      ne_eq, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, smul_eq_mul, mul_zero]
    field_simp [hs]; ring
  · simp only [ParametricSurface.firstFundForm_apply, real_inner_self_eq_norm_sq,
      EuclideanSpace.real_norm_sq_eq, partialV_invStereographic, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    field_simp [hs]; ring

/-- Determinant of `ParametricSurface.firstFundForm invStereographic p`. -/
theorem firstFundamentalForm_invStereographic_det (p : ℝ²) :
    (ParametricSurface.firstFundForm invStereographic p).det =
      16 / (1 + p 0 ^ 2 + p 1 ^ 2) ^ 4 := by
  have hs : 1 + p 0 ^ 2 + p 1 ^ 2 ≠ 0 := (invStereographic_denom_pos p).ne'
  rw [firstFundamentalForm_invStereographic, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
  field_simp [hs]; ring
/-- Strictly positive metric determinant of `invStereographic` at every $p \in \mathbb{R}^2$. -/
theorem firstFundamentalForm_invStereographic_det_pos (p : ℝ²) :
    0 < (ParametricSurface.firstFundForm invStereographic p).det := by
  rw [firstFundamentalForm_invStereographic_det]
  have hs := invStereographic_denom_pos p; positivity
/-- Closed-form spherical area density $\frac{4}{(1 + u^2 + v^2)^2}$ of `invStereographic`. -/
theorem areaDensity_invStereographic (p : ℝ²) :
    ParametricSurface.areaElement invStereographic p = 4 / (1 + p 0 ^ 2 + p 1 ^ 2) ^ 2 := by
  have hs : 0 < 1 + p 0 ^ 2 + p 1 ^ 2 := invStereographic_denom_pos p
  rw [ParametricSurface.areaElement_def, firstFundamentalForm_invStereographic_det]
  have hsq : (16 : ℝ) / (1 + p 0 ^ 2 + p 1 ^ 2) ^ 4 = (4 / (1 + p 0 ^ 2 + p 1 ^ 2) ^ 2) ^ 2 := by
    field_simp [hs.ne']; ring
  rw [hsq, Real.sqrt_sq (by positivity)]
/-- `invStereographic` is a genuine curved `IsRegularParamSurface` on $B(0, 1)$. -/
theorem isRegularParamSurface_invStereographic :
    IsRegularParamSurface (Metric.ball 0 1) invStereographic :=
  ⟨Metric.isOpen_ball.measurableSet,
    (contDiff_invStereographic.differentiable (by simp)).differentiableOn,
    fun p _ ↦ firstFundamentalForm_invStereographic_det_pos p⟩
/-- `invStereographic` is a conformal surface map from the flat open unit disk to the southern
hemisphere of $\mathbb{S}^2$ with $\eta(u, v) = \frac{4}{(1 + u^2 + v^2)^2} > 0$. -/
theorem isConformalSurfaceMap_planarDiskChart_invStereographic :
    IsConformalSurfaceMap (Metric.ball 0 1) planarDiskChart invStereographic := by
  refine ⟨fun p ↦ 4 / (1 + p 0 ^ 2 + p 1 ^ 2) ^ 2, fun p _ ↦ ?_, fun p _ ↦ ?_⟩
  · have hs := invStereographic_denom_pos p; positivity
  · rw [firstFundamentalForm_invStereographic, firstFundamentalForm_planarDiskChart]
/-- Stereographic projection from the curved southern-hemisphere patch `invStereographic` back to
`planarDiskChart` is a conformal surface map with $\eta(u, v) = \frac{(1 + u^2 + v^2)^2}{4} > 0$. -/
theorem isConformalSurfaceMap_invStereographic_planarDiskChart :
    IsConformalSurfaceMap (Metric.ball 0 1) invStereographic planarDiskChart :=
  isConformalSurfaceMap_planarDiskChart_invStereographic.symm

private theorem unitBall_integrableOn_pair {r rTilde : ℝ² → ℝ³}
    (hr : ContDiff ℝ ∞ r) (hrTilde : ContDiff ℝ ∞ rTilde)
    (hdet : ∀ p : ℝ², 0 < (ParametricSurface.firstFundForm r p).det) :
    IntegrableOn (fun p ↦ tangentialGradNormSq r rTilde p * ParametricSurface.areaElement r p)
        (Metric.ball 0 1) ∧
      IntegrableOn (ParametricSurface.areaElement rTilde) (Metric.ball 0 1) := by
  have hcR : ContDiffOn ℝ 1 r univ := hr.contDiffOn.of_le (by simp)
  have hcT : ContDiffOn ℝ 1 rTilde univ := hrTilde.contDiffOn.of_le (by simp)
  exact ⟨integrableOn_dirichletIntegrand_of_subset_compact isOpen_univ (isCompact_closedBall 0 1)
      Metric.ball_subset_closedBall (subset_univ _) hcR hcT fun p _ ↦ hdet p,
    integrableOn_areaDensity_of_subset_compact isOpen_univ (isCompact_closedBall 0 1)
      Metric.ball_subset_closedBall (subset_univ _) hcT⟩

/-- Vanishing continuous conformal energy for `invStereographic` over `planarDiskChart` on
$B(0, 1)$. -/
theorem continuousConformalEnergy_planarDiskChart_invStereographic :
    continuousConformalEnergy (Metric.ball 0 1) planarDiskChart invStereographic = 0 := by
  obtain ⟨hIntD, hIntA⟩ := unitBall_integrableOn_pair contDiff_planarDiskChart
    contDiff_invStereographic fun p ↦ by simp
  exact (continuousConformalEnergy_eq_zero_iff Metric.isOpen_ball
    (contDiff_planarDiskChart.contDiffOn.of_le (by simp))
    (contDiff_invStereographic.contDiffOn.of_le (by simp)) (fun p _ ↦ by simp)
    (fun p _ ↦ firstFundamentalForm_invStereographic_det_pos p) hIntD hIntA).mpr
    isConformalSurfaceMap_planarDiskChart_invStereographic
/-- Vanishing continuous conformal energy for stereographic parameterization from the curved
southern-hemisphere patch `invStereographic` onto `planarDiskChart` on $B(0, 1)$. -/
theorem continuousConformalEnergy_invStereographic_planarDiskChart :
    continuousConformalEnergy (Metric.ball 0 1) invStereographic planarDiskChart = 0 := by
  obtain ⟨hIntD, hIntA⟩ := unitBall_integrableOn_pair contDiff_invStereographic
    contDiff_planarDiskChart firstFundamentalForm_invStereographic_det_pos
  exact (continuousConformalEnergy_eq_zero_iff Metric.isOpen_ball
    (contDiff_invStereographic.contDiffOn.of_le (by simp))
    (contDiff_planarDiskChart.contDiffOn.of_le (by simp))
    (fun p _ ↦ firstFundamentalForm_invStereographic_det_pos p) (fun p _ ↦ by simp)
    hIntD hIntA).mpr isConformalSurfaceMap_invStereographic_planarDiskChart

private theorem measure_unitBall_toReal_pos :
    0 < (volume (Metric.ball (0 : ℝ²) 1)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne

/-- Non-degeneracy of the spherical patch: `continuousImageArea (Metric.ball 0 1) invStereographic`
is strictly positive. -/
theorem continuousImageArea_invStereographic_pos :
    0 < continuousImageArea (Metric.ball 0 1) invStereographic := by
  have hIntA := (unitBall_integrableOn_pair contDiff_planarDiskChart contDiff_invStereographic
    fun p ↦ by simp).2
  have hInt1 : IntegrableOn (fun _ : ℝ² ↦ (1 : ℝ)) (Metric.ball 0 1) :=
    (continuousOn_const.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  have hle : ∀ p ∈ Metric.ball (0 : ℝ²) 1,
      (1 : ℝ) ≤ ParametricSurface.areaElement invStereographic p := by
    intro p hp
    have hlt : ‖p‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ (by simpa using hp) (norm_nonneg p) two_ne_zero
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hlt
    rw [areaDensity_invStereographic, one_le_div (sq_pos_of_pos (invStereographic_denom_pos p))]
    nlinarith [(invStereographic_denom_pos p).le]
  have hmono : ∫ _p in Metric.ball (0 : ℝ²) 1, (1 : ℝ) ≤
      continuousImageArea (Metric.ball 0 1) invStereographic := by
    rw [continuousImageArea_def]
    exact setIntegral_mono_on hInt1 hIntA Metric.isOpen_ball.measurableSet hle
  have hpos1 : 0 < ∫ _p in Metric.ball (0 : ℝ²) 1, (1 : ℝ) := by
    simpa [Measure.real_def] using measure_unitBall_toReal_pos
  exact lt_of_lt_of_le hpos1 hmono

/-- Regular anisotropic shear immersion $(u, v) \mapsto (2u + v, v, 0)$ serving as a non-conformal
benchmark witness with strictly positive conformal energy. -/
def anisotropicShear (p : ℝ²) : ℝ³ := toLp 2 ![2 * p 0 + p 1, p 1, 0]
theorem anisotropicShear_def (p : ℝ²) : anisotropicShear p = toLp 2 ![2 * p 0 + p 1, p 1, 0] := rfl
/-- Smoothness of `anisotropicShear`. -/
theorem contDiff_anisotropicShear : ContDiff ℝ ∞ anisotropicShear :=
  contDiff_toLp_fin3 ((contDiff_const.mul contDiff_coord0).add contDiff_coord1)
    contDiff_coord1 contDiff_const
@[simp, grind =] theorem partialU_anisotropicShear (p : ℝ²) :
    ParametricSurface.paramTangent anisotropicShear p 0 = toLp 2 ![2, 0, 0] := by
  have hd : DifferentiableAt ℝ anisotropicShear p :=
    (contDiff_anisotropicShear.differentiable (by simp)) p
  have h0 := (((hasDerivAt_id (0 : ℝ)).const_add (p 0)).const_mul (2 : ℝ)).add_const (p 1)
  refine ext_fin3 ?_ ?_ ?_
  · rw [ParametricSurface.paramTangent_def, fderiv_single_coord_eq hd 0 0 h0
      (fun t ↦ by simp [anisotropicShear_def, add_comm])]; simp
  · rw [ParametricSurface.paramTangent_def, fderiv_single_coord_eq hd 0 1
      (hasDerivAt_const (0 : ℝ) (p 1)) (fun t ↦ by simp [anisotropicShear_def])]; simp
  · rw [ParametricSurface.paramTangent_def, fderiv_single_coord_eq hd 0 2
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)) (fun t ↦ by simp [anisotropicShear_def])]; simp
@[simp, grind =] theorem partialV_anisotropicShear (p : ℝ²) :
    ParametricSurface.paramTangent anisotropicShear p 1 = toLp 2 ![1, 1, 0] := by
  have hd : DifferentiableAt ℝ anisotropicShear p :=
    (contDiff_anisotropicShear.differentiable (by simp)) p
  have h0 := ((hasDerivAt_id (0 : ℝ)).const_add (p 1)).const_add (2 * p 0)
  refine ext_fin3 ?_ ?_ ?_
  · rw [ParametricSurface.paramTangent_def, fderiv_single_coord_eq hd 1 0 h0
      (fun t ↦ by simp [anisotropicShear_def, add_comm])]; simp
  · rw [ParametricSurface.paramTangent_def, fderiv_single_coord_eq hd 1 1
      ((hasDerivAt_id (0 : ℝ)).const_add (p 1))
      (fun t ↦ by simp [anisotropicShear_def, add_comm])]; simp
  · rw [ParametricSurface.paramTangent_def, fderiv_single_coord_eq hd 1 2
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)) (fun t ↦ by simp [anisotropicShear_def])]; simp
@[simp, grind =] theorem firstFundamentalForm_anisotropicShear_det (p : ℝ²) :
    (ParametricSurface.firstFundForm anisotropicShear p).det = 4 := by
  rw [Matrix.det_fin_two]
  simp only [Fin.isValue, ParametricSurface.firstFundForm_apply, partialU_anisotropicShear,
    partialV_anisotropicShear, PiLp.inner_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial]; norm_num
@[simp, grind =] theorem areaDensity_anisotropicShear (p : ℝ²) :
    ParametricSurface.areaElement anisotropicShear p = 2 := by
  rw [ParametricSurface.areaElement_def, firstFundamentalForm_anisotropicShear_det]
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h4, Real.sqrt_sq (by positivity)]
/-- `anisotropicShear` is a regular immersion on $B(0, 1)$, yet is not conformal to
`planarDiskChart`. -/
theorem not_isConformalSurfaceMap_planarDiskChart_anisotropicShear :
    ¬ IsConformalSurfaceMap (Metric.ball 0 1) planarDiskChart anisotropicShear := by
  rintro ⟨η, _, hη_eq⟩
  have h01 := congr_fun (congr_fun (hη_eq 0 (Metric.mem_ball_self zero_lt_one)) 0) 1
  simp [ParametricSurface.firstFundForm_apply, PiLp.inner_apply, Fin.sum_univ_three] at h01
/-- Strictly positive continuous conformal energy ($E_C > 0$) of the non-conformal immersion
`anisotropicShear` on the open unit disk $B(0, 1)$. -/
theorem continuousConformalEnergy_planarDiskChart_anisotropicShear_pos :
    0 < continuousConformalEnergy (Metric.ball 0 1) planarDiskChart anisotropicShear := by
  have hgrad (p : ℝ²) : tangentialGradNormSq planarDiskChart anisotropicShear p = 6 := by
    have hI := firstFundamentalForm_planarDiskChart p
    rw [tangentialGradNormSq_of_firstFundForm_eq_one hI,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [partialU_anisotropicShear, partialV_anisotropicShear, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  obtain ⟨hIntD, hIntA⟩ := unitBall_integrableOn_pair contDiff_planarDiskChart
    contDiff_anisotropicShear fun p ↦ by simp
  rw [continuousConformalEnergy_eq_setIntegral hIntD hIntA]
  have hcongr : (fun p : ℝ² ↦ (1 / 2 : ℝ) *
      tangentialGradNormSq planarDiskChart anisotropicShear p *
      ParametricSurface.areaElement planarDiskChart p -
      ParametricSurface.areaElement anisotropicShear p) = fun _ ↦ (1 : ℝ) := by
    funext p; rw [hgrad p, areaDensity_planarDiskChart, areaDensity_anisotropicShear]; norm_num
  rw [hcongr]
  simpa [Measure.real_def] using measure_unitBall_toReal_pos

end BenchmarkWitnesses

end Papers.arxiv_2311_18474

end
