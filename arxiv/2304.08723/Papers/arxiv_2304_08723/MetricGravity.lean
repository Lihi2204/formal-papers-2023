module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Ebert, Christian Ferko, Zhengdi
   Sun, "Root-$T \overline{T}$ Deformed Boundary Conditions in Holography", arXiv:2304.08723
   (v1), https://arxiv.org/abs/2304.08723, DOI: https://doi.org/10.1103/PhysRevD.107.126022.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08723.BoundaryConditions
public import PaperLib.Geometry.Lorentzian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Metric Formalism for $\mathrm{AdS}_3$ Gravity with Root-$T\overline{T}$ Boundary Conditions

This module formalizes Section 4.1 (metric formalism, Ba\~nados geometries, root-$T\overline{T}$
deformed boundary metric, horizon area, energy spectrum, and superluminal propagation) and
Section 5 (Cardy entropy scaling) of Ebert, Ferko, and Sun (`arXiv:2304.08723v1`).

## Source correspondence
- `arxiv_v3.tex`: equations (1325)--(1575) and (2016)--(2023).
-/

public section

namespace Papers.arxiv_2304_08723

open Bundle Filter Matrix Real Set TopologicalSpace Topology
open scoped ContDiff Manifold

noncomputable section

/-! ### 1. Ba\~nados Metric, Lorentzian Signature `(2, 1)`, and Fefferman-Graham Expansion -/

/-- Open domain of a Ba\~nados geometry in $(\rho, u, v)$ coordinates:
$\{(\rho, u, v) \in \mathbb{R}^3 \mid \rho > 0 \text{ and } \rho^2 \mathcal{L}_0
\overline{\mathcal{L}}_0 < 1\}$. -/
def banadosDomain (L0 Lb0 : ℝ) : Opens (EuclideanSpace ℝ (Fin 3)) where
  carrier := {p | 0 < p 0 ∧ p 0 ^ 2 * L0 * Lb0 < 1}
  is_open' := by
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0 :=
      (EuclideanSpace.proj 0).continuous
    rw [Set.ofPred_and]
    exact (isOpen_lt continuous_const h0).inter
      (isOpen_lt (((h0.pow 2).mul continuous_const).mul continuous_const) continuous_const)

@[simp]
theorem mem_banadosDomain_iff (L0 Lb0 : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ banadosDomain L0 Lb0 ↔ 0 < p 0 ∧ p 0 ^ 2 * L0 * Lb0 < 1 := Iff.rfl

/-- Every Ba\~nados domain `banadosDomain L0 Lb0` is nonempty. -/
theorem banadosDomain_nonempty (L0 Lb0 : ℝ) : Nonempty (banadosDomain L0 Lb0) := by
  let r : ℝ := 1 / (|L0 * Lb0| + 2)
  have hr : 0 < r := by positivity
  have hr1 : r < 1 := (div_lt_one (by positivity)).mpr (by linarith [abs_nonneg (L0 * Lb0)])
  have hr2 : r * |L0 * Lb0| < 1 := by
    rw [show r * |L0 * Lb0| = |L0 * Lb0| / (|L0 * Lb0| + 2) by dsimp [r]; ring,
      div_lt_one (by positivity)]; linarith
  refine ⟨⟨WithLp.toLp 2 ![r, 0, 0], hr, ?_⟩⟩
  have hle := mul_le_mul_of_nonneg_left (le_abs_self (L0 * Lb0)) hr.le
  nlinarith [show (WithLp.toLp 2 ![r, 0, 0]) 0 = r from rfl]

/-- Ambient Ba\~nados bilinear form at $p = (\rho, u, v) \in \mathbb{R}^3$ (eq. (1374)):
$ds^2 = \frac{\ell^2}{4\rho^2} d\rho^2 + \mathcal{L}_0 du^2 + \overline{\mathcal{L}}_0 dv^2 +
\left(\frac{1}{\rho} + \rho \mathcal{L}_0 \overline{\mathcal{L}}_0\right) du\,dv$. -/
def banadosAmbientBilin (ell L0 Lb0 : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (ell ^ 2 / (4 * p 0 ^ 2)) • (EuclideanSpace.proj 0).smulRight (EuclideanSpace.proj 0) +
    L0 • (EuclideanSpace.proj 1).smulRight (EuclideanSpace.proj 1) +
    Lb0 • (EuclideanSpace.proj 2).smulRight (EuclideanSpace.proj 2) +
    ((1 / p 0 + p 0 * L0 * Lb0) / 2) •
      ((EuclideanSpace.proj 1).smulRight (EuclideanSpace.proj 2) +
        (EuclideanSpace.proj 2).smulRight (EuclideanSpace.proj 1))

theorem banadosAmbientBilin_def (ell L0 Lb0 : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    banadosAmbientBilin ell L0 Lb0 p =
      (ell ^ 2 / (4 * p 0 ^ 2)) • (EuclideanSpace.proj 0).smulRight (EuclideanSpace.proj 0) +
        L0 • (EuclideanSpace.proj 1).smulRight (EuclideanSpace.proj 1) +
        Lb0 • (EuclideanSpace.proj 2).smulRight (EuclideanSpace.proj 2) +
        ((1 / p 0 + p 0 * L0 * Lb0) / 2) •
          ((EuclideanSpace.proj 1).smulRight (EuclideanSpace.proj 2) +
            (EuclideanSpace.proj 2).smulRight (EuclideanSpace.proj 1)) := by rfl

@[simp]
theorem banadosAmbientBilin_apply (ell L0 Lb0 : ℝ) (p v w : EuclideanSpace ℝ (Fin 3)) :
    banadosAmbientBilin ell L0 Lb0 p v w =
      (ell ^ 2 / (4 * p 0 ^ 2)) * (v 0 * w 0) + L0 * (v 1 * w 1) + Lb0 * (v 2 * w 2) +
        ((1 / p 0 + p 0 * L0 * Lb0) / 2) * (v 1 * w 2 + v 2 * w 1) := by
  simp only [banadosAmbientBilin_def, add_apply, smul_apply, smul_eq_mul]; rfl

private theorem banadosAmbientBilin_isSymm (ell L0 Lb0 : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (banadosAmbientBilin ell L0 Lb0 p).toBilinForm.IsSymm :=
  ⟨fun _ _ ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, banadosAmbientBilin_apply]; ring⟩

private theorem banadosAmbientBilin_nondegenerate {ell L0 Lb0 : ℝ} (hell : ell ≠ 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ banadosDomain L0 Lb0) :
    (banadosAmbientBilin ell L0 Lb0 p).toBilinForm.Nondegenerate := by
  obtain ⟨hρ, hdom⟩ := hp
  have hsep : ∀ v : EuclideanSpace ℝ (Fin 3),
      (∀ w, banadosAmbientBilin ell L0 Lb0 p v w = 0) → v = 0 := fun v hv ↦ by
    have h0 := hv (WithLp.toLp 2 ![1, 0, 0]); have h1 := hv (WithLp.toLp 2 ![0, 1, 0])
    have h2 := hv (WithLp.toLp 2 ![0, 0, 1]); simp only [banadosAmbientBilin_apply] at h0 h1 h2
    have h0' : (ell ^ 2 / (4 * p 0 ^ 2)) * v 0 = 0 := by simpa using h0
    have hv0 : v 0 = 0 := (mul_eq_zero.mp h0').resolve_left (by positivity)
    let B : ℝ := (1 / p 0 + p 0 * L0 * Lb0) / 2
    have heq1 : L0 * v 1 + B * v 2 = 0 := by dsimp [B]; simpa using h1
    have heq2 : B * v 1 + Lb0 * v 2 = 0 := by dsimp [B]; simpa [add_comm] using h2
    have hdet_ne : L0 * Lb0 - B ^ 2 ≠ 0 := by
      rw [show L0 * Lb0 - B ^ 2 = -(1 - p 0 ^ 2 * L0 * Lb0) ^ 2 / (4 * p 0 ^ 2) by
        dsimp [B]; field_simp [hρ.ne']; ring]
      exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (by linarith))) (by positivity)
    have hv1 : v 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination Lb0 * heq1 - B * heq2)).resolve_left hdet_ne
    have hv2 : v 2 = 0 :=
      (mul_eq_zero.mp (by linear_combination L0 * heq2 - B * heq1)).resolve_left hdet_ne
    ext i; fin_cases i <;> simp [hv0, hv1, hv2]
  exact ⟨hsep, fun v hv ↦ hsep v fun w ↦ by
    rw [← ContinuousLinearMap.toBilinForm_apply, (banadosAmbientBilin_isSymm ell L0 Lb0 p).eq]
    exact hv w⟩

private theorem contDiffAt_banadosAmbientBilin (ell L0 Lb0 : ℝ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p 0 ≠ 0) :
    ContDiffAt ℝ ∞ (banadosAmbientBilin ell L0 Lb0) p := by
  have hproj : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff.contDiffAt
  have hc1 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) ↦ ell ^ 2 / (4 * q 0 ^ 2)) p :=
    contDiffAt_const.div (contDiffAt_const.mul (hproj.pow 2))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hp))
  have hc2 : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 3) ↦ (1 / q 0 + q 0 * L0 * Lb0) / 2) p :=
    ((contDiffAt_const.div hproj hp).add
      ((hproj.mul contDiffAt_const).mul contDiffAt_const)).div_const 2
  rw [funext (banadosAmbientBilin_def ell L0 Lb0)]
  exact (((hc1.smul contDiffAt_const).add contDiffAt_const).add contDiffAt_const).add
    (hc2.smul contDiffAt_const)

private theorem contMDiffAt_modelBilin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Π y : F, TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ)
    {f : F → F →L[ℝ] F →L[ℝ] ℝ} (hb : ∀ y, (b y : F →L[ℝ] F →L[ℝ] ℝ) = f y)
    {x₀ : F} (hf : ContDiffAt ℝ ∞ f x₀) :
    ContMDiffAt 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun y : F ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) y (b y)) x₀ := by
  refine (contMDiffAt_section_iff x₀).2 <| hf.contMDiffAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ContinuousLinearMap.ext fun v ↦
      ContinuousLinearMap.ext fun w ↦ ?_)
  change ((trivializationAt (F →L[ℝ] F →L[ℝ] ℝ)
    (fun z ↦ TangentSpace 𝓘(ℝ, F) z →L[ℝ] TangentSpace 𝓘(ℝ, F) z →L[ℝ] ℝ) x₀)
    ⟨y, b y⟩).2 v w = f y v w
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  have hsymm (u : F) : (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x₀).symm y u = u := by
    simpa [trivializationAt_model_space_apply] using
      (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x₀).symm_apply_apply_mk
        (by simp : y ∈ (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x₀).baseSet)
        (u : TangentSpace 𝓘(ℝ, F) y)
  rw [hsymm v, hsymm w, hb y]; rfl

private def banadosTangentBilin (ell L0 Lb0 : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y →L[ℝ] ℝ :=
  banadosAmbientBilin ell L0 Lb0 y

/-- The Ba\~nados spacetime metric on `banadosDomain L0 Lb0`, as a smooth symmetric
nondegenerate metric of Lorentzian signature `(2, 1)`. -/
def banadosMetric (ell L0 Lb0 : ℝ) (hell : ell ≠ 0) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := banadosDomain L0 Lb0) where
  toContMDiffSection :=
    { toFun := TauCeti.Manifold.restrictOpenTangentSpaceBilinear
        (banadosTangentBilin ell L0 Lb0) (banadosDomain L0 Lb0)
      contMDiff_toFun := fun x ↦ TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear
        (contMDiffAt_modelBilin (banadosTangentBilin ell L0 Lb0) (fun _ ↦ rfl)
          (contDiffAt_banadosAmbientBilin ell L0 Lb0 x.2.1.ne')) }
  symm x := ⟨fun v w ↦ by
    change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (banadosTangentBilin ell L0 Lb0)
        (banadosDomain L0 Lb0) x v w =
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear (banadosTangentBilin ell L0 Lb0)
        (banadosDomain L0 Lb0) x w v
    simp only [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
    exact (banadosAmbientBilin_isSymm ell L0 Lb0 x.1).eq _ _⟩
  nondegenerate x := by
    have hleft : ∀ v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x,
        (∀ w, TauCeti.Manifold.restrictOpenTangentSpaceBilinear
          (banadosTangentBilin ell L0 Lb0) (banadosDomain L0 Lb0) x v w = 0) →
        v = 0 := fun v hv ↦ by
      let v' : EuclideanSpace ℝ (Fin 3) := v
      exact (banadosAmbientBilin_nondegenerate hell x.2).1 v' fun w ↦ by
        let w' : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x := w
        have hvw := hv w'
        simp only [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
          TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hvw
        exact hvw
    refine ⟨hleft, fun v hv ↦ hleft v fun w ↦ ?_⟩
    have hvw := hv w
    change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (banadosTangentBilin ell L0 Lb0)
      (banadosDomain L0 Lb0) x w v = 0 at hvw
    simp only [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply] at hvw ⊢
    exact ((banadosAmbientBilin_isSymm ell L0 Lb0 x.1).eq _ _).trans hvw

/-- Evaluation of `banadosMetric` at a point of `banadosDomain L0 Lb0` (eq. (1374)). -/
@[simp]
theorem banadosMetric_apply (ell L0 Lb0 : ℝ) (hell : ell ≠ 0)
    (x : banadosDomain L0 Lb0) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    banadosMetric ell L0 Lb0 hell x v w =
      (ell ^ 2 / (4 * x.1 0 ^ 2)) * (WithLp.ofLp (v : EuclideanSpace ℝ (Fin 3)) 0 *
        WithLp.ofLp (w : EuclideanSpace ℝ (Fin 3)) 0) +
        L0 * (WithLp.ofLp (v : EuclideanSpace ℝ (Fin 3)) 1 *
          WithLp.ofLp (w : EuclideanSpace ℝ (Fin 3)) 1) +
        Lb0 * (WithLp.ofLp (v : EuclideanSpace ℝ (Fin 3)) 2 *
          WithLp.ofLp (w : EuclideanSpace ℝ (Fin 3)) 2) +
        ((1 / x.1 0 + x.1 0 * L0 * Lb0) / 2) *
          (WithLp.ofLp (v : EuclideanSpace ℝ (Fin 3)) 1 *
            WithLp.ofLp (w : EuclideanSpace ℝ (Fin 3)) 2 +
            WithLp.ofLp (v : EuclideanSpace ℝ (Fin 3)) 2 *
              WithLp.ofLp (w : EuclideanSpace ℝ (Fin 3)) 1) := by
  change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (banadosTangentBilin ell L0 Lb0)
    (banadosDomain L0 Lb0) x v w = _
  rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  exact banadosAmbientBilin_apply ell L0 Lb0 x.1 v w

/-- Coordinate matrix of the Ba\~nados bulk metric (eq. (1374)) at radial coordinate $\rho$. -/
def banadosBulkMatrix (ell L0 Lb0 ρ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ell ^ 2 / (4 * ρ ^ 2), 0, 0;
     0, L0, (1 / ρ + ρ * L0 * Lb0) / 2;
     0, (1 / ρ + ρ * L0 * Lb0) / 2, Lb0]

theorem banadosBulkMatrix_def (ell L0 Lb0 ρ : ℝ) : banadosBulkMatrix ell L0 Lb0 ρ =
    !![ell ^ 2 / (4 * ρ ^ 2), 0, 0;
       0, L0, (1 / ρ + ρ * L0 * Lb0) / 2;
       0, (1 / ρ + ρ * L0 * Lb0) / 2, Lb0] := by rfl

theorem banadosMetric_matrix_eq (ell L0 Lb0 : ℝ) (hell : ell ≠ 0)
    (x : banadosDomain L0 Lb0) (i j : Fin 3) :
    banadosMetric ell L0 Lb0 hell x
        ((TauCeti.Manifold.tangentSpaceOpenEquiv x).symm (EuclideanSpace.basisFun (Fin 3) ℝ i))
        ((TauCeti.Manifold.tangentSpaceOpenEquiv x).symm (EuclideanSpace.basisFun (Fin 3) ℝ j)) =
      banadosBulkMatrix ell L0 Lb0 (x.1 0) i j := by
  have hk (k : Fin 3) : WithLp.ofLp (((TauCeti.Manifold.tangentSpaceOpenEquiv
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x).symm (EuclideanSpace.basisFun (Fin 3) ℝ k :
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x.1) : EuclideanSpace ℝ (Fin 3))) =
      WithLp.ofLp (EuclideanSpace.basisFun (Fin 3) ℝ k) := congrArg WithLp.ofLp <|
    TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x _
  rw [banadosMetric_apply, banadosBulkMatrix_def, hk i, hk j]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single]

/-- Determinant of the Ba\~nados metric matrix:
$\det g = -\frac{\ell^2}{16\rho^4}(1 - \rho^2 \mathcal{L}_0 \overline{\mathcal{L}}_0)^2$. -/
theorem banadosBulkMatrix_det (ell L0 Lb0 ρ : ℝ) (hρ : ρ ≠ 0) :
    (banadosBulkMatrix ell L0 Lb0 ρ).det =
      -(ell ^ 2 / (16 * ρ ^ 4)) * (1 - ρ ^ 2 * L0 * Lb0) ^ 2 := by
  rw [banadosBulkMatrix_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hρ]; ring

theorem banadosMetric_det_neg (ell L0 Lb0 : ℝ) (hell : ell ≠ 0) (x : banadosDomain L0 Lb0) :
    (banadosBulkMatrix ell L0 Lb0 (x.1 0)).det < 0 := by
  have hρ := x.2.1; have hdom := x.2.2; rw [banadosBulkMatrix_det ell L0 Lb0 (x.1 0) hρ.ne']
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (sq_pos_of_pos (by linarith))

private theorem sig_sq :
    sigPos (QuadraticMap.sq (R := ℝ)) = 1 ∧ sigNeg (QuadraticMap.sq (R := ℝ)) = 0 := by
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  have h := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp
    fun r hr ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq
    (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr h.2)
  rw [h.1, Module.finrank_self] at hsum; exact ⟨by omega, h.1⟩

private def diag2 (p q : ℝ) : QuadraticForm ℝ (ℝ × ℝ) :=
  p • (QuadraticMap.sq (R := ℝ)).comp (LinearMap.fst ℝ ℝ ℝ) +
    q • (QuadraticMap.sq (R := ℝ)).comp (LinearMap.snd ℝ ℝ ℝ)

private theorem diag2_apply (p q : ℝ) (v : ℝ × ℝ) :
    diag2 p q v = p * v.1 ^ 2 + q * v.2 ^ 2 := by simp [diag2, QuadraticMap.sq_apply, sq]

private def linEquiv2 {a b c d : ℝ} (h : a * d - b * c ≠ 0) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun v := (a * v.1 + b * v.2, c * v.1 + d * v.2)
  invFun w := ((d * w.1 - b * w.2) / (a * d - b * c), (-c * w.1 + a * w.2) / (a * d - b * c))
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring
  left_inv _ := Prod.ext (by dsimp; rw [div_eq_iff h]; ring) (by dsimp; rw [div_eq_iff h]; ring)
  right_inv _ := Prod.ext
    (by dsimp; rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h]; ring)
    (by dsimp; rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h]; ring)

private theorem sig_diag2_pos_neg {p q : ℝ} (hp : 0 < p) (hq : q < 0) :
    sigPos (diag2 p q) = 1 ∧ sigNeg (diag2 p q) = 1 := by
  have hqn : 0 < -q := neg_pos.mpr hq
  let L := linEquiv2 (a := Real.sqrt p) (b := 0) (c := 0) (d := Real.sqrt (-q))
    (by rw [mul_zero, sub_zero]; positivity)
  let e : (diag2 p q).IsometryEquiv
      ((QuadraticMap.sq (R := ℝ)).prod (-(QuadraticMap.sq (R := ℝ)))) :=
    { toLinearEquiv := L
      map_app' := fun v ↦ by
        rw [QuadraticMap.prod_apply, neg_apply, QuadraticMap.sq_apply, QuadraticMap.sq_apply,
          diag2_apply]
        change (Real.sqrt p * v.1 + 0 * v.2) * (Real.sqrt p * v.1 + 0 * v.2) +
          -((0 * v.1 + Real.sqrt (-q) * v.2) * (0 * v.1 + Real.sqrt (-q) * v.2)) = _
        linear_combination v.1 ^ 2 * Real.sq_sqrt hp.le -
          v.2 ^ 2 * Real.sq_sqrt (neg_nonneg.mpr hq.le) }
  exact ⟨by rw [QuadraticMap.Equivalent.sigPos_eq ⟨e⟩, QuadraticForm.sigPos_prod, sigPos_neg,
      sig_sq.1, sig_sq.2],
    by rw [QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, QuadraticForm.sigNeg_prod, sigNeg_neg,
      sig_sq.1, sig_sq.2]⟩

private theorem sig_diag2 {p q : ℝ} (hpq : p * q < 0) :
    sigPos (diag2 p q) = 1 ∧ sigNeg (diag2 p q) = 1 := by
  rcases mul_neg_iff.mp hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact sig_diag2_pos_neg hp hq
  · let e : (diag2 p q).IsometryEquiv (diag2 q p) :=
      { toLinearEquiv := LinearEquiv.prodComm ℝ ℝ ℝ
        map_app' := fun v ↦ by
          change diag2 q p (v.2, v.1) = diag2 p q v; rw [diag2_apply, diag2_apply]; ring }
    simpa [QuadraticMap.Equivalent.sigPos_eq ⟨e⟩, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩] using
      sig_diag2_pos_neg hq hp

private theorem isometryEquiv_quadForm_2D (a b c d : ℝ) (hd : 0 < d)
    (hdisc : b ^ 2 - a * c = d ^ 2) :
    ∃ Q : QuadraticForm ℝ (ℝ × ℝ),
      (∀ v : ℝ × ℝ, Q v = a * v.1 ^ 2 + 2 * b * v.1 * v.2 + c * v.2 ^ 2) ∧
      sigPos Q = 1 ∧ sigNeg Q = 1 := by
  by_cases ha : a = 0
  · subst ha; have hb : b ≠ 0 := fun hb0 ↦ by rw [hb0] at hdisc; nlinarith
    let M := linEquiv2 (a := b) (b := (c + 1) / 2) (c := b) (d := (c - 1) / 2)
      (by rw [show b * ((c - 1) / 2) - (c + 1) / 2 * b = -b by ring]; exact neg_ne_zero.mpr hb)
    let e : ((diag2 1 (-1)).comp M.toLinearMap).IsometryEquiv (diag2 1 (-1)) :=
      { toLinearEquiv := M, map_app' := fun _ ↦ rfl }
    have hsig := sig_diag2_pos_neg one_pos (by norm_num : (-1 : ℝ) < 0)
    exact ⟨(diag2 1 (-1)).comp M.toLinearMap, fun v ↦ by
      change diag2 1 (-1) (M v) = _; rw [diag2_apply]; dsimp [M, linEquiv2]; ring,
      by rw [QuadraticMap.Equivalent.sigPos_eq ⟨e⟩, hsig.1],
      by rw [QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, hsig.2]⟩
  · let M := linEquiv2 (a := 1) (b := b / a) (c := 0) (d := 1) (by norm_num)
    let e : ((diag2 a (-(d ^ 2) / a)).comp M.toLinearMap).IsometryEquiv
        (diag2 a (-(d ^ 2) / a)) := { toLinearEquiv := M, map_app' := fun _ ↦ rfl }
    have hsig := sig_diag2 (p := a) (q := -(d ^ 2) / a)
      (by rw [mul_div_cancel₀ _ ha]; exact neg_lt_zero.mpr (sq_pos_of_pos hd))
    exact ⟨(diag2 a (-(d ^ 2) / a)).comp M.toLinearMap, fun v ↦ by
      change diag2 a (-(d ^ 2) / a) (M v) = _
      rw [diag2_apply]; dsimp [M, linEquiv2]; rw [← hdisc]; field_simp [ha]; ring,
      by rw [QuadraticMap.Equivalent.sigPos_eq ⟨e⟩, hsig.1],
      by rw [QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, hsig.2]⟩

/-- The Ba\~nados metric has Lorentzian signature `(2, 1)` everywhere on `banadosDomain L0 Lb0`. -/
theorem banadosMetric_isLorentzian (ell L0 Lb0 : ℝ) (hell : ell ≠ 0) :
    TauCeti.Manifold.IsLorentzianMetric 2 (banadosMetric ell L0 Lb0 hell) := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff]; intro x
  have hρ := x.2.1; have hdom := x.2.2
  let B : ℝ := (1 / x.1 0 + x.1 0 * L0 * Lb0) / 2
  let d : ℝ := (1 - x.1 0 ^ 2 * L0 * Lb0) / (2 * x.1 0)
  obtain ⟨Q2, hQ2, hpos2, hneg2⟩ := isometryEquiv_quadForm_2D L0 B Lb0 d (by positivity)
    (by dsimp [B, d]; field_simp [hρ.ne']; ring)
  let c0 : ℝ := |ell| / (2 * x.1 0); have hc0 : c0 ≠ 0 := by positivity
  let L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x ≃ₗ[ℝ] (ℝ × (ℝ × ℝ)) :=
    { toFun := fun u ↦ let u' : EuclideanSpace ℝ (Fin 3) := u; (c0 * u' 0, (u' 1, u' 2))
      invFun := fun w ↦ (WithLp.toLp 2 ![w.1 / c0, w.2.1, w.2.2] : EuclideanSpace ℝ (Fin 3))
      map_add' := fun u v ↦ by
        let u' : EuclideanSpace ℝ (Fin 3) := u; let v' : EuclideanSpace ℝ (Fin 3) := v
        exact Prod.ext (by change c0 * (u' + v') 0 = c0 * u' 0 + c0 * v' 0; simp; ring)
          (Prod.ext (by change (u' + v') 1 = u' 1 + v' 1; simp)
            (by change (u' + v') 2 = u' 2 + v' 2; simp))
      map_smul' := fun r v ↦ by
        let v' : EuclideanSpace ℝ (Fin 3) := v
        exact Prod.ext (by change c0 * (r • v') 0 = r * (c0 * v' 0); simp; ring)
          (Prod.ext (by change (r • v') 1 = r * v' 1; simp)
            (by change (r • v') 2 = r * v' 2; simp))
      left_inv := fun u ↦ by
        let u' : EuclideanSpace ℝ (Fin 3) := u
        change (WithLp.toLp 2 ![c0 * u' 0 / c0, u' 1, u' 2] : EuclideanSpace ℝ (Fin 3)) = u'
        ext i; fin_cases i <;> simp [hc0]
      right_inv := fun _ ↦ Prod.ext (by dsimp; exact mul_div_cancel₀ _ hc0) rfl }
  let e : ((banadosMetric ell L0 Lb0 hell x).toBilinForm.toQuadraticMap).IsometryEquiv
      ((QuadraticMap.sq (R := ℝ)).prod Q2) :=
    { toLinearEquiv := L
      map_app' := fun v ↦ by
        rw [QuadraticMap.prod_apply, LinearMap.BilinMap.toQuadraticMap_apply,
          ContinuousLinearMap.toBilinForm_apply, banadosMetric_apply, hQ2, QuadraticMap.sq_apply]
        dsimp [L, B]; let v' : EuclideanSpace ℝ (Fin 3) := v
        have hc0sq : c0 * c0 = ell ^ 2 / (4 * x.1 0 ^ 2) := by
          dsimp [c0]; rw [div_mul_div_comm, ← sq, sq_abs]; ring
        linear_combination (v' 0 * v' 0) * hc0sq }
  exact Prod.ext (by rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst,
      QuadraticMap.Equivalent.sigPos_eq ⟨e⟩, QuadraticForm.sigPos_prod, sig_sq.1, hpos2])
    (by rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd,
      QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, QuadraticForm.sigNeg_prod, sig_sq.2, hneg2])

private theorem mat2_eq {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ} (h00 : a₁ = a₂) (h01 : b₁ = b₂)
    (h10 : c₁ = c₂) (h11 : d₁ = d₂) : !![a₁, b₁; c₁, d₁] = !![a₂, b₂; c₂, d₂] := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private theorem mat2_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) : !![a₁, b₁; c₁, d₁] * !![a₂, b₂; c₂, d₂] =
    !![a₁ * a₂ + b₁ * c₂, a₁ * b₂ + b₁ * d₂; c₁ * a₂ + d₁ * c₂, c₁ * b₂ + d₁ * d₂] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem mat2_transpose (a b c d : ℝ) : (!![a, b; c, d])ᵀ = !![a, c; b, d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem mat2_smul (r a b c d : ℝ) : r • !![a, b; c, d] =
    !![r * a, r * b; r * c, r * d] := by ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem mat2_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) : !![a₁, b₁; c₁, d₁] + !![a₂, b₂; c₂, d₂] =
    !![a₁ + a₂, b₁ + b₂; c₁ + c₂, d₁ + d₂] := by ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem mat2_one :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Boundary metric $g^{(0)}_{\alpha\beta} dx^\alpha dx^\beta = du\,dv$ in lightcone
coordinates (eq. (1364)). -/
def banadosG0 : Matrix (Fin 2) (Fin 2) ℝ := !![0, (1 / 2 : ℝ); (1 / 2 : ℝ), 0]

theorem banadosG0_def : banadosG0 = !![0, (1 / 2 : ℝ); (1 / 2 : ℝ), 0] := by rfl

/-- Inverse boundary metric $g^{(0)\alpha\beta} = \begin{pmatrix} 0 & 2 \\ 2 & 0 \end{pmatrix}$.
-/
theorem banadosG0_inv : banadosG0⁻¹ = !![0, (2 : ℝ); (2 : ℝ), 0] := by
  apply Matrix.inv_eq_right_inv; rw [banadosG0_def, mat2_mul, mat2_one]
  exact mat2_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem banadosG0_det : banadosG0.det = -(1 / 4 : ℝ) := by
  rw [banadosG0_def, Matrix.det_fin_two]; norm_num

theorem banadosG0_isLorentzian : IsLorentzianMatrix2 banadosG0 :=
  (isLorentzianMatrix2_def _).mpr
    ⟨by rw [banadosG0_def, Matrix.IsSymm, mat2_transpose], by rw [banadosG0_det]; norm_num⟩

/-- Second-order Fefferman-Graham coefficient $g^{(2)}_{\alpha\beta} dx^\alpha dx^\beta =
\mathcal{L} du^2 + \overline{\mathcal{L}} dv^2$ (eq. (1365)). -/
def banadosG2 (L Lb : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![L, 0; 0, Lb]

theorem banadosG2_def (L Lb : ℝ) : banadosG2 L Lb = !![L, 0; 0, Lb] := by rfl

/-- Fourth-order Fefferman-Graham coefficient $g^{(4)}_{\alpha\beta} dx^\alpha dx^\beta =
\mathcal{L}\overline{\mathcal{L}}\,du\,dv$ (eq. (1366)). -/
def banadosG4 (L Lb : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, (L * Lb) / 2; (L * Lb) / 2, 0]

theorem banadosG4_def (L Lb : ℝ) : banadosG4 L Lb = !![0, (L * Lb) / 2; (L * Lb) / 2, 0] := by rfl

theorem banadosG4_eq_smul (L Lb : ℝ) : banadosG4 L Lb = (L * Lb) • banadosG0 := by
  rw [banadosG4_def, banadosG0_def, mat2_smul]
  exact mat2_eq (by ring) (by ring) (by ring) (by ring)

/-- Fefferman-Graham termination relation (eq. (1332)):
$g^{(4)}_{\alpha\beta} = \frac{1}{4} g^{(2)}_{\alpha\gamma} g^{(0)\gamma\delta}
g^{(2)}_{\delta\beta}$. -/
theorem banadosG4_eq_fg_termination (L Lb : ℝ) :
    banadosG4 L Lb = (1 / 4 : ℝ) • (banadosG2 L Lb * banadosG0⁻¹ * banadosG2 L Lb) := by
  rw [banadosG0_inv, banadosG4_def, banadosG2_def, mat2_mul, mat2_mul, mat2_smul]
  exact mat2_eq (by ring) (by ring) (by ring) (by ring)

/-- Two-dimensional boundary slice metric in the Fefferman-Graham expansion (eq. (1325)):
$g(\rho) = \rho^{-1} g^{(0)} + g^{(2)} + \rho g^{(4)}$. -/
def banadosFGSlice (L Lb ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / ρ) • banadosG0 + banadosG2 L Lb + ρ • banadosG4 L Lb

theorem banadosFGSlice_def (L Lb ρ : ℝ) :
    banadosFGSlice L Lb ρ = (1 / ρ) • banadosG0 + banadosG2 L Lb + ρ • banadosG4 L Lb := by rfl

/-! ### 2. Root-$T\overline{T}$ Deformed Ba\~nados Metric, Horizon Area, and Spectrum -/

private theorem cosh_eq_half (mu : ℝ) : Real.cosh mu = Real.cosh (mu / 2) ^ 2 +
    Real.sinh (mu / 2) ^ 2 := by simpa [two_mul] using Real.cosh_two_mul (mu / 2)

private theorem sinh_eq_half (mu : ℝ) : Real.sinh mu = 2 * Real.sinh (mu / 2) *
    Real.cosh (mu / 2) := by simpa [two_mul] using Real.sinh_two_mul (mu / 2)

private theorem exp_neg_half_mul_half (mu : ℝ) : Real.exp (-mu / 2) * Real.exp (mu / 2) = 1 := by
  rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]

private theorem branch_nonneg_of_nonneg_mu {a b mu : ℝ} (hmu : 0 ≤ mu) :
    0 ≤ Real.sqrt a * Real.cosh (mu / 2) + Real.sqrt b * Real.sinh (mu / 2) :=
  add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.cosh_pos _).le)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sinh_nonneg_iff.mpr (div_nonneg hmu (by norm_num))))

/-- Seed boundary stress tensor $T^{(0)}_{\alpha\beta} = \frac{1}{2} g^{(2)}_{\alpha\beta}$
in units $4\pi G \ell = 1$ (eq. (1395)). -/
def banadosSeedStress (L Lb : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • banadosG2 L Lb

theorem banadosSeedStress_def (L Lb : ℝ) :
    banadosSeedStress L Lb = (1 / 2 : ℝ) • banadosG2 L Lb := by rfl

theorem banadosSeedStress_isSymm (L Lb : ℝ) : (banadosSeedStress L Lb).IsSymm := by
  rw [banadosSeedStress_def, banadosG2_def, mat2_smul, Matrix.IsSymm, mat2_transpose]

theorem banadosSeedStress_trace (L Lb : ℝ) :
    stressTrace banadosG0 (banadosSeedStress L Lb) = 0 := by
  rw [stressTrace_def, banadosG0_inv, banadosSeedStress_def, banadosG2_def, mat2_smul, mat2_mul]
  simp [Matrix.trace]

theorem banadosSeedStress_traceless (L Lb : ℝ) :
    tracelessPart banadosG0 (banadosSeedStress L Lb) = banadosSeedStress L Lb := by
  rw [tracelessPart_def, banadosSeedStress_trace, mul_zero, zero_smul, sub_zero]

theorem banadosSeedStress_rootTTOpSq (L Lb : ℝ) :
    rootTTOpSq banadosG0 (banadosSeedStress L Lb) = L * Lb := by
  rw [rootTTOpSq_def, banadosSeedStress_trace, sq, mul_zero, mul_zero, sub_zero, stressSqTrace_def,
    banadosG0_inv, banadosSeedStress_def, banadosG2_def, mat2_smul, mat2_mul, mat2_mul]
  simp [Matrix.trace]; ring

theorem banadosSeedStress_rootTTOperator (L Lb : ℝ) :
    rootTTOperator banadosG0 (banadosSeedStress L Lb) = Real.sqrt (L * Lb) := by
  rw [rootTTOperator_def, banadosSeedStress_rootTTOpSq]

theorem banadosRootTTDeformedMetric_eq {L Lb : ℝ} (hL : 0 < L) (hLb : 0 < Lb) (mu : ℝ) :
    rootTTDeformedMetric banadosG0 (banadosSeedStress L Lb) mu =
      (1 / 2 : ℝ) • !![Real.sqrt (L / Lb) * Real.sinh mu, Real.cosh mu;
                         Real.cosh mu, Real.sqrt (Lb / L) * Real.sinh mu] := by
  rw [rootTTDeformedMetric_def, banadosSeedStress_rootTTOperator, banadosSeedStress_traceless,
    banadosG0_def, banadosSeedStress_def, banadosG2_def, mat2_smul, mat2_smul, mat2_smul,
    mat2_smul, mat2_add, Real.sqrt_mul hL.le Lb, Real.sqrt_div hL.le Lb, Real.sqrt_div hLb.le L]
  have hsL := (Real.sqrt_pos.mpr hL).ne'; have hsLb := (Real.sqrt_pos.mpr hLb).ne'
  refine mat2_eq ?_ (by ring) (by ring) ?_ <;>
    · field_simp [hsL, hsLb]; simp only [Real.sq_sqrt hL.le, Real.sq_sqrt hLb.le]; ring

/-- Explicit matrix formula for $\widetilde{T}^{(\mu)} = T^{(\mu)}$ (eq. (1388)--(1391)). -/
theorem banadosRootTTDeformedTraceless_eq (L Lb mu : ℝ) :
    rootTTDeformedTraceless banadosG0 (banadosSeedStress L Lb) mu =
      (1 / 2 : ℝ) • !![L * Real.cosh mu, Real.sqrt (L * Lb) * Real.sinh mu;
                         Real.sqrt (L * Lb) * Real.sinh mu, Lb * Real.cosh mu] := by
  rw [rootTTDeformedTraceless_def, banadosSeedStress_rootTTOperator, banadosSeedStress_traceless,
    banadosG0_def, banadosSeedStress_def, banadosG2_def, mat2_smul, mat2_smul, mat2_smul,
    mat2_add, mat2_smul]
  exact mat2_eq (by ring) (by ring) (by ring) (by ring)

theorem banadosRootTTDeformedStress_eq (L Lb mu : ℝ) :
    rootTTDeformedStress banadosG0 (banadosSeedStress L Lb) mu =
      rootTTDeformedTraceless banadosG0 (banadosSeedStress L Lb) mu := by
  rw [rootTTDeformedStress_def, banadosSeedStress_trace, mul_zero, zero_smul, add_zero]

/-- Field-dependent coordinate Jacobian $\partial(U, V) / \partial(u, v)$ (eq. (1413)). -/
def rootTTJacobian (L Lb mu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh (mu / 2), Real.sqrt (Lb / L) * Real.sinh (mu / 2);
     Real.sqrt (L / Lb) * Real.sinh (mu / 2), Real.cosh (mu / 2)]

theorem rootTTJacobian_def (L Lb mu : ℝ) : rootTTJacobian L Lb mu = !![Real.cosh (mu / 2),
    Real.sqrt (Lb / L) * Real.sinh (mu / 2);
    Real.sqrt (L / Lb) * Real.sinh (mu / 2), Real.cosh (mu / 2)] := by rfl

private theorem sqrt_div_mul_sqrt_div_rev {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (b / a) * Real.sqrt (a / b) = 1 := by
  rw [← Real.sqrt_mul (div_nonneg hb.le ha.le),
    show (b / a) * (a / b) = 1 by field_simp [ha.ne', hb.ne'], Real.sqrt_one]

theorem rootTTJacobian_det {L Lb : ℝ} (hL : 0 < L) (hLb : 0 < Lb) (mu : ℝ) :
    (rootTTJacobian L Lb mu).det = 1 := by
  rw [rootTTJacobian_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination Real.cosh_sq_sub_sinh_sq (mu / 2) -
    Real.sinh (mu / 2) ^ 2 * sqrt_div_mul_sqrt_div_rev hL hLb

/-- Inverse Jacobian $\partial(u, v) / \partial(U, V)$ (eq. (1426)--(1432)). -/
theorem rootTTJacobian_inv {L Lb : ℝ} (hL : 0 < L) (hLb : 0 < Lb) (mu : ℝ) :
    (rootTTJacobian L Lb mu)⁻¹ = rootTTJacobian L Lb (-mu) := by
  apply Matrix.inv_eq_right_inv; rw [rootTTJacobian_def, rootTTJacobian_def, mat2_mul, mat2_one]
  simp only [neg_div, Real.cosh_neg, Real.sinh_neg]
  refine mat2_eq ?_ (by ring) (by ring) ?_ <;>
    linear_combination Real.cosh_sq_sub_sinh_sq (mu / 2) -
      Real.sinh (mu / 2) ^ 2 * sqrt_div_mul_sqrt_div_rev hL hLb

/-- Pullback identity $J^\top g^{(0)} J = \gamma^{(\mu)}$ (eq. (1405)). -/
theorem banadosRootTT_pullback {L Lb : ℝ} (hL : 0 < L) (hLb : 0 < Lb) (mu : ℝ) :
    (rootTTJacobian L Lb mu)ᵀ * banadosG0 * rootTTJacobian L Lb mu =
      rootTTDeformedMetric banadosG0 (banadosSeedStress L Lb) mu := by
  rw [banadosRootTTDeformedMetric_eq hL hLb mu, rootTTJacobian_def, banadosG0_def,
    mat2_transpose, mat2_mul, mat2_mul, mat2_smul, cosh_eq_half mu, sinh_eq_half mu]
  refine mat2_eq (by ring) ?_ ?_ (by ring) <;>
    linear_combination (1 / 2 : ℝ) * Real.sinh (mu / 2) ^ 2 * sqrt_div_mul_sqrt_div_rev hL hLb

/-- Pushforward identity $(J^{-1})^\top \gamma^{(\mu)} J^{-1} = g^{(0)}$ (eq. (1405)). -/
theorem banadosRootTT_pushforward {L Lb : ℝ} (hL : 0 < L) (hLb : 0 < Lb) (mu : ℝ) :
    ((rootTTJacobian L Lb mu)⁻¹)ᵀ * rootTTDeformedMetric banadosG0 (banadosSeedStress L Lb) mu *
        (rootTTJacobian L Lb mu)⁻¹ = banadosG0 := by
  have h1 := Matrix.mul_nonsing_inv _ (by rw [rootTTJacobian_det hL hLb mu]; simp)
  rw [← banadosRootTT_pullback hL hLb mu, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one,
    ← Matrix.mul_assoc, ← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mul]

/-- Fefferman-Graham coefficient $g^{(0)}$ in $(U, V)$ coordinates (eq. (1441)--(1442)). -/
theorem banadosG0_in_UV {Lmu Lbmu : ℝ} (hL : 0 < Lmu) (hLb : 0 < Lbmu) (mu : ℝ) :
    ((rootTTJacobian Lmu Lbmu mu)⁻¹)ᵀ * banadosG0 * (rootTTJacobian Lmu Lbmu mu)⁻¹ =
      !![-(1 / 2 : ℝ) * Real.sqrt (Lmu / Lbmu) * Real.sinh mu, (1 / 2 : ℝ) * Real.cosh mu;
         (1 / 2 : ℝ) * Real.cosh mu, -(1 / 2 : ℝ) * Real.sqrt (Lbmu / Lmu) * Real.sinh mu] := by
  rw [rootTTJacobian_inv hL hLb mu, banadosRootTT_pullback hL hLb (-mu),
    banadosRootTTDeformedMetric_eq hL hLb (-mu), mat2_smul, Real.sinh_neg, Real.cosh_neg]
  exact mat2_eq (by ring) (by ring) (by ring) (by ring)

/-- Fefferman-Graham coefficient $g^{(2)}$ in $(U, V)$ coordinates (eq. (1444)). -/
theorem banadosG2_in_UV {Lmu Lbmu : ℝ} (hL : 0 < Lmu) (hLb : 0 < Lbmu) (mu : ℝ) :
    ((rootTTJacobian Lmu Lbmu mu)⁻¹)ᵀ * banadosG2 Lmu Lbmu * (rootTTJacobian Lmu Lbmu mu)⁻¹ =
      !![Lmu * Real.cosh mu, -Real.sqrt (Lmu * Lbmu) * Real.sinh mu;
         -Real.sqrt (Lmu * Lbmu) * Real.sinh mu, Lbmu * Real.cosh mu] := by
  rw [rootTTJacobian_inv hL hLb mu, rootTTJacobian_def, banadosG2_def, mat2_transpose, mat2_mul,
    mat2_mul, cosh_eq_half mu, sinh_eq_half mu]
  have hsL := (Real.sqrt_pos.mpr hL).ne'; have hsLb := (Real.sqrt_pos.mpr hLb).ne'
  simp only [neg_div, Real.cosh_neg, Real.sinh_neg, Real.sqrt_mul hL.le Lbmu,
    Real.sqrt_div hL.le Lbmu, Real.sqrt_div hLb.le Lmu]
  refine mat2_eq ?_ ?_ ?_ ?_ <;>
    (field_simp [hsL, hsLb]; ring_nf; rw [Real.sq_sqrt hL.le, Real.sq_sqrt hLb.le]; ring)

/-- Fefferman-Graham coefficient $g^{(4)}$ in $(U, V)$ coordinates (eq. (1446)). -/
theorem banadosG4_in_UV {Lmu Lbmu : ℝ} (mu : ℝ) :
    ((rootTTJacobian Lmu Lbmu mu)⁻¹)ᵀ * banadosG4 Lmu Lbmu * (rootTTJacobian Lmu Lbmu mu)⁻¹ =
      (Lmu * Lbmu) •
        (((rootTTJacobian Lmu Lbmu mu)⁻¹)ᵀ * banadosG0 * (rootTTJacobian Lmu Lbmu mu)⁻¹) := by
  rw [banadosG4_eq_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- Linear transformation from $(dT, d\phi)$ to $(dU, dV) = (d\phi + dT, d\phi - dT)$. -/
def tPhiToUVMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, 1]

theorem tPhiToUVMatrix_def : tPhiToUVMatrix = !![1, 1; -1, 1] := by rfl

/-- Two-dimensional Fefferman-Graham slice in $(U, V)$ coordinates. -/
def rootTTDeformedSliceUV (Lmu Lbmu mu ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((rootTTJacobian Lmu Lbmu mu)⁻¹)ᵀ * banadosFGSlice Lmu Lbmu ρ * (rootTTJacobian Lmu Lbmu mu)⁻¹

theorem rootTTDeformedSliceUV_def (Lmu Lbmu mu ρ : ℝ) : rootTTDeformedSliceUV Lmu Lbmu mu ρ =
    ((rootTTJacobian Lmu Lbmu mu)⁻¹)ᵀ * banadosFGSlice Lmu Lbmu ρ *
      (rootTTJacobian Lmu Lbmu mu)⁻¹ := by rfl

/-- Deformed boundary slice at the event horizon $\rho_h = (\mathcal{L}_\mu
\overline{\mathcal{L}}_\mu)^{-1/2}$ in $(T, \phi)$ coordinates (eq. (1466)). -/
theorem rootTT_horizon_metric_TPhi {Lmu Lbmu : ℝ} (hL : 0 < Lmu) (hLb : 0 < Lbmu) (mu : ℝ) :
    tPhiToUVMatrixᵀ * rootTTDeformedSliceUV Lmu Lbmu mu (Real.sqrt (Lmu * Lbmu))⁻¹ *
        tPhiToUVMatrix = Real.exp (-mu) • !![(Real.sqrt Lmu - Real.sqrt Lbmu) ^ 2, Lmu - Lbmu;
          Lmu - Lbmu, (Real.sqrt Lmu + Real.sqrt Lbmu) ^ 2] := by
  let ρh : ℝ := (Real.sqrt (Lmu * Lbmu))⁻¹
  have hs := (Real.sqrt_pos.mpr (mul_pos hL hLb)).ne'
  have hsL := (Real.sqrt_pos.mpr hL).ne'; have hsLb := (Real.sqrt_pos.mpr hLb).ne'
  have hslice : banadosFGSlice Lmu Lbmu ρh =
      (2 * Real.sqrt (Lmu * Lbmu)) • banadosG0 + banadosG2 Lmu Lbmu := by
    rw [banadosFGSlice_def, banadosG4_eq_smul, smul_smul, add_right_comm, ← add_smul,
      show 1 / ρh + ρh * (Lmu * Lbmu) = 2 * Real.sqrt (Lmu * Lbmu) by
        dsimp [ρh]; field_simp [hs]; rw [Real.sq_sqrt (mul_pos hL hLb).le]; ring]
  have huv : rootTTDeformedSliceUV Lmu Lbmu mu ρh =
      Real.exp (-mu) • !![Lmu, Real.sqrt (Lmu * Lbmu); Real.sqrt (Lmu * Lbmu), Lbmu] := by
    rw [rootTTDeformedSliceUV_def, hslice, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, banadosG0_in_UV hL hLb mu, banadosG2_in_UV hL hLb mu, mat2_smul, mat2_add,
      mat2_smul, Real.sqrt_mul hL.le Lbmu, Real.sqrt_div hL.le Lbmu, Real.sqrt_div hLb.le Lmu,
      ← Real.cosh_sub_sinh mu]
    refine mat2_eq ?_ (by ring) (by ring) ?_ <;>
      (field_simp [hsL, hsLb]; simp only [Real.sq_sqrt hL.le, Real.sq_sqrt hLb.le]; ring)
  rw [huv, Matrix.mul_smul, Matrix.smul_mul, tPhiToUVMatrix_def, mat2_transpose, mat2_mul, mat2_mul,
    Real.sqrt_mul hL.le Lbmu]
  congr 1; refine mat2_eq ?_ (by ring) (by ring) ?_ <;>
    (ring_nf; simp only [Real.sq_sqrt hL.le, Real.sq_sqrt hLb.le]; ring)

/-- Undeformed black hole horizon area $A^{(0)} = \int_0^R d\phi \sqrt{g_{\phi\phi}}$
(eq. (1472)). -/
def undeformedHorizonArea (L0 Lb0 R : ℝ) : ℝ :=
  ∫ _ in (0 : ℝ)..R, Real.sqrt ((Real.sqrt L0 + Real.sqrt Lb0) ^ 2)

/-- Root-$T\overline{T}$ deformed black hole horizon area $A^{(\mu)}$ (eq. (1472)). -/
def deformedHorizonArea (Lmu Lbmu mu R : ℝ) : ℝ :=
  ∫ _ in (0 : ℝ)..R, Real.sqrt (Real.exp (-mu) * (Real.sqrt Lmu + Real.sqrt Lbmu) ^ 2)

theorem undeformedHorizonArea_eq (L0 Lb0 R : ℝ) :
    undeformedHorizonArea L0 Lb0 R = R * (Real.sqrt L0 + Real.sqrt Lb0) := by
  rw [undeformedHorizonArea, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg L0) (Real.sqrt_nonneg Lb0)), mul_comm]

theorem deformedHorizonArea_eq (Lmu Lbmu mu R : ℝ) : deformedHorizonArea Lmu Lbmu mu R =
    R * Real.exp (-mu / 2) * (Real.sqrt Lmu + Real.sqrt Lbmu) := by
  have hs := add_nonneg (Real.sqrt_nonneg Lmu) (Real.sqrt_nonneg Lbmu)
  rw [deformedHorizonArea, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    show Real.exp (-mu) = Real.exp (-mu / 2) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring,
    ← mul_pow, Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le hs), mul_assoc]

/-- Root-$T\overline{T}$ deformed stress tensor in $(U, V)$ coordinates (eq. (1479)). -/
theorem rootTTStressUV {Lmu Lbmu : ℝ} (hL : 0 < Lmu) (hLb : 0 < Lbmu) (mu : ℝ) :
    ((rootTTJacobian Lmu Lbmu mu)⁻¹)ᵀ *
        rootTTDeformedStress banadosG0 (banadosSeedStress Lmu Lbmu) mu *
        (rootTTJacobian Lmu Lbmu mu)⁻¹ = !![(1 / 2 : ℝ) * Lmu, 0; 0, (1 / 2 : ℝ) * Lbmu] := by
  rw [banadosRootTTDeformedStress_eq, banadosRootTTDeformedTraceless_eq,
    rootTTJacobian_inv hL hLb mu, rootTTJacobian_def, mat2_smul, mat2_transpose, mat2_mul, mat2_mul,
    cosh_eq_half mu, sinh_eq_half mu]
  have hc2 : Real.cosh (mu / 2) ^ 2 = Real.sinh (mu / 2) ^ 2 + 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (mu / 2)]
  have hsL := (Real.sqrt_pos.mpr hL).ne'; have hsLb := (Real.sqrt_pos.mpr hLb).ne'
  simp only [neg_div, Real.cosh_neg, Real.sinh_neg, Real.sqrt_mul hL.le Lbmu,
    Real.sqrt_div hL.le Lbmu, Real.sqrt_div hLb.le Lmu]
  refine mat2_eq ?_ ?_ ?_ ?_ <;>
    (field_simp [hsL, hsLb]; simp only [Real.sq_sqrt hL.le, Real.sq_sqrt hLb.le, hc2]; ring)

/-- Root-$T\overline{T}$ deformed stress tensor in $(T, \phi)$ coordinates (eq. (1480)). -/
theorem rootTTStressTPhi {Lmu Lbmu : ℝ} (hL : 0 < Lmu) (hLb : 0 < Lbmu) (mu : ℝ) :
    tPhiToUVMatrixᵀ * (((rootTTJacobian Lmu Lbmu mu)⁻¹)ᵀ *
        rootTTDeformedStress banadosG0 (banadosSeedStress Lmu Lbmu) mu *
        (rootTTJacobian Lmu Lbmu mu)⁻¹) * tPhiToUVMatrix =
      !![(1 / 2 : ℝ) * (Lmu + Lbmu), (1 / 2 : ℝ) * (Lmu - Lbmu);
         (1 / 2 : ℝ) * (Lmu - Lbmu), (1 / 2 : ℝ) * (Lmu + Lbmu)] := by
  rw [rootTTStressUV hL hLb mu, tPhiToUVMatrix_def, mat2_transpose, mat2_mul, mat2_mul]
  exact mat2_eq (by ring) (by ring) (by ring) (by ring)

/-- Deformed energy $E_\mu = \int_0^R d\phi \, T^{(\mu)}_{TT}$ (eq. (1487)). -/
def rootTTDeformedEnergy (G ell Lmu Lbmu R : ℝ) : ℝ :=
  ∫ _ in (0 : ℝ)..R, (1 / (4 * Real.pi * G * ell)) * ((1 / 2 : ℝ) * (Lmu + Lbmu))

/-- Deformed angular momentum $J_\mu = \int_0^R d\phi \, T^{(\mu)}_{T\phi}$ (eq. (1487)). -/
def rootTTDeformedAngularMomentum (G ell Lmu Lbmu R : ℝ) : ℝ :=
  ∫ _ in (0 : ℝ)..R, (1 / (4 * Real.pi * G * ell)) * ((1 / 2 : ℝ) * (Lmu - Lbmu))

theorem rootTTDeformedEnergy_eq (G ell Lmu Lbmu R : ℝ) :
    rootTTDeformedEnergy G ell Lmu Lbmu R = R / (8 * Real.pi * G * ell) * (Lmu + Lbmu) := by
  simp only [rootTTDeformedEnergy, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

theorem rootTTDeformedAngularMomentum_eq (G ell Lmu Lbmu R : ℝ) : rootTTDeformedAngularMomentum
    G ell Lmu Lbmu R = R / (8 * Real.pi * G * ell) * (Lmu - Lbmu) := by
  simp only [rootTTDeformedAngularMomentum, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]; ring

/-- Deformed left parameter $\mathcal{L}_\mu$ (eq. (1508)). -/
def rootTTDeformedL (L0 Lb0 mu : ℝ) : ℝ :=
  (Real.sqrt L0 * Real.cosh (mu / 2) + Real.sqrt Lb0 * Real.sinh (mu / 2)) ^ 2

/-- Deformed right parameter $\overline{\mathcal{L}}_\mu$ (eq. (1508)). -/
def rootTTDeformedLb (L0 Lb0 mu : ℝ) : ℝ :=
  (Real.sqrt Lb0 * Real.cosh (mu / 2) + Real.sqrt L0 * Real.sinh (mu / 2)) ^ 2

theorem rootTTDeformedL_nonneg (L0 Lb0 mu : ℝ) : 0 ≤ rootTTDeformedL L0 Lb0 mu := sq_nonneg _

theorem rootTTDeformedLb_nonneg (L0 Lb0 mu : ℝ) : 0 ≤ rootTTDeformedLb L0 Lb0 mu := sq_nonneg _

/-- Existence of a solution to the horizon-area and angular-momentum matching equations (1501)
whenever the square-root branch arguments are nonnegative. -/
theorem rootTT_matching_exists {L0 Lb0 mu : ℝ} (hL0 : 0 ≤ L0) (hLb0 : 0 ≤ Lb0)
    (hs1 : 0 ≤ Real.sqrt L0 * Real.cosh (mu / 2) + Real.sqrt Lb0 * Real.sinh (mu / 2))
    (hs2 : 0 ≤ Real.sqrt Lb0 * Real.cosh (mu / 2) + Real.sqrt L0 * Real.sinh (mu / 2)) :
    Real.sqrt L0 + Real.sqrt Lb0 = Real.exp (-mu / 2) *
          (Real.sqrt (rootTTDeformedL L0 Lb0 mu) + Real.sqrt (rootTTDeformedLb L0 Lb0 mu)) ∧
      L0 - Lb0 = rootTTDeformedL L0 Lb0 mu - rootTTDeformedLb L0 Lb0 mu := by
  rw [rootTTDeformedL, rootTTDeformedLb, Real.sqrt_sq hs1, Real.sqrt_sq hs2]
  refine ⟨?_, by linear_combination -Real.sq_sqrt hL0 + Real.sq_sqrt hLb0 -
    (Real.sqrt L0 ^ 2 - Real.sqrt Lb0 ^ 2) * Real.cosh_sq_sub_sinh_sq (mu / 2)⟩
  rw [show Real.sqrt L0 * Real.cosh (mu / 2) + Real.sqrt Lb0 * Real.sinh (mu / 2) +
    (Real.sqrt Lb0 * Real.cosh (mu / 2) + Real.sqrt L0 * Real.sinh (mu / 2)) =
    (Real.sqrt L0 + Real.sqrt Lb0) * Real.exp (mu / 2) by rw [← Real.cosh_add_sinh (mu / 2)]; ring,
    mul_left_comm, exp_neg_half_mul_half mu, mul_one]

theorem rootTT_matching_exists_of_nonneg_mu {L0 Lb0 mu : ℝ} (hL0 : 0 ≤ L0) (hLb0 : 0 ≤ Lb0)
    (hmu : 0 ≤ mu) : Real.sqrt L0 + Real.sqrt Lb0 = Real.exp (-mu / 2) *
        (Real.sqrt (rootTTDeformedL L0 Lb0 mu) + Real.sqrt (rootTTDeformedLb L0 Lb0 mu)) ∧
      L0 - Lb0 = rootTTDeformedL L0 Lb0 mu - rootTTDeformedLb L0 Lb0 mu :=
  rootTT_matching_exists hL0 hLb0 (branch_nonneg_of_nonneg_mu hmu) (branch_nonneg_of_nonneg_mu hmu)

/-- Uniqueness of the nonnegative solution to the matching equations (1501). -/
theorem rootTT_matching_unique {L0 Lb0 Lmu Lbmu mu : ℝ} (hL0 : 0 ≤ L0) (hLb0 : 0 ≤ Lb0)
    (hLmu : 0 ≤ Lmu) (hLbmu : 0 ≤ Lbmu)
    (hArea : Real.sqrt L0 + Real.sqrt Lb0 = Real.exp (-mu / 2) * (Real.sqrt Lmu + Real.sqrt Lbmu))
    (hMom : L0 - Lb0 = Lmu - Lbmu) :
    Lmu = rootTTDeformedL L0 Lb0 mu ∧ Lbmu = rootTTDeformedLb L0 Lb0 mu := by
  let a := Real.sqrt L0; let b := Real.sqrt Lb0; let x := Real.sqrt Lmu; let y := Real.sqrt Lbmu
  have ha := Real.sqrt_nonneg L0; have hb := Real.sqrt_nonneg Lb0
  have hx := Real.sqrt_nonneg Lmu; have hy := Real.sqrt_nonneg Lbmu
  have hexp := exp_neg_half_mul_half mu
  have hxy : x + y = Real.exp (mu / 2) * (a + b) := by
    linear_combination -Real.exp (mu / 2) * hArea - (x + y) * hexp
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · have ha0 : a = 0 := (by linarith); have hb0 : b = 0 := (by linarith)
    have hxy0 : x + y = 0 := by rw [hxy, ha0, hb0, add_zero, mul_zero]
    have hx0 : x = 0 := (by linarith); have hy0 : y = 0 := (by linarith)
    rw [← Real.sq_sqrt hLmu, ← Real.sq_sqrt hLbmu, rootTTDeformedL, rootTTDeformedLb,
      show Real.sqrt Lmu = 0 from hx0, show Real.sqrt Lbmu = 0 from hy0,
      show Real.sqrt L0 = 0 from ha0, show Real.sqrt Lb0 = 0 from hb0]; norm_num
  · have h2 : Real.exp (mu / 2) * (x - y) = a - b := mul_left_cancel₀ hab_pos.ne' (by
      have hsq : Real.exp (mu / 2) * (a + b) * (x - y) = (a + b) * (a - b) := by
        rw [← hxy]; linear_combination -hMom + (Real.sq_sqrt hLmu - Real.sq_sqrt hLbmu) -
          (Real.sq_sqrt hL0 - Real.sq_sqrt hLb0)
      linear_combination hsq)
    have hsub : x - y = Real.exp (-mu / 2) * (a - b) := by
      linear_combination Real.exp (-mu / 2) * h2 - (x - y) * hexp
    refine ⟨?_, ?_⟩
    · rw [← Real.sq_sqrt hLmu, rootTTDeformedL]; congr 1
      rw [Real.cosh_eq, Real.sinh_eq, ← neg_div]; linear_combination (hxy + hsub) / 2
    · rw [← Real.sq_sqrt hLbmu, rootTTDeformedLb]; congr 1
      rw [Real.cosh_eq, Real.sinh_eq, ← neg_div]; linear_combination (hxy - hsub) / 2

/-- Deformed energy in terms of $(\mathcal{L}_0, \overline{\mathcal{L}}_0)$ (eq. (1522)). -/
theorem rootTTDeformedEnergy_of_seed (G ell : ℝ) {L0 Lb0 : ℝ} (hL0 : 0 ≤ L0) (hLb0 : 0 ≤ Lb0)
    (mu R : ℝ) :
    rootTTDeformedEnergy G ell (rootTTDeformedL L0 Lb0 mu) (rootTTDeformedLb L0 Lb0 mu) R =
      R / (8 * Real.pi * G * ell) *
        ((L0 + Lb0) * Real.cosh mu + 2 * Real.sqrt (L0 * Lb0) * Real.sinh mu) := by
  rw [rootTTDeformedEnergy_eq, rootTTDeformedL, rootTTDeformedLb, cosh_eq_half mu, sinh_eq_half mu,
    Real.sqrt_mul hL0 Lb0]; congr 1
  linear_combination (Real.cosh (mu / 2) ^ 2 + Real.sinh (mu / 2) ^ 2) *
    (Real.sq_sqrt hL0 + Real.sq_sqrt hLb0)

/-- Holographic derivation of the root-$T\overline{T}$ energy spectrum
$E_\mu = E_0 \cosh \mu + \sqrt{E_0^2 - J_0^2} \sinh \mu$ (eq. (1539)). -/
theorem rootTT_energy_spectrum {G ell R E0 J0 : ℝ} (hG : 0 < G) (hell : 0 < ell) (hR : 0 < R)
    (hEJ : |J0| ≤ E0) (mu : ℝ) :
    let L0 := (4 * Real.pi * G * ell / R) * (E0 + J0)
    let Lb0 := (4 * Real.pi * G * ell / R) * (E0 - J0)
    rootTTDeformedEnergy G ell (rootTTDeformedL L0 Lb0 mu) (rootTTDeformedLb L0 Lb0 mu) R =
      E0 * Real.cosh mu + Real.sqrt (E0 ^ 2 - J0 ^ 2) * Real.sinh mu := by
  intro L0 Lb0; have hcp : 0 < 4 * Real.pi * G * ell / R := by positivity
  obtain ⟨hEJ1, hEJ2⟩ := abs_le.mp hEJ
  rw [rootTTDeformedEnergy_of_seed G ell (mul_nonneg hcp.le (by linarith))
    (mul_nonneg hcp.le (by linarith)) mu R,
    show L0 + Lb0 = (8 * Real.pi * G * ell / R) * E0 by dsimp [L0, Lb0]; ring,
    show L0 * Lb0 = (4 * Real.pi * G * ell / R) ^ 2 * (E0 ^ 2 - J0 ^ 2) by dsimp [L0, Lb0]; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcp.le]; field_simp [hG.ne', hell.ne', hR.ne']; ring

/-! ### 3. Superluminal Propagation for Negative $\mu$ -/

private def rootTTFlatBilin (mu : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  Real.exp mu • ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)) -
    Real.exp (-mu) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ))

private theorem rootTTFlatBilin_apply (mu : ℝ) (v w : ℝ × ℝ) : rootTTFlatBilin mu v w =
    Real.exp mu * (v.1 * w.1) - Real.exp (-mu) * (v.2 * w.2) := by simp [rootTTFlatBilin]

private def rootTTFlatTangentBilin (mu : ℝ) (y : ℝ × ℝ) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) y →L[ℝ] ℝ := rootTTFlatBilin mu

/-- Root-$T\overline{T}$ deformed flat metric $ds^2 = e^\mu dx^2 - e^{-\mu} dt^2$ on
`ℝ × ℝ` in $(x, t)$ coordinates matching `TauCeti.Manifold.minkowskiMetric2` (eq. (1554)). -/
def rootTTFlatMetric (mu : ℝ) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) where
  toContMDiffSection :=
    { toFun := rootTTFlatTangentBilin mu
      contMDiff_toFun := fun _ ↦ contMDiffAt_modelBilin (rootTTFlatTangentBilin mu)
        (fun _ ↦ rfl) (contDiffAt_const (c := rootTTFlatBilin mu)) }
  symm _ := ⟨fun a b ↦ by
    let a' : ℝ × ℝ := a; let b' : ℝ × ℝ := b
    change rootTTFlatBilin mu a' b' = rootTTFlatBilin mu b' a'
    simp only [rootTTFlatBilin_apply]; ring⟩
  nondegenerate _ := by
    have hleft : ∀ v : ℝ × ℝ, (∀ w, rootTTFlatBilin mu v w = 0) → v = 0 := fun v hv ↦ Prod.ext
      ((mul_eq_zero.mp (by simpa [rootTTFlatBilin_apply] using hv (1, 0))).resolve_left
        (Real.exp_pos mu).ne')
      ((mul_eq_zero.mp (by simpa [rootTTFlatBilin_apply] using hv (0, 1))).resolve_left
        (Real.exp_pos (-mu)).ne')
    refine ⟨hleft, fun v hv ↦ hleft v fun w ↦ ?_⟩
    let v' : ℝ × ℝ := v; change rootTTFlatBilin mu v' w = 0
    rw [show rootTTFlatBilin mu v' w = rootTTFlatBilin mu w v' by
      simp only [rootTTFlatBilin_apply]; ring]; exact hv w

@[simp]
theorem rootTTFlatMetric_apply (mu : ℝ) (x : ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    rootTTFlatMetric mu x v w = Real.exp mu * ((v : ℝ × ℝ).1 * (w : ℝ × ℝ).1) -
      Real.exp (-mu) * ((v : ℝ × ℝ).2 * (w : ℝ × ℝ).2) := by exact rootTTFlatBilin_apply mu v w

theorem rootTTFlatMetric_zero (x : ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    rootTTFlatMetric 0 x v w = TauCeti.Manifold.minkowskiMetric2 x v w := by
  rw [rootTTFlatMetric_apply, TauCeti.Manifold.minkowskiMetric2_apply]; simp

theorem rootTTFlatMetric_isLorentzian (mu : ℝ) :
    TauCeti.Manifold.IsLorentzianMetric 1 (rootTTFlatMetric mu) := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff]; intro x
  let e : (rootTTFlatMetric mu x).toBilinForm.toQuadraticMap.IsometryEquiv
      (diag2 (Real.exp mu) (-Real.exp (-mu))) :=
    { toLinearEquiv := LinearEquiv.refl ℝ (ℝ × ℝ)
      map_app' := fun v ↦ by
        rw [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
          rootTTFlatMetric_apply, diag2_apply]
        change Real.exp mu * (v : ℝ × ℝ).1 ^ 2 + -Real.exp (-mu) * (v : ℝ × ℝ).2 ^ 2 = _; ring }
  have hsig := sig_diag2_pos_neg (Real.exp_pos mu) (neg_lt_zero.mpr (Real.exp_pos (-mu)))
  exact Prod.ext (by rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst,
      QuadraticMap.Equivalent.sigPos_eq ⟨e⟩, hsig.1])
    (by rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd,
      QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, hsig.2])

/-- Matrix form of the deformed flat metric in $(t, x)$ coordinates (eq. (1554)). -/
theorem rootTTFlat_deformedMatrix_eq {R0 : ℝ} (hR0 : 0 < R0) (mu : ℝ) :
    rootTTDeformedMetric !![(-1 : ℝ), 0; 0, 1] !![R0, 0; 0, R0] mu =
      !![-Real.exp (-mu), 0; 0, Real.exp mu] := by
  have hηinv : !![(-1 : ℝ), 0; 0, 1]⁻¹ = !![(-1 : ℝ), 0; 0, 1] := by
    apply Matrix.inv_eq_right_inv; rw [mat2_mul, mat2_one]
    exact mat2_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htr : stressTrace !![(-1 : ℝ), 0; 0, 1] !![R0, 0; 0, R0] = 0 := by
    rw [stressTrace_def, hηinv, mat2_mul]; simp [Matrix.trace]
  have hsq : stressSqTrace !![(-1 : ℝ), 0; 0, 1] !![R0, 0; 0, R0] = 2 * R0 ^ 2 := by
    rw [stressSqTrace_def, hηinv, mat2_mul, mat2_mul]; simp [Matrix.trace]; ring
  rw [rootTTDeformedMetric_def, rootTTOperator_def, rootTTOpSq_def, htr, hsq,
    show (1 / 2 : ℝ) * (2 * R0 ^ 2) - (1 / 4 : ℝ) * 0 ^ 2 = R0 ^ 2 by ring, Real.sqrt_sq hR0.le,
    tracelessPart_def, htr, mul_zero, zero_smul, sub_zero, mat2_smul, mat2_smul, mat2_add]
  refine mat2_eq ?_ (by ring) (by ring) ?_ <;>
    [rw [← Real.cosh_sub_sinh mu]; rw [← Real.cosh_add_sinh mu]] <;>
    (rw [div_mul_cancel₀ _ hR0.ne']; ring)

/-- Lightlike vectors of `rootTTFlatMetric mu` obey $v_x^2 = e^{-2\mu} v_t^2$, i.e. propagation
speed $|v_x / v_t| = e^{-\mu}$ (eq. (1562)). -/
theorem rootTTFlat_lightlike_iff (mu : ℝ) (x : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    TauCeti.Manifold.IsLightlikeVector (rootTTFlatMetric mu) x v ↔
      (v : ℝ × ℝ).1 ^ 2 = Real.exp (-2 * mu) * (v : ℝ × ℝ).2 ^ 2 ∧ v ≠ 0 := by
  rw [TauCeti.Manifold.isLightlikeVector_iff, rootTTFlatMetric_apply]
  have hr : Real.exp (-mu) / Real.exp mu = Real.exp (-2 * mu) := by
    rw [← Real.exp_sub]; congr 1; ring
  refine ⟨fun ⟨h0, hne⟩ ↦ ⟨?_, hne⟩, fun ⟨hsq, hne⟩ ↦ ⟨?_, hne⟩⟩
  · rw [← hr]; field_simp [(Real.exp_pos mu).ne']; linear_combination h0
  · rw [← sq (v : ℝ × ℝ).1, ← sq (v : ℝ × ℝ).2, hsq, ← mul_assoc, ← Real.exp_add,
      show mu + -2 * mu = -mu by ring]; ring

/-- For negative deformation parameter $\mu < 0$, every lightlike vector of `rootTTFlatMetric mu`
is strictly spacelike in undeformed Minkowski space `minkowskiMetric2` (superluminal propagation,
L1575). -/
theorem rootTTFlat_superluminal_of_neg {mu : ℝ} (hmu : mu < 0) (x : ℝ × ℝ)
    {v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x}
    (hv : TauCeti.Manifold.IsLightlikeVector (rootTTFlatMetric mu) x v) :
    TauCeti.Manifold.IsSpacelikeVector TauCeti.Manifold.minkowskiMetric2 x v := by
  obtain ⟨hsq, hne⟩ := (rootTTFlat_lightlike_iff mu x v).mp hv
  rw [TauCeti.Manifold.isSpacelikeVector_iff, TauCeti.Manifold.minkowskiMetric2_apply]
  have hv2 : (v : ℝ × ℝ).2 ≠ 0 :=
    fun h2 ↦ hne (Prod.ext (sq_eq_zero_iff.mp (by rw [hsq, h2]; ring)) h2)
  have hlt : (v : ℝ × ℝ).2 ^ 2 < (v : ℝ × ℝ).1 ^ 2 := hsq ▸
    lt_mul_of_one_lt_left (sq_pos_of_ne_zero hv2) (Real.one_lt_exp_iff.mpr (by linarith))
  linarith [sq (v : ℝ × ℝ).1, sq (v : ℝ × ℝ).2]

/-! ### 4. Section 5: Cardy Entropy and Effective Central Charge -/

/-- Inversion formula for left- and right-moving energies (eq. (2016)) together with the deformed
energy-momentum spectrum relation. -/
theorem cardy_leftRight_inversion {EL0 ER0 mu : ℝ} (hL0 : 0 ≤ EL0) (hR0 : 0 ≤ ER0)
    (hs1 : 0 ≤ Real.sqrt EL0 * Real.cosh (mu / 2) + Real.sqrt ER0 * Real.sinh (mu / 2))
    (hs2 : 0 ≤ Real.sqrt ER0 * Real.cosh (mu / 2) + Real.sqrt EL0 * Real.sinh (mu / 2)) :
    let ELmu := rootTTDeformedL EL0 ER0 mu; let ERmu := rootTTDeformedLb EL0 ER0 mu
    Real.sqrt EL0 = Real.sqrt ELmu * Real.cosh (mu / 2) - Real.sqrt ERmu * Real.sinh (mu / 2) ∧
      Real.sqrt ER0 = Real.sqrt ERmu * Real.cosh (mu / 2) - Real.sqrt ELmu * Real.sinh (mu / 2) ∧
      ELmu + ERmu =
        (EL0 + ER0) * Real.cosh mu + Real.sqrt ((EL0 + ER0) ^ 2 - (EL0 - ER0) ^ 2) * Real.sinh mu ∧
      ELmu - ERmu = EL0 - ER0 := by
  intro ELmu ERmu; have hcs := Real.cosh_sq_sub_sinh_sq (mu / 2)
  have hEL : Real.sqrt ELmu = _ := Real.sqrt_sq hs1
  have hER : Real.sqrt ERmu = _ := Real.sqrt_sq hs2
  refine ⟨by rw [hEL, hER]; linear_combination -Real.sqrt EL0 * hcs,
    by rw [hEL, hER]; linear_combination -Real.sqrt ER0 * hcs, ?_,
    (rootTT_matching_exists hL0 hR0 hs1 hs2).2.symm⟩
  dsimp [ELmu, ERmu, rootTTDeformedL, rootTTDeformedLb]
  rw [cosh_eq_half mu, sinh_eq_half mu, show (EL0 + ER0) ^ 2 - (EL0 - ER0) ^ 2 =
    2 ^ 2 * (EL0 * ER0) by ring, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num),
    Real.sqrt_mul hL0 ER0]
  linear_combination (Real.cosh (mu / 2) ^ 2 + Real.sinh (mu / 2) ^ 2) *
    (Real.sq_sqrt hL0 + Real.sq_sqrt hR0)

theorem cardy_leftRight_inversion_of_nonneg_mu {EL0 ER0 mu : ℝ} (hL0 : 0 ≤ EL0) (hR0 : 0 ≤ ER0)
    (hmu : 0 ≤ mu) :
    let ELmu := rootTTDeformedL EL0 ER0 mu; let ERmu := rootTTDeformedLb EL0 ER0 mu
    Real.sqrt EL0 = Real.sqrt ELmu * Real.cosh (mu / 2) - Real.sqrt ERmu * Real.sinh (mu / 2) ∧
      Real.sqrt ER0 = Real.sqrt ERmu * Real.cosh (mu / 2) - Real.sqrt ELmu * Real.sinh (mu / 2) :=
  have h := cardy_leftRight_inversion hL0 hR0
    (branch_nonneg_of_nonneg_mu hmu) (branch_nonneg_of_nonneg_mu hmu); ⟨h.1, h.2.1⟩

/-- Cardy entropy exponent scaling and effective central charge $c_{\mathrm{eff}} = c e^{-\mu}$
(eq. (2023)). -/
theorem cardy_exponent_scaling {EL0 ER0 ELmu ERmu mu c : ℝ} (hc : 0 ≤ c)
    (hInv1 : Real.sqrt EL0 =
      Real.sqrt ELmu * Real.cosh (mu / 2) - Real.sqrt ERmu * Real.sinh (mu / 2))
    (hInv2 : Real.sqrt ER0 =
      Real.sqrt ERmu * Real.cosh (mu / 2) - Real.sqrt ELmu * Real.sinh (mu / 2)) :
    2 * Real.pi * Real.sqrt (c * EL0 / 6) + 2 * Real.pi * Real.sqrt (c * ER0 / 6) =
      2 * Real.pi * Real.sqrt (c * ELmu / 6) * Real.exp (-mu / 2) +
        2 * Real.pi * Real.sqrt (c * ERmu / 6) * Real.exp (-mu / 2) := by
  have hc6 : 0 ≤ c / 6 := div_nonneg hc (by norm_num)
  have hsum : Real.sqrt EL0 + Real.sqrt ER0 =
      Real.exp (-mu / 2) * (Real.sqrt ELmu + Real.sqrt ERmu) := by
    rw [hInv1, hInv2, show -mu / 2 = -(mu / 2) by ring, ← Real.cosh_sub_sinh (mu / 2)]; ring
  have hdiv : ∀ u : ℝ, c * u / 6 = (c / 6) * u := fun _ ↦ by ring
  rw [hdiv EL0, hdiv ER0, hdiv ELmu, hdiv ERmu, Real.sqrt_mul hc6, Real.sqrt_mul hc6,
    Real.sqrt_mul hc6, Real.sqrt_mul hc6]; linear_combination 2 * Real.pi * Real.sqrt (c / 6) * hsum

theorem cardy_effective_central_charge (ELmu ERmu mu c : ℝ) :
    2 * Real.pi * Real.sqrt (c * ELmu / 6) * Real.exp (-mu / 2) +
        2 * Real.pi * Real.sqrt (c * ERmu / 6) * Real.exp (-mu / 2) =
      2 * Real.pi * Real.sqrt ((c * Real.exp (-mu)) * ELmu / 6) +
        2 * Real.pi * Real.sqrt ((c * Real.exp (-mu)) * ERmu / 6) := by
  have hexp : Real.exp (-mu) = Real.exp (-mu / 2) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hrew : ∀ u : ℝ, (c * Real.exp (-mu)) * u / 6 = Real.exp (-mu / 2) ^ 2 * (c * u / 6) :=
    fun _ ↦ by rw [hexp]; ring
  rw [hrew ELmu, hrew ERmu, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Real.exp_pos _).le]; ring

end

end Papers.arxiv_2304_08723
