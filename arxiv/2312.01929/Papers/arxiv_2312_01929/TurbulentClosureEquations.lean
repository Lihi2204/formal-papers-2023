module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pritpal Matharu, Bartosz Protas,
   "Adjoint-Based Enforcement of State Constraints in PDE Optimization Problems",
   arXiv:2312.01929 (v2), https://arxiv.org/abs/2312.01929v2, DOI:
   https://doi.org/10.1016/j.jcp.2024.113298. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01929.FourthOrderRieszBVP
public import Papers.arxiv_2312_01929.RetractionAndKappa
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Two-Dimensional Navier–Stokes, Filtered LES Closure Equations, and Enstrophy-Constrained Design

Formalizes 2D doubly $2\pi$-periodic differential operators, integration-by-parts identities,
Smagorinsky/Leith eddy-viscosity closures, Navier–Stokes and filtered LES vorticity equations,
enstrophy/palinstrophy diagnostics, constrained optimal closure problems, and exact Kolmogorov
modes on $\Omega = [0, 2\pi]^2$ (`arXiv:2312.01929v2`, Sections 2.2, 4.2, and 5.2) under standard
Lean axioms.

## Source correspondence

* `mp23a_v14x.tex` (`arXiv:2312.01929v2`): Sections 2.2, 4.2, and 5.2.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2312_01929

open Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Gradient InnerProductSpace Matrix Topology

section PeriodicDomain

/-- Canonical two-dimensional Euclidean spatial domain type $\mathbb{R}^2$. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)
/-- Coordinate constructor $(x_0, x_1) \mapsto !₂[x_0, x_1]$ for `Vec2`. -/
def vec2Mk (x₀ x₁ : ℝ) : Vec2 := !₂[x₀, x₁]
@[simp, grind =] theorem vec2Mk_apply_zero (x₀ x₁ : ℝ) : vec2Mk x₀ x₁ 0 = x₀ := by rfl
@[simp, grind =] theorem vec2Mk_apply_one (x₀ x₁ : ℝ) : vec2Mk x₀ x₁ 1 = x₁ := by rfl
@[simp] theorem vec2Mk_eta (x : Vec2) : vec2Mk (x 0) (x 1) = x := by ext i; fin_cases i <;> rfl
/-- Explicit Euclidean inner product `⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1` on `Vec2`. -/
theorem inner_vec2_eq (u v : Vec2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
/-- Smoothness (`ContDiff ℝ ⊤`) of the coordinate constructor `(x₀, x₁) ↦ vec2Mk x₀ x₁`. -/
theorem contDiff_vec2Mk : ContDiff ℝ (⊤ : ℕ∞ω) (fun p : ℝ × ℝ ↦ vec2Mk p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ vec2Mk p.1 p.2) = fun p : ℝ × ℝ ↦
      p.1 • EuclideanSpace.single 0 (1 : ℝ) + p.2 • EuclideanSpace.single 1 (1 : ℝ) := by
    ext p i; fin_cases i <;> simp [vec2Mk]
  rw [heq]; exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)
/-- Continuity of the coordinate constructor `(x₀, x₁) ↦ vec2Mk x₀ x₁`. -/
theorem continuous_vec2Mk : Continuous (fun p : ℝ × ℝ ↦ vec2Mk p.1 p.2) :=
  contDiff_vec2Mk.continuous
/-- Doubly $2\pi$-periodic predicate on `Vec2`: invariance under shifts by $2\pi e_0, 2\pi e_1$. -/
def IsDoublyTwoPiPeriodic {α : Type*} (f : Vec2 → α) : Prop :=
  (∀ x : Vec2, f (x + (2 * Real.pi) • EuclideanSpace.single 0 1) = f x) ∧
    (∀ x : Vec2, f (x + (2 * Real.pi) • EuclideanSpace.single 1 1) = f x)
theorem isDoublyTwoPiPeriodic_def {α : Type*} (f : Vec2 → α) : IsDoublyTwoPiPeriodic f ↔
    (∀ x : Vec2, f (x + (2 * Real.pi) • EuclideanSpace.single 0 1) = f x) ∧
      (∀ x : Vec2, f (x + (2 * Real.pi) • EuclideanSpace.single 1 1) = f x) := by rfl
/-- Open fundamental domain $(0, 2\pi)^2 \subset \mathrm{Vec2}$ of the 2D periodic box. -/
def torusBox : Set Vec2 := {x : Vec2 | x 0 ∈ Ioo 0 (2 * Real.pi) ∧ x 1 ∈ Ioo 0 (2 * Real.pi)}
theorem mem_torusBox_iff (x : Vec2) :
    x ∈ torusBox ↔ x 0 ∈ Ioo 0 (2 * Real.pi) ∧ x 1 ∈ Ioo 0 (2 * Real.pi) := by rfl
/-- Iterated spatial integral $\int_0^{2\pi} \int_0^{2\pi} f(x_0, x_1)\,dx_1\,dx_0$ over
$\Omega = [0, 2\pi]^2$. -/
def torusIntegral (f : Vec2 → ℝ) : ℝ :=
  ∫ x₀ in (0 : ℝ)..(2 * Real.pi), ∫ x₁ in (0 : ℝ)..(2 * Real.pi), f (vec2Mk x₀ x₁)
theorem torusIntegral_def (f : Vec2 → ℝ) : torusIntegral f =
    ∫ x₀ in (0 : ℝ)..(2 * Real.pi), ∫ x₁ in (0 : ℝ)..(2 * Real.pi), f (vec2Mk x₀ x₁) := by rfl
@[simp] theorem torusIntegral_zero : torusIntegral (fun _ ↦ 0) = 0 := by simp [torusIntegral_def]
/-- Scalar multiplication pulls out of `torusIntegral`. -/
theorem torusIntegral_const_mul (c : ℝ) (f : Vec2 → ℝ) :
    torusIntegral (fun x ↦ c * f x) = c * torusIntegral f := by
  simp_rw [torusIntegral_def, intervalIntegral.integral_const_mul]
/-- Negation pulls out of `torusIntegral`. -/
theorem torusIntegral_neg (f : Vec2 → ℝ) :
    torusIntegral (fun x ↦ -f x) = -torusIntegral f := by
  simp_rw [torusIntegral_def, intervalIntegral.integral_neg]
/-- Additivity of `torusIntegral` for continuous scalar fields on `Vec2`. -/
theorem torusIntegral_add {f g : Vec2 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    torusIntegral (fun x ↦ f x + g x) = torusIntegral f + torusIntegral g := by
  rw [torusIntegral_def]
  have h1 : ∀ x₀ : ℝ, (∫ x₁ in (0 : ℝ)..(2 * Real.pi), (f (vec2Mk x₀ x₁) + g (vec2Mk x₀ x₁))) =
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi), f (vec2Mk x₀ x₁)) +
        ∫ x₁ in (0 : ℝ)..(2 * Real.pi), g (vec2Mk x₀ x₁) := fun x₀ ↦ by
    have hcx : Continuous (fun x₁ : ℝ ↦ vec2Mk x₀ x₁) :=
      continuous_vec2Mk.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.integral_add ((hf.comp hcx).intervalIntegrable _ _)
      ((hg.comp hcx).intervalIntegrable _ _)
  simp_rw [h1]
  have hfu : Continuous (Function.uncurry fun x₀ x₁ ↦ f (vec2Mk x₀ x₁)) := hf.comp continuous_vec2Mk
  have hgu : Continuous (Function.uncurry fun x₀ x₁ ↦ g (vec2Mk x₀ x₁)) := hg.comp continuous_vec2Mk
  exact intervalIntegral.integral_add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hfu 0
      (2 * Real.pi)).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgu 0
      (2 * Real.pi)).intervalIntegrable _ _)
/-- Bridge between the iterated integral `torusIntegral f` and the 2D Lebesgue set integral
$\int_{x \in \mathrm{torusBox}} f(x)\,d\mathrm{volume}$ for integrable functions on `torusBox`. -/
theorem torusIntegral_eq_setIntegral {f : Vec2 → ℝ} (hf : IntegrableOn f torusBox volume) :
    torusIntegral f = ∫ x in torusBox, f x ∂volume := by
  let e : Vec2 ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp_symm : MeasurePreserving e.symm volume volume :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (MeasureTheory.volume_preserving_finTwoArrow ℝ)).symm e
  have he_symm : ∀ p : ℝ × ℝ, e.symm p = vec2Mk p.1 p.2 := fun p ↦ by ext i; fin_cases i <;> rfl
  have hpre : e.symm ⁻¹' torusBox = Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi) := by
    ext p; simp [torusBox, he_symm]
  have hmap : ∫ x in torusBox, f x ∂volume =
      ∫ p in Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi), f (vec2Mk p.1 p.2) ∂volume := by
    rw [← hmp_symm.map_eq, MeasureTheory.setIntegral_map_equiv, hpre]; simp_rw [he_symm]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ f (vec2Mk p.1 p.2))
      (Ioo 0 (2 * Real.pi) ×ˢ Ioo 0 (2 * Real.pi)) (volume.prod volume) := by
    have h1 := (hmp_symm.integrableOn_comp_preimage e.symm.measurableEmbedding).2 hf
    rwa [hpre, Measure.volume_eq_prod] at h1
  rw [hmap, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_prod, torusIntegral_def,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun x₀ _ ↦ ?_
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

end PeriodicDomain

section PeriodicCalculus

private theorem gradient_apply_zero (f : Vec2 → ℝ) (x : Vec2) :
    ∇ f x 0 = fderiv ℝ f x (EuclideanSpace.single 0 1) := by
  have h : ⟪∇ f x, EuclideanSpace.single 0 1⟫_ℝ = fderiv ℝ f x (EuclideanSpace.single 0 1) := by
    simp [gradient]
  rw [inner_vec2_eq] at h; simpa using h
private theorem gradient_apply_one (f : Vec2 → ℝ) (x : Vec2) :
    ∇ f x 1 = fderiv ℝ f x (EuclideanSpace.single 1 1) := by
  have h : ⟪∇ f x, EuclideanSpace.single 1 1⟫_ℝ = fderiv ℝ f x (EuclideanSpace.single 1 1) := by
    simp [gradient]
  rw [inner_vec2_eq] at h; simpa using h
private theorem continuous_fderiv_apply {f : Vec2 → ℝ} (hf : ContDiff ℝ 1 f) (v : Vec2) :
    Continuous (fun x ↦ fderiv ℝ f x v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hf.continuous_fderiv one_ne_zero)
/-- Continuity of the spatial gradient $\nabla f$ for $C^1$ scalar fields on `Vec2`. -/
theorem continuous_gradient {f : Vec2 → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (∇ f) :=
  (InnerProductSpace.toDual ℝ Vec2).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
/-- Double $2\pi$-periodicity of `fderiv ℝ f` for a doubly $2\pi$-periodic map on `Vec2`. -/
theorem isDoublyTwoPiPeriodic_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Vec2 → E} (hper : IsDoublyTwoPiPeriodic f) : IsDoublyTwoPiPeriodic (fderiv ℝ f) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have h := @fderiv_comp_add_right ℝ _ Vec2 _ _ E _ _ f x
      ((2 * Real.pi) • EuclideanSpace.single 0 1)
    rwa [funext hper.1, eq_comm] at h
  · have h := @fderiv_comp_add_right ℝ _ Vec2 _ _ E _ _ f x
      ((2 * Real.pi) • EuclideanSpace.single 1 1)
    rwa [funext hper.2, eq_comm] at h
/-- Coordinate formula for `TauCeti.PDE.pointwiseDiv` of a differentiable vector field on `Vec2`. -/
theorem pointwiseDiv_vec2_eq {V : Vec2 → Vec2} {x : Vec2} (hV : DifferentiableAt ℝ V x) :
    TauCeti.PDE.pointwiseDiv V x = fderiv ℝ (fun y ↦ V y 0) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ V y 1) x (EuclideanSpace.single 1 1) := by
  rw [TauCeti.PDE.pointwiseDiv_apply,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  have hp0 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp x hV.hasFDerivAt).fderiv
  have hp1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp x hV.hasFDerivAt).fderiv
  rw [show fderiv ℝ (fun y ↦ V y 0) x = _ from hp0, show fderiv ℝ (fun y ↦ V y 1) x = _ from hp1]
  simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, LinearMap.toMatrix_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
/-- Skew-gradient operator $\nabla^\perp \psi := (\partial_{x_1} \psi, -\partial_{x_0} \psi)$. -/
def perpGrad (ψ : Vec2 → ℝ) (x : Vec2) : Vec2 :=
  vec2Mk (fderiv ℝ ψ x (EuclideanSpace.single 1 1)) (-(fderiv ℝ ψ x (EuclideanSpace.single 0 1)))
theorem perpGrad_def (ψ : Vec2 → ℝ) (x : Vec2) : perpGrad ψ x =
    vec2Mk (fderiv ℝ ψ x (EuclideanSpace.single 1 1))
      (-(fderiv ℝ ψ x (EuclideanSpace.single 0 1))) := by rfl
/-- Skew-divergence operator $\nabla^\perp \cdot V := \partial_{x_1} V_0 - \partial_{x_0} V_1$. -/
def perpDiv (V : Vec2 → Vec2) (x : Vec2) : ℝ :=
  fderiv ℝ (fun y ↦ V y 0) x (EuclideanSpace.single 1 1) -
    fderiv ℝ (fun y ↦ V y 1) x (EuclideanSpace.single 0 1)
theorem perpDiv_def (V : Vec2 → Vec2) (x : Vec2) : perpDiv V x =
    fderiv ℝ (fun y ↦ V y 0) x (EuclideanSpace.single 1 1) -
      fderiv ℝ (fun y ↦ V y 1) x (EuclideanSpace.single 0 1) := by rfl
/-- Pointwise orthogonality $\langle \nabla^\perp \psi(x), \nabla \psi(x) \rangle = 0$ on `Vec2`. -/
theorem inner_perpGrad_gradient_self (ψ : Vec2 → ℝ) (x : Vec2) :
    ⟪perpGrad ψ x, ∇ ψ x⟫_ℝ = 0 := by
  rw [inner_vec2_eq, perpGrad_def, vec2Mk_apply_zero, vec2Mk_apply_one,
    gradient_apply_zero, gradient_apply_one]; ring
@[simp] theorem fderiv_perpGrad_self (ψ : Vec2 → ℝ) (x : Vec2) :
    fderiv ℝ ψ x (perpGrad ψ x) = 0 := by
  simpa using inner_perpGrad_gradient_self ψ x
/-- $C^1$ regularity of `perpGrad ψ` for a $C^2$ streamfunction $\psi$ on `Vec2`. -/
theorem contDiff_one_perpGrad {ψ : Vec2 → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 1 (perpGrad ψ) := by
  have hf : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  let L₀ : (Vec2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)
  let L₁ : (Vec2 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 1 1)
  have heq : perpGrad ψ = fun x ↦
      (L₁ (fderiv ℝ ψ x)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (-(L₀ (fderiv ℝ ψ x))) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext x i; fin_cases i <;> simp [perpGrad_def, vec2Mk, L₀, L₁]
  rw [heq]; exact ((L₁.contDiff.comp hf).smul contDiff_const).add
    (((L₀.contDiff.comp hf).neg).smul contDiff_const)

/-- Every $C^2$ streamfunction $\psi$ induces a classically divergence-free field $\nabla^\perp
\psi$ on $\mathbb{R}^2$. -/
theorem isClassicalDivergenceFreeOn_perpGrad {ψ : Vec2 → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn univ (perpGrad ψ) := by
  have hp := contDiff_one_perpGrad hψ
  refine ⟨(hp.differentiable one_ne_zero).differentiableOn, fun x _ ↦ ?_⟩
  rw [pointwiseDiv_vec2_eq (hp.differentiable one_ne_zero x)]
  have hsymm := (hψ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have h01 : fderiv ℝ (fun y ↦ perpGrad ψ y 0) x (EuclideanSpace.single 0 1) =
      fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
    simpa [perpGrad_def] using congr_arg (fun L : Vec2 →L[ℝ] ℝ ↦ L (EuclideanSpace.single 0 1))
      (fderiv_clm_apply hd (differentiableAt_const (EuclideanSpace.single 1 1)))
  have hc : fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 0 1)) x
      (EuclideanSpace.single 1 1) =
      fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by
    simpa using congr_arg (fun L : Vec2 →L[ℝ] ℝ ↦ L (EuclideanSpace.single 1 1))
      (fderiv_clm_apply hd (differentiableAt_const (EuclideanSpace.single 0 1)))
  have hneg : fderiv ℝ (fun y ↦ perpGrad ψ y 1) x =
      -fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 0 1)) x := by
    change fderiv ℝ (fun y ↦ -(fderiv ℝ ψ y (EuclideanSpace.single 0 1))) x = _; exact fderiv_neg
  rw [h01, hneg, neg_apply, hc, hsymm.eq _ _, add_neg_cancel]
/-- Divergence of the spatial gradient equals the Laplacian $\nabla \cdot \nabla u = \Delta u$. -/
theorem pointwiseDiv_gradient_eq_laplacian {u : Vec2 → ℝ} (hu : ContDiff ℝ 2 u) (x : Vec2) :
    TauCeti.PDE.pointwiseDiv (∇ u) x = Δ u x := by
  have hgrad_cd : ContDiff ℝ 1 (∇ u) :=
    (InnerProductSpace.toDual ℝ Vec2).symm.contDiff.comp (hu.fderiv_right (by norm_num))
  have hdf : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [pointwiseDiv_vec2_eq (hgrad_cd.differentiable one_ne_zero x),
    funext (gradient_apply_zero u), funext (gradient_apply_one u),
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdf,
    Fin.sum_univ_two]
  simp [EuclideanSpace.basisFun_apply]
/-- Streamfunction-vorticity consistency: for $\Delta \psi = -w$ and $\mathbf{u} = \nabla^\perp
\psi$, $-\nabla^\perp \cdot \mathbf{u} = -\Delta \psi = w$. -/
theorem neg_perpDiv_perpGrad_eq_vorticity {ψ w : Vec2 → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hpoisson : ∀ x : Vec2, Δ ψ x = -w x) (x : Vec2) :
    -perpDiv (perpGrad ψ) x = -Δ ψ x ∧ -perpDiv (perpGrad ψ) x = w x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have h0 : (fun y ↦ perpGrad ψ y 0) = fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 1 1) := rfl
  have hneg : fderiv ℝ (fun y ↦ perpGrad ψ y 1) x =
      -fderiv ℝ (fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single 0 1)) x := by
    change fderiv ℝ (fun y ↦ -(fderiv ℝ ψ y (EuclideanSpace.single 0 1))) x = _; exact fderiv_neg
  have hpd : perpDiv (perpGrad ψ) x = Δ ψ x := by
    rw [perpDiv_def, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun
      (Fin 2) ℝ) hdf, Fin.sum_univ_two, h0, hneg, neg_apply]
    simp [EuclideanSpace.basisFun_apply]; ring
  rw [hpd]; exact ⟨rfl, by rw [hpoisson x, neg_neg]⟩

private theorem hasDerivAt_vec2Mk_right (x₀ x₁ : ℝ) :
    HasDerivAt (fun s ↦ vec2Mk x₀ s) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x₁ := by
  have heq : (fun s ↦ vec2Mk x₀ s) =
      fun s ↦ vec2Mk x₀ 0 + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext s i; fin_cases i <;> simp [vec2Mk]
  rw [heq]; simpa using ((hasDerivAt_id x₁).smul_const
    (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add (vec2Mk x₀ 0)
private theorem hasDerivAt_vec2Mk_left (x₀ x₁ : ℝ) :
    HasDerivAt (fun s ↦ vec2Mk s x₁) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x₀ := by
  have heq : (fun s ↦ vec2Mk s x₁) =
      fun s ↦ vec2Mk 0 x₁ + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext s i; fin_cases i <;> simp [vec2Mk]
  rw [heq]; simpa using ((hasDerivAt_id x₀).smul_const
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add (vec2Mk 0 x₁)

private theorem integral_two_pi_eq_zero {g g' : ℝ → ℝ} (hg' : Continuous g')
    (hd : ∀ s ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt g (g' s) s) (hp : g (2 * Real.pi) = g 0) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), g' s = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg'.intervalIntegrable _ _), hp, sub_self]

/-- Periodic divergence theorem on $\Omega = [0, 2\pi]^2$: $\int_\Omega (\nabla \cdot V)\,dx = 0$
for any $C^1$ doubly $2\pi$-periodic vector field $V$. -/
theorem torusIntegral_pointwiseDiv_eq_zero {V : Vec2 → Vec2}
    (hV : ContDiff ℝ 1 V) (hper : IsDoublyTwoPiPeriodic V) :
    torusIntegral (TauCeti.PDE.pointwiseDiv V) = 0 := by
  have hc0 : ContDiff ℝ 1 (fun y ↦ V y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hV
  have hc1 : ContDiff ℝ 1 (fun y ↦ V y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hV
  have hcont0 := continuous_fderiv_apply hc0 (EuclideanSpace.single 0 1)
  have hcont1 := continuous_fderiv_apply hc1 (EuclideanSpace.single 1 1)
  rw [show TauCeti.PDE.pointwiseDiv V = fun x ↦
      fderiv ℝ (fun y ↦ V y 0) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ V y 1) x (EuclideanSpace.single 1 1) from
    funext fun x ↦ pointwiseDiv_vec2_eq (hV.differentiable one_ne_zero x),
    torusIntegral_add hcont0 hcont1]
  have hint1 : torusIntegral (fun x ↦ fderiv ℝ (fun y ↦ V y 1) x (EuclideanSpace.single 1 1)) =
      0 := by
    rw [torusIntegral_def]; refine (intervalIntegral.integral_congr fun x₀ _ ↦ ?_).trans
      intervalIntegral.integral_zero
    exact integral_two_pi_eq_zero (g := fun s ↦ V (vec2Mk x₀ s) 1)
      (g' := fun x₁ ↦ fderiv ℝ (fun y ↦ V y 1) (vec2Mk x₀ x₁) (EuclideanSpace.single 1 1))
      (hcont1.comp (continuous_vec2Mk.comp (continuous_const.prodMk continuous_id)))
      (fun x₁ _ ↦ by exact (hc1.differentiable one_ne_zero
        (vec2Mk x₀ x₁)).hasFDerivAt.comp_hasDerivAt x₁ (hasDerivAt_vec2Mk_right x₀ x₁))
      (by simpa [show vec2Mk x₀ 0 + (2 * Real.pi) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) =
        vec2Mk x₀ (2 * Real.pi) by ext i; fin_cases i <;> simp [vec2Mk]] using
        congr_arg (fun v : Vec2 ↦ v 1) (hper.2 (vec2Mk x₀ 0)))
  have hint0 : torusIntegral (fun x ↦ fderiv ℝ (fun y ↦ V y 0) x (EuclideanSpace.single 0 1)) =
      0 := by
    rw [torusIntegral_def]
    have hInt : Integrable (Function.uncurry fun x₀ x₁ ↦
        fderiv ℝ (fun y ↦ V y 0) (vec2Mk x₀ x₁) (EuclideanSpace.single 0 1))
        ((volume.restrict (uIoc 0 (2 * Real.pi))).prod
          (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
      rw [Set.uIoc_of_le Real.two_pi_pos.le, Measure.prod_restrict]
      exact ((hcont0.comp continuous_vec2Mk).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hswap := MeasureTheory.intervalIntegral_integral_swap (a := 0) (b := 2 * Real.pi) hInt
    simp_rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le] at hswap; rw [hswap]
    refine (intervalIntegral.integral_congr fun x₁ _ ↦ ?_).trans intervalIntegral.integral_zero
    exact integral_two_pi_eq_zero (g := fun s ↦ V (vec2Mk s x₁) 0)
      (g' := fun x₀ ↦ fderiv ℝ (fun y ↦ V y 0) (vec2Mk x₀ x₁) (EuclideanSpace.single 0 1))
      (hcont0.comp (continuous_vec2Mk.comp (continuous_id.prodMk continuous_const)))
      (fun x₀ _ ↦ by exact (hc0.differentiable one_ne_zero
        (vec2Mk x₀ x₁)).hasFDerivAt.comp_hasDerivAt x₀ (hasDerivAt_vec2Mk_left x₀ x₁))
      (by simpa [show vec2Mk 0 x₁ + (2 * Real.pi) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) =
        vec2Mk (2 * Real.pi) x₁ by ext i; fin_cases i <;> simp [vec2Mk]] using
        congr_arg (fun v : Vec2 ↦ v 0) (hper.1 (vec2Mk 0 x₁)))
  rw [hint0, hint1, add_zero]

/-- Periodic integration by parts for divergence against a scalar field:
$\int_\Omega (\nabla \cdot V) f\,dx = -\int_\Omega \langle V, \nabla f \rangle\,dx$. -/
theorem torusIntegral_pointwiseDiv_mul {V : Vec2 → Vec2} {f : Vec2 → ℝ}
    (hV : ContDiff ℝ 1 V) (hf : ContDiff ℝ 1 f)
    (hVper : IsDoublyTwoPiPeriodic V) (hfper : IsDoublyTwoPiPeriodic f) :
    torusIntegral (fun x ↦ TauCeti.PDE.pointwiseDiv V x * f x) =
      -torusIntegral (fun x ↦ ⟪V x, ∇ f x⟫_ℝ) := by
  have hVf_cd : ContDiff ℝ 1 (fun x ↦ f x • V x) := hf.smul hV
  have hzero := torusIntegral_pointwiseDiv_eq_zero hVf_cd
    ⟨fun x ↦ by simp [hfper.1 x, hVper.1 x], fun x ↦ by simp [hfper.2 x, hVper.2 x]⟩
  have hc0 : ContDiff ℝ 1 (fun y ↦ V y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hV
  have hc1 : ContDiff ℝ 1 (fun y ↦ V y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hV
  have hprod : TauCeti.PDE.pointwiseDiv (fun y ↦ f y • V y) =
      fun x ↦ TauCeti.PDE.pointwiseDiv V x * f x + ⟪V x, ∇ f x⟫_ℝ := funext fun x ↦ by
    have hdf := hf.differentiable one_ne_zero x
    rw [pointwiseDiv_vec2_eq (hVf_cd.differentiable one_ne_zero x),
      pointwiseDiv_vec2_eq (hV.differentiable one_ne_zero x),
      inner_vec2_eq, gradient_apply_zero, gradient_apply_one]
    have hp0 : fderiv ℝ (fun y ↦ (f y • V y) 0) x =
        f x • fderiv ℝ (fun y ↦ V y 0) x + V x 0 • fderiv ℝ f x :=
      (hdf.hasFDerivAt.mul (hc0.differentiable one_ne_zero x).hasFDerivAt).fderiv
    have hp1 : fderiv ℝ (fun y ↦ (f y • V y) 1) x =
        f x • fderiv ℝ (fun y ↦ V y 1) x + V x 1 • fderiv ℝ f x :=
      (hdf.hasFDerivAt.mul (hc1.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [hp0, hp1]; simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hdiv_cont : Continuous (TauCeti.PDE.pointwiseDiv V) := by
    have heq : TauCeti.PDE.pointwiseDiv V = fun x ↦
        fderiv ℝ (fun y ↦ V y 0) x (EuclideanSpace.single 0 1) +
          fderiv ℝ (fun y ↦ V y 1) x (EuclideanSpace.single 1 1) :=
      funext fun x ↦ pointwiseDiv_vec2_eq (hV.differentiable one_ne_zero x)
    rw [heq]; exact (continuous_fderiv_apply hc0 _).add (continuous_fderiv_apply hc1 _)
  rw [hprod, torusIntegral_add (f := fun x ↦ TauCeti.PDE.pointwiseDiv V x * f x)
    (g := fun x ↦ ⟪V x, ∇ f x⟫_ℝ) (hdiv_cont.mul hf.continuous)
    (hV.continuous.inner (continuous_gradient hf))] at hzero
  linarith

/-- First Green identity on $\Omega = [0, 2\pi]^2$:
$\int_\Omega (\Delta u) v\,dx = -\int_\Omega \langle \nabla u, \nabla v \rangle\,dx$. -/
theorem torusIntegral_laplacian_mul {u v : Vec2 → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (huper : IsDoublyTwoPiPeriodic u) (hvper : IsDoublyTwoPiPeriodic v) :
    torusIntegral (fun x ↦ Δ u x * v x) = -torusIntegral (fun x ↦ ⟪∇ u x, ∇ v x⟫_ℝ) := by
  have hgrad_cd : ContDiff ℝ 1 (∇ u) :=
    (InnerProductSpace.toDual ℝ Vec2).symm.contDiff.comp (hu.fderiv_right (by norm_num))
  have hfu := isDoublyTwoPiPeriodic_fderiv huper
  have h := torusIntegral_pointwiseDiv_mul hgrad_cd hv
    ⟨fun x ↦ by simp only [gradient, hfu.1 x], fun x ↦ by simp only [gradient, hfu.2 x]⟩ hvper
  rwa [show (fun x ↦ TauCeti.PDE.pointwiseDiv (∇ u) x * v x) = fun x ↦ Δ u x * v x from
    funext fun x ↦ by rw [pointwiseDiv_gradient_eq_laplacian hu x]] at h
/-- Second Green identity (self-adjointness of $\Delta$) on $\Omega = [0, 2\pi]^2$:
$\int_\Omega (\Delta u) v\,dx = \int_\Omega u (\Delta v)\,dx$. -/
theorem torusIntegral_laplacian_symm {u v : Vec2 → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (huper : IsDoublyTwoPiPeriodic u) (hvper : IsDoublyTwoPiPeriodic v) :
    torusIntegral (fun x ↦ Δ u x * v x) = torusIntegral (fun x ↦ u x * Δ v x) := by
  rw [torusIntegral_laplacian_mul hu (hv.of_le (by norm_num)) huper hvper,
    show (fun x ↦ u x * Δ v x) = fun x ↦ Δ v x * u x from funext fun _ ↦ mul_comm _ _,
    torusIntegral_laplacian_mul hv (hu.of_le (by norm_num)) hvper huper,
    show (fun x ↦ ⟪∇ u x, ∇ v x⟫_ℝ) = fun x ↦ ⟪∇ v x, ∇ u x⟫_ℝ from
      funext fun _ ↦ real_inner_comm _ _]
/-- Skew-symmetry of incompressible streamfunction advection on $\Omega = [0, 2\pi]^2$:
$\int_\Omega (\nabla^\perp \psi \cdot \nabla g) h\,dx =
-\int_\Omega g (\nabla^\perp \psi \cdot \nabla h)\,dx$. -/
theorem torusIntegral_perpGrad_convection_skew {ψ g h : Vec2 → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (hψper : IsDoublyTwoPiPeriodic ψ) (hgper : IsDoublyTwoPiPeriodic g)
    (hhper : IsDoublyTwoPiPeriodic h) :
    torusIntegral (fun x ↦ ⟪perpGrad ψ x, ∇ g x⟫_ℝ * h x) =
      -torusIntegral (fun x ↦ g x * ⟪perpGrad ψ x, ∇ h x⟫_ℝ) := by
  have hp_cd := contDiff_one_perpGrad hψ
  have hfψ := isDoublyTwoPiPeriodic_fderiv hψper
  have hibp := torusIntegral_pointwiseDiv_mul hp_cd (hg.mul hh)
    ⟨fun x ↦ by simp only [perpGrad_def, hfψ.1 x], fun x ↦ by simp only [perpGrad_def, hfψ.2 x]⟩
    ⟨fun x ↦ by simp [hgper.1 x, hhper.1 x], fun x ↦ by simp [hgper.2 x, hhper.2 x]⟩
  rw [show (fun x ↦ TauCeti.PDE.pointwiseDiv (perpGrad ψ) x * (g x * h x)) = fun _ ↦ 0 from
    funext fun x ↦ by rw [(isClassicalDivergenceFreeOn_perpGrad hψ).2 x trivial, zero_mul],
    torusIntegral_zero] at hibp
  have hleib : (fun x ↦ ⟪perpGrad ψ x, ∇ (fun y ↦ g y * h y) x⟫_ℝ) =
      fun x ↦ ⟪perpGrad ψ x, ∇ g x⟫_ℝ * h x + g x * ⟪perpGrad ψ x, ∇ h x⟫_ℝ := funext fun x ↦ by
    have hfgh : fderiv ℝ (fun y ↦ g y * h y) x = g x • fderiv ℝ h x + h x • fderiv ℝ g x :=
      ((hg.differentiable one_ne_zero x).hasFDerivAt.mul
        (hh.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [inner_vec2_eq, inner_vec2_eq, inner_vec2_eq, gradient_apply_zero, gradient_apply_one,
      gradient_apply_zero, gradient_apply_one, gradient_apply_zero, gradient_apply_one, hfgh]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  rw [hleib, torusIntegral_add (f := fun x ↦ ⟪perpGrad ψ x, ∇ g x⟫_ℝ * h x)
    (g := fun x ↦ g x * ⟪perpGrad ψ x, ∇ h x⟫_ℝ)
    ((hp_cd.continuous.inner (continuous_gradient hg)).mul hh.continuous)
    (hg.continuous.mul (hp_cd.continuous.inner (continuous_gradient hh)))] at hibp
  linarith
/-- Periodic integration by parts between `perpGrad` and `perpDiv` on $\Omega = [0, 2\pi]^2$:
$\int_\Omega \langle \nabla^\perp \psi', F \rangle\,dx =
-\int_\Omega \psi' (\nabla^\perp \cdot F)\,dx$. -/
theorem torusIntegral_perpGrad_mul_eq_neg_perpDiv {ψ' : Vec2 → ℝ} {F : Vec2 → Vec2}
    (hψ' : ContDiff ℝ 1 ψ') (hF : ContDiff ℝ 1 F)
    (hψ'per : IsDoublyTwoPiPeriodic ψ') (hFper : IsDoublyTwoPiPeriodic F) :
    torusIntegral (fun x ↦ ⟪perpGrad ψ' x, F x⟫_ℝ) =
      -torusIntegral (fun x ↦ ψ' x * perpDiv F x) := by
  let V : Vec2 → Vec2 := fun x ↦ vec2Mk (-(F x 1)) (F x 0)
  have hF0 : ContDiff ℝ 1 (fun x ↦ F x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hF
  have hF1 : ContDiff ℝ 1 (fun x ↦ F x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hF
  have hV : ContDiff ℝ 1 V := (contDiff_vec2Mk.of_le le_top).comp (hF1.neg.prodMk hF0)
  have hibp := torusIntegral_pointwiseDiv_mul hV hψ'
    ⟨fun x ↦ by simp [V, hFper.1 x], fun x ↦ by simp [V, hFper.2 x]⟩ hψ'per
  have h1 : (fun x ↦ ⟪perpGrad ψ' x, F x⟫_ℝ) = fun x ↦ ⟪V x, ∇ ψ' x⟫_ℝ := funext fun x ↦ by
    rw [inner_vec2_eq, inner_vec2_eq, perpGrad_def, gradient_apply_zero, gradient_apply_one]
    simp [V]; ring
  have h2 : (fun x ↦ TauCeti.PDE.pointwiseDiv V x * ψ' x) = fun x ↦ ψ' x * perpDiv F x :=
    funext fun x ↦ by
      rw [pointwiseDiv_vec2_eq (hV.differentiable one_ne_zero x), perpDiv_def]
      have hneg : fderiv ℝ (fun y ↦ V y 0) x = -fderiv ℝ (fun y ↦ F y 1) x := by
        change fderiv ℝ (fun y ↦ -(F y 1)) x = _; exact fderiv_neg
      have h0' : (fun y ↦ V y 1) = fun y ↦ F y 0 := rfl
      rw [hneg, h0', neg_apply]; ring
  rw [h1]; linarith [h2 ▸ hibp]

end PeriodicCalculus

section ClosurePDE

/-- LES filter width $\eta := 2\pi / k_c$ associated with cutoff wavenumber $k_c$. -/
def lesFilterWidth (kc : ℝ) : ℝ := 2 * Real.pi / kc
theorem lesFilterWidth_def (kc : ℝ) : lesFilterWidth kc = 2 * Real.pi / kc := by rfl
/-- Base dimensional prefactor $\eta^3 \sqrt{s} + \nu_0$ in the eddy-viscosity ansatz. -/
def eddyViscosityBase (η ν₀ s : ℝ) : ℝ := η ^ 3 * Real.sqrt s + ν₀
theorem eddyViscosityBase_def (η ν₀ s) : eddyViscosityBase η ν₀ s = η ^ 3 * Real.sqrt s + ν₀ := by
  rfl
/-- Smagorinsky-type state-dependent eddy viscosity
$\nu(s; \varphi) := (\eta^3 \sqrt{s} + \nu_0)\,\varphi(s / s_{\max})$. -/
def eddyViscosity (η ν₀ smax : ℝ) (φ : ℝ → ℝ) (s : ℝ) : ℝ := eddyViscosityBase η ν₀ s * φ (s / smax)
theorem eddyViscosity_def (η ν₀ smax φ s) :
    eddyViscosity η ν₀ smax φ s = eddyViscosityBase η ν₀ s * φ (s / smax) := by rfl
/-- Classical 2D Leith eddy viscosity $\nu_L(s) := (C_L k_c)^3 \sqrt{s}$. -/
def leithViscosity (CL kc s : ℝ) : ℝ := (CL * kc) ^ 3 * Real.sqrt s
theorem leithViscosity_def (CL kc s) : leithViscosity CL kc s = (CL * kc) ^ 3 * Real.sqrt s := by
  rfl
/-- Leith-type eddy-viscosity perturbation $\nu'(s) = \nu_L(s) = (C_L k_c)^3 \sqrt{s}$. -/
def closurePerturbLeith (CL kc s : ℝ) : ℝ := leithViscosity CL kc s
theorem closurePerturbLeith_def (CL kc s) : closurePerturbLeith CL kc s = leithViscosity CL kc s :=
  by rfl
/-- Exponential eddy-viscosity perturbation $\nu'(s) = \exp(-2s / 30)$. -/
def closurePerturbExp (s : ℝ) : ℝ := Real.exp (-2 * s / 30)
theorem closurePerturbExp_def (s : ℝ) : closurePerturbExp s = Real.exp (-2 * s / 30) := by rfl
/-- Reduction of `eddyViscosity` at $\nu_0 = 0, \varphi \equiv 1$ to $(2\pi)^3 \sqrt{s}$ at
$k_c = 1$, and Leith recovery via $\varphi(\sigma) \equiv (C_L k_c / \eta)^3 \in \mathcal{S}$. -/
theorem eddyViscosity_eq_leithViscosity {η : ℝ} (hη : η ≠ 0) (CL kc smax s : ℝ) :
    eddyViscosity (lesFilterWidth 1) 0 smax (fun _ ↦ 1) s = (2 * Real.pi) ^ 3 * Real.sqrt s ∧
      (fun _ : ℝ ↦ (CL * kc / η) ^ 3) ∈ closureControlSubmodule ∧
      eddyViscosity η 0 smax (fun _ ↦ (CL * kc / η) ^ 3) s = leithViscosity CL kc s := by
  refine ⟨by simp [eddyViscosity_def, eddyViscosityBase_def, lesFilterWidth_def],
    const_mem_closureControlSubmodule _, ?_⟩
  rw [eddyViscosity_def, eddyViscosityBase_def, leithViscosity_def, add_zero]; field_simp [hη]
/-- Physical dissipativity characterization: $0 < \nu(s; \varphi) \iff 0 < \varphi(s / s_{\max})$
for $\eta \ge 0$ and $\nu_0 > 0$. -/
theorem eddyViscosity_pos_iff {η ν₀ smax s : ℝ} (hη : 0 ≤ η) (hν₀ : 0 < ν₀) (φ : ℝ → ℝ) :
    0 < eddyViscosity η ν₀ smax φ s ↔ 0 < φ (s / smax) := by
  rw [eddyViscosity_def, eddyViscosityBase_def]
  exact mul_pos_iff_of_pos_left
    (add_pos_of_nonneg_of_pos (mul_nonneg (pow_nonneg hη 3) (Real.sqrt_nonneg s)) hν₀)
/-- Energy-injection sign characterization: $\nu(s; \varphi) < 0 \iff \varphi(s / s_{\max}) < 0$
for $\eta \ge 0$ and $\nu_0 > 0$. -/
theorem eddyViscosity_neg_iff {η ν₀ smax s : ℝ} (hη : 0 ≤ η) (hν₀ : 0 < ν₀) (φ : ℝ → ℝ) :
    eddyViscosity η ν₀ smax φ s < 0 ↔ φ (s / smax) < 0 := by
  rw [eddyViscosity_def, eddyViscosityBase_def]
  have hb := add_pos_of_nonneg_of_pos (mul_nonneg (pow_nonneg hη 3) (Real.sqrt_nonneg s)) hν₀
  exact ⟨fun h ↦ neg_of_mul_neg_right h hb.le, fun h ↦ mul_neg_of_pos_of_neg hb h⟩

/-- Classical solution predicate for the 2D doubly $2\pi$-periodic incompressible Navier–Stokes
vorticity-streamfunction equations on $[0, T] \times \Omega$. -/
def SolvesNavierStokes2DVorticity (T νN α : ℝ) (fw w₀ : Vec2 → ℝ) (w ψ : ℝ → Vec2 → ℝ) : Prop :=
  0 < T ∧ (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (w t) ∧ ContDiff ℝ 2 (ψ t) ∧
      IsDoublyTwoPiPeriodic (w t) ∧ IsDoublyTwoPiPeriodic (ψ t)) ∧
    (∀ x : Vec2, ContDiffOn ℝ 1 (fun t ↦ w t x) (Icc 0 T)) ∧
    (∀ t ∈ Ioc 0 T, ∀ x : Vec2, derivWithin (fun s ↦ w s x) (Icc 0 T) t +
      ⟪perpGrad (ψ t) x, ∇ (w t) x⟫_ℝ = νN * Δ (w t) x - α * w t x + fw x) ∧
    (∀ t ∈ Ioc 0 T, ∀ x : Vec2, Δ (ψ t) x = -w t x) ∧ (∀ x : Vec2, w 0 x = w₀ x)
theorem solvesNavierStokes2DVorticity_def (T νN α : ℝ) (fw w₀ : Vec2 → ℝ) (w ψ : ℝ → Vec2 → ℝ) :
    SolvesNavierStokes2DVorticity T νN α fw w₀ w ψ ↔
      0 < T ∧ (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (w t) ∧ ContDiff ℝ 2 (ψ t) ∧
          IsDoublyTwoPiPeriodic (w t) ∧ IsDoublyTwoPiPeriodic (ψ t)) ∧
        (∀ x : Vec2, ContDiffOn ℝ 1 (fun t ↦ w t x) (Icc 0 T)) ∧
        (∀ t ∈ Ioc 0 T, ∀ x : Vec2, derivWithin (fun s ↦ w s x) (Icc 0 T) t +
          ⟪perpGrad (ψ t) x, ∇ (w t) x⟫_ℝ = νN * Δ (w t) x - α * w t x + fw x) ∧
        (∀ t ∈ Ioc 0 T, ∀ x : Vec2, Δ (ψ t) x = -w t x) ∧ (∀ x : Vec2, w 0 x = w₀ x) := by rfl

/-- Classical solution predicate for the filtered 2D LES vorticity-streamfunction equations with
state-dependent eddy viscosity $\nu(\|\nabla \tilde{\omega}\|^2; \varphi)$ on $[0, T] \times
\Omega$. -/
def SolvesLES2DVorticity (T νN α η ν₀ smax : ℝ)
    (filterOp : (Vec2 → ℝ) → (Vec2 → ℝ)) (filterVecOp : (Vec2 → Vec2) → (Vec2 → Vec2))
    (fw tw₀ : Vec2 → ℝ) (φ : ℝ → ℝ) (tw tψ : ℝ → Vec2 → ℝ) : Prop :=
  0 < T ∧ 0 < smax ∧ (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (tw t) ∧ ContDiff ℝ 2 (tψ t) ∧
      IsDoublyTwoPiPeriodic (tw t) ∧ IsDoublyTwoPiPeriodic (tψ t)) ∧
    (∀ x : Vec2, ContDiffOn ℝ 1 (fun t ↦ tw t x) (Icc 0 T)) ∧
    (∀ t ∈ Ioc 0 T, Differentiable ℝ (filterVecOp fun y ↦
      (νN + eddyViscosity η ν₀ smax φ (‖∇ (tw t) y‖ ^ 2)) • ∇ (tw t) y)) ∧
    (∀ t ∈ Ioc 0 T, ∀ x : Vec2, derivWithin (fun s ↦ tw s x) (Icc 0 T) t +
      filterOp (fun y ↦ ⟪perpGrad (tψ t) y, ∇ (tw t) y⟫_ℝ) x =
      TauCeti.PDE.pointwiseDiv (filterVecOp fun y ↦
        (νN + eddyViscosity η ν₀ smax φ (‖∇ (tw t) y‖ ^ 2)) • ∇ (tw t) y) x - α * tw t x + fw x) ∧
    (∀ t ∈ Ioc 0 T, ∀ x : Vec2, Δ (tψ t) x = -tw t x) ∧ (∀ x : Vec2, tw 0 x = tw₀ x)
theorem solvesLES2DVorticity_def (T νN α η ν₀ smax : ℝ)
    (filterOp : (Vec2 → ℝ) → (Vec2 → ℝ)) (filterVecOp : (Vec2 → Vec2) → (Vec2 → Vec2))
    (fw tw₀ : Vec2 → ℝ) (φ : ℝ → ℝ) (tw tψ : ℝ → Vec2 → ℝ) :
    SolvesLES2DVorticity T νN α η ν₀ smax filterOp filterVecOp fw tw₀ φ tw tψ ↔
      0 < T ∧ 0 < smax ∧ (∀ t ∈ Icc 0 T, ContDiff ℝ 2 (tw t) ∧ ContDiff ℝ 2 (tψ t) ∧
          IsDoublyTwoPiPeriodic (tw t) ∧ IsDoublyTwoPiPeriodic (tψ t)) ∧
        (∀ x : Vec2, ContDiffOn ℝ 1 (fun t ↦ tw t x) (Icc 0 T)) ∧
        (∀ t ∈ Ioc 0 T, Differentiable ℝ (filterVecOp fun y ↦
          (νN + eddyViscosity η ν₀ smax φ (‖∇ (tw t) y‖ ^ 2)) • ∇ (tw t) y)) ∧
        (∀ t ∈ Ioc 0 T, ∀ x : Vec2, derivWithin (fun s ↦ tw s x) (Icc 0 T) t +
          filterOp (fun y ↦ ⟪perpGrad (tψ t) y, ∇ (tw t) y⟫_ℝ) x =
          TauCeti.PDE.pointwiseDiv (filterVecOp fun y ↦
            (νN + eddyViscosity η ν₀ smax φ (‖∇ (tw t) y‖ ^ 2)) • ∇ (tw t) y) x -
            α * tw t x + fw x) ∧
        (∀ t ∈ Ioc 0 T, ∀ x : Vec2, Δ (tψ t) x = -tw t x) ∧ (∀ x : Vec2, tw 0 x = tw₀ x) := by rfl

/-- Unfiltered specialization (`filterOp = id`, `filterVecOp = id`) of `SolvesLES2DVorticity`. -/
def SolvesUnfilteredLES2D (T νN α η ν₀ smax : ℝ)
    (fw tw₀ : Vec2 → ℝ) (φ : ℝ → ℝ) (tw tψ : ℝ → Vec2 → ℝ) : Prop :=
  SolvesLES2DVorticity T νN α η ν₀ smax id id fw tw₀ φ tw tψ
theorem solvesUnfilteredLES2D_def (T νN α η ν₀ smax fw tw₀ φ tw tψ) :
    SolvesUnfilteredLES2D T νN α η ν₀ smax fw tw₀ φ tw tψ ↔
      SolvesLES2DVorticity T νN α η ν₀ smax id id fw tw₀ φ tw tψ := by rfl
/-- Instantaneous 2D enstrophy $\mathcal{E}(t) := \frac{1}{2} \int_\Omega w(t, x)^2\,dx$. -/
def enstrophy2D (w : ℝ → Vec2 → ℝ) (t : ℝ) : ℝ := (1 / 2 : ℝ) * torusIntegral (fun x ↦ (w t x) ^ 2)
theorem enstrophy2D_def (w t) :
    enstrophy2D w t = (1 / 2 : ℝ) * torusIntegral (fun x ↦ (w t x) ^ 2) := by rfl
/-- Instantaneous 2D palinstrophy $\mathcal{P}(t) := \frac{1}{2} \int_\Omega \|\nabla w\|^2\,dx$. -/
def palinstrophy2D (w : ℝ → Vec2 → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * torusIntegral (fun x ↦ ‖∇ (w t) x‖ ^ 2)
theorem palinstrophy2D_def (w t) :
    palinstrophy2D w t = (1 / 2 : ℝ) * torusIntegral (fun x ↦ ‖∇ (w t) x‖ ^ 2) := by rfl
/-- Characteristic eddy turnover time
$t_e := \left(\left(\int_0^T \mathcal{E}(t)\,dt\right) / (8\pi^2 T)\right)^{-1/2}$. -/
def eddyTurnoverTime (T : ℝ) (w : ℝ → Vec2 → ℝ) : ℝ :=
  ((∫ t in (0 : ℝ)..T, enstrophy2D w t) / (8 * Real.pi ^ 2 * T)) ^ (-(1 / 2 : ℝ))
theorem eddyTurnoverTime_def (T w) : eddyTurnoverTime T w =
    ((∫ t in (0 : ℝ)..T, enstrophy2D w t) / (8 * Real.pi ^ 2 * T)) ^ (-(1 / 2 : ℝ)) := by rfl
/-- Palinstrophy-matching error objective functional $\mathcal{J}(\varphi)$. -/
def closureObjective (T D : ℝ) (Ptarget : ℝ → ℝ) (tw : ℝ → Vec2 → ℝ) : ℝ :=
  (1 / (2 * D)) * ∫ t in (0 : ℝ)..T, (Ptarget t - palinstrophy2D tw t) ^ 2
theorem closureObjective_def (T D Ptarget tw) : closureObjective T D Ptarget tw =
    (1 / (2 * D)) * ∫ t in (0 : ℝ)..T, (Ptarget t - palinstrophy2D tw t) ^ 2 := by rfl
/-- Time-averaged LES enstrophy $[\widetilde{\mathcal{E}}(\cdot; \varphi)]_T$. -/
def closureAvgEnstrophy (T : ℝ) (tw : ℝ → Vec2 → ℝ) : ℝ := timeAvg T (enstrophy2D tw)
theorem closureAvgEnstrophy_def (T tw) : closureAvgEnstrophy T tw = timeAvg T (enstrophy2D tw) := by
  rfl
/-- Nonlinear enstrophy-constraint manifold $\mathcal{M} \subset \mathcal{S}$. -/
def closureEnstrophyManifold (T E₀ : ℝ) (twSol : (ℝ → ℝ) → (ℝ → Vec2 → ℝ)) : Set (ℝ → ℝ) :=
  {φ ∈ closureControlSubmodule | closureAvgEnstrophy T (twSol φ) = E₀}
@[simp, grind =] theorem mem_closureEnstrophyManifold_iff (T E₀ twSol φ) :
    φ ∈ closureEnstrophyManifold T E₀ twSol ↔
      φ ∈ closureControlSubmodule ∧ closureAvgEnstrophy T (twSol φ) = E₀ := by rfl
/-- Unconstrained optimal closure problem over $\mathcal{S}$. -/
def IsOptimalClosureUnconstrained (T D : ℝ) (Ptarget : ℝ → ℝ)
    (twSol : (ℝ → ℝ) → (ℝ → Vec2 → ℝ)) (φ₀ : ℝ → ℝ) : Prop :=
  φ₀ ∈ closureControlSubmodule ∧ ∀ φ ∈ closureControlSubmodule,
    closureObjective T D Ptarget (twSol φ₀) ≤ closureObjective T D Ptarget (twSol φ)
theorem isOptimalClosureUnconstrained_def (T D Ptarget twSol φ₀) :
    IsOptimalClosureUnconstrained T D Ptarget twSol φ₀ ↔
      φ₀ ∈ closureControlSubmodule ∧ ∀ φ ∈ closureControlSubmodule,
        closureObjective T D Ptarget (twSol φ₀) ≤ closureObjective T D Ptarget (twSol φ) := by rfl
/-- Equivalence between `IsOptimalClosureUnconstrained` and `IsGlobalMinimizerC` ($m = 0$). -/
theorem isOptimalClosureUnconstrained_iff_isGlobalMinimizerC (T D : ℝ) (Ptarget : ℝ → ℝ)
    (twSol : (ℝ → ℝ) → (ℝ → Vec2 → ℝ)) (φ₀ : closureControlSubmodule) :
    IsOptimalClosureUnconstrained T D Ptarget twSol φ₀.1 ↔
      IsGlobalMinimizerC (fun tw (_ : closureControlSubmodule) ↦ closureObjective T D Ptarget tw)
        (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 0)))
        (fun φ : closureControlSubmodule ↦ twSol φ.1) φ₀ := by
  rw [isOptimalClosureUnconstrained_def, isGlobalMinimizerC_iff]
  simp [φ₀.2, mem_constraintManifold_iff, reducedObjective_apply, Subtype.forall]
/-- Enstrophy-constrained optimal closure problem over $\mathcal{M} \subset \mathcal{S}$. -/
def IsOptimalClosureConstrained (T D E₀ : ℝ) (Ptarget : ℝ → ℝ)
    (twSol : (ℝ → ℝ) → (ℝ → Vec2 → ℝ)) (φ₀ : ℝ → ℝ) : Prop :=
  φ₀ ∈ closureEnstrophyManifold T E₀ twSol ∧ ∀ φ ∈ closureEnstrophyManifold T E₀ twSol,
    closureObjective T D Ptarget (twSol φ₀) ≤ closureObjective T D Ptarget (twSol φ)
theorem isOptimalClosureConstrained_def (T D E₀ Ptarget twSol φ₀) :
    IsOptimalClosureConstrained T D E₀ Ptarget twSol φ₀ ↔
      φ₀ ∈ closureEnstrophyManifold T E₀ twSol ∧ ∀ φ ∈ closureEnstrophyManifold T E₀ twSol,
        closureObjective T D Ptarget (twSol φ₀) ≤ closureObjective T D Ptarget (twSol φ) := by rfl
/-- Equivalence between `IsOptimalClosureConstrained` and `IsGlobalMinimizerC` ($m = 1$). -/
theorem isOptimalClosureConstrained_iff_isGlobalMinimizerC (T D E₀ : ℝ) (Ptarget : ℝ → ℝ)
    (twSol : (ℝ → ℝ) → (ℝ → Vec2 → ℝ)) (φ₀ : closureControlSubmodule) :
    IsOptimalClosureConstrained T D E₀ Ptarget twSol φ₀.1 ↔
      IsGlobalMinimizerC (fun tw (_ : closureControlSubmodule) ↦ closureObjective T D Ptarget tw)
        (fun tw _ ↦ (closureAvgEnstrophy T tw - E₀) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        (fun φ : closureControlSubmodule ↦ twSol φ.1) φ₀ := by
  have hzero : ∀ r : ℝ, (r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 0 ↔ r = 0 := fun r ↦
    ⟨fun h ↦ by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h,
      fun h ↦ by simp [h]⟩
  rw [isOptimalClosureConstrained_def, isGlobalMinimizerC_iff]
  simp [mem_closureEnstrophyManifold_iff, φ₀.2, mem_constraintManifold_iff, hzero, sub_eq_zero,
    reducedObjective_apply, Subtype.forall]

end ClosurePDE

section KolmogorovMode

/-- Single-wavenumber Kolmogorov vorticity/streamfunction mode $w_\lambda(t, x) := e^{-\lambda t}
\cos(x_0)$. -/
def kolmogorovVorticity (lam : ℝ) (t : ℝ) (x : Vec2) : ℝ := Real.exp (-lam * t) * Real.cos (x 0)
theorem kolmogorovVorticity_def (lam t x) :
    kolmogorovVorticity lam t x = Real.exp (-lam * t) * Real.cos (x 0) := by rfl
/-- Spatial smoothness (`ContDiff ℝ ⊤`) of `kolmogorovVorticity a t`. -/
theorem contDiff_kolmogorovVorticity (a t : ℝ) : ContDiff ℝ (⊤ : ℕ∞ω) (kolmogorovVorticity a t) :=
  contDiff_const.mul (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
/-- Double $2\pi$-periodicity of `kolmogorovVorticity lam t`. -/
theorem isDoublyTwoPiPeriodic_kolmogorovVorticity (lam t : ℝ) :
    IsDoublyTwoPiPeriodic (kolmogorovVorticity lam t) :=
  ⟨fun x ↦ by simp [kolmogorovVorticity_def, Real.cos_add_two_pi],
    fun x ↦ by simp [kolmogorovVorticity_def]⟩
/-- Explicit spatial gradient $\nabla w_\lambda(t, x) = (-e^{-\lambda t} \sin(x_0), 0)$. -/
theorem gradient_kolmogorovVorticity (lam t : ℝ) (x : Vec2) :
    ∇ (kolmogorovVorticity lam t) x = vec2Mk (-Real.exp (-lam * t) * Real.sin (x 0)) 0 := by
  have hcos : HasFDerivAt (fun y : Vec2 ↦ Real.cos (y 0))
      ((-Real.sin (x 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hf := (hcos.const_mul (Real.exp (-lam * t))).fderiv
  have h0 := gradient_apply_zero (kolmogorovVorticity lam t) x
  have h1 := gradient_apply_one (kolmogorovVorticity lam t) x
  rw [show fderiv ℝ (kolmogorovVorticity lam t) x = _ from hf] at h0 h1
  rw [← vec2Mk_eta (∇ (kolmogorovVorticity lam t) x), h0, h1]; ext i; fin_cases i <;> simp [vec2Mk]
/-- Eigenfunction identity $\Delta w_\lambda(t, x) = -w_\lambda(t, x)$ for `kolmogorovVorticity`. -/
theorem laplacian_kolmogorovVorticity (lam t : ℝ) (x : Vec2) :
    Δ (kolmogorovVorticity lam t) x = -kolmogorovVorticity lam t x := by
  have hcd2 : ContDiff ℝ 2 (kolmogorovVorticity lam t) :=
    (contDiff_kolmogorovVorticity lam t).of_le le_top
  have hg : ContDiff ℝ 1 (∇ (kolmogorovVorticity lam t)) :=
    (InnerProductSpace.toDual ℝ Vec2).symm.contDiff.comp (hcd2.fderiv_right (by norm_num))
  rw [← pointwiseDiv_gradient_eq_laplacian hcd2 x,
    pointwiseDiv_vec2_eq (hg.differentiable one_ne_zero x),
    show (fun y ↦ ∇ (kolmogorovVorticity lam t) y 0) = fun y ↦ -Real.exp (-lam * t) * Real.sin (y 0)
      from funext fun y ↦ by rw [gradient_kolmogorovVorticity]; simp,
    show (fun y ↦ ∇ (kolmogorovVorticity lam t) y 1) = fun _ ↦ 0 from
      funext fun y ↦ by rw [gradient_kolmogorovVorticity]; simp]
  have hsin : HasFDerivAt (fun y : Vec2 ↦ Real.sin (y 0))
      ((Real.cos (x 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  rw [(hsin.const_mul (-Real.exp (-lam * t))).fderiv]; simp [kolmogorovVorticity_def]
/-- Divergence of a constant-scaled spatial gradient $\nabla \cdot (c \nabla u) = c \Delta u$. -/
theorem pointwiseDiv_const_smul_gradient {u : Vec2 → ℝ} (hu : ContDiff ℝ 2 u) (c : ℝ) (x : Vec2) :
    Differentiable ℝ (fun y ↦ c • ∇ u y) ∧
      TauCeti.PDE.pointwiseDiv (fun y ↦ c • ∇ u y) x = c * Δ u x := by
  have hd : Differentiable ℝ (∇ u) := ((InnerProductSpace.toDual ℝ Vec2).symm.contDiff.comp
    (hu.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  refine ⟨hd.const_smul c, ?_⟩
  rw [TauCeti.PDE.pointwiseDiv_apply, show fderiv ℝ (fun y ↦ c • ∇ u y) x = c • fderiv ℝ (∇ u) x
      from ((hd x).hasFDerivAt.const_smul c).fderiv, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.map_smul, ← TauCeti.PDE.pointwiseDiv_apply, pointwiseDiv_gradient_eq_laplacian hu x,
    smul_eq_mul]
/-- Exact unfiltered LES solution theorem for `kolmogorovVorticity (\nu_N + \nu_0 c + \alpha)`. -/
theorem solvesUnfilteredLES2D_kolmogorovVorticity {T smax : ℝ} (hT : 0 < T) (hsmax : 0 < smax)
    (νN α ν₀ c : ℝ) : let lam := νN + ν₀ * c + α
    SolvesUnfilteredLES2D T νN α 0 ν₀ smax (fun _ ↦ 0) (fun x ↦ Real.cos (x 0)) (fun _ ↦ c)
      (kolmogorovVorticity lam) (kolmogorovVorticity lam) := by
  intro lam; rw [solvesUnfilteredLES2D_def, solvesLES2DVorticity_def]
  have hcd2 : ∀ t, ContDiff ℝ 2 (kolmogorovVorticity lam t) :=
    fun t ↦ (contDiff_kolmogorovVorticity lam t).of_le le_top
  have hed : ∀ t, (fun y : Vec2 ↦ (νN + eddyViscosity 0 ν₀ smax (fun _ ↦ c)
      (‖∇ (kolmogorovVorticity lam t) y‖ ^ 2)) • ∇ (kolmogorovVorticity lam t) y) =
      fun y ↦ (νN + ν₀ * c) • ∇ (kolmogorovVorticity lam t) y := fun t ↦ by
    ext y i; simp [eddyViscosity_def, eddyViscosityBase_def]
  refine ⟨hT, hsmax, fun t _ ↦ ⟨hcd2 t, hcd2 t, isDoublyTwoPiPeriodic_kolmogorovVorticity lam t,
    isDoublyTwoPiPeriodic_kolmogorovVorticity lam t⟩, fun _ ↦
      (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
        contDiff_const).contDiffOn (s := Icc 0 T)).of_le le_top,
    fun t _ ↦ by rw [id_eq, hed t]; exact (pointwiseDiv_const_smul_gradient (hcd2 t) _ 0).1,
    fun t ht x ↦ ?_, fun t _ x ↦ laplacian_kolmogorovVorticity lam t x,
    fun x ↦ by simp [kolmogorovVorticity_def]⟩
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (-lam * Real.exp (-lam * t)) t := by
    have h1 := (Real.hasDerivAt_exp (-lam * t)).comp t ((hasDerivAt_id t).const_mul (-lam))
    rw [show Real.exp ∘ HMul.hMul (-lam) = fun s : ℝ ↦ Real.exp (-lam * s) from rfl] at h1
    convert h1 using 1; ring
  have hdw : derivWithin (fun s ↦ kolmogorovVorticity lam s x) (Icc 0 T) t =
      -lam * kolmogorovVorticity lam t x :=
    (by simpa [kolmogorovVorticity_def, mul_assoc] using
      hexp.mul_const (Real.cos (x 0)) : HasDerivAt _ _ t).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hT t (Ioc_subset_Icc_self ht))
  rw [hdw, id_eq, id_eq, inner_perpGrad_gradient_self, hed t,
    (pointwiseDiv_const_smul_gradient (hcd2 t) (νN + ν₀ * c) x).2, laplacian_kolmogorovVorticity]
  dsimp [lam]; ring
/-- Exact 2D Navier–Stokes solution theorem for `kolmogorovVorticity (\nu_N + \alpha)`. -/
theorem solvesNavierStokes2DVorticity_kolmogorovVorticity {T : ℝ} (hT : 0 < T) (νN α : ℝ) :
    let lam := νN + α
    SolvesNavierStokes2DVorticity T νN α (fun _ ↦ 0) (fun x ↦ Real.cos (x 0))
      (kolmogorovVorticity lam) (kolmogorovVorticity lam) := by
  intro lam; have hles := solvesUnfilteredLES2D_kolmogorovVorticity hT zero_lt_one νN α 0 0
  rw [solvesUnfilteredLES2D_def, solvesLES2DVorticity_def,
    show νN + 0 * 0 + α = lam by dsimp [lam]; ring] at hles
  rcases hles with ⟨_, _, hreg, htime, _, hpde, hpoiss, hic⟩
  refine ⟨hT, hreg, htime, fun t ht x ↦ ?_, hpoiss, hic⟩
  have hp := hpde t ht x
  rw [id_eq, id_eq, show (fun y : Vec2 ↦ (νN + eddyViscosity 0 0 1 (fun _ ↦ 0)
      (‖∇ (kolmogorovVorticity lam t) y‖ ^ 2)) • ∇ (kolmogorovVorticity lam t) y) =
      fun y ↦ νN • ∇ (kolmogorovVorticity lam t) y by
    ext y i; simp [eddyViscosity_def, eddyViscosityBase_def],
    (pointwiseDiv_const_smul_gradient (hreg t (Ioc_subset_Icc_self ht)).1 νN x).2] at hp
  exact hp
/-- Exact integral $\int_0^{2\pi} \cos^2(x_0)\,dx_0 = \pi$. -/
theorem integral_zero_two_pi_cos_sq :
    (∫ x₀ in (0 : ℝ)..(2 * Real.pi), Real.cos x₀ ^ 2) = Real.pi := by
  have hftc : (∫ x₀ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * x₀)) = 0 := by
    have hd : ∀ x₀ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Real.sin (2 * s)) (Real.cos (2 * x₀)) x₀ := fun x₀ _ ↦ by
      have h1 := ((Real.hasDerivAt_sin (2 * x₀)).comp x₀
        ((hasDerivAt_id x₀).const_mul 2)).const_mul (1 / 2 : ℝ)
      rw [show (fun y : ℝ ↦ (1 / 2 : ℝ) * (Real.sin ∘ HMul.hMul 2) y) =
          fun s ↦ (1 / 2 : ℝ) * Real.sin (2 * s) from rfl] at h1
      convert h1 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _),
      show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]; simp
  rw [show (fun x₀ : ℝ ↦ Real.cos x₀ ^ 2) = fun x₀ ↦ (1 : ℝ) / 2 + (1 / 2) * Real.cos (2 * x₀) from
      funext fun x₀ ↦ by linarith [Real.cos_two_mul x₀],
    intervalIntegral.integral_add (f := fun _ ↦ (1 : ℝ) / 2)
      (g := fun x₀ ↦ (1 / 2) * Real.cos (2 * x₀)) intervalIntegrable_const
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).const_mul
        (1 / 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hftc]
  simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]; ring
/-- Closed-form enstrophy of `kolmogorovVorticity`: $\mathcal{E}(t) = \pi^2 e^{-2\lambda t}$. -/
theorem enstrophy2D_kolmogorovVorticity (lam t : ℝ) :
    enstrophy2D (kolmogorovVorticity lam) t = Real.pi ^ 2 * Real.exp (-2 * lam * t) := by
  rw [enstrophy2D_def, torusIntegral_def]
  have hinner : ∀ x₀ : ℝ, (∫ x₁ in (0 : ℝ)..(2 * Real.pi),
      (kolmogorovVorticity lam t (vec2Mk x₀ x₁)) ^ 2) =
      (2 * Real.pi * Real.exp (-2 * lam * t)) * Real.cos x₀ ^ 2 := fun x₀ ↦ by
    have hconst : ∀ x₁ : ℝ, (kolmogorovVorticity lam t (vec2Mk x₀ x₁)) ^ 2 =
        Real.exp (-2 * lam * t) * Real.cos x₀ ^ 2 := fun _ ↦ by
      rw [kolmogorovVorticity_def, vec2Mk_apply_zero, mul_pow, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hconst, intervalIntegral.integral_const, smul_eq_mul]; ring
  simp_rw [hinner, intervalIntegral.integral_const_mul, integral_zero_two_pi_cos_sq]; ring
/-- Closed-form palinstrophy of `kolmogorovVorticity`: $\mathcal{P}(t) = \pi^2 e^{-2\lambda t}$. -/
theorem palinstrophy2D_kolmogorovVorticity (lam t : ℝ) :
    palinstrophy2D (kolmogorovVorticity lam) t = Real.pi ^ 2 * Real.exp (-2 * lam * t) := by
  have hcd2 : ContDiff ℝ 2 (kolmogorovVorticity lam t) :=
    (contDiff_kolmogorovVorticity lam t).of_le le_top
  have hper := isDoublyTwoPiPeriodic_kolmogorovVorticity lam t
  have hibp := torusIntegral_laplacian_mul hcd2 (hcd2.of_le (by norm_num)) hper hper
  rw [show (fun x ↦ Δ (kolmogorovVorticity lam t) x * kolmogorovVorticity lam t x) =
      fun x ↦ -(kolmogorovVorticity lam t x ^ 2) from
      funext fun x ↦ by rw [laplacian_kolmogorovVorticity, sq]; ring, torusIntegral_neg] at hibp
  rw [palinstrophy2D_def, show torusIntegral (fun x ↦ ‖∇ (kolmogorovVorticity lam t) x‖ ^ 2) =
      torusIntegral (fun x ↦ kolmogorovVorticity lam t x ^ 2) by
    rw [show (fun x ↦ ‖∇ (kolmogorovVorticity lam t) x‖ ^ 2) =
      fun x ↦ ⟪∇ (kolmogorovVorticity lam t) x, ∇ (kolmogorovVorticity lam t) x⟫_ℝ from
      funext fun _ ↦ (real_inner_self_eq_norm_sq _).symm]; linarith,
    ← enstrophy2D_def, enstrophy2D_kolmogorovVorticity]

end KolmogorovMode
end Papers.arxiv_2312_01929
