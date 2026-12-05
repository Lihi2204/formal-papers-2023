module

/- Source paper attribution (adapted work):
Title: Analysis Accelerated Mirror Descent via High-resolution ODEs
Authors: Ya-xiang Yuan and Yi Zhang
Source: arXiv:2308.03242 (v1), https://arxiv.org/abs/2308.03242
Copyright: Copyright (c) 2023 Ya-xiang Yuan and Yi Zhang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Strong

/-!
# Mirror-Map Duality, Trajectories, Lyapunov Potentials, and Dyadic Rate Lemmas

Shared convex-duality bridges, continuous-time ODE trajectories, discrete-time mirror-descent and
accelerated mirror-descent recursions, Lyapunov energy functionals, higher-order rising-factorial
and Banach-space conjugate infrastructure, and dyadic `=o[atTop]` rate lemmas for the formalization
of Ya-xiang Yuan and Yi Zhang, *Analysis Accelerated Mirror Descent via High-resolution ODEs*
(`arXiv:2308.03242v1`).

## Main declarations

- Real and constrained conjugates on Hilbert spaces: `conjugateReal`, `constrainedEReal`,
  `constrainedConjugateReal`, `lowerSemicontinuous_coe_of_convexOn_differentiable`,
  `continuous_of_convexOn_finiteDimensional`,
  `lowerSemicontinuous_coe_of_convexOn_finiteDimensional`,
  `lowerSemicontinuous_constrainedEReal`, `isStronglyConvexWith_constrainedEReal`,
  `hasGradientAt_conjugateReal`, `hasLipschitzGrad_conjugateReal`, `convexOn_conjugateReal`,
  `isCocoercive_gradient_conjugateReal`, `gradient_conjugateReal_eq_iff`,
  `gradient_conjugateReal_gradient`, `gradient_gradient_conjugateReal`, `conjugateReal_gradient_eq`,
  `hasGradientAt_constrainedConjugateReal`, `hasLipschitzGrad_constrainedConjugateReal`,
  `convexOn_constrainedConjugateReal`, `isCocoercive_gradient_constrainedConjugateReal`,
  `gradient_constrainedConjugateReal_mem`, `gradient_constrainedConjugateReal_of_forall_le`,
  `gradient_constrainedConjugateReal_of_hasGradientAt`,
  `gradient_constrainedConjugateReal_zero_of_isMinOn`,
  `sub_le_inner_sub_half_mul_norm_grad_sub_sq`.
- Trajectories, sequences, and Lyapunov functions: `IsMirrorMapSeq`, `IsMirrorFlowSol`,
  `mirrorFlowLyapunov`, `mirrorSeqLyapunov`, `IsHighResMirrorODESol`, `highResMirrorLyapunov`,
  `IsUnconstrainedAccelMirrorSeq`, `unconstrainedAccelLyapunov`, `IsConstrainedAccelMirrorSeq`,
  `IsNesterovAccelMirrorSeq`, `constrainedAccelLyapunov`.
- Higher-order mirror-descent definitions: `risingFactorial`, `IsPthStronglyConvex`,
  `banachConjugate`, `banachConjugateGrad`, `IsHigherOrderAccelStep`, `IsHigherOrderMirrorSeq`,
  `IsUnmappedHigherOrderMirrorSeq`, `higherOrderLyapunov`.
- Dyadic `=o[atTop]` convergence lemmas: `sInf_image_Icc_isLittleO_inv_pow`,
  `inf'_Iic_isLittleO_inv_pow`, `inf'_Iic_of_succ_isLittleO_inv_pow`.

## Source correspondence

Anchored to `mirror.tex` (`arXiv:2308.03242v1`):

- Section 1.2 (Notations): `conjugateReal`, `constrainedEReal`, `constrainedConjugateReal`,
  `banachConjugate`, `banachConjugateGrad`.
- Section 2: `IsMirrorMapSeq`,
  `IsMirrorFlowSol`, `mirrorFlowLyapunov`, `mirrorSeqLyapunov`.
- Section 3.1: `IsHighResMirrorODESol`, `highResMirrorLyapunov`,
  `IsNesterovAccelMirrorSeq`.
- Section 3.2: `IsUnconstrainedAccelMirrorSeq`, `unconstrainedAccelLyapunov`.
- Section 3.3: `IsConstrainedAccelMirrorSeq`, `constrainedAccelLyapunov`.
- Section 3.4: `risingFactorial`, `IsPthStronglyConvex`,
  `IsHigherOrderAccelStep`, `IsHigherOrderMirrorSeq`, `IsUnmappedHigherOrderMirrorSeq`,
  `higherOrderLyapunov`.
- Dyadic Cauchy-criterion step in `\label{cor:1}`, `\label{thm:7}`:
  `sInf_image_Icc_isLittleO_inv_pow`,
  `inf'_Iic_isLittleO_inv_pow`, `inf'_Iic_of_succ_isLittleO_inv_pow`.

## Formalization Notes

- In `\label{eq:highmirrorode}` and `\label{eq:acceleratedmirrorode2}`, the dual equation is
  written $\dot{Z} = -\frac{t}{2} \nabla f(X)$ omitting $\sigma$, whereas
  `\label{eq:acceleratedmirrorode}` includes $\sigma$: $\dot{Z} = -\frac{t\sigma}{2} \nabla f(X)$.
  `IsHighResMirrorODESol` adopts `\label{eq:acceleratedmirrorode}` so that the Lyapunov derivative
  cancellation with $t^2 \sigma (f(X(t)) - f(x^*))$ holds for arbitrary $\sigma > 0$.
- In `\label{eq:acceleratedmirror}`, the norm term in the $y_{k+1}$ subproblem is printed as
  $\|x - x_k\|^2$ instead of $\|y - x_k\|^2$ (corrected in `\label{thm:5}`);
  `IsNesterovAccelMirrorSeq` uses $\|w - x_k\|^2$ in the minimization variable $w$.
- In `\label{eq:wibisonomirrormap}`, the primal convex combination is printed as
  $x_{k+1} = \frac{p}{k+p} z_k + \frac{k}{k+p} y_k$ without the dual-to-primal mirror map
  $\nabla \varphi^*(z_k)$ used in the proof of `\label{thm:7}` (Appendix B.3). Both
  `IsHigherOrderMirrorSeq` (applying `banachConjugateGrad φ (z k)`) and
  `IsUnmappedHigherOrderMirrorSeq` (literal Hilbert-space recursion) are formalized.
-/

@[expose] public section

open Filter Set Topology
open scoped Asymptotics InnerProductSpace

namespace Papers.arxiv_2308_03242

/-! ### Real and constrained Legendre–Fenchel conjugates on inner product spaces -/

section ConstrainedEReal

variable {H : Type*}

/-- Extended-real indicator extension of $\varphi : H \to \mathbb{R}$ on $C \subseteq H$, equal to
$(\varphi(x) : \overline{\mathbb{R}})$ for $x \in C$ and $\top$ for $x \notin C$. -/
noncomputable def constrainedEReal (C : Set H) (φ : H → ℝ) (x : H) : EReal := by
  classical exact if x ∈ C then (φ x : EReal) else ⊤
/-- Definitional unfolding of `constrainedEReal`. -/
theorem constrainedEReal_def (C : Set H) (φ : H → ℝ) (x : H) :
    constrainedEReal C φ x = by classical exact if x ∈ C then (φ x : EReal) else ⊤ := rfl
/-- Value of `constrainedEReal C φ` at a point $x \in C$. -/
theorem constrainedEReal_of_mem {C : Set H} {φ : H → ℝ} {x : H} (hx : x ∈ C) :
    constrainedEReal C φ x = (φ x : EReal) := by rw [constrainedEReal_def]; classical simp [hx]
/-- Value of `constrainedEReal C φ` outside $C$. -/
theorem constrainedEReal_of_notMem {C : Set H} {φ : H → ℝ} {x : H} (hx : x ∉ C) :
    constrainedEReal C φ x = ⊤ := by rw [constrainedEReal_def]; classical simp [hx]
@[simp, grind =] theorem constrainedEReal_univ (φ : H → ℝ) :
    constrainedEReal Set.univ φ = fun x ↦ (φ x : EReal) := by
  ext x; exact constrainedEReal_of_mem (mem_univ x)
/-- `constrainedEReal C φ` never takes the value $\bot$. -/
@[simp] theorem constrainedEReal_ne_bot (C : Set H) (φ : H → ℝ) (x : H) :
    constrainedEReal C φ x ≠ ⊥ := by rw [constrainedEReal_def]; classical split_ifs <;> simp
/-- The effective domain $\{x \mid \mathrm{constrainedEReal}\,C\,\varphi\,x \neq \top\}$ is $C$. -/
@[simp] theorem constrainedEReal_ne_top_iff {C : Set H} {φ : H → ℝ} {x : H} :
    constrainedEReal C φ x ≠ ⊤ ↔ x ∈ C := by
  rw [constrainedEReal_def]; classical split_ifs with hx <;> simp [hx]
/-- Real projection of `constrainedEReal C φ x` at $x \in C$. -/
theorem toReal_constrainedEReal_of_mem {C : Set H} {φ : H → ℝ} {x : H} (hx : x ∈ C) :
    (constrainedEReal C φ x).toReal = φ x := by rw [constrainedEReal_of_mem hx, EReal.toReal_coe]
/-- When $C$ is nonempty, `constrainedEReal C φ` is a proper extended-real potential. -/
theorem isProperPotential_constrainedEReal {C : Set H} (hC : C.Nonempty) (φ : H → ℝ) :
    VariationalAnalysis.IsProperPotential (constrainedEReal C φ) := by
  obtain ⟨x₀, hx₀⟩ := hC
  exact VariationalAnalysis.isProperPotential_iff.mpr
    ⟨constrainedEReal_ne_bot C φ, x₀, constrainedEReal_ne_top_iff.mpr hx₀⟩

/-- If $C \subseteq H$ is closed and $\varphi$ is continuous on $C$, then `constrainedEReal C φ` is
lower semicontinuous on $H$. -/
theorem lowerSemicontinuous_constrainedEReal [TopologicalSpace H] {C : Set H} {φ : H → ℝ}
    (hC : IsClosed C) (hφ : ContinuousOn φ C) :
    LowerSemicontinuous (constrainedEReal C φ) := by
  intro x₀ y hy
  by_cases hx₀ : x₀ ∈ C
  · rw [constrainedEReal_of_mem hx₀] at hy
    have hcont : ContinuousWithinAt (fun x ↦ (φ x : EReal)) C x₀ :=
      continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt (hφ x₀ hx₀)
    have hev : ∀ᶠ x in 𝓝[C] x₀, y < (φ x : EReal) := hcont.eventually (isOpen_Ioi.mem_nhds hy)
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with x hx
    by_cases hmem : x ∈ C
    · rw [constrainedEReal_of_mem hmem]; exact hx hmem
    · rw [constrainedEReal_of_notMem hmem]; exact hy.trans_le le_top
  · rw [constrainedEReal_of_notMem hx₀] at hy
    filter_upwards [hC.isOpen_compl.mem_nhds hx₀] with x hx
    rw [constrainedEReal_of_notMem hx]; exact hy

end ConstrainedEReal

section InnerProductConjugates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Real-valued Legendre–Fenchel conjugate
$\varphi^*(z) = \bigl(\sup_{x \in H} (\langle x, z \rangle - \varphi(x))\bigr).\mathrm{toReal}$ of
$\varphi : H \to \mathbb{R}$ on a real inner product space $H$. -/
noncomputable def conjugateReal (φ : H → ℝ) (z : H) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (φ x : EReal)) z).toReal
/-- Definitional unfolding of `conjugateReal`. -/
theorem conjugateReal_def (φ : H → ℝ) (z : H) :
    conjugateReal φ z =
      (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (φ x : EReal)) z).toReal := rfl
@[simp, grind =] theorem conjugateReal_apply (φ : H → ℝ) (z : H) :
    conjugateReal φ z =
      (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (φ x : EReal)) z).toReal := rfl

/-- Real-valued constrained Legendre–Fenchel conjugate
$\varphi_C^*(z) = \bigl(\sup_{x \in C} (\langle x, z \rangle - \varphi(x))\bigr).\mathrm{toReal}$
of $\varphi : H \to \mathbb{R}$ over $C \subseteq H$. -/
noncomputable def constrainedConjugateReal (C : Set H) (φ : H → ℝ) (z : H) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ H) (constrainedEReal C φ) z).toReal
/-- Definitional unfolding of `constrainedConjugateReal`. -/
theorem constrainedConjugateReal_def (C : Set H) (φ : H → ℝ) (z : H) :
    constrainedConjugateReal C φ z =
      (TauCeti.fenchelConjugate (innerₗ H) (constrainedEReal C φ) z).toReal := rfl
@[simp, grind =] theorem constrainedConjugateReal_univ (φ : H → ℝ) :
    constrainedConjugateReal Set.univ φ = conjugateReal φ := by
  ext z; simp [constrainedConjugateReal_def]

/-- Every Fréchet-differentiable globally convex function $\varphi : H \to \mathbb{R}$ is lower
semicontinuous when coerced to $\overline{\mathbb{R}}$. -/
theorem lowerSemicontinuous_coe_of_convexOn_differentiable {φ : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hdiff : Differentiable ℝ φ) :
    LowerSemicontinuous (fun x ↦ (φ x : EReal)) := by
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (hdiff x).hasFDerivAt.hasFDerivWithinAt)).mp hconv
  intro x₀ y hy
  let ℓ : H → ℝ := fun x ↦ φ x₀ + fderiv ℝ φ x₀ (x - x₀)
  have hℓ_cont : Continuous (fun x ↦ (ℓ x : EReal)) :=
    continuous_coe_real_ereal.comp
      (continuous_const.add ((fderiv ℝ φ x₀).continuous.comp (continuous_id.sub continuous_const)))
  have hy' : y < (ℓ x₀ : EReal) := by simpa [ℓ] using hy
  filter_upwards [hℓ_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds hy')] with x hx
  exact hx.trans_le (EReal.coe_le_coe_iff.mpr (htan x (mem_univ x) x₀ (mem_univ x₀)))

/-- Every globally convex function on a finite-dimensional real inner product space is continuous.
-/
theorem continuous_of_convexOn_finiteDimensional [FiniteDimensional ℝ H] {φ : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) : Continuous φ := by
  have hc := hconv.continuousOn_interior; rwa [interior_univ, continuousOn_univ] at hc
/-- Every globally convex function on a finite-dimensional real inner product space is lower
semicontinuous when coerced to $\overline{\mathbb{R}}$. -/
theorem lowerSemicontinuous_coe_of_convexOn_finiteDimensional [FiniteDimensional ℝ H] {φ : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) : LowerSemicontinuous (fun x ↦ (φ x : EReal)) :=
  (continuous_coe_real_ereal.comp
    (continuous_of_convexOn_finiteDimensional hconv)).lowerSemicontinuous

/-- If $\varphi$ is $\sigma$-strongly convex on $C$, then `constrainedEReal C φ` is
$\sigma$-strongly convex in the extended-real sense. -/
theorem isStronglyConvexWith_constrainedEReal {C : Set H} {σ : ℝ} {φ : H → ℝ}
    (hφ : StrongConvexOn C σ φ) :
    VariationalAnalysis.IsStronglyConvexWith σ (constrainedEReal C φ) := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn (constrainedEReal_ne_bot C φ)]
  have hdom : {x : H | constrainedEReal C φ x ≠ ⊤} = C := by
    ext x; exact constrainedEReal_ne_top_iff
  rw [hdom]; refine ⟨hφ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩; dsimp only
  rw [toReal_constrainedEReal_of_mem (hφ.1 hx hy ha hb hab),
    toReal_constrainedEReal_of_mem hx, toReal_constrainedEReal_of_mem hy]
  exact hφ.2 hx hy ha hb hab

/-- Co-coercive step inequality for a convex $\sigma^{-1}$-smooth potential ($\sigma > 0$):
$\psi(z_1) - \psi(z_2) \le \langle z_1 - z_2, g(z_1) \rangle -
\frac{\sigma}{2} \|g(z_1) - g(z_2)\|^2$. -/
theorem sub_le_inner_sub_half_mul_norm_grad_sub_sq {σ : ℝ} {ψ : H → ℝ} {g : H → H}
    (hσ : 0 < σ) (hψ : ConvexOn ℝ Set.univ ψ) (hLip : TauCeti.HasLipschitzGrad σ⁻¹ ψ g)
    (z₁ z₂ : H) :
    ψ z₁ - ψ z₂ ≤ ⟪z₁ - z₂, g z₁⟫_ℝ - (σ / 2) * ‖g z₁ - g z₂‖ ^ 2 := by
  let ψAux : H → ℝ := fun w ↦ ψ w - ⟪g z₁, w⟫_ℝ
  have hAux_lip : TauCeti.HasLipschitzGrad σ⁻¹ ψAux (fun w ↦ g w - g z₁) := by
    rw [TauCeti.hasLipschitzGrad_iff]; refine ⟨hLip.nonneg, fun w ↦ ?_, fun u v ↦ ?_⟩
    · have hsub := (hLip.hasFDerivAt w).sub (innerSL ℝ (g z₁)).hasFDerivAt
      rwa [show innerSL ℝ (g w) - innerSL ℝ (g z₁) = innerSL ℝ (g w - g z₁) by ext v; simp] at hsub
    · rw [show (g u - g z₁) - (g v - g z₁) = g u - g v by abel]; exact hLip.lipschitz u v
  have hAux_min : IsMinOn ψAux Set.univ z₁ := fun w _ ↦ by
    change ψ z₁ - ⟪g z₁, z₁⟫_ℝ ≤ ψ w - ⟪g z₁, w⟫_ℝ
    have htan := hψ.add_inner_le_of_hasFDerivAt (hLip.hasFDerivAt z₁) w
    rw [inner_sub_right] at htan; linarith
  have hbound := hAux_lip.norm_grad_sq_le_two_mul_sub_of_isMin hAux_min z₂
  have hdiff_eq : ψAux z₂ - ψAux z₁ = ψ z₂ - ψ z₁ + ⟪z₁ - z₂, g z₁⟫_ℝ := by
    dsimp only [ψAux]; rw [real_inner_comm (g z₁) (z₁ - z₂), inner_sub_right]; ring
  rw [hdiff_eq, norm_sub_rev (g z₂) (g z₁)] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ σ / 2)
  have hcancel : (σ / 2) * (2 * σ⁻¹ * (ψ z₂ - ψ z₁ + ⟪z₁ - z₂, g z₁⟫_ℝ)) =
      ψ z₂ - ψ z₁ + ⟪z₁ - z₂, g z₁⟫_ℝ := by field_simp [hσ.ne']
  linarith

end InnerProductConjugates

/-! ### Complete Hilbert-space conjugate duality bridges -/

section CompleteConjugates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma toDual_eq_innerSL (v : H) : InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
  ext w; simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

private lemma conjugateReal_duality_bundle {σ : ℝ} {φ : H → ℝ} (hσ : 0 < σ)
    (hstr : StrongConvexOn Set.univ σ φ) (hlsc : LowerSemicontinuous (fun x ↦ (φ x : EReal))) :
    (∀ z : H, TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (φ x : EReal)) z ≠ ⊤) ∧
      (∀ z : H, HasGradientAt (conjugateReal φ) (gradient (conjugateReal φ) z) z) ∧
      TauCeti.HasLipschitzGrad σ⁻¹ (conjugateReal φ) (gradient (conjugateReal φ)) ∧
      (∀ z : H, TauCeti.subdifferential (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (φ x : EReal))) z =
          {gradient (conjugateReal φ) z}) ∧
      IsCocoercive σ (gradient (conjugateReal φ)) := by
  have hprop : VariationalAnalysis.IsProperPotential (fun x ↦ (φ x : EReal)) :=
    VariationalAnalysis.isProperPotential_iff.mpr
      ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hstrE : VariationalAnalysis.IsStronglyConvexWith σ (fun x ↦ (φ x : EReal)) :=
    VariationalAnalysis.isStronglyConvexWith_coe_iff.mpr hstr
  have hconv : Convex ℝ {p : H × ℝ | (φ p.1 : EReal) ≤ p.2} := hstrE.convex_epigraph hσ.le
  have hspec := VariationalAnalysis.isStronglyConvexWith_fenchelConjugate_gradient_spec
    hprop hconv hlsc hσ hstrE
  dsimp only at hspec
  rw [show (fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (φ x : EReal)) y).toReal) =
      conjugateReal φ from (funext (conjugateReal_def φ)).symm] at hspec
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1⟩

/-- If $\varphi : H \to \mathbb{R}$ is $\sigma$-strongly convex ($\sigma > 0$) and extended-real
lower semicontinuous on a real Hilbert space $H$, then `conjugateReal φ` is everywhere Fréchet
differentiable with gradient `gradient (conjugateReal φ)`. -/
theorem hasGradientAt_conjugateReal {σ : ℝ} {φ : H → ℝ} (hσ : 0 < σ)
    (hstr : StrongConvexOn Set.univ σ φ) (hlsc : LowerSemicontinuous (fun x ↦ (φ x : EReal)))
    (z : H) : HasGradientAt (conjugateReal φ) (gradient (conjugateReal φ) z) z :=
  (conjugateReal_duality_bundle hσ hstr hlsc).2.1 z
/-- Under $\sigma$-strong convexity ($\sigma > 0$) and extended-real lower semicontinuity,
`conjugateReal φ` has a $\sigma^{-1}$-Lipschitz gradient. -/
theorem hasLipschitzGrad_conjugateReal {σ : ℝ} {φ : H → ℝ} (hσ : 0 < σ)
    (hstr : StrongConvexOn Set.univ σ φ) (hlsc : LowerSemicontinuous (fun x ↦ (φ x : EReal))) :
    TauCeti.HasLipschitzGrad σ⁻¹ (conjugateReal φ) (gradient (conjugateReal φ)) :=
  (conjugateReal_duality_bundle hσ hstr hlsc).2.2.1
/-- Under $\sigma$-strong convexity ($\sigma > 0$) and extended-real lower semicontinuity,
`conjugateReal φ` is globally convex. -/
theorem convexOn_conjugateReal {σ : ℝ} {φ : H → ℝ} (hσ : 0 < σ)
    (hstr : StrongConvexOn Set.univ σ φ) (hlsc : LowerSemicontinuous (fun x ↦ (φ x : EReal))) :
    ConvexOn ℝ Set.univ (conjugateReal φ) := by
  have hdom : {z : H | TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (φ x : EReal)) z ≠ ⊤} =
      Set.univ := Set.eq_univ_of_forall (conjugateReal_duality_bundle hσ hstr hlsc).1
  have hcv := TauCeti.convexOn_toReal_fenchelConjugate_coe φ
  rwa [hdom, show (fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (φ x : EReal)) y).toReal) =
    conjugateReal φ from (funext (conjugateReal_def φ)).symm] at hcv
/-- Under $\sigma$-strong convexity ($\sigma > 0$) and extended-real lower semicontinuity,
`gradient (conjugateReal φ)` is $\sigma$-cocoercive. -/
theorem isCocoercive_gradient_conjugateReal {σ : ℝ} {φ : H → ℝ} (hσ : 0 < σ)
    (hstr : StrongConvexOn Set.univ σ φ) (hlsc : LowerSemicontinuous (fun x ↦ (φ x : EReal))) :
    IsCocoercive σ (gradient (conjugateReal φ)) :=
  (conjugateReal_duality_bundle hσ hstr hlsc).2.2.2.2

/-- Differentiable wrapper for `hasGradientAt_conjugateReal`. -/
theorem hasGradientAt_conjugateReal_of_differentiable {σ : ℝ} {φ : H → ℝ} (hσ : 0 < σ)
    (hstr : StrongConvexOn Set.univ σ φ) (hdiff : Differentiable ℝ φ) (z : H) :
    HasGradientAt (conjugateReal φ) (gradient (conjugateReal φ) z) z :=
  hasGradientAt_conjugateReal hσ hstr
    (lowerSemicontinuous_coe_of_convexOn_differentiable (hstr.strictConvexOn hσ).convexOn hdiff) z
/-- Differentiable wrapper for `hasLipschitzGrad_conjugateReal`. -/
theorem hasLipschitzGrad_conjugateReal_of_differentiable {σ : ℝ} {φ : H → ℝ} (hσ : 0 < σ)
    (hstr : StrongConvexOn Set.univ σ φ) (hdiff : Differentiable ℝ φ) :
    TauCeti.HasLipschitzGrad σ⁻¹ (conjugateReal φ) (gradient (conjugateReal φ)) :=
  hasLipschitzGrad_conjugateReal hσ hstr
    (lowerSemicontinuous_coe_of_convexOn_differentiable (hstr.strictConvexOn hσ).convexOn hdiff)
/-- Differentiable wrapper for `convexOn_conjugateReal`. -/
theorem convexOn_conjugateReal_of_differentiable {σ : ℝ} {φ : H → ℝ} (hσ : 0 < σ)
    (hstr : StrongConvexOn Set.univ σ φ) (hdiff : Differentiable ℝ φ) :
    ConvexOn ℝ Set.univ (conjugateReal φ) :=
  convexOn_conjugateReal hσ hstr
    (lowerSemicontinuous_coe_of_convexOn_differentiable (hstr.strictConvexOn hσ).convexOn hdiff)
/-- Differentiable wrapper for `isCocoercive_gradient_conjugateReal`. -/
theorem isCocoercive_gradient_conjugateReal_of_differentiable {σ : ℝ} {φ : H → ℝ} (hσ : 0 < σ)
    (hstr : StrongConvexOn Set.univ σ φ) (hdiff : Differentiable ℝ φ) :
    IsCocoercive σ (gradient (conjugateReal φ)) :=
  isCocoercive_gradient_conjugateReal hσ hstr
    (lowerSemicontinuous_coe_of_convexOn_differentiable (hstr.strictConvexOn hσ).convexOn hdiff)

/-- Legendre gradient inversion equivalence: for differentiable $\sigma$-strongly convex $\varphi$
($\sigma > 0$), $\nabla \varphi^*(z) = x \iff z = \nabla \varphi(x)$. -/
theorem gradient_conjugateReal_eq_iff {σ : ℝ} {φ : H → ℝ} (hσ : 0 < σ)
    (hstr : StrongConvexOn Set.univ σ φ) (hdiff : Differentiable ℝ φ) {z x : H} :
    gradient (conjugateReal φ) z = x ↔ z = gradient φ x := by
  have hconv : ConvexOn ℝ Set.univ φ := (hstr.strictConvexOn hσ).convexOn
  have hlsc := lowerSemicontinuous_coe_of_convexOn_differentiable hconv hdiff
  have hsing := (conjugateReal_duality_bundle hσ hstr hlsc).2.2.2.1 z
  have hfd : HasFDerivAt φ (innerSL ℝ (gradient φ x)) x :=
    toDual_eq_innerSL (gradient φ x) ▸ hasGradientAt_iff_hasFDerivAt.mp (hdiff x).hasGradientAt
  have hmem := TauCeti.mem_subdifferential_fenchelConjugate_coe_iff hconv hfd (y := z)
  rw [hsing, mem_singleton_iff] at hmem
  exact ⟨fun h ↦ (hmem.mp h.symm).symm, fun h ↦ (hmem.mpr h.symm).symm⟩
/-- Left inverse identity $\nabla \varphi^*(\nabla \varphi(x)) = x$ for differentiable
$\sigma$-strongly convex $\varphi$ ($\sigma > 0$). -/
theorem gradient_conjugateReal_gradient {σ : ℝ} {φ : H → ℝ} (hσ : 0 < σ)
    (hstr : StrongConvexOn Set.univ σ φ) (hdiff : Differentiable ℝ φ) (x : H) :
    gradient (conjugateReal φ) (gradient φ x) = x :=
  (gradient_conjugateReal_eq_iff hσ hstr hdiff).mpr rfl
/-- Right inverse identity $\nabla \varphi(\nabla \varphi^*(z)) = z$ for differentiable
$\sigma$-strongly convex $\varphi$ ($\sigma > 0$). -/
theorem gradient_gradient_conjugateReal {σ : ℝ} {φ : H → ℝ} (hσ : 0 < σ)
    (hstr : StrongConvexOn Set.univ σ φ) (hdiff : Differentiable ℝ φ) (z : H) :
    gradient φ (gradient (conjugateReal φ) z) = z :=
  ((gradient_conjugateReal_eq_iff hσ hstr hdiff).mp rfl).symm
/-- Fenchel–Young identity $\varphi^*(\nabla \varphi(x)) = \langle x, \nabla \varphi(x) \rangle -
\varphi(x)$ for convex differentiable $\varphi : H \to \mathbb{R}$. -/
theorem conjugateReal_gradient_eq {φ : H → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    (hdiff : Differentiable ℝ φ) (x : H) :
    conjugateReal φ (gradient φ x) = ⟪x, gradient φ x⟫_ℝ - φ x := by
  have hfd : HasFDerivAt φ (innerSL ℝ (gradient φ x)) x :=
    toDual_eq_innerSL (gradient φ x) ▸ hasGradientAt_iff_hasFDerivAt.mp (hdiff x).hasGradientAt
  rw [conjugateReal_def]; exact TauCeti.toReal_fenchelConjugate_coe_grad hconv hfd

private lemma constrainedConjugateReal_duality_bundle {C : Set H} {σ : ℝ} {φ : H → ℝ}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hstr : StrongConvexOn C σ φ)
    (hcont : ContinuousOn φ C) (hσ : 0 < σ) :
    (∀ z : H, TauCeti.fenchelConjugate (innerₗ H) (constrainedEReal C φ) z ≠ ⊤) ∧
      (∀ z : H, HasGradientAt (constrainedConjugateReal C φ)
        (gradient (constrainedConjugateReal C φ) z) z) ∧
      TauCeti.HasLipschitzGrad σ⁻¹ (constrainedConjugateReal C φ)
        (gradient (constrainedConjugateReal C φ)) ∧
      (∀ z : H, TauCeti.subdifferential (innerₗ H)
        (TauCeti.fenchelConjugate (innerₗ H) (constrainedEReal C φ)) z =
          {gradient (constrainedConjugateReal C φ) z}) ∧
      IsCocoercive σ (gradient (constrainedConjugateReal C φ)) := by
  have hprop := isProperPotential_constrainedEReal hC_ne φ
  have hstrE := isStronglyConvexWith_constrainedEReal hstr
  have hconv := hstrE.convex_epigraph hσ.le
  have hlsc := lowerSemicontinuous_constrainedEReal hC_cl hcont
  have hspec := VariationalAnalysis.isStronglyConvexWith_fenchelConjugate_gradient_spec
    hprop hconv hlsc hσ hstrE
  dsimp only at hspec
  rw [show (fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) (constrainedEReal C φ) y).toReal) =
      constrainedConjugateReal C φ from (funext (constrainedConjugateReal_def C φ)).symm] at hspec
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1⟩

/-- Every constrained conjugate $\varphi_C^*$ of a continuous $\sigma$-strongly convex function
$\varphi$ ($\sigma > 0$) on a nonempty closed convex set $C \subseteq H$ is Fréchet differentiable
everywhere with gradient `gradient (constrainedConjugateReal C φ)`. -/
theorem hasGradientAt_constrainedConjugateReal {C : Set H} {σ : ℝ} {φ : H → ℝ}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hstr : StrongConvexOn C σ φ)
    (hcont : ContinuousOn φ C) (hσ : 0 < σ) (z : H) :
    HasGradientAt (constrainedConjugateReal C φ) (gradient (constrainedConjugateReal C φ) z) z :=
  (constrainedConjugateReal_duality_bundle hC_ne hC_cl hstr hcont hσ).2.1 z
/-- Under nonempty closed $C$, continuous $\varphi$ on $C$, and $\sigma$-strong convexity on $C$
($\sigma > 0$), `constrainedConjugateReal C φ` has a $\sigma^{-1}$-Lipschitz gradient. -/
theorem hasLipschitzGrad_constrainedConjugateReal {C : Set H} {σ : ℝ} {φ : H → ℝ}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hstr : StrongConvexOn C σ φ)
    (hcont : ContinuousOn φ C) (hσ : 0 < σ) :
    TauCeti.HasLipschitzGrad σ⁻¹ (constrainedConjugateReal C φ)
      (gradient (constrainedConjugateReal C φ)) :=
  (constrainedConjugateReal_duality_bundle hC_ne hC_cl hstr hcont hσ).2.2.1
/-- Under nonempty closed $C$, continuous $\varphi$ on $C$, and $\sigma$-strong convexity on $C$
($\sigma > 0$), `constrainedConjugateReal C φ` is globally convex on $H$. -/
theorem convexOn_constrainedConjugateReal {C : Set H} {σ : ℝ} {φ : H → ℝ}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hstr : StrongConvexOn C σ φ)
    (hcont : ContinuousOn φ C) (hσ : 0 < σ) :
    ConvexOn ℝ Set.univ (constrainedConjugateReal C φ) := by
  have hfin := (constrainedConjugateReal_duality_bundle hC_ne hC_cl hstr hcont hσ).1
  obtain ⟨x₀, hx₀⟩ := hC_ne
  have hbot : ∀ z : H, TauCeti.fenchelConjugate (innerₗ H) (constrainedEReal C φ) z ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ H) (constrainedEReal_ne_top_iff.mpr hx₀)
  have hdom : {z : H | TauCeti.fenchelConjugate (innerₗ H) (constrainedEReal C φ) z ≠ ⊤} =
      Set.univ := Set.eq_univ_of_forall hfin
  have hcv := TauCeti.convexOn_toReal
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) (constrainedEReal C φ)) hbot
  rwa [hdom, show (fun z ↦ (TauCeti.fenchelConjugate (innerₗ H) (constrainedEReal C φ) z).toReal) =
    constrainedConjugateReal C φ from (funext (constrainedConjugateReal_def C φ)).symm] at hcv
/-- Under nonempty closed $C$, continuous $\varphi$ on $C$, and $\sigma$-strong convexity on $C$
($\sigma > 0$), `gradient (constrainedConjugateReal C φ)` is $\sigma$-cocoercive. -/
theorem isCocoercive_gradient_constrainedConjugateReal {C : Set H} {σ : ℝ} {φ : H → ℝ}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hstr : StrongConvexOn C σ φ)
    (hcont : ContinuousOn φ C) (hσ : 0 < σ) :
    IsCocoercive σ (gradient (constrainedConjugateReal C φ)) :=
  (constrainedConjugateReal_duality_bundle hC_ne hC_cl hstr hcont hσ).2.2.2.2

/-- Every dual mirror-map image $\nabla \varphi_C^*(z)$ lies in the constraint set $C$. -/
theorem gradient_constrainedConjugateReal_mem {C : Set H} {σ : ℝ} {φ : H → ℝ}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (hstr : StrongConvexOn C σ φ)
    (hcont : ContinuousOn φ C) (hσ : 0 < σ) (z : H) :
    gradient (constrainedConjugateReal C φ) z ∈ C := by
  have hprop := isProperPotential_constrainedEReal hC_ne φ
  have hstrE := isStronglyConvexWith_constrainedEReal hstr
  have hconv := hstrE.convex_epigraph hσ.le
  have hlsc := lowerSemicontinuous_constrainedEReal hC_cl hcont
  have hsing := (constrainedConjugateReal_duality_bundle hC_ne hC_cl hstr hcont hσ).2.2.2.1 z
  have hmem_conj : gradient (constrainedConjugateReal C φ) z ∈ TauCeti.subdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) (constrainedEReal C φ)) z := by
    rw [hsing]; exact mem_singleton _
  have hop := VariationalAnalysis.opInv_subdifferential_fenchelConjugate hprop hconv hlsc
  have hmem_prim : z ∈ TauCeti.subdifferential (innerₗ H) (constrainedEReal C φ)
      (gradient (constrainedConjugateReal C φ) z) := by
    rw [← hop, MonotoneOperator.mem_opInv_iff]; exact hmem_conj
  exact constrainedEReal_ne_top_iff.mp
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hmem_prim)

/-- Subgradient characterization of the constrained conjugate gradient, value, and Bregman
divergence at $x \in C$ whenever $\varphi(x) + \langle g_x, y - x \rangle \le \varphi(y)$ for all
$y \in C$. -/
theorem gradient_constrainedConjugateReal_of_forall_le {C : Set H} {σ : ℝ} {φ : H → ℝ}
    (hC_cl : IsClosed C) (hstr : StrongConvexOn C σ φ) (hcont : ContinuousOn φ C) (hσ : 0 < σ)
    {x gx : H} (hx : x ∈ C) (hsub : ∀ y ∈ C, φ x + ⟪gx, y - x⟫_ℝ ≤ φ y) :
    gradient (constrainedConjugateReal C φ) gx = x ∧
      constrainedConjugateReal C φ gx = ⟪x, gx⟫_ℝ - φ x ∧
      ∀ z : H, bregmanDivergence (constrainedConjugateReal C φ) z gx =
        constrainedConjugateReal C φ z + φ x - ⟪x, z⟫_ℝ := by
  have hC_ne : C.Nonempty := ⟨x, hx⟩
  have hmem : gx ∈ TauCeti.subdifferential (innerₗ H) (constrainedEReal C φ) x := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨constrainedEReal_ne_bot C φ x, constrainedEReal_ne_top_iff.mpr hx, fun y ↦ ?_⟩
    by_cases hy : y ∈ C
    · rw [constrainedEReal_of_mem hx, constrainedEReal_of_mem hy, innerₗ_apply_apply,
        real_inner_comm gx (y - x), ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hsub y hy
    · rw [constrainedEReal_of_notMem hy]; exact le_top
  have hrec := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H) hmem
  have hflip : (innerₗ H).flip = innerₗ H := by ext u v; simp [innerₗ_apply_apply]
  rw [hflip] at hrec
  have hbun := constrainedConjugateReal_duality_bundle hC_ne hC_cl hstr hcont hσ
  have hgx_eq : gradient (constrainedConjugateReal C φ) gx = x := by
    rw [hbun.2.2.2.1 gx, mem_singleton_iff] at hrec; exact hrec.symm
  have hfy := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hmem
  rw [toReal_constrainedEReal_of_mem hx, ← constrainedConjugateReal_def C φ gx,
    innerₗ_apply_apply] at hfy
  have hval : constrainedConjugateReal C φ gx = ⟪x, gx⟫_ℝ - φ x := by linarith
  refine ⟨hgx_eq, hval, fun z ↦ ?_⟩
  have hfd : HasFDerivAt (constrainedConjugateReal C φ) (innerSL ℝ x) gx := by
    have hga := hbun.2.1 gx; rw [hgx_eq] at hga
    exact toDual_eq_innerSL x ▸ hasGradientAt_iff_hasFDerivAt.mp hga
  rw [hfd.bregmanDivergence_eq z, hval, innerSL_apply_apply, inner_sub_right]; ring

/-- Gradient, value, and Bregman divergence formulas for `constrainedConjugateReal C φ` at a
gradient $g_x$ of $\varphi$ at $x \in C$. -/
theorem gradient_constrainedConjugateReal_of_hasGradientAt {C : Set H} {σ : ℝ} {φ : H → ℝ}
    (hC_cl : IsClosed C) (hstr : StrongConvexOn C σ φ) (hcont : ContinuousOn φ C) (hσ : 0 < σ)
    {x gx : H} (hx : x ∈ C) (hga : HasGradientAt φ gx x) :
    gradient (constrainedConjugateReal C φ) gx = x ∧
      constrainedConjugateReal C φ gx = ⟪x, gx⟫_ℝ - φ x ∧
      ∀ z : H, bregmanDivergence (constrainedConjugateReal C φ) z gx =
        constrainedConjugateReal C φ z + φ x - ⟪x, z⟫_ℝ := by
  refine gradient_constrainedConjugateReal_of_forall_le hC_cl hstr hcont hσ hx fun y hy ↦ ?_
  have hfd : HasFDerivAt φ (innerSL ℝ gx) x :=
    toDual_eq_innerSL gx ▸ hasGradientAt_iff_hasFDerivAt.mp hga
  have hle := hstr.add_add_le_of_hasFDerivWithinAt hx hy hfd.hasFDerivWithinAt
  rw [innerSL_apply_apply] at hle
  linarith [show 0 ≤ σ / 2 * ‖y - x‖ ^ 2 by positivity]

/-- At the $\varphi$-center $x_0 \in \arg\min_{w \in C} \varphi(w)$, $\nabla \varphi_C^*(0) = x_0$
and $\varphi_C^*(0) = -\varphi(x_0)$. -/
theorem gradient_constrainedConjugateReal_zero_of_isMinOn {C : Set H} {σ : ℝ} {φ : H → ℝ}
    (hC_cl : IsClosed C) (hstr : StrongConvexOn C σ φ) (hcont : ContinuousOn φ C) (hσ : 0 < σ)
    {x0 : H} (hx0 : x0 ∈ C) (hmin : IsMinOn φ C x0) :
    gradient (constrainedConjugateReal C φ) 0 = x0 ∧
      constrainedConjugateReal C φ 0 = -φ x0 := by
  have h := gradient_constrainedConjugateReal_of_forall_le hC_cl hstr hcont hσ hx0
    (gx := 0) (fun y hy ↦ by simpa using hmin hy)
  exact ⟨h.1, by simpa using h.2.1⟩

end CompleteConjugates

section FiniteDimensionalConjugates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Finite-dimensional wrapper for `hasGradientAt_conjugateReal`. -/
theorem hasGradientAt_conjugateReal_of_finiteDimensional {σ : ℝ} {φ : H → ℝ} (hσ : 0 < σ)
    (hstr : StrongConvexOn Set.univ σ φ) (z : H) :
    HasGradientAt (conjugateReal φ) (gradient (conjugateReal φ) z) z :=
  hasGradientAt_conjugateReal hσ hstr
    (lowerSemicontinuous_coe_of_convexOn_finiteDimensional (hstr.strictConvexOn hσ).convexOn) z
/-- Finite-dimensional wrapper for `hasLipschitzGrad_conjugateReal`. -/
theorem hasLipschitzGrad_conjugateReal_of_finiteDimensional {σ : ℝ} {φ : H → ℝ} (hσ : 0 < σ)
    (hstr : StrongConvexOn Set.univ σ φ) :
    TauCeti.HasLipschitzGrad σ⁻¹ (conjugateReal φ) (gradient (conjugateReal φ)) :=
  hasLipschitzGrad_conjugateReal hσ hstr
    (lowerSemicontinuous_coe_of_convexOn_finiteDimensional (hstr.strictConvexOn hσ).convexOn)
/-- Finite-dimensional wrapper for `convexOn_conjugateReal`. -/
theorem convexOn_conjugateReal_of_finiteDimensional {σ : ℝ} {φ : H → ℝ} (hσ : 0 < σ)
    (hstr : StrongConvexOn Set.univ σ φ) :
    ConvexOn ℝ Set.univ (conjugateReal φ) :=
  convexOn_conjugateReal hσ hstr
    (lowerSemicontinuous_coe_of_convexOn_finiteDimensional (hstr.strictConvexOn hσ).convexOn)
/-- Finite-dimensional wrapper for `isCocoercive_gradient_conjugateReal`. -/
theorem isCocoercive_gradient_conjugateReal_of_finiteDimensional {σ : ℝ} {φ : H → ℝ} (hσ : 0 < σ)
    (hstr : StrongConvexOn Set.univ σ φ) :
    IsCocoercive σ (gradient (conjugateReal φ)) :=
  isCocoercive_gradient_conjugateReal hσ hstr
    (lowerSemicontinuous_coe_of_convexOn_finiteDimensional (hstr.strictConvexOn hσ).convexOn)

end FiniteDimensionalConjugates

/-! ### Mirror-descent and accelerated mirror-descent trajectories and Lyapunov potentials -/

section HilbertTrajectories

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Mirror-map sequence predicate on a real Hilbert space $H$:
$\nabla \varphi^*(z_0) = x_0$, $z_{k+1} = z_k - \sigma s \nabla f(x_k)$, and
$x_{k+1} = \nabla \varphi^*(z_{k+1})$ for all $k \in \mathbb{N}$. -/
def IsMirrorMapSeq (σ s : ℝ) (f φ : H → ℝ) (x z : ℕ → H) : Prop :=
  gradient (conjugateReal φ) (z 0) = x 0 ∧
    ∀ k : ℕ, z (k + 1) = z k - (σ * s) • gradient f (x k) ∧
      x (k + 1) = gradient (conjugateReal φ) (z (k + 1))
/-- Definitional unfolding of `IsMirrorMapSeq`. -/
theorem isMirrorMapSeq_def (σ s : ℝ) (f φ : H → ℝ) (x z : ℕ → H) :
    IsMirrorMapSeq σ s f φ x z =
      (gradient (conjugateReal φ) (z 0) = x 0 ∧
        ∀ k : ℕ, z (k + 1) = z k - (σ * s) • gradient f (x k) ∧
          x (k + 1) = gradient (conjugateReal φ) (z (k + 1))) := rfl
@[simp, grind =] theorem isMirrorMapSeq_iff {σ s : ℝ} {f φ : H → ℝ} {x z : ℕ → H} :
    IsMirrorMapSeq σ s f φ x z ↔
      gradient (conjugateReal φ) (z 0) = x 0 ∧
        ∀ k : ℕ, z (k + 1) = z k - (σ * s) • gradient f (x k) ∧
          x (k + 1) = gradient (conjugateReal φ) (z (k + 1)) := Iff.rfl
/-- Along any mirror-map sequence, $x_k = \nabla \varphi^*(z_k)$ holds for every $k \in \mathbb{N}$.
-/
theorem IsMirrorMapSeq.apply_eq {σ s : ℝ} {f φ : H → ℝ} {x z : ℕ → H}
    (h : IsMirrorMapSeq σ s f φ x z) (k : ℕ) : x k = gradient (conjugateReal φ) (z k) := by
  cases k with | zero => exact h.1.symm | succ k => exact (h.2 k).2
/-- Dual step rule $z_{k+1} = z_k - \sigma s \nabla f(x_k)$ for `IsMirrorMapSeq`. -/
theorem IsMirrorMapSeq.z_succ {σ s : ℝ} {f φ : H → ℝ} {x z : ℕ → H}
    (h : IsMirrorMapSeq σ s f φ x z) (k : ℕ) : z (k + 1) = z k - (σ * s) • gradient f (x k) :=
  (h.2 k).1

/-- Continuous-time mirror-descent ODE solution predicate on $[0, \infty)$:
$Z(0) = z_0$, $X(0) = x_0$, $\nabla \varphi^*(z_0) = x_0$, and for all $t \ge 0$,
$X(t) = \nabla \varphi^*(Z(t))$ and $\dot{Z}(t) = -\sigma \nabla f(X(t))$. -/
def IsMirrorFlowSol (σ : ℝ) (f φ : H → ℝ) (x0 z0 : H) (X Z : ℝ → H) : Prop :=
  Z 0 = z0 ∧ X 0 = x0 ∧ gradient (conjugateReal φ) z0 = x0 ∧
    ∀ t ≥ 0, X t = gradient (conjugateReal φ) (Z t) ∧ HasDerivAt Z (-(σ • gradient f (X t))) t
/-- Definitional unfolding of `IsMirrorFlowSol`. -/
theorem isMirrorFlowSol_def (σ : ℝ) (f φ : H → ℝ) (x0 z0 : H) (X Z : ℝ → H) :
    IsMirrorFlowSol σ f φ x0 z0 X Z =
      (Z 0 = z0 ∧ X 0 = x0 ∧ gradient (conjugateReal φ) z0 = x0 ∧
        ∀ t ≥ 0, X t = gradient (conjugateReal φ) (Z t) ∧
          HasDerivAt Z (-(σ • gradient f (X t))) t) := rfl
@[simp, grind =] theorem isMirrorFlowSol_iff {σ : ℝ} {f φ : H → ℝ} {x0 z0 : H} {X Z : ℝ → H} :
    IsMirrorFlowSol σ f φ x0 z0 X Z ↔
      Z 0 = z0 ∧ X 0 = x0 ∧ gradient (conjugateReal φ) z0 = x0 ∧
        ∀ t ≥ 0, X t = gradient (conjugateReal φ) (Z t) ∧
          HasDerivAt Z (-(σ • gradient f (X t))) t := Iff.rfl

/-- High-resolution ODE trajectory predicate for accelerated mirror descent on $[0, \infty)$ with
gradient-correction coefficient $\sqrt{s}$. -/
def IsHighResMirrorODESol (σ s : ℝ) (f φ : H → ℝ) (x0 z0 : H) (X Z : ℝ → H) : Prop :=
  ContinuousOn X (Set.Ici 0) ∧ ContinuousOn Z (Set.Ici 0) ∧
    X 0 = x0 ∧ Z 0 = z0 ∧ gradient (conjugateReal φ) z0 = x0 ∧
    ∀ t > 0, DifferentiableAt ℝ X t ∧ HasDerivAt Z (-((t * σ / 2) • gradient f (X t))) t ∧
      HasDerivAt X ((2 / t) • (gradient (conjugateReal φ) (Z t) - X t) -
        Real.sqrt s • gradient f (X t)) t
/-- Definitional unfolding of `IsHighResMirrorODESol`. -/
theorem isHighResMirrorODESol_def (σ s : ℝ) (f φ : H → ℝ) (x0 z0 : H) (X Z : ℝ → H) :
    IsHighResMirrorODESol σ s f φ x0 z0 X Z =
      (ContinuousOn X (Set.Ici 0) ∧ ContinuousOn Z (Set.Ici 0) ∧
        X 0 = x0 ∧ Z 0 = z0 ∧ gradient (conjugateReal φ) z0 = x0 ∧
        ∀ t > 0, DifferentiableAt ℝ X t ∧ HasDerivAt Z (-((t * σ / 2) • gradient f (X t))) t ∧
          HasDerivAt X ((2 / t) • (gradient (conjugateReal φ) (Z t) - X t) -
            Real.sqrt s • gradient f (X t)) t) := rfl
@[simp, grind =] theorem isHighResMirrorODESol_iff {σ s : ℝ} {f φ : H → ℝ} {x0 z0 : H}
    {X Z : ℝ → H} :
    IsHighResMirrorODESol σ s f φ x0 z0 X Z ↔
      ContinuousOn X (Set.Ici 0) ∧ ContinuousOn Z (Set.Ici 0) ∧
        X 0 = x0 ∧ Z 0 = z0 ∧ gradient (conjugateReal φ) z0 = x0 ∧
        ∀ t > 0, DifferentiableAt ℝ X t ∧ HasDerivAt Z (-((t * σ / 2) • gradient f (X t))) t ∧
          HasDerivAt X ((2 / t) • (gradient (conjugateReal φ) (Z t) - X t) -
            Real.sqrt s • gradient f (X t)) t := Iff.rfl
/-- Rearranged mirror-map identity
$\nabla \varphi^*(Z(t)) = \frac{t}{2} \dot{X}(t) + \frac{t}{2} \sqrt{s} \nabla f(X(t)) + X(t)$ along
a solution of `IsHighResMirrorODESol` for $t > 0$. -/
theorem IsHighResMirrorODESol.gradient_conjugateReal_eq {σ s : ℝ} {f φ : H → ℝ} {x0 z0 : H}
    {X Z : ℝ → H} (h : IsHighResMirrorODESol σ s f φ x0 z0 X Z) {t : ℝ} (ht : 0 < t) {X' : H}
    (hX' : HasDerivAt X X' t) :
    gradient (conjugateReal φ) (Z t) =
      (t / 2) • X' + ((t / 2) * Real.sqrt s) • gradient f (X t) + X t := by
  have hmul := congrArg ((t / 2) • ·) (hX'.unique (h.2.2.2.2.2 t ht).2.2)
  have ht2 : (t / 2) * (2 / t) = 1 := by field_simp [ht.ne']
  rw [smul_sub, smul_smul, ht2, one_smul, smul_smul] at hmul
  calc gradient (conjugateReal φ) (Z t)
      = ((gradient (conjugateReal φ) (Z t) - X t) - ((t / 2) * Real.sqrt s) • gradient f (X t)) +
          ((t / 2) * Real.sqrt s) • gradient f (X t) + X t := by abel
    _ = (t / 2) • X' + ((t / 2) * Real.sqrt s) • gradient f (X t) + X t := by rw [← hmul]

/-- Unconstrained discrete accelerated mirror-descent recursion on a real Hilbert space $H$:
$z_{k+1} = z_k - \frac{(k+1)\sigma s}{2} \nabla f(x_k)$ and
$(k+3) x_{k+1} = 2 \nabla \varphi^*(z_{k+1}) + (k+1)(x_k - s \nabla f(x_k))$. -/
def IsUnconstrainedAccelMirrorSeq (σ s : ℝ) (f φ : H → ℝ) (x z : ℕ → H) : Prop :=
  ∀ k : ℕ, z (k + 1) = z k - (((k : ℝ) + 1) * σ * s / 2) • gradient f (x k) ∧
    ((k : ℝ) + 3) • x (k + 1) =
      (2 : ℝ) • gradient (conjugateReal φ) (z (k + 1)) +
        ((k : ℝ) + 1) • (x k - s • gradient f (x k))
/-- Definitional unfolding of `IsUnconstrainedAccelMirrorSeq`. -/
theorem isUnconstrainedAccelMirrorSeq_def (σ s : ℝ) (f φ : H → ℝ) (x z : ℕ → H) :
    IsUnconstrainedAccelMirrorSeq σ s f φ x z =
      (∀ k : ℕ, z (k + 1) = z k - (((k : ℝ) + 1) * σ * s / 2) • gradient f (x k) ∧
        ((k : ℝ) + 3) • x (k + 1) =
          (2 : ℝ) • gradient (conjugateReal φ) (z (k + 1)) +
            ((k : ℝ) + 1) • (x k - s • gradient f (x k))) := rfl
@[simp, grind =] theorem isUnconstrainedAccelMirrorSeq_iff {σ s : ℝ} {f φ : H → ℝ} {x z : ℕ → H} :
    IsUnconstrainedAccelMirrorSeq σ s f φ x z ↔
      ∀ k : ℕ, z (k + 1) = z k - (((k : ℝ) + 1) * σ * s / 2) • gradient f (x k) ∧
        ((k : ℝ) + 3) • x (k + 1) =
          (2 : ℝ) • gradient (conjugateReal φ) (z (k + 1)) +
            ((k : ℝ) + 1) • (x k - s • gradient f (x k)) := Iff.rfl
/-- Explicit mirror-map expression
$\nabla \varphi^*(z_{k+1}) = \frac{1}{2}\bigl((k+3)x_{k+1} - (k+1)x_k + (k+1)s \nabla f(x_k)\bigr)$
for `IsUnconstrainedAccelMirrorSeq`. -/
theorem IsUnconstrainedAccelMirrorSeq.gradient_conjugateReal_eq {σ s : ℝ} {f φ : H → ℝ}
    {x z : ℕ → H} (h : IsUnconstrainedAccelMirrorSeq σ s f φ x z) (k : ℕ) :
    gradient (conjugateReal φ) (z (k + 1)) =
      (1 / 2 : ℝ) • (((k : ℝ) + 3) • x (k + 1) - ((k : ℝ) + 1) • x k +
        (((k : ℝ) + 1) * s) • gradient f (x k)) := by rw [(h k).2]; module

/-- Constrained mirror-map accelerated mirror-descent recursion over $C \subseteq H$:
$x_0 = \nabla \varphi_C^*(z_0)$, $y_0 \in C$,
$z_{k+1} = z_k - \frac{(k+1)\sigma s}{2} \nabla f(x_k)$, $y_{k+1}$ minimizes
$w \mapsto s \langle \nabla f(x_k), w \rangle + \frac{1}{2}\|w - x_k\|^2$ over $C$, and
$x_{k+1} = \frac{k+1}{k+3} y_{k+1} + \frac{2}{k+3} \nabla \varphi_C^*(z_{k+1})$. -/
def IsConstrainedAccelMirrorSeq (C : Set H) (σ s : ℝ) (f φ : H → ℝ) (x y z : ℕ → H) : Prop :=
  x 0 = gradient (constrainedConjugateReal C φ) (z 0) ∧ y 0 ∈ C ∧
    ∀ k : ℕ, z (k + 1) = z k - (((k : ℝ) + 1) * σ * s / 2) • gradient f (x k) ∧ y (k + 1) ∈ C ∧
      IsMinOn (fun w ↦ s * ⟪gradient f (x k), w⟫_ℝ + (1 / 2) * ‖w - x k‖ ^ 2) C (y (k + 1)) ∧
      x (k + 1) = (((k : ℝ) + 1) / ((k : ℝ) + 3)) • y (k + 1) +
        (2 / ((k : ℝ) + 3)) • gradient (constrainedConjugateReal C φ) (z (k + 1))
/-- Definitional unfolding of `IsConstrainedAccelMirrorSeq`. -/
theorem isConstrainedAccelMirrorSeq_def (C : Set H) (σ s : ℝ) (f φ : H → ℝ) (x y z : ℕ → H) :
    IsConstrainedAccelMirrorSeq C σ s f φ x y z =
      (x 0 = gradient (constrainedConjugateReal C φ) (z 0) ∧ y 0 ∈ C ∧
        ∀ k : ℕ, z (k + 1) = z k - (((k : ℝ) + 1) * σ * s / 2) • gradient f (x k) ∧ y (k + 1) ∈ C ∧
          IsMinOn (fun w ↦ s * ⟪gradient f (x k), w⟫_ℝ + (1 / 2) * ‖w - x k‖ ^ 2) C (y (k + 1)) ∧
          x (k + 1) = (((k : ℝ) + 1) / ((k : ℝ) + 3)) • y (k + 1) +
            (2 / ((k : ℝ) + 3)) • gradient (constrainedConjugateReal C φ) (z (k + 1))) := rfl
@[simp, grind =] theorem isConstrainedAccelMirrorSeq_iff {C : Set H} {σ s : ℝ} {f φ : H → ℝ}
    {x y z : ℕ → H} :
    IsConstrainedAccelMirrorSeq C σ s f φ x y z ↔
      x 0 = gradient (constrainedConjugateReal C φ) (z 0) ∧ y 0 ∈ C ∧
        ∀ k : ℕ, z (k + 1) = z k - (((k : ℝ) + 1) * σ * s / 2) • gradient f (x k) ∧ y (k + 1) ∈ C ∧
          IsMinOn (fun w ↦ s * ⟪gradient f (x k), w⟫_ℝ + (1 / 2) * ‖w - x k‖ ^ 2) C (y (k + 1)) ∧
          x (k + 1) = (((k : ℝ) + 1) / ((k : ℝ) + 3)) • y (k + 1) +
            (2 / ((k : ℝ) + 3)) • gradient (constrainedConjugateReal C φ) (z (k + 1)) := Iff.rfl
/-- Every iterate $y_k$ of `IsConstrainedAccelMirrorSeq` belongs to $C$. -/
theorem IsConstrainedAccelMirrorSeq.y_mem {C : Set H} {σ s : ℝ} {f φ : H → ℝ} {x y z : ℕ → H}
    (h : IsConstrainedAccelMirrorSeq C σ s f φ x y z) (k : ℕ) : y k ∈ C := by
  cases k with | zero => exact h.2.1 | succ k => exact (h.2.2 k).2.1
/-- Uniform convex-combination formula
$x_k = \frac{k}{k+2} y_k + \frac{2}{k+2} \nabla \varphi_C^*(z_k)$ valid for all $k \in \mathbb{N}$
along `IsConstrainedAccelMirrorSeq`. -/
theorem IsConstrainedAccelMirrorSeq.x_eq {C : Set H} {σ s : ℝ} {f φ : H → ℝ} {x y z : ℕ → H}
    (h : IsConstrainedAccelMirrorSeq C σ s f φ x y z) (k : ℕ) :
    x k = ((k : ℝ) / ((k : ℝ) + 2)) • y k +
      (2 / ((k : ℝ) + 2)) • gradient (constrainedConjugateReal C φ) (z k) := by
  cases k with
  | zero => rw [h.1]; simp
  | succ k =>
    have hx := (h.2.2 k).2.2.2; push_cast
    rwa [show (k : ℝ) + 1 + 2 = (k : ℝ) + 3 by ring]

/-- Nesterov's primal constrained accelerated mirror-descent recursion over $C \subseteq H$,
initialized at the $\varphi$-center $x_0 \in \arg\min_{w \in C} \varphi(w)$ with $y_0 = x_0$. -/
def IsNesterovAccelMirrorSeq (C : Set H) (σ s : ℝ) (f φ : H → ℝ) (x y zPrimal : ℕ → H) : Prop :=
  x 0 ∈ C ∧ IsMinOn φ C (x 0) ∧ y 0 = x 0 ∧
    ∀ k : ℕ, y (k + 1) ∈ C ∧
      IsMinOn (fun w ↦ s * ⟪gradient f (x k), w - x k⟫_ℝ + (1 / 2) * ‖w - x k‖ ^ 2)
        C (y (k + 1)) ∧ zPrimal (k + 1) ∈ C ∧
      IsMinOn (fun w ↦ (1 / (σ * s)) * φ w +
        ∑ i ∈ Finset.Iic k, (((i : ℝ) + 1) / 2) * (f (x i) + ⟪gradient f (x i), w - x i⟫_ℝ))
        C (zPrimal (k + 1)) ∧
      x (k + 1) = (2 / ((k : ℝ) + 3)) • zPrimal (k + 1) +
        (((k : ℝ) + 1) / ((k : ℝ) + 3)) • y (k + 1)
/-- Definitional unfolding of `IsNesterovAccelMirrorSeq`. -/
theorem isNesterovAccelMirrorSeq_def (C : Set H) (σ s : ℝ) (f φ : H → ℝ) (x y zPrimal : ℕ → H) :
    IsNesterovAccelMirrorSeq C σ s f φ x y zPrimal =
      (x 0 ∈ C ∧ IsMinOn φ C (x 0) ∧ y 0 = x 0 ∧
        ∀ k : ℕ, y (k + 1) ∈ C ∧
          IsMinOn (fun w ↦ s * ⟪gradient f (x k), w - x k⟫_ℝ + (1 / 2) * ‖w - x k‖ ^ 2)
            C (y (k + 1)) ∧ zPrimal (k + 1) ∈ C ∧
          IsMinOn (fun w ↦ (1 / (σ * s)) * φ w +
            ∑ i ∈ Finset.Iic k, (((i : ℝ) + 1) / 2) * (f (x i) + ⟪gradient f (x i), w - x i⟫_ℝ))
            C (zPrimal (k + 1)) ∧
          x (k + 1) = (2 / ((k : ℝ) + 3)) • zPrimal (k + 1) +
            (((k : ℝ) + 1) / ((k : ℝ) + 3)) • y (k + 1)) := rfl
@[simp, grind =] theorem isNesterovAccelMirrorSeq_iff {C : Set H} {σ s : ℝ} {f φ : H → ℝ}
    {x y zPrimal : ℕ → H} :
    IsNesterovAccelMirrorSeq C σ s f φ x y zPrimal ↔
      x 0 ∈ C ∧ IsMinOn φ C (x 0) ∧ y 0 = x 0 ∧
        ∀ k : ℕ, y (k + 1) ∈ C ∧
          IsMinOn (fun w ↦ s * ⟪gradient f (x k), w - x k⟫_ℝ + (1 / 2) * ‖w - x k‖ ^ 2)
            C (y (k + 1)) ∧ zPrimal (k + 1) ∈ C ∧
          IsMinOn (fun w ↦ (1 / (σ * s)) * φ w +
            ∑ i ∈ Finset.Iic k, (((i : ℝ) + 1) / 2) * (f (x i) + ⟪gradient f (x i), w - x i⟫_ℝ))
            C (zPrimal (k + 1)) ∧
          x (k + 1) = (2 / ((k : ℝ) + 3)) • zPrimal (k + 1) +
            (((k : ℝ) + 1) / ((k : ℝ) + 3)) • y (k + 1) := Iff.rfl

end HilbertTrajectories

section InnerProductLyapunov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuous-time Lyapunov potential for mirror flow:
$\mathcal{E}(t) = t \sigma (f(X(t)) - f(x^*)) + D_{\varphi^*}(Z(t), z^*)$. -/
noncomputable def mirrorFlowLyapunov (σ : ℝ) (f φ : H → ℝ) (xStar zStar : H)
    (X Z : ℝ → H) (t : ℝ) : ℝ :=
  t * σ * (f (X t) - f xStar) + bregmanDivergence (conjugateReal φ) (Z t) zStar
/-- Definitional unfolding of `mirrorFlowLyapunov`. -/
theorem mirrorFlowLyapunov_def (σ : ℝ) (f φ : H → ℝ) (xStar zStar : H) (X Z : ℝ → H) (t : ℝ) :
    mirrorFlowLyapunov σ f φ xStar zStar X Z t =
      t * σ * (f (X t) - f xStar) + bregmanDivergence (conjugateReal φ) (Z t) zStar := rfl
@[simp, grind =] theorem mirrorFlowLyapunov_apply (σ : ℝ) (f φ : H → ℝ) (xStar zStar : H)
    (X Z : ℝ → H) (t : ℝ) :
    mirrorFlowLyapunov σ f φ xStar zStar X Z t =
      t * σ * (f (X t) - f xStar) + bregmanDivergence (conjugateReal φ) (Z t) zStar := rfl

/-- Discrete-time Lyapunov potential for mirror descent:
$\mathcal{E}(k) = k s \sigma (f(x_k) - f(x^*)) + D_{\varphi^*}(z_k, z^*)$. -/
noncomputable def mirrorSeqLyapunov (σ s : ℝ) (f φ : H → ℝ) (xStar zStar : H)
    (x z : ℕ → H) (k : ℕ) : ℝ :=
  (k : ℝ) * s * σ * (f (x k) - f xStar) + bregmanDivergence (conjugateReal φ) (z k) zStar
/-- Definitional unfolding of `mirrorSeqLyapunov`. -/
theorem mirrorSeqLyapunov_def (σ s : ℝ) (f φ : H → ℝ) (xStar zStar : H) (x z : ℕ → H) (k : ℕ) :
    mirrorSeqLyapunov σ s f φ xStar zStar x z k =
      (k : ℝ) * s * σ * (f (x k) - f xStar) + bregmanDivergence (conjugateReal φ) (z k) zStar := rfl
@[simp, grind =] theorem mirrorSeqLyapunov_apply (σ s : ℝ) (f φ : H → ℝ) (xStar zStar : H)
    (x z : ℕ → H) (k : ℕ) :
    mirrorSeqLyapunov σ s f φ xStar zStar x z k =
      (k : ℝ) * s * σ * (f (x k) - f xStar) + bregmanDivergence (conjugateReal φ) (z k) zStar := rfl

/-- Continuous-time Lyapunov potential for high-resolution accelerated mirror-descent ODEs:
$\mathcal{E}(t) = t^2 \sigma (f(X(t)) - f(x^*)) + 4 D_{\varphi^*}(Z(t), z^*)$. -/
noncomputable def highResMirrorLyapunov (σ : ℝ) (f φ : H → ℝ) (xStar zStar : H)
    (X Z : ℝ → H) (t : ℝ) : ℝ :=
  t ^ 2 * σ * (f (X t) - f xStar) + 4 * bregmanDivergence (conjugateReal φ) (Z t) zStar
/-- Definitional unfolding of `highResMirrorLyapunov`. -/
theorem highResMirrorLyapunov_def (σ : ℝ) (f φ : H → ℝ) (xStar zStar : H) (X Z : ℝ → H) (t : ℝ) :
    highResMirrorLyapunov σ f φ xStar zStar X Z t =
      t ^ 2 * σ * (f (X t) - f xStar) + 4 * bregmanDivergence (conjugateReal φ) (Z t) zStar := rfl
@[simp, grind =] theorem highResMirrorLyapunov_apply (σ : ℝ) (f φ : H → ℝ) (xStar zStar : H)
    (X Z : ℝ → H) (t : ℝ) :
    highResMirrorLyapunov σ f φ xStar zStar X Z t =
      t ^ 2 * σ * (f (X t) - f xStar) + 4 * bregmanDivergence (conjugateReal φ) (Z t) zStar := rfl

/-- Discrete Lyapunov potential for unconstrained accelerated mirror descent:
$\mathcal{E}(k) = (k+1)(k+2) \sigma s (f(x_k) - f(x^*)) + 4 D_{\varphi^*}(z_{k+1}, z^*)$. -/
noncomputable def unconstrainedAccelLyapunov (σ s : ℝ) (f φ : H → ℝ) (xStar zStar : H)
    (x z : ℕ → H) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * ((k : ℝ) + 2) * σ * s * (f (x k) - f xStar) +
    4 * bregmanDivergence (conjugateReal φ) (z (k + 1)) zStar
/-- Definitional unfolding of `unconstrainedAccelLyapunov`. -/
theorem unconstrainedAccelLyapunov_def (σ s : ℝ) (f φ : H → ℝ) (xStar zStar : H)
    (x z : ℕ → H) (k : ℕ) :
    unconstrainedAccelLyapunov σ s f φ xStar zStar x z k =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) * σ * s * (f (x k) - f xStar) +
        4 * bregmanDivergence (conjugateReal φ) (z (k + 1)) zStar := rfl
@[simp, grind =] theorem unconstrainedAccelLyapunov_apply (σ s : ℝ) (f φ : H → ℝ) (xStar zStar : H)
    (x z : ℕ → H) (k : ℕ) :
    unconstrainedAccelLyapunov σ s f φ xStar zStar x z k =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) * σ * s * (f (x k) - f xStar) +
        4 * bregmanDivergence (conjugateReal φ) (z (k + 1)) zStar := rfl

/-- Discrete Lyapunov potential for constrained accelerated mirror descent:
$\mathcal{E}(k) = k(k+1) \sigma s (f(y_k) - f(x^*)) + 4 D_{\varphi_C^*}(z_k, z^*)$. -/
noncomputable def constrainedAccelLyapunov (C : Set H) (σ s : ℝ) (f φ : H → ℝ)
    (xStar zStar : H) (y z : ℕ → H) (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) + 1) * σ * s * (f (y k) - f xStar) +
    4 * bregmanDivergence (constrainedConjugateReal C φ) (z k) zStar
/-- Definitional unfolding of `constrainedAccelLyapunov`. -/
theorem constrainedAccelLyapunov_def (C : Set H) (σ s : ℝ) (f φ : H → ℝ)
    (xStar zStar : H) (y z : ℕ → H) (k : ℕ) :
    constrainedAccelLyapunov C σ s f φ xStar zStar y z k =
      (k : ℝ) * ((k : ℝ) + 1) * σ * s * (f (y k) - f xStar) +
        4 * bregmanDivergence (constrainedConjugateReal C φ) (z k) zStar := rfl
@[simp, grind =] theorem constrainedAccelLyapunov_apply (C : Set H) (σ s : ℝ) (f φ : H → ℝ)
    (xStar zStar : H) (y z : ℕ → H) (k : ℕ) :
    constrainedAccelLyapunov C σ s f φ xStar zStar y z k =
      (k : ℝ) * ((k : ℝ) + 1) * σ * s * (f (y k) - f xStar) +
        4 * bregmanDivergence (constrainedConjugateReal C φ) (z k) zStar := rfl

end InnerProductLyapunov

/-! ### Rising factorials and higher-order mirror descent -/

section RisingFactorial

/-- Real-valued rising factorial $k^{(p)} = \prod_{j=0}^{p-1} (k + j)$ for $k, p \in \mathbb{N}$. -/
def risingFactorial (k p : ℕ) : ℝ := ∏ j ∈ Finset.range p, ((k + j : ℕ) : ℝ)
/-- Definitional unfolding of `risingFactorial`. -/
theorem risingFactorial_def (k p : ℕ) :
    risingFactorial k p = ∏ j ∈ Finset.range p, ((k + j : ℕ) : ℝ) := rfl
@[simp, grind =] theorem risingFactorial_zero_right (k : ℕ) : risingFactorial k 0 = 1 := by
  simp [risingFactorial_def]
@[simp, grind =] theorem risingFactorial_one_right (k : ℕ) : risingFactorial k 1 = (k : ℝ) := by
  simp [risingFactorial_def]
@[simp, grind =] theorem risingFactorial_two_right (k : ℕ) :
    risingFactorial k 2 = (k : ℝ) * ((k : ℝ) + 1) := by
  rw [risingFactorial_def, Finset.prod_range_succ, Finset.prod_range_one]; push_cast; ring
/-- Right-step recursion $k^{(p+1)} = k^{(p)} (k + p)$. -/
theorem risingFactorial_succ_right (k p : ℕ) :
    risingFactorial k (p + 1) = risingFactorial k p * ((k + p : ℕ) : ℝ) := by
  rw [risingFactorial_def, risingFactorial_def, Finset.prod_range_succ]
/-- For $p \ge 1$, $0^{(p)} = 0$. -/
theorem risingFactorial_zero_left_of_pos {p : ℕ} (hp : 1 ≤ p) : risingFactorial 0 p = 0 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [risingFactorial_def, Finset.prod_range_succ']; simp
/-- Nonnegativity of `risingFactorial k p` for all $k, p \in \mathbb{N}$. -/
theorem risingFactorial_nonneg (k p : ℕ) : 0 ≤ risingFactorial k p :=
  Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
/-- Strict positivity of `risingFactorial k p` whenever $k \ge 1$. -/
theorem risingFactorial_pos {k : ℕ} (hk : 1 ≤ k) (p : ℕ) : 0 < risingFactorial k p :=
  Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (by omega)
/-- Forward-difference identity $(k+1)^{(p)} - k^{(p)} = p (k+1)^{(p-1)}$ for $p \ge 1$. -/
theorem risingFactorial_succ_sub (k : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    risingFactorial (k + 1) p - risingFactorial k p =
      (p : ℝ) * risingFactorial (k + 1) (p - 1) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have h1 := risingFactorial_succ_right (k + 1) q
  have h2 : risingFactorial k (q + 1) = risingFactorial (k + 1) q * (k : ℝ) := by
    rw [risingFactorial_def, Finset.prod_range_succ', risingFactorial_def, Nat.add_zero]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [show k + (j + 1) = k + 1 + j by omega]
  change risingFactorial (k + 1) (q + 1) - risingFactorial k (q + 1) =
    ((q + 1 : ℕ) : ℝ) * risingFactorial (k + 1) q
  rw [h1, h2]; push_cast; ring
/-- Lower bound $k^p \le k^{(p)}$ for all $k, p \in \mathbb{N}$. -/
theorem pow_le_risingFactorial (k p : ℕ) : (k : ℝ) ^ p ≤ risingFactorial k p := by
  rw [risingFactorial_def]
  calc (k : ℝ) ^ p = ∏ _j ∈ Finset.range p, (k : ℝ) := by simp
    _ ≤ ∏ j ∈ Finset.range p, ((k + j : ℕ) : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg k)
          (fun j _ ↦ Nat.cast_le.mpr (Nat.le_add_right k j))
/-- Fractional-power rising-factorial inequality
$(m^{(p-1)})^{p/(p-1)} \le m^{(p)}$ for $p \ge 2$ and $m \ge 1$. -/
theorem rpow_risingFactorial_le {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    (risingFactorial m (p - 1)) ^ ((p : ℝ) / ((p : ℝ) - 1)) ≤ risingFactorial m p := by
  set q : ℕ := p - 1
  have hqp : p = q + 1 := by omega
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_nn : 0 ≤ risingFactorial m q := (risingFactorial_pos hm q).le
  have hB_nn : 0 ≤ risingFactorial m (q + 1) := (risingFactorial_pos hm (q + 1)).le
  have hfac : risingFactorial m q ≤ ((m + q : ℕ) : ℝ) ^ q := by
    rw [risingFactorial_def]
    calc ∏ j ∈ Finset.range q, ((m + j : ℕ) : ℝ)
        ≤ ∏ _j ∈ Finset.range q, ((m + q : ℕ) : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
              (fun j hj ↦ Nat.cast_le.mpr (by have := Finset.mem_range.mp hj; omega))
      _ = ((m + q : ℕ) : ℝ) ^ q := by simp
  have hpow : (risingFactorial m q) ^ (q + 1) ≤ (risingFactorial m (q + 1)) ^ q := by
    rw [pow_succ, risingFactorial_succ_right, mul_pow]
    exact mul_le_mul_of_nonneg_left hfac (pow_nonneg hA_nn q)
  have hrpow := Real.rpow_le_rpow (pow_nonneg hA_nn (q + 1)) hpow (inv_nonneg.mpr hq_pos.le)
  rw [← Real.rpow_natCast (risingFactorial m q) (q + 1), ← Real.rpow_mul hA_nn,
    ← Real.rpow_natCast (risingFactorial m (q + 1)) q, ← Real.rpow_mul hB_nn,
    mul_inv_cancel₀ hq_pos.ne', Real.rpow_one] at hrpow
  have hexp : ((q + 1 : ℕ) : ℝ) * (q : ℝ)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
    rw [hqp]; push_cast; rw [add_sub_cancel_right, div_eq_mul_inv]
  rwa [hexp, ← hqp] at hrpow

end RisingFactorial

section HigherOrderNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform $p$-th order strong convexity of modulus $\sigma > 0$ and integer order $p \ge 2$ on a
real normed space $E$: $\varphi$ is globally convex and Fréchet differentiable with
$\frac{\sigma}{p} \|x - y\|^p \le D_\varphi(x, y)$ for all $x, y \in E$. -/
def IsPthStronglyConvex (p : ℕ) (σ : ℝ) (φ : E → ℝ) : Prop :=
  2 ≤ p ∧ 0 < σ ∧ ConvexOn ℝ Set.univ φ ∧ Differentiable ℝ φ ∧
    ∀ x y : E, (σ / (p : ℝ)) * ‖x - y‖ ^ p ≤ bregmanDivergence φ x y
/-- Definitional unfolding of `IsPthStronglyConvex`. -/
theorem isPthStronglyConvex_def (p : ℕ) (σ : ℝ) (φ : E → ℝ) :
    IsPthStronglyConvex p σ φ =
      (2 ≤ p ∧ 0 < σ ∧ ConvexOn ℝ Set.univ φ ∧ Differentiable ℝ φ ∧
        ∀ x y : E, (σ / (p : ℝ)) * ‖x - y‖ ^ p ≤ bregmanDivergence φ x y) := rfl
@[simp, grind =] theorem isPthStronglyConvex_iff {p : ℕ} {σ : ℝ} {φ : E → ℝ} :
    IsPthStronglyConvex p σ φ ↔
      2 ≤ p ∧ 0 < σ ∧ ConvexOn ℝ Set.univ φ ∧ Differentiable ℝ φ ∧
        ∀ x y : E, (σ / (p : ℝ)) * ‖x - y‖ ^ p ≤ bregmanDivergence φ x y := Iff.rfl

/-- Real-valued Legendre–Fenchel conjugate $\varphi^*(z) = \sup_{x \in E} (z(x) - \varphi(x))$ on
the continuous dual `StrongDual ℝ E` of a real normed space $E$. -/
noncomputable def banachConjugate (φ : E → ℝ) (z : StrongDual ℝ E) : ℝ :=
  sSup (Set.range fun x : E ↦ z x - φ x)
/-- Definitional unfolding of `banachConjugate`. -/
theorem banachConjugate_def (φ : E → ℝ) (z : StrongDual ℝ E) :
    banachConjugate φ z = sSup (Set.range fun x : E ↦ z x - φ x) := rfl
@[simp, grind =] theorem banachConjugate_apply (φ : E → ℝ) (z : StrongDual ℝ E) :
    banachConjugate φ z = sSup (Set.range fun x : E ↦ z x - φ x) := rfl
/-- When $x \in E$ globally maximizes $u \mapsto z(u) - \varphi(u)$, `banachConjugate φ z` equals
$z(x) - \varphi(x)$. -/
theorem banachConjugate_eq_of_isMaxOn {φ : E → ℝ} {z : StrongDual ℝ E} {x : E}
    (hx : IsMaxOn (fun u : E ↦ z u - φ u) Set.univ x) :
    banachConjugate φ z = z x - φ x := by
  rw [banachConjugate_def]
  have hbdd : BddAbove (Set.range fun u : E ↦ z u - φ u) :=
    ⟨z x - φ x, by rintro _ ⟨u, rfl⟩; exact hx (mem_univ u)⟩
  exact le_antisymm
    (csSup_le (range_nonempty _) (by rintro _ ⟨u, rfl⟩; exact hx (mem_univ u)))
    (le_csSup hbdd ⟨x, rfl⟩)

/-- Primal maximizer selection $\nabla \varphi^*(z) \in \arg\max_{u \in E} (z(u) - \varphi(u))$ for
`banachConjugate φ` at $z \in E^*$, defaulting to $0$ when no global maximizer exists. -/
noncomputable def banachConjugateGrad (φ : E → ℝ) (z : StrongDual ℝ E) : E := by
  classical exact
    if h : ∃ x : E, IsMaxOn (fun u : E ↦ z u - φ u) Set.univ x then h.choose else 0
/-- Definitional unfolding of `banachConjugateGrad`. -/
theorem banachConjugateGrad_def (φ : E → ℝ) (z : StrongDual ℝ E) :
    banachConjugateGrad φ z =
      by classical exact
        if h : ∃ x : E, IsMaxOn (fun u : E ↦ z u - φ u) Set.univ x then h.choose else 0 := rfl
/-- Optimality specification of `banachConjugateGrad φ z` whenever a global maximizer exists. -/
theorem banachConjugateGrad_spec_of_exists {φ : E → ℝ} {z : StrongDual ℝ E}
    (h : ∃ x : E, IsMaxOn (fun u : E ↦ z u - φ u) Set.univ x) :
    IsMaxOn (fun u : E ↦ z u - φ u) Set.univ (banachConjugateGrad φ z) := by
  rw [banachConjugateGrad_def]; classical simp only [h, ↓reduceDIte]; exact h.choose_spec
/-- Identification of `banachConjugateGrad φ z` with a unique global maximizer $x \in E$. -/
theorem banachConjugateGrad_eq_of_isMaxOn_unique {φ : E → ℝ} {z : StrongDual ℝ E} {x : E}
    (hx : IsMaxOn (fun u : E ↦ z u - φ u) Set.univ x)
    (huniq : ∀ y : E, IsMaxOn (fun u : E ↦ z u - φ u) Set.univ y → y = x) :
    banachConjugateGrad φ z = x :=
  huniq _ (banachConjugateGrad_spec_of_exists ⟨x, hx⟩)

/-- Higher-order gradient-map progress condition on a real normed space $E$:
$M s^{1/(p-1)} \|Df(y_k)\|_*^{p/(p-1)} \le Df(y_k)(x_k - y_k)$ for all $k \in \mathbb{N}$. -/
def IsHigherOrderAccelStep (p : ℕ) (M s : ℝ) (f : E → ℝ) (x y : ℕ → E) : Prop :=
  ∀ k : ℕ, M * s ^ ((1 : ℝ) / ((p : ℝ) - 1)) * ‖fderiv ℝ f (y k)‖ ^ ((p : ℝ) / ((p : ℝ) - 1)) ≤
    fderiv ℝ f (y k) (x k - y k)
/-- Definitional unfolding of `IsHigherOrderAccelStep`. -/
theorem isHigherOrderAccelStep_def (p : ℕ) (M s : ℝ) (f : E → ℝ) (x y : ℕ → E) :
    IsHigherOrderAccelStep p M s f x y =
      (∀ k : ℕ, M * s ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
        ‖fderiv ℝ f (y k)‖ ^ ((p : ℝ) / ((p : ℝ) - 1)) ≤ fderiv ℝ f (y k) (x k - y k)) := rfl
@[simp, grind =] theorem isHigherOrderAccelStep_iff {p : ℕ} {M s : ℝ} {f : E → ℝ} {x y : ℕ → E} :
    IsHigherOrderAccelStep p M s f x y ↔
      ∀ k : ℕ, M * s ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
        ‖fderiv ℝ f (y k)‖ ^ ((p : ℝ) / ((p : ℝ) - 1)) ≤ fderiv ℝ f (y k) (x k - y k) := Iff.rfl

/-- Higher-order mirror-descent recursion on a real normed space $E$ with dual-to-primal mirror map
`banachConjugateGrad φ`. -/
def IsHigherOrderMirrorSeq (p : ℕ) (C s : ℝ) (f φ : E → ℝ)
    (x y : ℕ → E) (z : ℕ → StrongDual ℝ E) : Prop :=
  banachConjugateGrad φ (z 0) = x 0 ∧
    ∀ k : ℕ, x (k + 1) = ((p : ℝ) / ((k : ℝ) + (p : ℝ))) • banachConjugateGrad φ (z k) +
        ((k : ℝ) / ((k : ℝ) + (p : ℝ))) • y k ∧
      z (k + 1) = z k - (C * s * (p : ℝ) * risingFactorial (k + 1) (p - 1)) • fderiv ℝ f (y (k + 1))
/-- Definitional unfolding of `IsHigherOrderMirrorSeq`. -/
theorem isHigherOrderMirrorSeq_def (p : ℕ) (C s : ℝ) (f φ : E → ℝ)
    (x y : ℕ → E) (z : ℕ → StrongDual ℝ E) :
    IsHigherOrderMirrorSeq p C s f φ x y z =
      (banachConjugateGrad φ (z 0) = x 0 ∧
        ∀ k : ℕ, x (k + 1) = ((p : ℝ) / ((k : ℝ) + (p : ℝ))) • banachConjugateGrad φ (z k) +
            ((k : ℝ) / ((k : ℝ) + (p : ℝ))) • y k ∧
          z (k + 1) = z k -
            (C * s * (p : ℝ) * risingFactorial (k + 1) (p - 1)) • fderiv ℝ f (y (k + 1))) := rfl
@[simp, grind =] theorem isHigherOrderMirrorSeq_iff {p : ℕ} {C s : ℝ} {f φ : E → ℝ}
    {x y : ℕ → E} {z : ℕ → StrongDual ℝ E} :
    IsHigherOrderMirrorSeq p C s f φ x y z ↔
      banachConjugateGrad φ (z 0) = x 0 ∧
        ∀ k : ℕ, x (k + 1) = ((p : ℝ) / ((k : ℝ) + (p : ℝ))) • banachConjugateGrad φ (z k) +
            ((k : ℝ) / ((k : ℝ) + (p : ℝ))) • y k ∧
          z (k + 1) = z k -
            (C * s * (p : ℝ) * risingFactorial (k + 1) (p - 1)) • fderiv ℝ f (y (k + 1)) := Iff.rfl
/-- Cleared-denominator identity $(k + p) x_{k+1} - k y_k = p \nabla \varphi^*(z_k)$ along
`IsHigherOrderMirrorSeq` for $p \ge 1$. -/
theorem IsHigherOrderMirrorSeq.smul_x_succ_sub {p : ℕ} {C s : ℝ} {f φ : E → ℝ}
    {x y : ℕ → E} {z : ℕ → StrongDual ℝ E} (h : IsHigherOrderMirrorSeq p C s f φ x y z)
    (hp : 1 ≤ p) (k : ℕ) :
    ((k : ℝ) + (p : ℝ)) • x (k + 1) - (k : ℝ) • y k = (p : ℝ) • banachConjugateGrad φ (z k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + (p : ℝ) := by
    have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [(h.2 k).1, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hk_pos.ne',
    mul_div_cancel₀ _ hk_pos.ne', add_sub_cancel_right]

/-- Discrete Lyapunov potential for higher-order mirror descent on a real normed space $E$:
$\mathcal{E}(k) = C s k^{(p)} (f(y_k) - f(x^*)) + D_{\varphi^*}(z_k, z^*)$. -/
noncomputable def higherOrderLyapunov (p : ℕ) (C s : ℝ) (f φ : E → ℝ)
    (xStar : E) (zStar : StrongDual ℝ E) (y : ℕ → E) (z : ℕ → StrongDual ℝ E) (k : ℕ) : ℝ :=
  C * s * risingFactorial k p * (f (y k) - f xStar) +
    bregmanDivergence (banachConjugate φ) (z k) zStar
/-- Definitional unfolding of `higherOrderLyapunov`. -/
theorem higherOrderLyapunov_def (p : ℕ) (C s : ℝ) (f φ : E → ℝ)
    (xStar : E) (zStar : StrongDual ℝ E) (y : ℕ → E) (z : ℕ → StrongDual ℝ E) (k : ℕ) :
    higherOrderLyapunov p C s f φ xStar zStar y z k =
      C * s * risingFactorial k p * (f (y k) - f xStar) +
        bregmanDivergence (banachConjugate φ) (z k) zStar := rfl
@[simp, grind =] theorem higherOrderLyapunov_apply (p : ℕ) (C s : ℝ) (f φ : E → ℝ)
    (xStar : E) (zStar : StrongDual ℝ E) (y : ℕ → E) (z : ℕ → StrongDual ℝ E) (k : ℕ) :
    higherOrderLyapunov p C s f φ xStar zStar y z k =
      C * s * risingFactorial k p * (f (y k) - f xStar) +
        bregmanDivergence (banachConjugate φ) (z k) zStar := rfl

end HigherOrderNormed

section HigherOrderHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Literal unmapped Hilbert-space higher-order mirror-descent recursion omitting $\nabla \varphi^*$
in the $x_{k+1}$ convex-combination step. -/
def IsUnmappedHigherOrderMirrorSeq (p : ℕ) (C s : ℝ) (f φ : H → ℝ) (x y z : ℕ → H) : Prop :=
  gradient (conjugateReal φ) (z 0) = x 0 ∧
    ∀ k : ℕ, x (k + 1) = ((p : ℝ) / ((k : ℝ) + (p : ℝ))) • z k +
        ((k : ℝ) / ((k : ℝ) + (p : ℝ))) • y k ∧
      z (k + 1) = z k - (C * s * (p : ℝ) * risingFactorial (k + 1) (p - 1)) • gradient f (y (k + 1))
/-- Definitional unfolding of `IsUnmappedHigherOrderMirrorSeq`. -/
theorem isUnmappedHigherOrderMirrorSeq_def (p : ℕ) (C s : ℝ) (f φ : H → ℝ) (x y z : ℕ → H) :
    IsUnmappedHigherOrderMirrorSeq p C s f φ x y z =
      (gradient (conjugateReal φ) (z 0) = x 0 ∧
        ∀ k : ℕ, x (k + 1) = ((p : ℝ) / ((k : ℝ) + (p : ℝ))) • z k +
            ((k : ℝ) / ((k : ℝ) + (p : ℝ))) • y k ∧
          z (k + 1) = z k -
            (C * s * (p : ℝ) * risingFactorial (k + 1) (p - 1)) • gradient f (y (k + 1))) := rfl
@[simp, grind =] theorem isUnmappedHigherOrderMirrorSeq_iff {p : ℕ} {C s : ℝ} {f φ : H → ℝ}
    {x y z : ℕ → H} :
    IsUnmappedHigherOrderMirrorSeq p C s f φ x y z ↔
      gradient (conjugateReal φ) (z 0) = x 0 ∧
        ∀ k : ℕ, x (k + 1) = ((p : ℝ) / ((k : ℝ) + (p : ℝ))) • z k +
            ((k : ℝ) / ((k : ℝ) + (p : ℝ))) • y k ∧
          z (k + 1) = z k -
            (C * s * (p : ℝ) * risingFactorial (k + 1) (p - 1)) • gradient f (y (k + 1)) := Iff.rfl

end HigherOrderHilbert

/-! ### Continuous and discrete dyadic `=o[atTop]` rate lemmas -/

section DyadicAsymptotics

/-- Continuous dyadic `=o[atTop]` rate lemma: if $E : \mathbb{R} \to \mathbb{R}$ is continuous and
nonnegative on $[0, \infty)$ and satisfies $\dot{E}(t) \le -c t^{p-1} g(t)$ for $t > 0$ with
$c > 0$, $p \ge 1$, and $g \ge 0$ on $[0, \infty)$, then
$\inf_{u \in [0, t]} g(u) = o(1 / t^p)$ as $t \to \infty$. -/
theorem sInf_image_Icc_isLittleO_inv_pow {E E' g : ℝ → ℝ} {p : ℕ} (hp : 1 ≤ p) {c : ℝ}
    (hc : 0 < c) (hE_cont : ContinuousOn E (Set.Ici 0)) (hE_nonneg : ∀ t ≥ 0, 0 ≤ E t)
    (hg_nonneg : ∀ u ≥ 0, 0 ≤ g u) (hE_deriv : ∀ t > 0, HasDerivAt E (E' t) t)
    (hE_le : ∀ t > 0, E' t ≤ -c * t ^ (p - 1) * g t) :
    (fun t : ℝ ↦ sInf (g '' Set.Icc 0 t)) =o[Filter.atTop] (fun t : ℝ ↦ 1 / t ^ p) := by
  have hE_anti : AntitoneOn E (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := E') (convex_Ici 0) hE_cont
      (fun t ht ↦ (hE_deriv t (by rwa [interior_Ici] at ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        linarith [hE_le t ht,
          mul_nonneg (mul_nonneg hc.le (pow_nonneg ht.le (p - 1))) (hg_nonneg t ht.le)])
  let E₀ : ℝ → ℝ := fun t ↦ E (max t 0)
  have hE₀_anti : Antitone E₀ := fun a b hab ↦
    hE_anti (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
  have hE₀_bdd : BddBelow (Set.range E₀) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact hE_nonneg (max t 0) (le_max_right t 0)⟩
  have hE_lim : Tendsto E atTop (𝓝 (⨅ t, E₀ t)) := by
    refine (tendsto_atTop_ciInf hE₀_anti hE₀_bdd).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact congrArg E (max_eq_left ht)
  have hhalf_atTop : Tendsto (fun t : ℝ ↦ t / 2) atTop atTop :=
    tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
  have hdiff_zero : Tendsto (fun t : ℝ ↦ ((2 * (p : ℝ)) / c) * (E (t / 2) - E t)) atTop (𝓝 0) := by
    have hsub := (hE_lim.comp hhalf_atTop).sub hE_lim; rw [sub_self] at hsub
    simpa only [Function.comp_def, mul_zero] using hsub.const_mul ((2 * (p : ℝ)) / c)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound : ∀ t : ℝ, 0 < t →
      0 ≤ sInf (g '' Set.Icc 0 t) ∧
        sInf (g '' Set.Icc 0 t) ≤ (((2 * (p : ℝ)) / c) * (E (t / 2) - E t)) * (1 / t ^ p) := by
    intro t ht
    have hne_0t : (g '' Set.Icc 0 t).Nonempty := ⟨g 0, 0, ⟨le_rfl, ht.le⟩, rfl⟩
    have hbdd_0t : BddBelow (g '' Set.Icc 0 t) :=
      ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact hg_nonneg u hu.1⟩
    have hne_half : (g '' Set.Icc (t / 2) t).Nonempty := ⟨g t, t, ⟨by linarith, le_rfl⟩, rfl⟩
    have hbdd_half : BddBelow (g '' Set.Icc (t / 2) t) :=
      ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact hg_nonneg u (by linarith [hu.1])⟩
    set m : ℝ := sInf (g '' Set.Icc (t / 2) t)
    have hm_nn : 0 ≤ m :=
      le_csInf hne_half (by rintro _ ⟨u, hu, rfl⟩; exact hg_nonneg u (by linarith [hu.1]))
    have hsInf_nn : 0 ≤ sInf (g '' Set.Icc 0 t) :=
      le_csInf hne_0t (by rintro _ ⟨u, hu, rfl⟩; exact hg_nonneg u hu.1)
    have hsInf_le_m : sInf (g '' Set.Icc 0 t) ≤ m :=
      csInf_le_csInf hbdd_0t hne_half (Set.image_mono fun u hu ↦ ⟨by linarith [hu.1], hu.2⟩)
    let Φ : ℝ → ℝ := fun u ↦ E u + (c * m / (p : ℝ)) * u ^ p
    have hΦ_cont : ContinuousOn Φ (Set.Icc (t / 2) t) :=
      (hE_cont.mono fun u hu ↦ by change 0 ≤ u; linarith [hu.1]).add
        (continuous_const.mul (continuous_pow p)).continuousOn
    have hΦ_anti : AntitoneOn Φ (Set.Icc (t / 2) t) :=
      antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun u ↦ E' u + (c * m / (p : ℝ)) * ((p : ℝ) * u ^ (p - 1)))
        (convex_Icc (t / 2) t) hΦ_cont
        (fun u hu ↦ by
          rw [interior_Icc] at hu
          exact ((hE_deriv u (by linarith [hu.1])).add
            ((hasDerivAt_pow p u).const_mul (c * m / (p : ℝ)))).hasDerivWithinAt)
        (fun u hu ↦ by
          rw [interior_Icc] at hu
          have hu_pos : 0 < u := by linarith [hu.1]
          have hm_le_gu : m ≤ g u := csInf_le hbdd_half ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩
          have h2 : (c * m / (p : ℝ)) * ((p : ℝ) * u ^ (p - 1)) = c * u ^ (p - 1) * m := by
            field_simp [hp_pos.ne']
          linarith [hE_le u hu_pos, h2,
            mul_le_mul_of_nonneg_left hm_le_gu (mul_nonneg hc.le (pow_nonneg hu_pos.le (p - 1)))])
    have hΦ_step : Φ t ≤ Φ (t / 2) :=
      hΦ_anti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    dsimp only [Φ] at hΦ_step
    have hpow_diff : (1 / 2 : ℝ) * t ^ p ≤ t ^ p - (t / 2) ^ p := by
      have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ p := le_self_pow₀ (by norm_num) (by omega)
      have hdiv_le : (1 : ℝ) / (2 : ℝ) ^ p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2p
      rw [div_pow, show t ^ p - t ^ p / (2 : ℝ) ^ p = (1 - 1 / (2 : ℝ) ^ p) * t ^ p by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht.le p)
    have hm_prod : (c / (2 * (p : ℝ))) * (m * t ^ p) ≤ E (t / 2) - E t := by
      have hcm_nn : 0 ≤ c * m / (p : ℝ) := div_nonneg (mul_nonneg hc.le hm_nn) hp_pos.le
      calc (c / (2 * (p : ℝ))) * (m * t ^ p)
          = (c * m / (p : ℝ)) * ((1 / 2 : ℝ) * t ^ p) := by ring
        _ ≤ (c * m / (p : ℝ)) * (t ^ p - (t / 2) ^ p) := mul_le_mul_of_nonneg_left hpow_diff hcm_nn
        _ ≤ E (t / 2) - E t := by linarith
    have hsInf_prod : sInf (g '' Set.Icc 0 t) * t ^ p ≤
        ((2 * (p : ℝ)) / c) * (E (t / 2) - E t) := by
      have hsub_mul := mul_le_mul_of_nonneg_right hsInf_le_m (pow_nonneg ht.le p)
      have hle1 : (c / (2 * (p : ℝ))) * (sInf (g '' Set.Icc 0 t) * t ^ p) ≤ E (t / 2) - E t :=
        (mul_le_mul_of_nonneg_left hsub_mul (by positivity)).trans hm_prod
      have hmul := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ (2 * (p : ℝ)) / c)
      rwa [show ((2 * (p : ℝ)) / c) * ((c / (2 * (p : ℝ))) * (sInf (g '' Set.Icc 0 t) * t ^ p)) =
        sInf (g '' Set.Icc 0 t) * t ^ p by field_simp [hc.ne', hp_pos.ne']] at hmul
    refine ⟨hsInf_nn, ?_⟩
    have htp_pos : 0 < t ^ p := pow_pos ht p
    have hdiv := mul_le_mul_of_nonneg_right hsInf_prod (by positivity : 0 ≤ 1 / t ^ p)
    rwa [show sInf (g '' Set.Icc 0 t) * t ^ p * (1 / t ^ p) = sInf (g '' Set.Icc 0 t) by
      field_simp [htp_pos.ne']] at hdiv
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), hdiff_zero.eventually (gt_mem_nhds hε)] with t ht hlt
  obtain ⟨hnn, hle⟩ := hbound t ht
  have htp_nn : 0 ≤ 1 / t ^ p := by positivity
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg htp_nn]
  exact hle.trans (mul_le_mul_of_nonneg_right hlt.le htp_nn)

private lemma sum_Ico_succ_sub (E : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (E (i + 1) - E i) = E b - E a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right a d), ih (Nat.le_add_right a d)]
    ring

/-- Discrete dyadic `=o[atTop]` rate lemma: if $E, g : \mathbb{N} \to \mathbb{R}$ are nonnegative
and satisfy $E(i + 1) - E(i) \le -c i^p g(i)$ eventually for some $c > 0$ and $p \in \mathbb{N}$,
then $\min_{0 \le i \le k} g(i) = o(1 / k^{p+1})$ as $k \to \infty$. -/
theorem inf'_Iic_isLittleO_inv_pow {E g : ℕ → ℝ} {p : ℕ} {c : ℝ} (hc : 0 < c)
    (hE_nonneg : ∀ k : ℕ, 0 ≤ E k) (hg_nonneg : ∀ i : ℕ, 0 ≤ g i)
    (hstep : ∃ K₀ : ℕ, ∀ i ≥ K₀, E (i + 1) - E i ≤ -c * (i : ℝ) ^ p * g i) :
    (fun k : ℕ ↦ (Finset.Iic k).inf' Finset.nonempty_Iic g) =o[Filter.atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ (p + 1)) := by
  obtain ⟨K₀, hK₀⟩ := hstep
  let F : ℕ → ℝ := fun n ↦ E (K₀ + n)
  have hF_anti : Antitone F := antitone_nat_of_succ_le fun n ↦ by
    have h := hK₀ (K₀ + n) (Nat.le_add_right K₀ n)
    have hnn : 0 ≤ c * ((K₀ + n : ℕ) : ℝ) ^ p * g (K₀ + n) :=
      mul_nonneg (mul_nonneg hc.le (pow_nonneg (Nat.cast_nonneg _) p)) (hg_nonneg _)
    change E (K₀ + (n + 1)) ≤ E (K₀ + n)
    rw [show K₀ + (n + 1) = (K₀ + n) + 1 by omega]; linarith
  have hF_bdd : BddBelow (Set.range F) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hE_nonneg _⟩
  have hE_lim : Tendsto E atTop (𝓝 (⨅ n, F n)) := by
    have hshift : Tendsto (fun k : ℕ ↦ k - K₀) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨K₀ + N, fun k hk ↦ by omega⟩
    refine ((tendsto_atTop_ciInf hF_anti hF_bdd).comp hshift).congr' ?_
    filter_upwards [eventually_ge_atTop K₀] with k hk
    dsimp only [Function.comp_def, F]; rw [Nat.add_sub_of_le hk]
  have hdiv2_atTop : Tendsto (fun k : ℕ ↦ k / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨2 * N, fun k hk ↦ by omega⟩
  have hsucc_atTop : Tendsto (fun k : ℕ ↦ k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
  set C_p : ℝ := (2 * (4 : ℝ) ^ p) / c
  have hCp_pos : 0 < C_p := by positivity
  have hdiff_zero : Tendsto (fun k : ℕ ↦ C_p * (E (k / 2) - E (k + 1))) atTop (𝓝 0) := by
    have hsub := (hE_lim.comp hdiv2_atTop).sub (hE_lim.comp hsucc_atTop)
    rw [sub_self] at hsub
    simpa only [Function.comp_def, mul_zero] using hsub.const_mul C_p
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [eventually_ge_atTop (max (2 * K₀) 2),
    hdiff_zero.eventually (gt_mem_nhds hε)] with k hk hlt
  have hk_K₀ : K₀ ≤ k / 2 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set m : ℝ := (Finset.Iic k).inf' Finset.nonempty_Iic g
  have hm_nn : 0 ≤ m := Finset.le_inf' Finset.nonempty_Iic g fun i _ ↦ hg_nonneg i
  have hsum_eq : ∑ i ∈ Finset.Ico (k / 2) (k + 1), (E (i + 1) - E i) = E (k + 1) - E (k / 2) :=
    sum_Ico_succ_sub E (by omega)
  have hterm_le : ∀ i ∈ Finset.Ico (k / 2) (k + 1),
      E (i + 1) - E i ≤ -(c * ((k / 2 : ℕ) : ℝ) ^ p * m) := by
    intro i hi; rw [Finset.mem_Ico] at hi
    have hm_le : m ≤ g i := Finset.inf'_le g (Finset.mem_Iic.mpr (by omega))
    have hpow_le : ((k / 2 : ℕ) : ℝ) ^ p ≤ (i : ℝ) ^ p :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hi.1) p
    have hprod : c * ((k / 2 : ℕ) : ℝ) ^ p * m ≤ c * (i : ℝ) ^ p * g i :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hc.le) hm_le hm_nn
        (mul_nonneg hc.le (pow_nonneg (Nat.cast_nonneg _) p))
    linarith [hK₀ i (le_trans hk_K₀ hi.1)]
  set B : ℝ := c * ((k / 2 : ℕ) : ℝ) ^ p * m
  have hconst_sum : ∑ _i ∈ Finset.Ico (k / 2) (k + 1), (-B) =
      -(((k + 1 - k / 2 : ℕ) : ℝ) * B) := by
    have htel := sum_Ico_succ_sub (fun i : ℕ ↦ -(i : ℝ) * B) (a := k / 2) (b := k + 1) (by omega)
    have hstep_c : ∀ i : ℕ, -((i + 1 : ℕ) : ℝ) * B - -(i : ℝ) * B = -B := fun i ↦ by
      push_cast; ring
    simp only [hstep_c] at htel
    rw [htel, Nat.cast_sub (by omega : k / 2 ≤ k + 1)]; push_cast; ring
  have hsum_le := Finset.sum_le_sum hterm_le
  rw [hsum_eq, hconst_sum] at hsum_le
  have hcard_ge : (k : ℝ) / 2 ≤ ((k + 1 - k / 2 : ℕ) : ℝ) := by
    have hcast : (k : ℝ) ≤ ((2 * (k + 1 - k / 2) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at hcast; linarith
  have hdiv4_le : ((k : ℝ) / 4) ^ p ≤ ((k / 2 : ℕ) : ℝ) ^ p := by
    have hcast : (k : ℝ) ≤ ((4 * (k / 2) : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at hcast; exact pow_le_pow_left₀ (by positivity) (by linarith) p
  have hprod_bound : (c / (2 * (4 : ℝ) ^ p)) * (m * (k : ℝ) ^ (p + 1)) ≤
      E (k / 2) - E (k + 1) := by
    calc (c / (2 * (4 : ℝ) ^ p)) * (m * (k : ℝ) ^ (p + 1))
        = ((k : ℝ) / 2) * (c * ((k : ℝ) / 4) ^ p * m) := by rw [div_pow, pow_succ]; ring
      _ ≤ ((k + 1 - k / 2 : ℕ) : ℝ) * B := by
            refine mul_le_mul hcard_ge ?_ (by positivity) (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv4_le hc.le) hm_nn
      _ ≤ E (k / 2) - E (k + 1) := by linarith
  have hm_kp : m * (k : ℝ) ^ (p + 1) ≤ C_p * (E (k / 2) - E (k + 1)) := by
    have hmul := mul_le_mul_of_nonneg_left hprod_bound hCp_pos.le
    rwa [show C_p * ((c / (2 * (4 : ℝ) ^ p)) * (m * (k : ℝ) ^ (p + 1))) =
      m * (k : ℝ) ^ (p + 1) by dsimp only [C_p]; field_simp [hc.ne']] at hmul
  have hkp_pos : (0 : ℝ) < (k : ℝ) ^ (p + 1) := pow_pos hk_pos (p + 1)
  have hinv_nn : 0 ≤ 1 / (k : ℝ) ^ (p + 1) := by positivity
  have hm_le_rhs : m ≤ (C_p * (E (k / 2) - E (k + 1))) * (1 / (k : ℝ) ^ (p + 1)) := by
    have hdiv := mul_le_mul_of_nonneg_right hm_kp hinv_nn
    rwa [show m * (k : ℝ) ^ (p + 1) * (1 / (k : ℝ) ^ (p + 1)) = m by
      field_simp [hkp_pos.ne']] at hdiv
  rw [Real.norm_of_nonneg hm_nn, Real.norm_of_nonneg hinv_nn]
  exact hm_le_rhs.trans (mul_le_mul_of_nonneg_right hlt.le hinv_nn)

/-- Index-shift transfer for discrete minima: if $q \ge 1$, $g \ge 0$, and
$\min_{0 \le i \le k} g(i + 1) = o(1 / k^q)$, then $\min_{0 \le i \le k} g(i) = o(1 / k^q)$. -/
theorem inf'_Iic_of_succ_isLittleO_inv_pow {g : ℕ → ℝ} {q : ℕ} (hq : 1 ≤ q)
    (h : (fun k : ℕ ↦ (Finset.Iic k).inf' Finset.nonempty_Iic (fun i ↦ g (i + 1))) =o[Filter.atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ q))
    (hg : ∀ i : ℕ, 0 ≤ g i) :
    (fun k : ℕ ↦ (Finset.Iic k).inf' Finset.nonempty_Iic g) =o[Filter.atTop]
      (fun k : ℕ ↦ 1 / (k : ℝ) ^ q) := by
  have h2q : (2 : ℝ) ≤ (2 : ℝ) ^ q := le_self_pow₀ (by norm_num) (by omega)
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := lt_of_lt_of_le two_pos h2q
  rw [Asymptotics.isLittleO_iff] at h ⊢; intro ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (h (div_pos hε h2q_pos))
  rw [eventually_atTop]; refine ⟨max (M₀ + 1) 2, fun k hk ↦ ?_⟩
  set m : ℕ := k - 1
  have hm_ge : M₀ ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnn_k : 0 ≤ (Finset.Iic k).inf' Finset.nonempty_Iic g :=
    Finset.le_inf' Finset.nonempty_Iic g fun i _ ↦ hg i
  have hnn_m : 0 ≤ (Finset.Iic m).inf' Finset.nonempty_Iic (fun i ↦ g (i + 1)) :=
    Finset.le_inf' Finset.nonempty_Iic _ fun i _ ↦ hg (i + 1)
  have hinf_le : (Finset.Iic k).inf' Finset.nonempty_Iic g ≤
      (Finset.Iic m).inf' Finset.nonempty_Iic (fun i ↦ g (i + 1)) :=
    Finset.le_inf' Finset.nonempty_Iic _ fun i hi ↦
      Finset.inf'_le g (Finset.mem_Iic.mpr (by rw [Finset.mem_Iic] at hi; omega))
  have hstep := hM₀ m hm_ge
  have hinv_m_nn : 0 ≤ 1 / (m : ℝ) ^ q := by positivity
  have hinv_k_nn : 0 ≤ 1 / (k : ℝ) ^ q := by positivity
  rw [Real.norm_of_nonneg hnn_m, Real.norm_of_nonneg hinv_m_nn] at hstep
  rw [Real.norm_of_nonneg hnn_k, Real.norm_of_nonneg hinv_k_nn]
  have hk_le_2m : (k : ℝ) ≤ 2 * (m : ℝ) := by
    have hcast : (k : ℝ) ≤ ((2 * m : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    simpa using hcast
  have hpow_le : (k : ℝ) ^ q ≤ (2 : ℝ) ^ q * (m : ℝ) ^ q := by
    simpa only [mul_pow] using pow_le_pow_left₀ hk_pos.le hk_le_2m q
  have hinv_le : 1 / (m : ℝ) ^ q ≤ (2 : ℝ) ^ q * (1 / (k : ℝ) ^ q) := by
    have hmq_pos : 0 < (m : ℝ) ^ q := pow_pos hm_pos q
    have hkq_pos : 0 < (k : ℝ) ^ q := pow_pos hk_pos q
    have hdiv := mul_le_mul_of_nonneg_right hpow_le
      (by positivity : 0 ≤ 1 / ((m : ℝ) ^ q * (k : ℝ) ^ q))
    rwa [show (k : ℝ) ^ q * (1 / ((m : ℝ) ^ q * (k : ℝ) ^ q)) = 1 / (m : ℝ) ^ q by
        field_simp [hmq_pos.ne', hkq_pos.ne'],
      show (2 : ℝ) ^ q * (m : ℝ) ^ q * (1 / ((m : ℝ) ^ q * (k : ℝ) ^ q)) =
        (2 : ℝ) ^ q * (1 / (k : ℝ) ^ q) by field_simp [hmq_pos.ne', hkq_pos.ne']] at hdiv
  calc (Finset.Iic k).inf' Finset.nonempty_Iic g
      ≤ (Finset.Iic m).inf' Finset.nonempty_Iic (fun i ↦ g (i + 1)) := hinf_le
    _ ≤ ε / (2 : ℝ) ^ q * (1 / (m : ℝ) ^ q) := hstep
    _ ≤ ε / (2 : ℝ) ^ q * ((2 : ℝ) ^ q * (1 / (k : ℝ) ^ q)) :=
        mul_le_mul_of_nonneg_left hinv_le (div_nonneg hε.le h2q_pos.le)
    _ = ε * (1 / (k : ℝ) ^ q) := by field_simp [h2q_pos.ne']

end DyadicAsymptotics

end Papers.arxiv_2308_03242
