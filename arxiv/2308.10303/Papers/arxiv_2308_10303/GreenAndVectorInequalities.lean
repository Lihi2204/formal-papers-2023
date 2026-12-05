module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushik Mohanta, Jagmohan Tyagi, "Improved
   Hardy inequalities on Riemannian Manifolds", arXiv:2308.10303,
   https://arxiv.org/abs/2308.10303v1, DOI: https://doi.org/10.1080/17476933.2023.2247998.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10303.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Green's Formula, Weak Formulations, and Vector Inequalities

This module formalizes three ingredients from Kaushik Mohanta and Jagmohan Tyagi, *Improved Hardy
inequalities on Riemannian Manifolds* (`arXiv:2308.10303v1`), under standard Lean axioms:

1. **Divergence product rule and Lemma 9 (Green's formula)**:
   `divergence_smul_eq_add_inner_mgradient` (`main.tex:320`), `greens_formula_divergence`,
   `greens_formula_pLaplaceBeltrami`, `greens_formula_pLaplaceBeltrami_symm`, and
   `greens_formula_laplaceBeltrami` on any open subset $\Omega \subseteq M$.
2. **Weak-formulation derivations**: showing strong differential inequalities on $\rho$ and
   $\varphi$ over an open domain $\Omega \subseteq M$ imply `WeakSuperharmonicWeight`,
   `WeakSubquadraticWeight`, and `WeakRemainderSubsolution`.
3. **Lemma 10 (vector inequalities)**: general ($1 < p < \infty$),
   subquadratic ($1 \le p \le 2$), and superquadratic ($p \ge 2$) estimates for
   $\|X + Y\|^p - \|X\|^p$ on any real inner product space and on tangent spaces $T_x M$.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_10303

open Bundle FiberBundle Filter MeasureTheory Riemannian.Tensor Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

/-! ### Part 1: Divergence Product Rule and Lemma 9 (Green's Formula) -/

section GreenFormula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem continuousAt_inner_mgradient_of_contMDiffAt {ρ : M → ℝ}
    {X : (x : M) → TangentSpace I x} {x : M}
    (hρ : ContMDiffAt I 𝓘(ℝ) 1 ρ x) (hX : ContMDiffAt I I.tangent 1 (T% X) x) :
    ContinuousAt (fun y ↦ inner ℝ (X y) (mgradient I ρ y)) x := by
  have h1 : ContMDiffAt I.tangent 𝓘(ℝ) 0 (fun v : TangentBundle I M ↦ mvfderiv I ρ v.1 v.2)
      ⟨x, X x⟩ :=
    hρ.contMDiffAt_mvfderiv_apply (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)
  simpa only [Function.comp_def, inner_mgradient_right] using
    (h1.comp x (hX.of_le (by norm_num))).continuousAt

private theorem continuousAt_norm_mgradient_of_contMDiffAt
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 1 f x) :
    ContinuousAt (fun y ↦ ‖mgradient I f y‖) x := by
  have : IsManifold I (0 + 1) M := by rw [zero_add]; infer_instance
  have : IsContMDiffRiemannianBundle I 0 E (fun y : M ↦ TangentSpace I y) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have hmf : ContMDiffAt I I.tangent 0 (T% (mgradient I f)) x :=
    contMDiffAt_mgradient (n := 0) (by rwa [zero_add])
  have hdg : ContMDiffAt I.tangent 𝓘(ℝ) 0 (fun v : TangentBundle I M ↦ mvfderiv I f v.1 v.2)
      ⟨x, mgradient I f x⟩ :=
    hf.contMDiffAt_mvfderiv_apply (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)
  have hsq : ContinuousAt (fun y ↦ ‖mgradient I f y‖ ^ 2) x := by
    simpa only [Function.comp_def, ← inner_mgradient_right, real_inner_self_eq_norm_sq] using
      (hdg.comp x hmf).continuousAt
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Product rule for the Riemannian divergence:
$\mathrm{div}(f X) = f \mathrm{div}(X) + \langle \nabla f, X \rangle$. -/
theorem divergence_smul_eq_add_inner_mgradient (f : M → ℝ)
    (X : (x : M) → TangentSpace I x) (x : M)
    (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) x) :
    divergence I (f • X) x = f x * divergence I X x + inner ℝ (mgradient I f x) (X x) := by
  rw [divergence_smul_function I f X x hf hX, inner_mgradient]

/-- Divergence identity for a power-weighted $p$-gradient field:
$\mathrm{div}(\rho^r |\nabla \rho|^{p-2} \nabla \rho) =
 \rho^r \Delta_p \rho + r \rho^{r-1} \|\nabla \rho\|^p$. -/
theorem divergence_rpow_smul_pGradientField {p : ℝ} (hp : 1 < p) (r : ℝ)
    {ρ : M → ℝ} {x : M}
    (hρ_diff : MDifferentiableAt I 𝓘(ℝ) ρ x) (hρ_pos : 0 < ρ x)
    (hX : MDifferentiableAt I I.tangent (T% (pGradientField I p ρ)) x) :
    divergence I (fun y ↦ ρ y ^ r • pGradientField I p ρ y) x =
      ρ x ^ r * pLaplaceBeltrami I p ρ x + r * ρ x ^ (r - 1) * ‖mgradient I ρ x‖ ^ p := by
  have hdiv := divergence_smul_eq_add_inner_mgradient (fun y ↦ ρ y ^ r) (pGradientField I p ρ) x
    (mdifferentiableAt_rpow_of_pos hρ_diff hρ_pos r) hX
  rw [mgradient_rpow_of_pos hρ_diff hρ_pos r, real_inner_smul_left,
    inner_self_pGradientField I hp ρ x, ← pLaplaceBeltrami_apply] at hdiv
  exact hdiv

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem integrable_mul_divergence_and_ibp {Ω : Set M} (hΩ : IsOpen Ω) {ξ : M → ℝ}
    (hξ : IsCc1On I Ω ξ) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiffOn I I.tangent 1 (T% X) Ω) :
    Integrable (fun x ↦ ξ x * divergence I X x) (riemannianVolume I M) ∧
      ∫ x, inner ℝ (X x) (mgradient I ξ x) ∂riemannianVolume I M =
        -∫ x, ξ x * divergence I X x ∂riemannianVolume I M := by
  let W : (x : M) → TangentSpace I x := ξ • X
  have hW : ContMDiff I I.tangent 1 (T% W) :=
    ContMDiffOn.smul_section_of_tsupport hξ.contMDiff.contMDiffOn hΩ hξ.tsupport_subset hX
  have hWc : HasCompactSupport (β := E) W :=
    hξ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left _ _)
  have hdivW_int : Integrable (divergence I W) (riemannianVolume I M) :=
    integrable_divergence hW hWc
  have hinner_int : Integrable (fun x ↦ inner ℝ (X x) (mgradient I ξ x)) (riemannianVolume I M) :=
    integrable_of_isCc1On_of_continuousAt hξ
      (fun x hx ↦ continuousAt_inner_mgradient_of_contMDiffAt (hξ.contMDiff x)
        (hX.contMDiffAt (hΩ.mem_nhds hx)))
      (fun x hx ↦ by rw [mgradient_eq_zero_of_notMem_tsupport I hx, inner_zero_right])
  have hpt (x : M) : divergence I W x =
      ξ x * divergence I X x + inner ℝ (X x) (mgradient I ξ x) := by
    by_cases hx : x ∈ Ω
    · have h := divergence_smul_eq_add_inner_mgradient ξ X x
        ((hξ.contMDiff x).mdifferentiableAt one_ne_zero)
        ((hX.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero)
      rwa [real_inner_comm] at h
    · have hxts : x ∉ tsupport ξ := fun h ↦ hx (hξ.tsupport_subset h)
      have hxW : x ∉ tsupport (α := E) W := fun h ↦ hxts (tsupport_smul_subset_left ξ X h)
      rw [divergence_eq_zero_of_notMem_tsupport I hxW, image_eq_zero_of_notMem_tsupport hxts,
        zero_mul, mgradient_eq_zero_of_notMem_tsupport I hxts, inner_zero_right, add_zero]
  have hmul_int : Integrable (fun x ↦ ξ x * divergence I X x) (riemannianVolume I M) :=
    (hdivW_int.sub hinner_int).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, hpt]; ring)
  refine ⟨hmul_int, ?_⟩
  have h0 := integral_divergence_eq_zero hW hWc
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add hmul_int hinner_int] at h0
  exact eq_neg_of_add_eq_zero_right h0

/-- **Lemma 9 (Green's formula)** (`\label{green}`, `main.tex:322-328`): divergence
integration-by-parts formula on an open subset $\Omega \subseteq M$ for a vector field $X$ that is
$C^1$ on $\Omega$ and $\xi \in C_c^1(\Omega)$. -/
theorem greens_formula_divergence {Ω : Set M} (hΩ : IsOpen Ω) {ξ : M → ℝ}
    (hξ : IsCc1On I Ω ξ) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiffOn I I.tangent 1 (T% X) Ω) :
    ∫ x in Ω, inner ℝ (X x) (mgradient I ξ x) ∂riemannianVolume I M =
      -∫ x in Ω, ξ x * divergence I X x ∂riemannianVolume I M := by
  rw [setIntegral_eq_integral_of_isCc1On hξ fun x hx ↦ by
      rw [mgradient_eq_zero_of_notMem_tsupport I hx, inner_zero_right],
    setIntegral_eq_integral_of_isCc1On hξ fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]]
  exact (integrable_mul_divergence_and_ibp hΩ hξ hX).2

/-- **Green's formula for the $p$-Laplace-Beltrami operator**: for $\xi \in C_c^1(\Omega)$ on an
open subset $\Omega \subseteq M$ and a function $f$ whose $p$-gradient field
$|\nabla f|^{p-2} \nabla f$ is $C^1$ on $\Omega$,
$\int_\Omega \langle |\nabla f|^{p-2} \nabla f, \nabla \xi \rangle \, dV_g =
 -\int_\Omega \xi \, \Delta_p f \, dV_g$. -/
theorem greens_formula_pLaplaceBeltrami {Ω : Set M} (hΩ : IsOpen Ω) (p : ℝ) {f ξ : M → ℝ}
    (hξ : IsCc1On I Ω ξ)
    (hf : ContMDiffOn I I.tangent 1 (T% (pGradientField I p f)) Ω) :
    ∫ x in Ω, inner ℝ (pGradientField I p f x) (mgradient I ξ x) ∂riemannianVolume I M =
      -∫ x in Ω, ξ x * pLaplaceBeltrami I p f x ∂riemannianVolume I M := by
  simpa only [pLaplaceBeltrami_apply] using greens_formula_divergence hΩ hξ hf

/-- Symmetric inner-product form of Green's formula for the $p$-Laplace-Beltrami operator on an
open subset $\Omega \subseteq M$. -/
theorem greens_formula_pLaplaceBeltrami_symm {Ω : Set M} (hΩ : IsOpen Ω) (p : ℝ) {f ξ : M → ℝ}
    (hξ : IsCc1On I Ω ξ)
    (hf : ContMDiffOn I I.tangent 1 (T% (pGradientField I p f)) Ω) :
    ∫ x in Ω, inner ℝ (mgradient I ξ x) (pGradientField I p f x) ∂riemannianVolume I M =
      -∫ x in Ω, ξ x * pLaplaceBeltrami I p f x ∂riemannianVolume I M := by
  have heq : (fun x ↦ inner ℝ (mgradient I ξ x) (pGradientField I p f x)) =
      fun x ↦ inner ℝ (pGradientField I p f x) (mgradient I ξ x) :=
    funext fun x ↦ real_inner_comm _ _
  rw [heq]
  exact greens_formula_pLaplaceBeltrami hΩ p hξ hf

/-- Specialization of **Lemma 9** to the Laplace-Beltrami operator ($p = 2$) for
$f \in C^2(\Omega)$ on an open subset $\Omega \subseteq M$ and $\xi \in C_c^1(\Omega)$. -/
theorem greens_formula_laplaceBeltrami {Ω : Set M} (hΩ : IsOpen Ω) {f ξ : M → ℝ}
    (hξ : IsCc1On I Ω ξ) (hf : ContMDiffOn I 𝓘(ℝ) 2 f Ω) :
    ∫ x in Ω, inner ℝ (mgradient I f x) (mgradient I ξ x) ∂riemannianVolume I M =
      -∫ x in Ω, ξ x * laplaceBeltrami I f x ∂riemannianVolume I M := by
  have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  have hgrad : ContMDiffOn I I.tangent 1 (T% (mgradient I f)) Ω := fun x hx ↦
    (contMDiffAt_mgradient (n := 1) (by
      simpa only [one_add_one_eq_two] using hf.contMDiffAt (hΩ.mem_nhds hx))).contMDiffWithinAt
  simpa only [laplaceBeltrami_def] using greens_formula_divergence hΩ hξ hgrad

/-! ### Part 2: Weak Formulations from Strong Differential Inequalities -/

/-- Integration by parts against a power-weighted $p$-gradient field on an open subset
$\Omega \subseteq M$. -/
theorem integral_inner_mgradient_pGradientField_mul_rpow {Ω : Set M} (hΩ : IsOpen Ω) {p : ℝ}
    (hp : 1 < p) (r : ℝ) {ρ ξ : M → ℝ}
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hX : ContMDiffOn I I.tangent 1 (T% (pGradientField I p ρ)) Ω) (hξ : IsCc1On I Ω ξ) :
    ∫ x in Ω, inner ℝ (mgradient I ξ x) (pGradientField I p ρ x) * ρ x ^ r
        ∂riemannianVolume I M =
      -∫ x in Ω, ξ x * (ρ x ^ r * pLaplaceBeltrami I p ρ x +
        r * ρ x ^ (r - 1) * ‖mgradient I ρ x‖ ^ p) ∂riemannianVolume I M := by
  have hρr : ContMDiffOn I 𝓘(ℝ) 1 (fun x ↦ ρ x ^ r) Ω := fun x hx ↦
    (contMDiffAt_rpow_of_pos (hρ.contMDiffAt (hΩ.mem_nhds hx)) (hρ_pos x hx) r).contMDiffWithinAt
  have hgreen := greens_formula_divergence hΩ hξ (ContMDiffOn.smul_section hρr hX)
  have hlhs : (fun x ↦ inner ℝ (((fun y ↦ ρ y ^ r) • pGradientField I p ρ) x)
        (mgradient I ξ x)) =
      fun x ↦ inner ℝ (mgradient I ξ x) (pGradientField I p ρ x) * ρ x ^ r :=
    funext fun x ↦ by
      change inner ℝ (ρ x ^ r • pGradientField I p ρ x) (mgradient I ξ x) = _
      rw [real_inner_smul_left, real_inner_comm (pGradientField I p ρ x), mul_comm]
  have hrhs : ∫ x in Ω, ξ x * divergence I ((fun y ↦ ρ y ^ r) • pGradientField I p ρ) x
        ∂riemannianVolume I M =
      ∫ x in Ω, ξ x * (ρ x ^ r * pLaplaceBeltrami I p ρ x +
        r * ρ x ^ (r - 1) * ‖mgradient I ρ x‖ ^ p) ∂riemannianVolume I M :=
    setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ congrArg (ξ x * ·) <|
      divergence_rpow_smul_pGradientField hp r
        ((hρ.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero) (hρ_pos x hx)
        ((hX.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero)
  rw [hlhs, hrhs] at hgreen
  exact hgreen

/-- The strong differential inequality on $\rho$ over an open domain $\Omega \subseteq M$ implies
`WeakSuperharmonicWeight`. -/
theorem weakSuperharmonicWeight_of_pLaplaceBeltrami_ineq {Ω : Set M} (hΩ : IsOpen Ω) {p α β : ℝ}
    (hp : 1 < p) (hβ : p - 1 + β ≠ 0) {ρ : M → ℝ}
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hX : ContMDiffOn I I.tangent 1 (T% (pGradientField I p ρ)) Ω)
    (heq5 : ∀ x ∈ Ω,
      ((α + β) / (p - 1 + β)) * (‖mgradient I ρ x‖ ^ p / ρ x) ≤
        (-1 / (p - 1 + β)) * pLaplaceBeltrami I p ρ x) :
    WeakSuperharmonicWeight I Ω p α β ρ := by
  rw [weakSuperharmonicWeight_iff]
  intro ξ hξ hξ_nonneg
  let Z : (x : M) → TangentSpace I x := (fun y ↦ ρ y ^ (-p + 1 + α)) • pGradientField I p ρ
  have hρr : ContMDiffOn I 𝓘(ℝ) 1 (fun x ↦ ρ x ^ (-p + 1 + α)) Ω := fun x hx ↦
    (contMDiffAt_rpow_of_pos (hρ.contMDiffAt (hΩ.mem_nhds hx))
      (hρ_pos x hx) (-p + 1 + α)).contMDiffWithinAt
  have hZ : ContMDiffOn I I.tangent 1 (T% Z) Ω := ContMDiffOn.smul_section hρr hX
  have hgreen := greens_formula_divergence hΩ hξ hZ
  have hglhs : (fun x ↦ inner ℝ (Z x) (mgradient I ξ x)) =
      fun x ↦ inner ℝ (mgradient I ξ x) (pGradientField I p ρ x) * ρ x ^ (-p + 1 + α) :=
    funext fun x ↦ by
      change inner ℝ (ρ x ^ (-p + 1 + α) • pGradientField I p ρ x) (mgradient I ξ x) = _
      rw [real_inner_smul_left, real_inner_comm (pGradientField I p ρ x), mul_comm]
  rw [hglhs] at hgreen
  rw [hgreen,
    setIntegral_eq_integral_of_isCc1On hξ fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero],
    setIntegral_eq_integral_of_isCc1On hξ fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul],
    mul_neg, ← neg_mul, ← integral_const_mul]
  have hintL : Integrable (fun x ↦ (‖mgradient I ρ x‖ ^ p / ρ x ^ (p - α)) * ξ x)
      (riemannianVolume I M) :=
    integrable_of_isCc1On_of_continuousAt hξ
      (fun x hx ↦ (((continuousAt_norm_mgradient_of_contMDiffAt
          (hρ.contMDiffAt (hΩ.mem_nhds hx))).rpow_const (Or.inr (by linarith))).div
        ((hρ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const (Or.inl (hρ_pos x hx).ne'))
        (Real.rpow_pos_of_pos (hρ_pos x hx) _).ne').mul hξ.continuous.continuousAt)
      (fun x hx ↦ by simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero])
  have hintR : Integrable (fun x ↦ -(1 / (p - 1 + β)) * (ξ x * divergence I Z x))
      (riemannianVolume I M) :=
    (integrable_mul_divergence_and_ibp hΩ hξ hZ).1.const_mul _
  refine MeasureTheory.integral_mono hintL hintR fun x ↦ ?_
  by_cases hx : x ∈ tsupport ξ
  · have hxΩ : x ∈ Ω := hξ.tsupport_subset hx
    have hρx : 0 < ρ x := hρ_pos x hxΩ
    have hdivZ : divergence I Z x =
        ρ x ^ (-p + 1 + α) * pLaplaceBeltrami I p ρ x +
          (-p + 1 + α) * ρ x ^ (-p + 1 + α - 1) * ‖mgradient I ρ x‖ ^ p :=
      divergence_rpow_smul_pGradientField hp (-p + 1 + α)
        ((hρ.contMDiffAt (hΩ.mem_nhds hxΩ)).mdifferentiableAt one_ne_zero) hρx
        ((hX.contMDiffAt (hΩ.mem_nhds hxΩ)).mdifferentiableAt one_ne_zero)
    rw [hdivZ]
    have hineq := mul_le_mul_of_nonneg_left (heq5 x hxΩ)
      (mul_nonneg (hξ_nonneg x hxΩ) (Real.rpow_nonneg hρx.le (-p + 1 + α)))
    have hr1 : ρ x ^ (-p + 1 + α) / ρ x = (ρ x ^ (p - α))⁻¹ := by
      rw [← Real.rpow_sub_one hρx.ne', ← Real.rpow_neg hρx.le]; congr 1; ring
    have hr2 : ρ x ^ (-p + 1 + α - 1) = (ρ x ^ (p - α))⁻¹ := by
      rw [← Real.rpow_neg hρx.le]; congr 1; ring
    have hc : (α + β) / (p - 1 + β) + (-1 / (p - 1 + β)) * (-p + 1 + α) = 1 := by
      field_simp; ring
    have hL : ξ x * ρ x ^ (-p + 1 + α) *
        (((α + β) / (p - 1 + β)) * (‖mgradient I ρ x‖ ^ p / ρ x)) =
        ((α + β) / (p - 1 + β)) * ((‖mgradient I ρ x‖ ^ p / ρ x ^ (p - α)) * ξ x) := by
      rw [div_eq_mul_inv (‖mgradient I ρ x‖ ^ p) (ρ x), div_eq_mul_inv _ (ρ x ^ (p - α)), ← hr1,
        div_eq_mul_inv]; ring
    rw [hL] at hineq
    have hid : (‖mgradient I ρ x‖ ^ p / ρ x ^ (p - α)) * ξ x =
        ((α + β) / (p - 1 + β)) * ((‖mgradient I ρ x‖ ^ p / ρ x ^ (p - α)) * ξ x) +
        (-1 / (p - 1 + β)) * (ξ x *
          ((-p + 1 + α) * ρ x ^ (-p + 1 + α - 1) * ‖mgradient I ρ x‖ ^ p)) := by
      rw [hr2, div_eq_mul_inv]
      calc ‖mgradient I ρ x‖ ^ p * (ρ x ^ (p - α))⁻¹ * ξ x
          = ((α + β) / (p - 1 + β) + (-1 / (p - 1 + β)) * (-p + 1 + α)) *
            (‖mgradient I ρ x‖ ^ p * (ρ x ^ (p - α))⁻¹ * ξ x) := by rw [hc, one_mul]
        _ = _ := by ring
    linarith [show -(1 / (p - 1 + β)) * (ξ x * (ρ x ^ (-p + 1 + α) * pLaplaceBeltrami I p ρ x +
        (-p + 1 + α) * ρ x ^ (-p + 1 + α - 1) * ‖mgradient I ρ x‖ ^ p)) =
      ξ x * ρ x ^ (-p + 1 + α) * ((-1 / (p - 1 + β)) * pLaplaceBeltrami I p ρ x) +
        (-1 / (p - 1 + β)) * (ξ x *
          ((-p + 1 + α) * ρ x ^ (-p + 1 + α - 1) * ‖mgradient I ρ x‖ ^ p)) by ring]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- The shifted strong differential inequality on $\rho$ over an open domain $\Omega \subseteq M$
implies `WeakSubquadraticWeight`. -/
theorem weakSubquadraticWeight_of_pLaplaceBeltrami_ineq {Ω : Set M} (hΩ : IsOpen Ω) {p α β : ℝ}
    (hp : 1 < p) (hβ : p - 1 + β ≠ 0) {ρ : M → ℝ}
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hX : ContMDiffOn I I.tangent 1 (T% (pGradientField I p ρ)) Ω)
    (heq219 : ∀ x ∈ Ω,
      ((p - 1 + α + 2 * β) / (p - 1 + β)) * (‖mgradient I ρ x‖ ^ p / ρ x) ≤
        (-1 / (p - 1 + β)) * pLaplaceBeltrami I p ρ x) :
    WeakSubquadraticWeight I Ω p α β ρ := by
  have hsuper : WeakSuperharmonicWeight I Ω p (p - 1 + α + β) β ρ :=
    weakSuperharmonicWeight_of_pLaplaceBeltrami_ineq hΩ hp hβ hρ hρ_pos hX fun x hx ↦ by
      rw [show p - 1 + α + β + β = p - 1 + α + 2 * β by ring]; exact heq219 x hx
  rw [weakSubquadraticWeight_iff]
  rw [weakSuperharmonicWeight_iff] at hsuper
  intro ξ hξ hξ_nonneg
  have h1 := hsuper ξ hξ hξ_nonneg
  rw [show -p + 1 + (p - 1 + α + β) = α + β by ring] at h1
  have hlhs : ∫ x in Ω, (‖mgradient I ρ x‖ ^ p / ρ x) * ρ x ^ (α + β) * ξ x
        ∂riemannianVolume I M =
      ∫ x in Ω, (‖mgradient I ρ x‖ ^ p / ρ x ^ (p - (p - 1 + α + β))) * ξ x
        ∂riemannianVolume I M := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
    have hne : ρ x ^ (α + β) ≠ 0 := (Real.rpow_pos_of_pos (hρ_pos x hx) _).ne'
    rw [show p - (p - 1 + α + β) = 1 - (α + β) by ring, Real.rpow_sub (hρ_pos x hx), Real.rpow_one]
    field_simp
  rwa [hlhs]

/-- The strong differential inequality linking $\varphi$, $\rho$, and $V$ over an open domain
$\Omega \subseteq M$ implies `WeakRemainderSubsolution`. -/
theorem weakRemainderSubsolution_of_pLaplaceBeltrami_ineq {Ω : Set M} (hΩ : IsOpen Ω) {p α β : ℝ}
    (hp : 1 < p) {ρ V φ : M → ℝ}
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hφ : ContMDiffOn I 𝓘(ℝ) 1 φ Ω) (hφ_pos : ∀ x ∈ Ω, 0 < φ x)
    (hXφ : ContMDiffOn I I.tangent 1 (T% (pGradientField I p φ)) Ω)
    (hV_cont : ∀ x ∈ Ω, ContinuousAt V x)
    (heq224 : ∀ x ∈ Ω,
      pLaplaceBeltrami I p φ x +
        (p - 1 + α + β) * (inner ℝ (pGradientField I p φ x) (mgradient I ρ x) / ρ x) +
        (V x / hardyConstantC p) * φ x ^ (p - 1) ≤ 0) :
    WeakRemainderSubsolution I Ω p α β ρ V φ := by
  rw [weakRemainderSubsolution_iff]
  intro ξ hξ hξ_nonneg
  let g : M → ℝ := fun x ↦ φ x ^ (-p + 1) * ρ x ^ α
  let Z : (x : M) → TangentSpace I x := g • pGradientField I p φ
  have hφr : ContMDiffOn I 𝓘(ℝ) 1 (fun x ↦ φ x ^ (-p + 1)) Ω := fun x hx ↦
    (contMDiffAt_rpow_of_pos (hφ.contMDiffAt (hΩ.mem_nhds hx))
      (hφ_pos x hx) (-p + 1)).contMDiffWithinAt
  have hρr : ContMDiffOn I 𝓘(ℝ) 1 (fun x ↦ ρ x ^ α) Ω := fun x hx ↦
    (contMDiffAt_rpow_of_pos (hρ.contMDiffAt (hΩ.mem_nhds hx))
      (hρ_pos x hx) α).contMDiffWithinAt
  have hZ : ContMDiffOn I I.tangent 1 (T% Z) Ω := ContMDiffOn.smul_section (hφr.mul hρr) hXφ
  have hgreen := greens_formula_divergence hΩ hξ hZ
  have hglhs : (fun x ↦ inner ℝ (Z x) (mgradient I ξ x)) =
      fun x ↦ inner ℝ (pGradientField I p φ x) (mgradient I ξ x) * φ x ^ (-p + 1) * ρ x ^ α :=
    funext fun x ↦ by
      change inner ℝ ((φ x ^ (-p + 1) * ρ x ^ α) • pGradientField I p φ x) (mgradient I ξ x) = _
      rw [real_inner_smul_left]; ring
  rw [hglhs] at hgreen
  have hdivZ : ∀ x ∈ Ω, divergence I Z x =
      φ x ^ (-p + 1) * ρ x ^ α * pLaplaceBeltrami I p φ x +
        α * φ x ^ (-p + 1) * ρ x ^ (α - 1) * inner ℝ (pGradientField I p φ x) (mgradient I ρ x) -
        (p - 1) * ‖mgradient I φ x‖ ^ p * ρ x ^ α * φ x ^ (-p) := by
    intro x hx
    have h1 := divergence_smul_eq_add_inner_mgradient g (pGradientField I p φ) x
      (((hφr.mul hρr).contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero)
      ((hXφ.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero)
    have hgrad_g := mgradient_mul_apply
      ((hφr.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero)
      ((hρr.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero)
    rw [mgradient_rpow_of_pos ((hρ.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero)
        (hρ_pos x hx) α,
      mgradient_rpow_of_pos ((hφ.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero)
        (hφ_pos x hx) (-p + 1)] at hgrad_g
    rw [h1, hgrad_g, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, inner_self_pGradientField I hp φ x,
      real_inner_comm (mgradient I ρ x), pLaplaceBeltrami_apply, show -p + 1 - 1 = -p by ring]
    simp only [g]; ring
  rw [hgreen,
    setIntegral_eq_integral_of_isCc1On hξ fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_mul],
    setIntegral_eq_integral_of_isCc1On hξ fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul],
    setIntegral_eq_integral_of_isCc1On hξ fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_mul, zero_mul],
    setIntegral_eq_integral_of_isCc1On hξ fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_mul, zero_mul]]
  have hint0 : Integrable (fun x ↦ (V x / hardyConstantC p) * ξ x * ρ x ^ α)
      (riemannianVolume I M) :=
    integrable_of_isCc1On_of_continuousAt hξ
      (fun x hx ↦ (((hV_cont x hx).div_const _).mul hξ.continuous.continuousAt).mul
        ((hρ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const (Or.inl (hρ_pos x hx).ne')))
      (fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_mul])
  have hint1 : Integrable (fun x ↦ -(ξ x * divergence I Z x)) (riemannianVolume I M) :=
    (integrable_mul_divergence_and_ibp hΩ hξ hZ).1.neg
  have hint2 : Integrable (fun x ↦ (p - 1) * (‖mgradient I φ x‖ ^ p * ξ x * ρ x ^ α *
      φ x ^ (-p))) (riemannianVolume I M) :=
    (integrable_of_isCc1On_of_continuousAt hξ
      (fun x hx ↦ ((((continuousAt_norm_mgradient_of_contMDiffAt
          (hφ.contMDiffAt (hΩ.mem_nhds hx))).rpow_const (Or.inr (by linarith))).mul
          hξ.continuous.continuousAt).mul
          ((hρ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const
            (Or.inl (hρ_pos x hx).ne'))).mul
        ((hφ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const (Or.inl (hφ_pos x hx).ne')))
      (fun x hx ↦ by
        simp only [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hx, mul_zero,
          zero_mul])).const_mul _
  have hint3 : Integrable (fun x ↦ (p - 1 + β) * (inner ℝ (pGradientField I p φ x)
      (mgradient I ρ x) * ξ x * φ x ^ (-p + 1) * ρ x ^ (-1 + α))) (riemannianVolume I M) :=
    (integrable_of_isCc1On_of_continuousAt hξ
      (fun x hx ↦ ((((continuousAt_inner_mgradient_of_contMDiffAt
          (hρ.contMDiffAt (hΩ.mem_nhds hx)) (hXφ.contMDiffAt (hΩ.mem_nhds hx))).mul
          hξ.continuous.continuousAt).mul
          ((hφ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const
            (Or.inl (hφ_pos x hx).ne'))).mul
        ((hρ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const (Or.inl (hρ_pos x hx).ne'))))
      (fun x hx ↦ by
        simp only [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hx, mul_zero,
          zero_mul])).const_mul _
  have hint12 : Integrable (fun x ↦ -(ξ x * divergence I Z x) -
      (p - 1) * (‖mgradient I φ x‖ ^ p * ξ x * ρ x ^ α * φ x ^ (-p))) (riemannianVolume I M) :=
    hint1.sub hint2
  rw [← integral_neg, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hint1 hint2, ← integral_sub hint12 hint3]
  refine MeasureTheory.integral_mono hint0 (hint12.sub hint3) fun x ↦ ?_
  by_cases hx : x ∈ tsupport ξ
  · have hxΩ : x ∈ Ω := hξ.tsupport_subset hx
    have hscale : 0 ≤ ξ x * φ x ^ (-p + 1) * ρ x ^ α :=
      mul_nonneg (mul_nonneg (hξ_nonneg x hxΩ) (Real.rpow_nonneg (hφ_pos x hxΩ).le _))
        (Real.rpow_nonneg (hρ_pos x hxΩ).le _)
    have hineq := mul_nonpos_of_nonneg_of_nonpos hscale (heq224 x hxΩ)
    have hρ1 : ρ x ^ (α - 1) = ρ x ^ α / ρ x := Real.rpow_sub_one (hρ_pos x hxΩ).ne' α
    have hρ2 : ρ x ^ (-1 + α) = ρ x ^ α / ρ x := by
      rw [show (-1 : ℝ) + α = α - 1 by ring, Real.rpow_sub_one (hρ_pos x hxΩ).ne']
    have hφ1 : φ x ^ (-p + 1) * φ x ^ (p - 1) = 1 := by
      rw [← Real.rpow_add (hφ_pos x hxΩ), show -p + 1 + (p - 1) = 0 by ring, Real.rpow_zero]
    rw [hdivZ x hxΩ, hρ1, hρ2]
    have hcomb : -(ξ x * (φ x ^ (-p + 1) * ρ x ^ α * pLaplaceBeltrami I p φ x +
          α * φ x ^ (-p + 1) * (ρ x ^ α / ρ x) *
            inner ℝ (pGradientField I p φ x) (mgradient I ρ x) -
          (p - 1) * ‖mgradient I φ x‖ ^ p * ρ x ^ α * φ x ^ (-p))) -
        (p - 1) * (‖mgradient I φ x‖ ^ p * ξ x * ρ x ^ α * φ x ^ (-p)) -
        (p - 1 + β) * (inner ℝ (pGradientField I p φ x) (mgradient I ρ x) * ξ x *
          φ x ^ (-p + 1) * (ρ x ^ α / ρ x)) =
        -(ξ x * φ x ^ (-p + 1) * ρ x ^ α * (pLaplaceBeltrami I p φ x +
          (p - 1 + α + β) * (inner ℝ (pGradientField I p φ x) (mgradient I ρ x) / ρ x))) := by ring
    have hterm : (V x / hardyConstantC p) * ξ x * ρ x ^ α =
        ξ x * φ x ^ (-p + 1) * ρ x ^ α * ((V x / hardyConstantC p) * φ x ^ (p - 1)) := by
      calc (V x / hardyConstantC p) * ξ x * ρ x ^ α
          = (V x / hardyConstantC p) * ξ x * ρ x ^ α * (φ x ^ (-p + 1) * φ x ^ (p - 1)) := by
            rw [hφ1, mul_one]
        _ = _ := by ring
    rw [hcomb]; linarith
  · simp [image_eq_zero_of_notMem_tsupport hx]

end GreenFormula

/-! ### Part 3: Lemma 10 (Vector Inequalities) -/

section VectorInequalities

/-- **General vector inequality** ($1 < p < \infty$, Lemma 10):
$\|X + Y\|^p - \|X\|^p \ge p \|X\|^{p-2} \langle X, Y \rangle$. -/
theorem norm_add_rpow_sub_ge_general {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {p : ℝ} (hp : 1 < p) (X Y : V) :
    p * ‖X‖ ^ (p - 2) * inner ℝ X Y ≤ ‖X + Y‖ ^ p - ‖X‖ ^ p := by
  by_cases hX : ‖X‖ = 0
  · have hX0 : X = 0 := norm_eq_zero.mp hX; subst hX0
    simp only [norm_zero, inner_zero_left, mul_zero, zero_add,
      Real.zero_rpow (by linarith : p ≠ 0), sub_zero]
    exact Real.rpow_nonneg (norm_nonneg Y) p
  · have hXpos : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg X) (Ne.symm hX)
    set t : ℝ := ‖X + Y‖ / ‖X‖
    have ht0 : 0 ≤ t := div_nonneg (norm_nonneg _) hXpos.le
    have hbernoulli : 1 + p * (t - 1) ≤ t ^ p := by
      have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : (0 : ℝ) ≤ 1 / p)
        (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp.le)) (Real.rpow_nonneg ht0 p)
        zero_le_one (by ring)
      rw [Real.one_rpow, mul_one, ← Real.rpow_mul ht0, mul_one_div_cancel (by linarith),
        Real.rpow_one] at hgm
      have hmul := mul_le_mul_of_nonneg_left hgm (by linarith : (0 : ℝ) ≤ p)
      have hmul' : p * (1 / p * t ^ p + (1 - 1 / p) * 1) = t ^ p + (p - 1) := by field_simp
      linarith
    have hcs : inner ℝ X Y / ‖X‖ ^ 2 ≤ t - 1 := by
      have h1 : ‖X‖ ^ 2 + inner ℝ X Y ≤ ‖X‖ * ‖X + Y‖ := by
        rw [← real_inner_self_eq_norm_sq, ← inner_add_right]; exact real_inner_le_norm X (X + Y)
      have h2 := div_le_div_of_nonneg_right h1 (sq_nonneg ‖X‖)
      have h3 : (‖X‖ ^ 2 + inner ℝ X Y) / ‖X‖ ^ 2 = 1 + inner ℝ X Y / ‖X‖ ^ 2 := by field_simp
      have h4 : (‖X‖ * ‖X + Y‖) / ‖X‖ ^ 2 = t := by simp only [t]; field_simp
      linarith
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_left hcs (by linarith : (0 : ℝ) ≤ p)] :
        p * (inner ℝ X Y / ‖X‖ ^ 2) ≤ t ^ p - 1) (Real.rpow_nonneg hXpos.le p)
    have hrhs : (t ^ p - 1) * ‖X‖ ^ p = ‖X + Y‖ ^ p - ‖X‖ ^ p := by
      rw [sub_mul, one_mul, Real.div_rpow (norm_nonneg _) hXpos.le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hXpos p).ne']
    have hlhs : p * (inner ℝ X Y / ‖X‖ ^ 2) * ‖X‖ ^ p = p * ‖X‖ ^ (p - 2) * inner ℝ X Y := by
      have : ‖X‖ ^ p / ‖X‖ ^ 2 = ‖X‖ ^ (p - 2) := by
        rw [← Real.rpow_natCast ‖X‖ 2, ← Real.rpow_sub hXpos]; norm_num
      rw [← this]; ring
    linarith

/-! #### Regularized 1D quadratic helpers -/

private def regQuad {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (X Y : V) (ε t : ℝ) : ℝ := ‖X + t • Y‖ ^ 2 + ε ^ 2

private def regPhi {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (X Y : V) (p ε t : ℝ) : ℝ := (regQuad X Y ε t) ^ (p / 2)

private def regPhi' {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (X Y : V) (p ε t : ℝ) : ℝ := p * (regQuad X Y ε t) ^ ((p - 2) / 2) * inner ℝ (X + t • Y) Y

private def regPhi'' {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (X Y : V) (p ε t : ℝ) : ℝ :=
  p * (regQuad X Y ε t) ^ ((p - 2) / 2) * ‖Y‖ ^ 2 +
    p * (p - 2) * (regQuad X Y ε t) ^ ((p - 4) / 2) * (inner ℝ (X + t • Y) Y) ^ 2

private theorem regQuad_pos {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (X Y : V) {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 < regQuad X Y ε t := by
  simp only [regQuad]; positivity

private theorem hasDerivAt_regQuad {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (X Y : V) (ε t : ℝ) :
    HasDerivAt (regQuad X Y ε) (2 * inner ℝ (X + t • Y) Y) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ ‖X‖ ^ 2 + 2 * s * inner ℝ X Y + s ^ 2 * ‖Y‖ ^ 2 + ε ^ 2)
      (2 * inner ℝ X Y + 2 * t * ‖Y‖ ^ 2) t := by
    have h1 := ((hasDerivAt_id t).const_mul 2).mul_const (inner ℝ X Y)
    have h2 := (hasDerivAt_pow 2 t).mul_const (‖Y‖ ^ 2)
    have h3 := ((h1.const_add (‖X‖ ^ 2)).add h2).add_const (ε ^ 2)
    refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp only [Pi.add_apply, id])).congr_deriv ?_
    push_cast; ring
  have hfun : regQuad X Y ε = fun s ↦ ‖X‖ ^ 2 + 2 * s * inner ℝ X Y + s ^ 2 * ‖Y‖ ^ 2 + ε ^ 2 :=
    funext fun s ↦ by
      simp only [regQuad, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]; ring
  rw [hfun]
  refine hd.congr_deriv ?_
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring

private theorem hasDerivAt_regPhi {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (X Y : V) (p : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (regPhi X Y p ε) (regPhi' X Y p ε t) t := by
  have h1 := (Real.hasDerivAt_rpow_const (p := p / 2) (Or.inl (regQuad_pos X Y hε t).ne')).comp t
    (hasDerivAt_regQuad X Y ε t)
  change HasDerivAt (fun s ↦ (regQuad X Y ε s) ^ (p / 2))
    (p * (regQuad X Y ε t) ^ ((p - 2) / 2) * inner ℝ (X + t • Y) Y) t
  refine h1.congr_deriv ?_
  rw [show p / 2 - 1 = (p - 2) / 2 by ring]; ring

private theorem hasDerivAt_regPhi' {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (X Y : V) (p : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (regPhi' X Y p ε) (regPhi'' X Y p ε t) t := by
  have h1 := (Real.hasDerivAt_rpow_const (p := (p - 2) / 2)
    (Or.inl (regQuad_pos X Y hε t).ne')).comp t (hasDerivAt_regQuad X Y ε t)
  have h2 : HasDerivAt (fun s ↦ inner ℝ (X + s • Y) Y) (‖Y‖ ^ 2) t := by
    have hfun : (fun s : ℝ ↦ inner ℝ (X + s • Y) Y) = fun s ↦ inner ℝ X Y + s * ‖Y‖ ^ 2 :=
      funext fun s ↦ by rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [hfun]
    simpa using ((hasDerivAt_id t).mul_const (‖Y‖ ^ 2)).const_add (inner ℝ X Y)
  change HasDerivAt (fun s ↦ p * (regQuad X Y ε s) ^ ((p - 2) / 2) * inner ℝ (X + s • Y) Y)
    (p * (regQuad X Y ε t) ^ ((p - 2) / 2) * ‖Y‖ ^ 2 +
      p * (p - 2) * (regQuad X Y ε t) ^ ((p - 4) / 2) * (inner ℝ (X + t • Y) Y) ^ 2) t
  refine ((h1.const_mul p).mul h2).congr_deriv ?_
  simp only [Function.comp_apply]
  rw [show (p - 2) / 2 - 1 = (p - 4) / 2 by ring]; ring

private theorem mul_sub_le_of_hasDerivAt_ge {ψ ψ' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt ψ (ψ' t) t)
    (hle : ∀ t ∈ Icc a b, c ≤ ψ' t) : c * (b - a) ≤ ψ b - ψ a := by
  have hg : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ ψ s - c * s) (ψ' t - c) t := fun t ht ↦
    (hderiv t ht).sub (by simpa using (hasDerivAt_id t).const_mul c)
  have hmono : MonotoneOn (fun s ↦ ψ s - c * s) (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ sub_nonneg.mpr (hle t (interior_subset ht)))
  linarith [hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab]

private theorem tendsto_regPhi_taylor {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {p : ℝ} (hp : 0 < p) {X : V} (hXpos : 0 < ‖X‖) (Y : V) :
    Tendsto (fun ε : ℝ ↦ regPhi X Y p ε 1 - regPhi X Y p ε 0 - regPhi' X Y p ε 0)
      (𝓝[>] 0) (𝓝 (‖X + Y‖ ^ p - ‖X‖ ^ p - p * ‖X‖ ^ (p - 2) * inner ℝ X Y)) := by
  have hquad (a : ℝ) : Tendsto (fun ε : ℝ ↦ a ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 (a ^ 2)) := by
    simpa using (tendsto_const_nhds (x := a ^ 2)).add
      (((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
  have hrpow0 {a : ℝ} (ha : 0 ≤ a) :
      Tendsto (fun ε : ℝ ↦ (a ^ 2 + ε ^ 2) ^ (p / 2)) (𝓝[>] 0) (𝓝 (a ^ p)) := by
    have heq : (a ^ 2) ^ (p / 2) = a ^ p := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha]; congr 1; norm_num; ring
    simpa only [Function.comp_def, heq] using
      ((Real.continuous_rpow_const (by linarith : 0 ≤ p / 2)).tendsto (a ^ 2)).comp (hquad a)
  have hrpow_pos (q : ℝ) :
      Tendsto (fun ε : ℝ ↦ (‖X‖ ^ 2 + ε ^ 2) ^ (q / 2)) (𝓝[>] 0) (𝓝 (‖X‖ ^ q)) := by
    have heq : (‖X‖ ^ 2) ^ (q / 2) = ‖X‖ ^ q := by
      rw [← Real.rpow_natCast ‖X‖ 2, ← Real.rpow_mul hXpos.le]; congr 1; norm_num; ring
    simpa only [Function.comp_def, heq] using
      (Real.continuousAt_rpow_const (‖X‖ ^ 2) (q / 2)
        (Or.inl (sq_pos_of_pos hXpos).ne')).tendsto.comp (hquad ‖X‖)
  have ht1 : Tendsto (fun ε : ℝ ↦ regPhi X Y p ε 1) (𝓝[>] 0) (𝓝 (‖X + Y‖ ^ p)) := by
    simpa only [regPhi, regQuad, one_smul] using hrpow0 (norm_nonneg (X + Y))
  have ht0 : Tendsto (fun ε : ℝ ↦ regPhi X Y p ε 0) (𝓝[>] 0) (𝓝 (‖X‖ ^ p)) := by
    simpa only [regPhi, regQuad, zero_smul, add_zero] using hrpow_pos p
  have ht' : Tendsto (fun ε : ℝ ↦ regPhi' X Y p ε 0) (𝓝[>] 0)
      (𝓝 (p * ‖X‖ ^ (p - 2) * inner ℝ X Y)) := by
    simpa only [regPhi', regQuad, zero_smul, add_zero] using
      (tendsto_const_nhds.mul (hrpow_pos (p - 2))).mul tendsto_const_nhds
  exact (ht1.sub ht0).sub ht'

/-- **Subquadratic vector inequality** ($1 \le p \le 2$, Lemma 10):
$\|X + Y\|^p - \|X\|^p \ge
 \frac{p(p-1)}{2} \frac{\|Y\|^2}{(\|X\| + \|Y\|)^{2-p}} + p \|X\|^{p-2} \langle X, Y \rangle$. -/
theorem norm_add_rpow_sub_ge_of_le_two {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (X Y : V) :
    (p * (p - 1) / 2) * (‖Y‖ ^ 2 / (‖X‖ + ‖Y‖) ^ (2 - p)) +
      p * ‖X‖ ^ (p - 2) * inner ℝ X Y ≤ ‖X + Y‖ ^ p - ‖X‖ ^ p := by
  by_cases hX : X = 0
  · subst hX
    simp only [norm_zero, zero_add, inner_zero_left, mul_zero, add_zero,
      Real.zero_rpow (by linarith : p ≠ 0), sub_zero]
    by_cases hY : Y = 0
    · simp [hY, Real.zero_rpow (by linarith : p ≠ 0)]
    · have hYpos : 0 < ‖Y‖ := norm_pos_iff.mpr hY
      rw [show ‖Y‖ ^ 2 / ‖Y‖ ^ (2 - p) = ‖Y‖ ^ p by
        rw [← Real.rpow_natCast ‖Y‖ 2, ← Real.rpow_sub hYpos]; congr 1; norm_num]
      have hc : p * (p - 1) / 2 ≤ 1 := by nlinarith
      nlinarith [Real.rpow_nonneg hYpos.le p]
  · have hXpos : 0 < ‖X‖ := norm_pos_iff.mpr hX
    have hXYpos : 0 < ‖X‖ + ‖Y‖ := add_pos_of_pos_of_nonneg hXpos (norm_nonneg Y)
    have hε_bound (ε : ℝ) (hε : 0 < ε) :
        (p * (p - 1) / 2) * (‖Y‖ ^ 2 * (‖X‖ + ‖Y‖ + ε) ^ (p - 2)) ≤
          regPhi X Y p ε 1 - regPhi X Y p ε 0 - regPhi' X Y p ε 0 := by
      set K : ℝ := p * (p - 1) * ‖Y‖ ^ 2 * (‖X‖ + ‖Y‖ + ε) ^ (p - 2)
      have hK_le : ∀ t ∈ Icc (0 : ℝ) 1, K ≤ regPhi'' X Y p ε t := fun t ht ↦ by
        have hQpos := regQuad_pos X Y hε t
        have hcs : (inner ℝ (X + t • Y) Y) ^ 2 ≤ regQuad X Y ε t * ‖Y‖ ^ 2 := by
          have h1 : (inner ℝ (X + t • Y) Y) ^ 2 ≤ (‖X + t • Y‖ * ‖Y‖) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
              exact abs_real_inner_le_norm (X + t • Y) Y)
          rw [mul_pow] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right
            (by simp only [regQuad]; linarith [sq_nonneg ε]) (sq_nonneg _))
        have hpow : (regQuad X Y ε t) ^ ((p - 4) / 2) * regQuad X Y ε t =
            (regQuad X Y ε t) ^ ((p - 2) / 2) := by
          rw [← Real.rpow_add_one hQpos.ne']; congr 1; ring
        have hterm2 := mul_le_mul_of_nonpos_left hcs
          (mul_nonpos_of_nonpos_of_nonneg (by nlinarith : p * (p - 2) ≤ 0)
            (Real.rpow_nonneg hQpos.le ((p - 4) / 2)))
        have hphi'' : p * (p - 1) * ‖Y‖ ^ 2 * (regQuad X Y ε t) ^ ((p - 2) / 2) ≤
            regPhi'' X Y p ε t := by
          have hmul : p * (p - 2) * (regQuad X Y ε t) ^ ((p - 2) / 2) * ‖Y‖ ^ 2 =
              p * (p - 2) * (regQuad X Y ε t) ^ ((p - 4) / 2) *
                (regQuad X Y ε t * ‖Y‖ ^ 2) := by rw [← hpow]; ring
          simp only [regPhi'']; linarith
        have hQle : regQuad X Y ε t ≤ (‖X‖ + ‖Y‖ + ε) ^ 2 := by
          have hnorm : ‖X + t • Y‖ ≤ ‖X‖ + ‖Y‖ := by
            calc ‖X + t • Y‖ ≤ ‖X‖ + ‖t • Y‖ := norm_add_le _ _
              _ = ‖X‖ + t * ‖Y‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
              _ ≤ ‖X‖ + 1 * ‖Y‖ := by gcongr; exact ht.2
              _ = ‖X‖ + ‖Y‖ := by ring
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          simp only [regQuad]; nlinarith [norm_nonneg X, norm_nonneg Y]
        have hrp : (‖X‖ + ‖Y‖ + ε) ^ (p - 2) ≤ (regQuad X Y ε t) ^ ((p - 2) / 2) := by
          have h1 := Real.rpow_le_rpow_of_nonpos hQpos hQle (by linarith : (p - 2) / 2 ≤ 0)
          rwa [← Real.rpow_natCast (‖X‖ + ‖Y‖ + ε) 2, ← Real.rpow_mul (by linarith),
            show ((2 : ℕ) : ℝ) * ((p - 2) / 2) = p - 2 by push_cast; ring] at h1
        exact (mul_le_mul_of_nonneg_left hrp (by positivity)).trans hphi''
      have h1 : ∀ t ∈ Icc (0 : ℝ) 1, K * t ≤ regPhi' X Y p ε t - regPhi' X Y p ε 0 :=
        fun t ht ↦ by
          linarith [mul_sub_le_of_hasDerivAt_ge ht.1 (fun s _ ↦ hasDerivAt_regPhi' X Y p hε s)
            (fun s hs ↦ hK_le s ⟨hs.1, hs.2.trans ht.2⟩)]
      have h2 := mul_sub_le_of_hasDerivAt_ge (c := 0) zero_le_one
        (fun t _ ↦ (((hasDerivAt_regPhi X Y p hε t).sub_const (regPhi X Y p ε 0)).sub
          (by simpa using (hasDerivAt_id t).const_mul (regPhi' X Y p ε 0))).sub
          ((hasDerivAt_pow 2 t).const_mul (K / 2)))
        (fun t ht ↦ by
          have : K / 2 * (↑2 * t ^ (2 - 1)) = K * t := by push_cast; ring
          linarith [h1 t ht])
      simp only [Pi.sub_apply, K] at h2 ⊢; linarith
    have htL : Tendsto (fun ε : ℝ ↦ (p * (p - 1) / 2) * (‖Y‖ ^ 2 * (‖X‖ + ‖Y‖ + ε) ^ (p - 2)))
        (𝓝[>] 0) (𝓝 ((p * (p - 1) / 2) * (‖Y‖ ^ 2 / (‖X‖ + ‖Y‖) ^ (2 - p)))) := by
      have hsum : Tendsto (fun ε : ℝ ↦ ‖X‖ + ‖Y‖ + ε) (𝓝[>] 0) (𝓝 (‖X‖ + ‖Y‖)) := by
        simpa using (tendsto_const_nhds (x := ‖X‖ + ‖Y‖)).add
          ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds)
      have hrp : Tendsto (fun ε : ℝ ↦ (‖X‖ + ‖Y‖ + ε) ^ (p - 2)) (𝓝[>] 0)
          (𝓝 (((‖X‖ + ‖Y‖) ^ (2 - p))⁻¹)) := by
        rw [← Real.rpow_neg hXYpos.le, show -(2 - p) = p - 2 by ring]
        exact (Real.continuousAt_rpow_const _ _ (Or.inl hXYpos.ne')).tendsto.comp hsum
      simpa only [div_eq_mul_inv] using (tendsto_const_nhds.mul (tendsto_const_nhds.mul hrp))
    linarith [le_of_tendsto_of_tendsto htL (tendsto_regPhi_taylor (by linarith) hXpos Y)
      (eventually_mem_nhdsWithin.mono hε_bound)]

/-- **Superquadratic vector inequality** ($p \ge 2$, Lemma 10):
$\|X + Y\|^p - \|X\|^p \ge C(p) \|Y\|^p + p \|X\|^{p-2} \langle X, Y \rangle$,
with explicit constant `hardyConstantC p = 2 ^ (-2 * p - 1) * p`. -/
theorem norm_add_rpow_sub_ge_of_two_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {p : ℝ} (hp : 2 ≤ p) (X Y : V) :
    hardyConstantC p * ‖Y‖ ^ p +
      p * ‖X‖ ^ (p - 2) * inner ℝ X Y ≤ ‖X + Y‖ ^ p - ‖X‖ ^ p := by
  by_cases hY : Y = 0
  · subst hY; simp [Real.zero_rpow (by linarith : p ≠ 0)]
  have hYpos : 0 < ‖Y‖ := norm_pos_iff.mpr hY
  by_cases hX : X = 0
  · subst hX
    simp only [norm_zero, zero_add, inner_zero_left, mul_zero, add_zero,
      Real.zero_rpow (by linarith : p ≠ 0), sub_zero, hardyConstantC_of_two_le hp]
    have hpow : p ≤ (2 : ℝ) ^ (2 * p + 1) := by
      have hn : (⌈p⌉₊ : ℝ) ≤ (2 : ℝ) ^ ⌈p⌉₊ := by
        exact_mod_cast (Nat.lt_two_pow_self (n := ⌈p⌉₊)).le
      have hceil : (⌈p⌉₊ : ℝ) ≤ 2 * p + 1 := by
        linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ p)]
      calc p ≤ (⌈p⌉₊ : ℝ) := Nat.le_ceil p
        _ ≤ (2 : ℝ) ^ (⌈p⌉₊ : ℝ) := by simpa only [Real.rpow_natCast] using hn
        _ ≤ (2 : ℝ) ^ (2 * p + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
    have hcoeff : (2 : ℝ) ^ (-2 * p - 1) * p ≤ 1 := by
      rw [show (2 : ℝ) ^ (-2 * p - 1) = ((2 : ℝ) ^ (2 * p + 1))⁻¹ by
            rw [← Real.rpow_neg two_pos.le]; congr 1; ring,
          inv_mul_le_iff₀ (Real.rpow_pos_of_pos two_pos _), mul_one]
      exact hpow
    nlinarith [Real.rpow_nonneg hYpos.le p]
  · have hXpos : 0 < ‖X‖ := norm_pos_iff.mpr hX
    have hexists_ab : ∃ a b : ℝ, 0 ≤ a ∧ b - a = 1 / 8 ∧ b ≤ 3 / 4 ∧
        ∀ t ∈ Icc a b, (1 / 4) * ‖Y‖ ≤ ‖X + t • Y‖ := by
      by_cases hfirst : ∀ t ∈ Icc (0 : ℝ) (1 / 8), (1 / 4) * ‖Y‖ ≤ ‖X + t • Y‖
      · exact ⟨0, 1 / 8, le_rfl, by norm_num, by norm_num, hfirst⟩
      · push Not at hfirst
        rcases hfirst with ⟨t₀, ht₀, hlt⟩
        refine ⟨5 / 8, 3 / 4, by norm_num, by norm_num, le_rfl, fun t ht ↦ ?_⟩
        have htri : ‖(t - t₀) • Y‖ ≤ ‖X + t • Y‖ + ‖X + t₀ • Y‖ := by
          rw [show (t - t₀) • Y = (X + t • Y) - (X + t₀ • Y) by module]; exact norm_sub_le _ _
        rw [norm_smul, Real.norm_of_nonneg (by linarith [ht₀.2, ht.1])] at htri
        nlinarith [ht₀.2, ht.1]
    rcases hexists_ab with ⟨a, b, ha0, hba, hb34, hnorm_ab⟩
    have hε_bound (ε : ℝ) (hε : 0 < ε) :
        hardyConstantC p * ‖Y‖ ^ p ≤
          regPhi X Y p ε 1 - regPhi X Y p ε 0 - regPhi' X Y p ε 0 := by
      let h : ℝ → ℝ := fun t ↦ regPhi X Y p ε t - regPhi X Y p ε 0 - regPhi' X Y p ε 0 * t
      let h' : ℝ → ℝ := fun t ↦ regPhi' X Y p ε t - regPhi' X Y p ε 0
      have hh (t : ℝ) : HasDerivAt h (h' t) t :=
        ((hasDerivAt_regPhi X Y p hε t).sub_const _).sub
          (by simpa using (hasDerivAt_id t).const_mul (regPhi' X Y p ε 0))
      have hh' (t : ℝ) : HasDerivAt h' (regPhi'' X Y p ε t) t :=
        (hasDerivAt_regPhi' X Y p hε t).sub_const _
      have hh''_nonneg (t : ℝ) : 0 ≤ regPhi'' X Y p ε t := by
        have hQpos := regQuad_pos X Y hε t; have hp2 : 0 ≤ p - 2 := by linarith
        simp only [regPhi'']; positivity
      set K₂ : ℝ := p * ‖Y‖ ^ 2 * ((1 / 4) * ‖Y‖) ^ (p - 2)
      have hh''_ab : ∀ t ∈ Icc a b, K₂ ≤ regPhi'' X Y p ε t := fun t ht ↦ by
        have hQpos := regQuad_pos X Y hε t; have hp2 : 0 ≤ p - 2 := by linarith
        have hQ_ge : ((1 / 4) * ‖Y‖) ^ 2 ≤ regQuad X Y ε t := by
          have := pow_le_pow_left₀ (by positivity) (hnorm_ab t ht) 2
          simp only [regQuad]; linarith [sq_nonneg ε]
        have hrp : ((1 / 4) * ‖Y‖) ^ (p - 2) ≤ (regQuad X Y ε t) ^ ((p - 2) / 2) := by
          have h1 := Real.rpow_le_rpow (sq_nonneg _) hQ_ge (by linarith : 0 ≤ (p - 2) / 2)
          rwa [← Real.rpow_natCast ((1 / 4) * ‖Y‖) 2, ← Real.rpow_mul (by positivity),
            show ((2 : ℕ) : ℝ) * ((p - 2) / 2) = p - 2 by push_cast; ring] at h1
        have h1 := mul_le_mul_of_nonneg_left hrp (by positivity : 0 ≤ p * ‖Y‖ ^ 2)
        have h2 : 0 ≤ p * (p - 2) * (regQuad X Y ε t) ^ ((p - 4) / 2) *
            (inner ℝ (X + t • Y) Y) ^ 2 := by positivity
        simp only [regPhi'', K₂]; linarith
      have hh'0 : h' 0 = 0 := by simp [h']
      have hh0 : h 0 = 0 := by simp [h]
      have hh'a : 0 ≤ h' a := by
        linarith [mul_sub_le_of_hasDerivAt_ge ha0 (fun t _ ↦ hh' t) (fun t _ ↦ hh''_nonneg t)]
      have hh'b : K₂ * (1 / 8) ≤ h' b := by
        have hstep := mul_sub_le_of_hasDerivAt_ge (by linarith : a ≤ b) (fun t _ ↦ hh' t) hh''_ab
        rw [hba] at hstep; linarith
      have hhb : 0 ≤ h b := by
        have hmono : ∀ t ∈ Icc (0 : ℝ) b, 0 ≤ h' t := fun t ht ↦ by
          linarith [mul_sub_le_of_hasDerivAt_ge ht.1 (fun s _ ↦ hh' s) (fun s _ ↦ hh''_nonneg s)]
        linarith [mul_sub_le_of_hasDerivAt_ge (by linarith : 0 ≤ b) (fun t _ ↦ hh t) hmono]
      have hh1 : (K₂ * (1 / 8)) * (1 - b) ≤ h 1 := by
        have hmono : ∀ t ∈ Icc b 1, K₂ * (1 / 8) ≤ h' t := fun t ht ↦ by
          linarith [mul_sub_le_of_hasDerivAt_ge ht.1 (fun s _ ↦ hh' s) (fun s _ ↦ hh''_nonneg s)]
        linarith [mul_sub_le_of_hasDerivAt_ge (by linarith : b ≤ 1) (fun t _ ↦ hh t) hmono]
      have hconst : hardyConstantC p * ‖Y‖ ^ p = (K₂ * (1 / 8)) * (1 / 4) := by
        rw [hardyConstantC_of_two_le hp]
        have hpowY : ‖Y‖ ^ 2 * ‖Y‖ ^ (p - 2) = ‖Y‖ ^ p := by
          rw [← Real.rpow_natCast ‖Y‖ 2, ← Real.rpow_add hYpos]; congr 1; norm_num
        have hpow2 : (2 : ℝ) ^ ((-2 : ℝ) * (p - 2)) * (2 : ℝ) ^ (-5 : ℝ) =
            (2 : ℝ) ^ (-2 * p - 1) := by rw [← Real.rpow_add two_pos]; congr 1; ring
        simp only [K₂]
        rw [Real.mul_rpow (by norm_num) hYpos.le,
          show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
        calc (2 : ℝ) ^ (-2 * p - 1) * p * ‖Y‖ ^ p
            = ((2 : ℝ) ^ ((-2 : ℝ) * (p - 2)) * (2 : ℝ) ^ (-5 : ℝ)) * p *
              (‖Y‖ ^ 2 * ‖Y‖ ^ (p - 2)) := by rw [hpow2, hpowY]
          _ = p * ‖Y‖ ^ 2 * ((2 : ℝ) ^ ((-2 : ℝ) * (p - 2)) * ‖Y‖ ^ (p - 2)) *
              ((1 / 8 : ℝ) * (1 / 4 : ℝ)) := by
              rw [show (1 / 8 : ℝ) * (1 / 4 : ℝ) = (2 : ℝ) ^ (-5 : ℝ) by norm_num]; ring
          _ = _ := by ring
      have hfin := (mul_le_mul_of_nonneg_left (by linarith : (1 / 4 : ℝ) ≤ 1 - b)
        (by positivity : 0 ≤ K₂ * (1 / 8))).trans hh1
      simpa only [h, mul_one, ← hconst] using hfin
    linarith [le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_regPhi_taylor (by linarith) hXpos Y) (eventually_mem_nhdsWithin.mono hε_bound)]

end VectorInequalities

/-! #### Tangent-space specializations of Lemma 10 -/

section TangentSpaceEstimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Tangent-space specialization of the general vector inequality ($1 < p < \infty$, Lemma 10). -/
theorem lemma7_p_estimate_general {p : ℝ} (hp : 1 < p) (x : M) (X_x Y_x : TangentSpace I x) :
    p * ‖X_x‖ ^ (p - 2) * inner ℝ X_x Y_x ≤ ‖X_x + Y_x‖ ^ p - ‖X_x‖ ^ p :=
  norm_add_rpow_sub_ge_general hp X_x Y_x

/-- Tangent-space specialization of the subquadratic vector inequality ($1 \le p \le 2$,
Lemma 10). -/
theorem lemma7_p_estimate_of_le_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (x : M)
    (X_x Y_x : TangentSpace I x) :
    (p * (p - 1) / 2) * (‖Y_x‖ ^ 2 / (‖X_x‖ + ‖Y_x‖) ^ (2 - p)) +
      p * ‖X_x‖ ^ (p - 2) * inner ℝ X_x Y_x ≤ ‖X_x + Y_x‖ ^ p - ‖X_x‖ ^ p :=
  norm_add_rpow_sub_ge_of_le_two hp1 hp2 X_x Y_x

/-- Tangent-space specialization of the superquadratic vector inequality ($p \ge 2$, Lemma 10). -/
theorem lemma7_p_estimate_of_two_le {p : ℝ} (hp : 2 ≤ p) (x : M) (X_x Y_x : TangentSpace I x) :
    hardyConstantC p * ‖Y_x‖ ^ p +
      p * ‖X_x‖ ^ (p - 2) * inner ℝ X_x Y_x ≤ ‖X_x + Y_x‖ ^ p - ‖X_x‖ ^ p :=
  norm_add_rpow_sub_ge_of_two_le hp X_x Y_x

end TangentSpaceEstimates

end Papers.arxiv_2308_10303
