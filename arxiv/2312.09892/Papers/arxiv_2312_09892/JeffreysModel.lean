module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Giorgi, Federico Zullo, "Nonlinear
   and nonlocal models of heat conduction in continuum thermodynamics", arXiv:2312.09892 (v1),
   https://arxiv.org/abs/2312.09892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09892.HigherOrderColemanNoll

import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Jeffreys-Type Heat Conductors and Temperature Evolution

Formalization of Section 5.1 (`main.tex:796-925`) of Claudio Giorgi and Federico Zullo's
*Nonlinear and nonlocal models of heat conduction in continuum thermodynamics*
(`arXiv:2312.09892v1`), verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2312_09892

open Filter Topology
open scoped ContDiff InnerProductSpace Matrix

/-! ### Jeffreys-Type Heat Conductors: Constitutive Law and Free-Energy Families -/

/-- **Two-conductor Fourier + Maxwell--Cattaneo--Vernotte decomposition**: for differentiable
trajectories $\mathbf{q}_{\mathrm{R}}, \nabla_{\mathrm{R}}\theta$, the Jeffreys constitutive law
holds at time $t$ if and only if $\mathbf{q}_{\mathrm{R}} = -\boldsymbol{\kappa}\nabla_{\mathrm{R}}
\theta + \mathbf{y}_{\mathrm{R}}$ for a differentiable MCV flux $\mathbf{y}_{\mathrm{R}}$ solving
$\tau \dot{\mathbf{y}}_{\mathrm{R}} + \mathbf{y}_{\mathrm{R}} = (\boldsymbol{\kappa} -
\boldsymbol{\xi}) \nabla_{\mathrm{R}}\theta$. -/
theorem jeffreys_two_conductor_iff {qR g : ℝ → Vec3} {ξ κ : Mat3} {τ t : ℝ}
    (hqR : DifferentiableAt ℝ qR t) (hg : DifferentiableAt ℝ g t) :
    (∃ yR : ℝ → Vec3, DifferentiableAt ℝ yR t ∧
        (∀ s, qR s = -matAct κ (g s) + yR s) ∧
        τ • deriv yR t + yR t = matAct (κ - ξ) (g t)) ↔
      τ • deriv qR t + qR t = -matAct ξ (g t) - τ • matAct κ (deriv g t) := by
  have hκg : HasDerivAt (fun s ↦ matAct κ (g s)) (matAct κ (deriv g t)) t :=
    hasDerivAt_matAct_comp hg
  constructor
  · rintro ⟨yR, hyR, hq_eq, hy_ode⟩
    have hd : HasDerivAt qR (-matAct κ (deriv g t) + deriv yR t) t := by
      rw [funext hq_eq]; exact hκg.neg.fun_add hyR.hasDerivAt
    rw [hd.deriv, hq_eq t, smul_add, smul_neg]
    calc -(τ • matAct κ (deriv g t)) + τ • deriv yR t + (-matAct κ (g t) + yR t)
        = (τ • deriv yR t + yR t) - matAct κ (g t) - τ • matAct κ (deriv g t) := by abel
      _ = -matAct ξ (g t) - τ • matAct κ (deriv g t) := by
          rw [hy_ode, matAct_sub_left]; abel
  · intro hJ
    refine ⟨fun s ↦ qR s + matAct κ (g s), hqR.fun_add hκg.differentiableAt, fun s ↦ by simp, ?_⟩
    rw [(hqR.hasDerivAt.fun_add hκg).deriv, smul_add, matAct_sub_left]
    calc τ • deriv qR t + τ • matAct κ (deriv g t) + (qR t + matAct κ (g t))
        = (τ • deriv qR t + qR t) + τ • matAct κ (deriv g t) + matAct κ (g t) := by abel
      _ = matAct κ (g t) - matAct ξ (g t) := by rw [hJ]; abel

/-- Vanishing Fourier tensor $\boldsymbol{\kappa} = \mathbf{0}$ reduces the Jeffreys constitutive
equation to the anisotropic Maxwell--Cattaneo--Vernotte law. -/
theorem jeffreys_zero_kappa_mcv (τ : ℝ) (ξ : Mat3) (qR qRdot g gdot : Vec3) :
    (τ • qRdot + qR = -matAct ξ g - τ • matAct (0 : Mat3) gdot) ↔
      τ • qRdot + qR = -matAct ξ g := by simp

/-- Auxiliary flux vector $\mathbf{Q}_{\mathrm{R}} = (\boldsymbol{\xi} + \boldsymbol{\kappa})^{-1}
(\mathbf{q}_{\mathrm{R}} + \boldsymbol{\kappa} \nabla_{\mathrm{R}}\theta)$ for the first Jeffreys
free energy. -/
noncomputable def jeffreysAuxVec (ξ κ : Mat3) (qR gradθ : Vec3) : Vec3 :=
  matAct (ξ + κ)⁻¹ (qR + matAct κ gradθ)

lemma jeffreysAuxVec_def (ξ κ : Mat3) (qR gradθ : Vec3) :
    jeffreysAuxVec ξ κ qR gradθ = matAct (ξ + κ)⁻¹ (qR + matAct κ gradθ) := by rfl

@[simp, grind =]
lemma jeffreysAuxVec_apply (ξ κ : Mat3) (qR gradθ : Vec3) (i : Fin 3) :
    jeffreysAuxVec ξ κ qR gradθ i =
      ∑ j : Fin 3, (ξ + κ)⁻¹ i j * (qR j + ∑ k : Fin 3, κ j k * gradθ k) := by
  simp [jeffreysAuxVec_def]

/-- First quadratic Helmholtz free energy density $\psi$ for a Jeffreys-type heat conductor with
$\boldsymbol{\xi} + \boldsymbol{\kappa} \in \mathrm{Sym}^*$. -/
noncomputable def jeffreysFreeEnergy
    (ρR τ : ℝ) (ψ₀ : ℝ → ℝ) (ξ κ : Mat3) (θ : ℝ) (qR gradθ : Vec3) : ℝ :=
  ψ₀ θ + τ / (2 * ρR * θ) *
    ⟪qR + matAct κ gradθ, matAct (ξ + κ)⁻¹ (qR + matAct κ gradθ)⟫_ℝ

lemma jeffreysFreeEnergy_def
    (ρR τ : ℝ) (ψ₀ : ℝ → ℝ) (ξ κ : Mat3) (θ : ℝ) (qR gradθ : Vec3) :
    jeffreysFreeEnergy ρR τ ψ₀ ξ κ θ qR gradθ =
      ψ₀ θ + τ / (2 * ρR * θ) *
        ⟪qR + matAct κ gradθ, matAct (ξ + κ)⁻¹ (qR + matAct κ gradθ)⟫_ℝ := by rfl

/-- First entropy production density $\sigma$ associated with `jeffreysFreeEnergy`. -/
noncomputable def jeffreysEntropyProd
    (ρR : ℝ) (ξ κ : Mat3) (θ : ℝ) (qR gradθ : Vec3) : ℝ :=
  (ρR * θ ^ 2)⁻¹ * (⟪qR, matAct (ξ + κ)⁻¹ qR⟫_ℝ +
    ⟪gradθ, matAct (κ * (ξ + κ)⁻¹ * ξ) gradθ⟫_ℝ)

lemma jeffreysEntropyProd_def
    (ρR : ℝ) (ξ κ : Mat3) (θ : ℝ) (qR gradθ : Vec3) :
    jeffreysEntropyProd ρR ξ κ θ qR gradθ =
      (ρR * θ ^ 2)⁻¹ * (⟪qR, matAct (ξ + κ)⁻¹ qR⟫_ℝ +
        ⟪gradθ, matAct (κ * (ξ + κ)⁻¹ * ξ) gradθ⟫_ℝ) := by rfl

/-- Partial gradients of `jeffreysFreeEnergy` with respect to $\mathbf{q}_{\mathrm{R}}$ and
$\nabla_{\mathrm{R}}\theta$. -/
theorem jeffreysFreeEnergy_gradients
    {ρR τ θ : ℝ} {ψ₀ : ℝ → ℝ} {ξ κ : Mat3} {qR gradθ : Vec3}
    (hρR : ρR ≠ 0) (hξκ : IsSymmNonSingular (ξ + κ)) (hκ : κ.IsSymm) :
    ρR • gradScalar3 (fun q ↦ jeffreysFreeEnergy ρR τ ψ₀ ξ κ θ q gradθ) qR =
        (τ / θ) • jeffreysAuxVec ξ κ qR gradθ ∧
      ρR • gradScalar3 (fun g ↦ jeffreysFreeEnergy ρR τ ψ₀ ξ κ θ qR g) gradθ =
        (τ / θ) • matAct κ (jeffreysAuxVec ξ κ qR gradθ) := by
  obtain ⟨_, _, hgq, hgg, _⟩ := quadFreeEnergy_gradients_aux hξκ.inv.isSymm hκ (ψ₀ θ)
    (τ / (2 * ρR * θ)) qR gradθ
  refine ⟨?_, ?_⟩
  · simp_rw [jeffreysFreeEnergy_def]; rw [hgq, smul_smul, ← jeffreysAuxVec_def]
    congr 1; field_simp [hρR]
  · simp_rw [jeffreysFreeEnergy_def]; rw [hgg, smul_smul, ← jeffreysAuxVec_def]
    congr 1; field_simp [hρR]

/-- Algebraic dissipation factorization for `jeffreysFreeEnergy` and `jeffreysEntropyProd`. -/
theorem jeffreys_dissipation_identity
    {ρR τ θ : ℝ} {ψ₀ : ℝ → ℝ} {ξ κ : Mat3} {qR gradθ gradθdot : Vec3}
    (hρR : ρR ≠ 0) (hθ : θ ≠ 0) (hξκ : IsSymmNonSingular (ξ + κ)) (hκ : κ.IsSymm) :
    θ⁻¹ * ⟪qR, gradθ⟫_ℝ +
        ρR * ⟪gradScalar3 (fun g ↦ jeffreysFreeEnergy ρR τ ψ₀ ξ κ θ qR g) gradθ, gradθdot⟫_ℝ +
        ρR * θ * jeffreysEntropyProd ρR ξ κ θ qR gradθ =
      θ⁻¹ * ⟪qR + matAct ξ gradθ + τ • matAct κ gradθdot,
        jeffreysAuxVec ξ κ qR gradθ⟫_ℝ := by
  have hgrad := (jeffreysFreeEnergy_gradients (ψ₀ := ψ₀) (τ := τ) (θ := θ) (qR := qR)
    (gradθ := gradθ) hρR hξκ hκ).2
  have hterm2 : ρR * ⟪gradScalar3 (fun g ↦ jeffreysFreeEnergy ρR τ ψ₀ ξ κ θ qR g) gradθ,
      gradθdot⟫_ℝ = θ⁻¹ * ⟪τ • matAct κ gradθdot, jeffreysAuxVec ξ κ qR gradθ⟫_ℝ := by
    rw [← real_inner_smul_left, hgrad, real_inner_smul_left, real_inner_smul_left,
      inner_matAct_symm hκ, real_inner_comm (jeffreysAuxVec ξ κ qR gradθ)]; ring
  have hterm3 : ρR * θ * jeffreysEntropyProd ρR ξ κ θ qR gradθ =
      θ⁻¹ * (⟪qR, matAct (ξ + κ)⁻¹ qR⟫_ℝ +
        ⟪gradθ, matAct (κ * (ξ + κ)⁻¹ * ξ) gradθ⟫_ℝ) := by
    rw [jeffreysEntropyProd_def]; field_simp [hρR, hθ]
  have hM : (ξ + κ)⁻¹.IsSymm := hξκ.inv.isSymm
  have hquad_eq : ⟪matAct ξ gradθ, matAct (ξ + κ)⁻¹ (matAct κ gradθ)⟫_ℝ =
      ⟪gradθ, matAct (κ * (ξ + κ)⁻¹ * ξ) gradθ⟫_ℝ := by
    rw [← inner_matAct_symm hM, ← inner_matAct_symm hκ, real_inner_comm _ gradθ,
      ← matAct_mul, ← matAct_mul, mul_assoc]
  have hsym_cross : ⟪matAct ξ gradθ, matAct (ξ + κ)⁻¹ qR⟫_ℝ =
      ⟪qR, matAct (ξ + κ)⁻¹ (matAct ξ gradθ)⟫_ℝ :=
    (inner_matAct_symm hM (matAct ξ gradθ) qR).symm.trans
      (real_inner_comm qR (matAct (ξ + κ)⁻¹ (matAct ξ gradθ)))
  have hcross : ⟪qR, matAct (ξ + κ)⁻¹ (matAct κ gradθ)⟫_ℝ +
      ⟪qR, matAct (ξ + κ)⁻¹ (matAct ξ gradθ)⟫_ℝ = ⟪qR, gradθ⟫_ℝ := by
    rw [← inner_add_right, ← matAct_add_right, ← matAct_add_left, add_comm κ ξ, ← matAct_mul,
      hξκ.inv_mul_cancel, matAct_one]
  rw [hterm2, hterm3, jeffreysAuxVec_def, matAct_add_right, inner_add_left, inner_add_left,
    inner_add_right, inner_add_right, inner_add_right, hquad_eq, hsym_cross]
  linarith [congrArg (fun z ↦ θ⁻¹ * z) hcross]

/-- Representation-Lemma derivation of the Jeffreys constitutive law from `jeffreysFreeEnergy`
and `jeffreysEntropyProd` upon choosing $\tau \mathbf{G} = -\mathbf{q}_{\mathrm{R}} -
\boldsymbol{\xi} \nabla_{\mathrm{R}}\theta - \tau \boldsymbol{\kappa} \nabla_{\mathrm{R}}
\dot{\theta}$. -/
theorem jeffreys_representation_derivation
    {ρR τ θ : ℝ} {ψ₀ : ℝ → ℝ} {ξ κ : Mat3} {qR gradθ gradθdot G : Vec3}
    (hρR : ρR ≠ 0) (hτ : τ ≠ 0) (hθ : θ ≠ 0)
    (hξκ : IsSymmNonSingular (ξ + κ)) (hκ : κ.IsSymm)
    (hQ : jeffreysAuxVec ξ κ qR gradθ ≠ 0)
    (hG : τ • G = -qR - matAct ξ gradθ - τ • matAct κ gradθdot) :
    let ψ := jeffreysFreeEnergy ρR τ ψ₀ ξ κ
    let σ := jeffreysEntropyProd ρR ξ κ θ qR gradθ
    let dqψ := gradScalar3 (fun q ↦ ψ θ q gradθ) qR
    let dgψ := gradScalar3 (fun g ↦ ψ θ qR g) gradθ
    let N := ‖jeffreysAuxVec ξ κ qR gradθ‖⁻¹ • jeffreysAuxVec ξ κ qR gradθ
    let qRdot := -((θ⁻¹ * ⟪qR, gradθ⟫_ℝ + ρR * ⟪dgψ, gradθdot⟫_ℝ + ρR * θ * σ) /
        (ρR * ‖dqψ‖ ^ 2)) • dqψ + matAct (1 - vecOuter N N) G
    τ • qRdot + qR = -matAct ξ gradθ - τ • matAct κ gradθdot := by
  intro ψ σ dqψ dgψ N qRdot
  have hgrad_q := (jeffreysFreeEnergy_gradients (ψ₀ := ψ₀) (τ := τ) (θ := θ) (qR := qR)
    (gradθ := gradθ) hρR hξκ hκ).1
  have hdqψ_eq : dqψ = (τ / (ρR * θ)) • jeffreysAuxVec ξ κ qR gradθ := by
    have := congrArg (fun v ↦ ρR⁻¹ • v) hgrad_q
    dsimp only [dqψ, ψ] at this ⊢
    rw [smul_smul, inv_mul_cancel₀ hρR, one_smul, smul_smul] at this
    rw [this]; congr 1; field_simp [hρR]
  have hdiss := jeffreys_dissipation_identity (ψ₀ := ψ₀) (τ := τ) (qR := qR) (gradθ := gradθ)
    (gradθdot := gradθdot) hρR hθ hξκ hκ
  have hQnorm : ‖jeffreysAuxVec ξ κ qR gradθ‖ ≠ 0 := norm_ne_zero_iff.mpr hQ
  have hdq_norm_sq : ‖dqψ‖ ^ 2 = (τ / (ρR * θ)) ^ 2 * ‖jeffreysAuxVec ξ κ qR gradθ‖ ^ 2 := by
    rw [hdqψ_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hG_eq : G = -τ⁻¹ • (qR + matAct ξ gradθ + τ • matAct κ gradθdot) := by
    have h1 := congrArg (fun v ↦ τ⁻¹ • v) hG
    rw [smul_smul, inv_mul_cancel₀ hτ, one_smul] at h1
    rw [h1, neg_smul, ← smul_neg]; congr 1; abel
  have hfirst : -((θ⁻¹ * ⟪qR, gradθ⟫_ℝ + ρR * ⟪dgψ, gradθdot⟫_ℝ + ρR * θ * σ) /
      (ρR * ‖dqψ‖ ^ 2)) • dqψ = ⟪N, G⟫_ℝ • N := by
    dsimp only [dgψ, ψ, σ, N]
    rw [hdiss, hdq_norm_sq, hdqψ_eq, hG_eq, smul_smul, real_inner_smul_left,
      real_inner_smul_right, smul_smul, real_inner_comm (jeffreysAuxVec ξ κ qR gradθ)]
    congr 1; field_simp [hρR, hτ, hθ, hQnorm]
  dsimp only [qRdot]
  rw [hfirst, ← orthogProjCompl_vec3_eq, orthogProjCompl_def, add_sub_cancel, hG_eq, smul_smul,
    mul_neg, mul_inv_cancel₀ hτ, neg_one_smul]
  abel

/-- Every solution of the Jeffreys constitutive equation satisfies the first-order heat-rate
dissipation relation with `jeffreysFreeEnergy` and `jeffreysEntropyProd` whenever
$\boldsymbol{\xi} + \boldsymbol{\kappa} \in \mathrm{Sym}^*$ and $\boldsymbol{\kappa}$ is
symmetric. -/
theorem jeffreys_heat_rate_satisfaction
    {ρR τ θ : ℝ} {ψ₀ : ℝ → ℝ} {ξ κ : Mat3} {qR qRdot gradθ gradθdot : Vec3}
    (hρR : ρR ≠ 0) (hθ : θ ≠ 0)
    (hξκ : IsSymmNonSingular (ξ + κ)) (hκ : κ.IsSymm)
    (hJ : τ • qRdot + qR = -matAct ξ gradθ - τ • matAct κ gradθdot) :
    ρR * ⟪gradScalar3 (fun q ↦ jeffreysFreeEnergy ρR τ ψ₀ ξ κ θ q gradθ) qR, qRdot⟫_ℝ +
      ρR * ⟪gradScalar3 (fun g ↦ jeffreysFreeEnergy ρR τ ψ₀ ξ κ θ qR g) gradθ, gradθdot⟫_ℝ +
      θ⁻¹ * ⟪qR, gradθ⟫_ℝ = -ρR * θ * jeffreysEntropyProd ρR ξ κ θ qR gradθ := by
  have hgrad_q := (jeffreysFreeEnergy_gradients (ψ₀ := ψ₀) (τ := τ) (θ := θ) (qR := qR)
    (gradθ := gradθ) hρR hξκ hκ).1
  have hdiss := jeffreys_dissipation_identity (ψ₀ := ψ₀) (τ := τ) (qR := qR) (gradθ := gradθ)
    (gradθdot := gradθdot) hρR hθ hξκ hκ
  have hτqdot : τ • qRdot = -(qR + matAct ξ gradθ + τ • matAct κ gradθdot) := by
    rw [eq_sub_of_add_eq hJ]; abel
  have hterm1 : ρR * ⟪gradScalar3 (fun q ↦ jeffreysFreeEnergy ρR τ ψ₀ ξ κ θ q gradθ) qR, qRdot⟫_ℝ =
      -(θ⁻¹ * ⟪qR + matAct ξ gradθ + τ • matAct κ gradθdot, jeffreysAuxVec ξ κ qR gradθ⟫_ℝ) := by
    rw [← real_inner_smul_left, hgrad_q, real_inner_smul_left]
    have htau_in : (τ / θ) * ⟪jeffreysAuxVec ξ κ qR gradθ, qRdot⟫_ℝ =
        θ⁻¹ * ⟪τ • qRdot, jeffreysAuxVec ξ κ qR gradθ⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_comm qRdot]; ring
    rw [htau_in, hτqdot, inner_neg_left]; ring
  linarith

/-- General anisotropic positivity of `jeffreysEntropyProd`: whenever $\boldsymbol{\xi}$ and
$\boldsymbol{\kappa}$ are positive semidefinite with $\boldsymbol{\xi} + \boldsymbol{\kappa} \in
\mathrm{Sym}^+$, $\sigma \ge 0$ holds everywhere without requiring proportionality or
commutativity. -/
theorem jeffreysEntropyProd_nonneg
    {ρR θ : ℝ} {ξ κ : Mat3} (hρR : 0 < ρR) (hθ : 0 < θ)
    (hξ : ξ.PosSemidef) (hκ : κ.PosSemidef) (hξκ : (ξ + κ).PosDef)
    (qR gradθ : Vec3) :
    0 ≤ jeffreysEntropyProd ρR ξ κ θ qR gradθ := by
  rw [jeffreysEntropyProd_def]
  refine mul_nonneg (inv_nonneg.mpr (by positivity)) (add_nonneg ?_ ?_)
  · exact (posSemidef_iff_inner_matAct.mp (posDef_inv hξκ).posSemidef).2 qR
  · rw [jeffreys_parallel_quad_identity (posDef_isSymmNonSingular hξκ) gradθ]
    exact add_nonneg ((posSemidef_iff_inner_matAct.mp hκ).2 _)
      ((posSemidef_iff_inner_matAct.mp hξ).2 _)

/-- Sufficiency of the proportionality condition $\boldsymbol{\xi} \in \mathrm{Sym}^+$ and
$\boldsymbol{\kappa} = \beta \boldsymbol{\xi}$ ($\beta \ge 0$) for thermodynamic consistency of
the Jeffreys model. -/
theorem jeffreys_proportional_consistent
    {ρR τ θ β : ℝ} {ψ₀ : ℝ → ℝ} {ξ κ : Mat3} {qR qRdot gradθ gradθdot : Vec3}
    (hρR : 0 < ρR) (hθ : 0 < θ)
    (hξ : ξ.PosDef) (hβ : 0 ≤ β) (hκ : κ = β • ξ)
    (hJ : τ • qRdot + qR = -matAct ξ gradθ - τ • matAct κ gradθdot) :
    ρR * ⟪gradScalar3 (fun q ↦ jeffreysFreeEnergy ρR τ ψ₀ ξ κ θ q gradθ) qR, qRdot⟫_ℝ +
        ρR * ⟪gradScalar3 (fun g ↦ jeffreysFreeEnergy ρR τ ψ₀ ξ κ θ qR g) gradθ, gradθdot⟫_ℝ +
        θ⁻¹ * ⟪qR, gradθ⟫_ℝ = -ρR * θ * jeffreysEntropyProd ρR ξ κ θ qR gradθ ∧
      0 ≤ jeffreysEntropyProd ρR ξ κ θ qR gradθ := by
  have hκ_psd : κ.PosSemidef := by
    rw [hκ, posSemidef_iff_inner_matAct]
    obtain ⟨hsymm, hpos⟩ := posSemidef_iff_inner_matAct.mp hξ.posSemidef
    refine ⟨hsymm.smul β, fun u ↦ ?_⟩
    rw [matAct_smul_left, real_inner_smul_right]; exact mul_nonneg hβ (hpos u)
  have hξκ_pd : (ξ + κ).PosDef := posDef_add_posSemidef hξ hκ_psd
  exact ⟨jeffreys_heat_rate_satisfaction (ne_of_gt hρR) (ne_of_gt hθ)
    (posDef_isSymmNonSingular hξκ_pd) (posSemidef_iff_inner_matAct.mp hκ_psd).1 hJ,
    jeffreysEntropyProd_nonneg hρR hθ hξ.posSemidef hκ_psd hξκ_pd qR gradθ⟩

/-- Auxiliary flux vector $\mathbf{Q}_{\mathrm{R}}^* = (\boldsymbol{\xi} - \boldsymbol{\kappa})^{-1}
(\mathbf{q}_{\mathrm{R}} + \boldsymbol{\kappa} \nabla_{\mathrm{R}}\theta)$ for the alternative
Jeffreys free energy. -/
noncomputable def jeffreysAuxVecStar (ξ κ : Mat3) (qR gradθ : Vec3) : Vec3 :=
  matAct (ξ - κ)⁻¹ (qR + matAct κ gradθ)

lemma jeffreysAuxVecStar_def (ξ κ : Mat3) (qR gradθ : Vec3) :
    jeffreysAuxVecStar ξ κ qR gradθ = matAct (ξ - κ)⁻¹ (qR + matAct κ gradθ) := by rfl

@[simp, grind =]
lemma jeffreysAuxVecStar_apply (ξ κ : Mat3) (qR gradθ : Vec3) (i : Fin 3) :
    jeffreysAuxVecStar ξ κ qR gradθ i =
      ∑ j : Fin 3, (ξ - κ)⁻¹ i j * (qR j + ∑ k : Fin 3, κ j k * gradθ k) := by
  simp [jeffreysAuxVecStar_def]

/-- Alternative quadratic Helmholtz free energy density $\psi^*$ for a Jeffreys-type heat conductor
with $\boldsymbol{\xi} - \boldsymbol{\kappa} \in \mathrm{Sym}^*$. -/
noncomputable def jeffreysFreeEnergyStar
    (ρR τ : ℝ) (ψ₀ : ℝ → ℝ) (ξ κ : Mat3) (θ : ℝ) (qR gradθ : Vec3) : ℝ :=
  ψ₀ θ + τ / (2 * ρR * θ) *
    ⟪qR + matAct κ gradθ, matAct (ξ - κ)⁻¹ (qR + matAct κ gradθ)⟫_ℝ

lemma jeffreysFreeEnergyStar_def
    (ρR τ : ℝ) (ψ₀ : ℝ → ℝ) (ξ κ : Mat3) (θ : ℝ) (qR gradθ : Vec3) :
    jeffreysFreeEnergyStar ρR τ ψ₀ ξ κ θ qR gradθ =
      ψ₀ θ + τ / (2 * ρR * θ) *
        ⟪qR + matAct κ gradθ, matAct (ξ - κ)⁻¹ (qR + matAct κ gradθ)⟫_ℝ := by rfl

/-- Alternative entropy production density $\sigma^*$ associated with `jeffreysFreeEnergyStar`. -/
noncomputable def jeffreysEntropyProdStar
    (ρR : ℝ) (ξ κ : Mat3) (θ : ℝ) (qR gradθ : Vec3) : ℝ :=
  (ρR * θ ^ 2)⁻¹ *
    (⟪qR + matAct κ gradθ, matAct (ξ - κ)⁻¹ (qR + matAct κ gradθ)⟫_ℝ +
      ⟪gradθ, matAct κ gradθ⟫_ℝ)

lemma jeffreysEntropyProdStar_def
    (ρR : ℝ) (ξ κ : Mat3) (θ : ℝ) (qR gradθ : Vec3) :
    jeffreysEntropyProdStar ρR ξ κ θ qR gradθ =
      (ρR * θ ^ 2)⁻¹ *
        (⟪qR + matAct κ gradθ, matAct (ξ - κ)⁻¹ (qR + matAct κ gradθ)⟫_ℝ +
          ⟪gradθ, matAct κ gradθ⟫_ℝ) := by rfl

/-- Partial gradients of `jeffreysFreeEnergyStar` with respect to $\mathbf{q}_{\mathrm{R}}$ and
$\nabla_{\mathrm{R}}\theta$. -/
theorem jeffreysFreeEnergyStar_gradients
    {ρR τ θ : ℝ} {ψ₀ : ℝ → ℝ} {ξ κ : Mat3} {qR gradθ : Vec3}
    (hρR : ρR ≠ 0) (hξκ : IsSymmNonSingular (ξ - κ)) (hκ : κ.IsSymm) :
    ρR • gradScalar3 (fun q ↦ jeffreysFreeEnergyStar ρR τ ψ₀ ξ κ θ q gradθ) qR =
        (τ / θ) • jeffreysAuxVecStar ξ κ qR gradθ ∧
      ρR • gradScalar3 (fun g ↦ jeffreysFreeEnergyStar ρR τ ψ₀ ξ κ θ qR g) gradθ =
        (τ / θ) • matAct κ (jeffreysAuxVecStar ξ κ qR gradθ) := by
  obtain ⟨_, _, hgq, hgg, _⟩ := quadFreeEnergy_gradients_aux hξκ.inv.isSymm hκ (ψ₀ θ)
    (τ / (2 * ρR * θ)) qR gradθ
  refine ⟨?_, ?_⟩
  · simp_rw [jeffreysFreeEnergyStar_def]; rw [hgq, smul_smul, ← jeffreysAuxVecStar_def]
    congr 1; field_simp [hρR]
  · simp_rw [jeffreysFreeEnergyStar_def]; rw [hgg, smul_smul, ← jeffreysAuxVecStar_def]
    congr 1; field_simp [hρR]

/-- Thermodynamic consistency of the alternative pair $(\psi^*, \sigma^*)$ along all solutions of
the Jeffreys constitutive equation, with $\sigma^* \ge 0$ whenever $\boldsymbol{\xi} -
\boldsymbol{\kappa} \in \mathrm{Sym}^+$ and $\boldsymbol{\kappa}$ is positive semidefinite. -/
theorem jeffreysStar_heat_rate_and_nonneg
    {ρR τ θ : ℝ} {ψ₀ : ℝ → ℝ} {ξ κ : Mat3} {qR qRdot gradθ gradθdot : Vec3}
    (hρR : 0 < ρR) (hθ : 0 < θ)
    (hξκ : IsSymmNonSingular (ξ - κ)) (hκ : κ.IsSymm)
    (hJ : τ • qRdot + qR = -matAct ξ gradθ - τ • matAct κ gradθdot) :
    (ρR * ⟪gradScalar3 (fun q ↦ jeffreysFreeEnergyStar ρR τ ψ₀ ξ κ θ q gradθ) qR, qRdot⟫_ℝ +
        ρR * ⟪gradScalar3 (fun g ↦ jeffreysFreeEnergyStar ρR τ ψ₀ ξ κ θ qR g) gradθ, gradθdot⟫_ℝ +
        θ⁻¹ * ⟪qR, gradθ⟫_ℝ = -ρR * θ * jeffreysEntropyProdStar ρR ξ κ θ qR gradθ) ∧
      ((ξ - κ).PosDef → κ.PosSemidef → 0 ≤ jeffreysEntropyProdStar ρR ξ κ θ qR gradθ) := by
  have hρR_ne : ρR ≠ 0 := ne_of_gt hρR
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ
  obtain ⟨hgq, hgg⟩ := jeffreysFreeEnergyStar_gradients (ψ₀ := ψ₀) (τ := τ) (θ := θ)
    (qR := qR) (gradθ := gradθ) hρR_ne hξκ hκ
  refine ⟨?_, fun hpd hpsd ↦ ?_⟩
  · have hτqdot : τ • qRdot + τ • matAct κ gradθdot =
        -(qR + matAct κ gradθ) - matAct (ξ - κ) gradθ := by
      rw [eq_sub_of_add_eq hJ, matAct_sub_left]; abel
    have hsum12 :
        ρR * ⟪gradScalar3 (fun q ↦ jeffreysFreeEnergyStar ρR τ ψ₀ ξ κ θ q gradθ) qR, qRdot⟫_ℝ +
          ρR * ⟪gradScalar3 (fun g ↦ jeffreysFreeEnergyStar ρR τ ψ₀ ξ κ θ qR g) gradθ,
            gradθdot⟫_ℝ =
        θ⁻¹ * ⟪jeffreysAuxVecStar ξ κ qR gradθ, τ • qRdot + τ • matAct κ gradθdot⟫_ℝ := by
      rw [← real_inner_smul_left, ← real_inner_smul_left, hgq, hgg, real_inner_smul_left,
        real_inner_smul_left, inner_matAct_symm hκ, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]; ring
    have hcancel : ⟪jeffreysAuxVecStar ξ κ qR gradθ, matAct (ξ - κ) gradθ⟫_ℝ =
        ⟪qR + matAct κ gradθ, gradθ⟫_ℝ := by
      rw [jeffreysAuxVecStar_def, inner_matAct_symm hξκ.inv.isSymm, ← matAct_mul,
        hξκ.inv_mul_cancel, matAct_one]
    have hσ_eq : ρR * θ * jeffreysEntropyProdStar ρR ξ κ θ qR gradθ =
        θ⁻¹ * (⟪qR + matAct κ gradθ, jeffreysAuxVecStar ξ κ qR gradθ⟫_ℝ +
          ⟪gradθ, matAct κ gradθ⟫_ℝ) := by
      rw [jeffreysEntropyProdStar_def, jeffreysAuxVecStar_def]; field_simp [hρR_ne, hθ_ne]
    have hneg_σ : -ρR * θ * jeffreysEntropyProdStar ρR ξ κ θ qR gradθ =
        -(ρR * θ * jeffreysEntropyProdStar ρR ξ κ θ qR gradθ) := by ring
    rw [hsum12, hτqdot, inner_sub_right, inner_neg_right, hcancel, inner_add_left,
      real_inner_comm (qR + matAct κ gradθ) (jeffreysAuxVecStar ξ κ qR gradθ), hneg_σ, hσ_eq,
      real_inner_comm (matAct κ gradθ) gradθ]
    ring
  · rw [jeffreysEntropyProdStar_def]
    exact mul_nonneg (inv_nonneg.mpr (by positivity))
      (add_nonneg ((posSemidef_iff_inner_matAct.mp (posDef_inv hpd).posSemidef).2 _)
        ((posSemidef_iff_inner_matAct.mp hpsd).2 _))

/-- **Non-uniqueness of thermodynamically consistent free energies**: every convex combination
$\psi_\lambda = \lambda \psi + (1 - \lambda) \psi^*$ and $\sigma_\lambda = \lambda \sigma +
(1 - \lambda) \sigma^*$ ($\lambda \in [0, 1]$) satisfies the first-order heat-rate dissipation
equation with $\sigma_\lambda \ge 0$, and when $\boldsymbol{\kappa} \neq \mathbf{0}$ and
$\tau > 0$ the map $\lambda \mapsto \psi_\lambda$ is injective, yielding infinitely many distinct
consistent free energies. -/
theorem jeffreys_convex_combination_family
    {ρR τ θ : ℝ} {ψ₀ : ℝ → ℝ} {ξ κ : Mat3}
    (hρR : 0 < ρR) (hτ : 0 < τ) (hθ : 0 < θ)
    (hξ : ξ.PosSemidef) (hκ : κ.PosSemidef)
    (hξκ_plus : (ξ + κ).PosDef) (hξκ_minus : (ξ - κ).PosDef) :
    let ψ_lam := fun (lam : ℝ) q g ↦
      lam * jeffreysFreeEnergy ρR τ ψ₀ ξ κ θ q g +
        (1 - lam) * jeffreysFreeEnergyStar ρR τ ψ₀ ξ κ θ q g
    let σ_lam := fun (lam : ℝ) q g ↦
      lam * jeffreysEntropyProd ρR ξ κ θ q g +
        (1 - lam) * jeffreysEntropyProdStar ρR ξ κ θ q g
    (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ qR qRdot gradθ gradθdot : Vec3,
      τ • qRdot + qR = -matAct ξ gradθ - τ • matAct κ gradθdot →
      ρR * ⟪gradScalar3 (fun q ↦ ψ_lam lam q gradθ) qR, qRdot⟫_ℝ +
        ρR * ⟪gradScalar3 (fun g ↦ ψ_lam lam qR g) gradθ, gradθdot⟫_ℝ +
        θ⁻¹ * ⟪qR, gradθ⟫_ℝ = -ρR * θ * σ_lam lam qR gradθ ∧
      0 ≤ σ_lam lam qR gradθ) ∧
    (κ ≠ 0 → Function.Injective ψ_lam) := by
  intro ψ_lam σ_lam
  have hκ_symm : κ.IsSymm := (posSemidef_iff_inner_matAct.mp hκ).1
  have hplus_ns := posDef_isSymmNonSingular hξκ_plus
  have hminus_ns := posDef_isSymmNonSingular hξκ_minus
  refine ⟨fun lam hlam qR qRdot gradθ gradθdot hJ ↦ ?_, fun hκ_ne lam1 lam2 h_eq ↦ ?_⟩
  · have h1 := jeffreys_heat_rate_satisfaction (ψ₀ := ψ₀) (ne_of_gt hρR) (ne_of_gt hθ)
      hplus_ns hκ_symm hJ
    have h1_nn := jeffreysEntropyProd_nonneg hρR hθ hξ hκ hξκ_plus qR gradθ
    obtain ⟨h2, h2_nn_fn⟩ := jeffreysStar_heat_rate_and_nonneg (ψ₀ := ψ₀) hρR hθ hminus_ns
      hκ_symm hJ
    obtain ⟨hfq1, hfg1, hgq1, hgg1, _⟩ := quadFreeEnergy_gradients_aux hplus_ns.inv.isSymm hκ_symm
      (ψ₀ θ) (τ / (2 * ρR * θ)) qR gradθ
    obtain ⟨hfq2, hfg2, hgq2, hgg2, _⟩ := quadFreeEnergy_gradients_aux hminus_ns.inv.isSymm hκ_symm
      (ψ₀ θ) (τ / (2 * ρR * θ)) qR gradθ
    have hgrad_q_lam : gradScalar3 (fun q ↦ ψ_lam lam q gradθ) qR =
        lam • gradScalar3 (fun q ↦ jeffreysFreeEnergy ρR τ ψ₀ ξ κ θ q gradθ) qR +
          (1 - lam) • gradScalar3 (fun q ↦ jeffreysFreeEnergyStar ρR τ ψ₀ ξ κ θ q gradθ) qR := by
      dsimp only [ψ_lam]
      simp_rw [jeffreysFreeEnergy_def, jeffreysFreeEnergyStar_def]
      rw [hgq1, hgq2]
      refine gradScalar3_eq_of_hasFDerivAt ((hfq1.const_mul lam).add (hfq2.const_mul (1 - lam)))
        fun v ↦ ?_
      simp [InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left]
    have hgrad_g_lam : gradScalar3 (fun g ↦ ψ_lam lam qR g) gradθ =
        lam • gradScalar3 (fun g ↦ jeffreysFreeEnergy ρR τ ψ₀ ξ κ θ qR g) gradθ +
          (1 - lam) • gradScalar3 (fun g ↦ jeffreysFreeEnergyStar ρR τ ψ₀ ξ κ θ qR g) gradθ := by
      dsimp only [ψ_lam]
      simp_rw [jeffreysFreeEnergy_def, jeffreysFreeEnergyStar_def]
      rw [hgg1, hgg2]
      refine gradScalar3_eq_of_hasFDerivAt ((hfg1.const_mul lam).add (hfg2.const_mul (1 - lam)))
        fun v ↦ ?_
      simp [InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left]
    refine ⟨?_, add_nonneg (mul_nonneg hlam.1 h1_nn)
      (mul_nonneg (sub_nonneg.mpr hlam.2) (h2_nn_fn hξκ_minus hκ))⟩
    rw [hgrad_q_lam, hgrad_g_lam, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    dsimp only [σ_lam]; linear_combination lam * h1 + (1 - lam) * h2
  · by_contra hne
    have hdiff_ne : lam1 - lam2 ≠ 0 := sub_ne_zero.mpr hne
    have hc_ne : τ / (2 * ρR * θ) ≠ 0 := by positivity
    have hquad_eq : ∀ q : Vec3, ⟪q, matAct (ξ + κ)⁻¹ q⟫_ℝ = ⟪q, matAct (ξ - κ)⁻¹ q⟫_ℝ := by
      intro q
      have hq := congrArg (fun f ↦ f q 0) h_eq
      dsimp only [ψ_lam] at hq
      have hpt := sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
        (lam1 - lam2) * (jeffreysFreeEnergy ρR τ ψ₀ ξ κ θ q 0 -
          jeffreysFreeEnergyStar ρR τ ψ₀ ξ κ θ q 0) = 0)).resolve_left hdiff_ne)
      rw [jeffreysFreeEnergy_def, jeffreysFreeEnergyStar_def, matAct_zero_right, add_zero] at hpt
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
        (τ / (2 * ρR * θ)) * (⟪q, matAct (ξ + κ)⁻¹ q⟫_ℝ - ⟪q, matAct (ξ - κ)⁻¹ q⟫_ℝ) =
          0)).resolve_left hc_ne)
    let D : Mat3 := (ξ + κ)⁻¹ - (ξ - κ)⁻¹
    have hD_symm : D.IsSymm := hplus_ns.inv.isSymm.sub hminus_ns.inv.isSymm
    have hD_quad : ∀ q : Vec3, ⟪q, matAct D q⟫_ℝ = 0 := fun q ↦ by
      dsimp only [D]; rw [matAct_sub_left, inner_sub_right, hquad_eq q, sub_self]
    have hD_eq : (ξ + κ)⁻¹ = (ξ - κ)⁻¹ := sub_eq_zero.mp (by
      ext i j
      let ei : Vec3 := EuclideanSpace.single i 1
      let ej : Vec3 := EuclideanSpace.single j 1
      have hp := hD_quad (ei + ej)
      rw [matAct_add_right, inner_add_left, inner_add_right, inner_add_right, hD_quad ei,
        hD_quad ej, ← inner_matAct_symm hD_symm ei ej, real_inner_comm ej (matAct D ei)] at hp
      have hentry : ⟪matAct D ei, ej⟫_ℝ = D i j := by
        have h1 : ⟪ej, matAct D ei⟫_ℝ = D j i := by
          simp [ei, ej, EuclideanSpace.inner_single_left, matAct_apply]
        rw [real_inner_comm, h1, hD_symm.apply i j]
      have hp2 : ⟪matAct D ei, ej⟫_ℝ = 0 := by rw [real_inner_comm]; linarith
      exact hentry.symm.trans hp2)
    have h_sum_eq : ξ + κ = ξ - κ := by
      calc ξ + κ = (ξ + κ) * ((ξ - κ)⁻¹ * (ξ - κ)) := by rw [hminus_ns.inv_mul_cancel, mul_one]
        _ = ((ξ + κ) * (ξ + κ)⁻¹) * (ξ - κ) := by rw [← hD_eq, mul_assoc]
        _ = ξ - κ := by rw [hplus_ns.mul_inv_cancel, one_mul]
    exact hκ_ne (by
      ext i j; have hij := congrArg (fun M : Mat3 ↦ M i j) h_sum_eq
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at hij ⊢; linarith)

/-! ### Sharp Consistency Characterizations and Counterexamples for the Jeffreys Model -/

/-- **Sharp anisotropic thermodynamic consistency of the Jeffreys model**: under the standing
assumption $\boldsymbol{\xi} \in \mathrm{Sym}^+$ and symmetric $\boldsymbol{\kappa}$ with
$\tau > 0$, $\rho_{\mathrm{R}} > 0$, and $\theta > 0$, a differentiable free energy
$\psi(\mathbf{q}_{\mathrm{R}}, \nabla_{\mathrm{R}}\theta)$ satisfying the first-order heat-rate
dissipation inequality with $\sigma \ge 0$ exists if and only if $\boldsymbol{\kappa}$ is positive
semidefinite (proportionality $\boldsymbol{\kappa} = \beta \boldsymbol{\xi}$ is not required). -/
theorem jeffreys_anisotropic_consistency_iff
    {ρR τ θ : ℝ} {ξ κ : Mat3}
    (hρR : 0 < ρR) (hτ : 0 < τ) (hθ : 0 < θ)
    (hξ : ξ.PosDef) (hκ_symm : κ.IsSymm) :
    (∃ ψ : Vec3 → Vec3 → ℝ,
        Differentiable ℝ (fun p : Vec3 × Vec3 ↦ ψ p.1 p.2) ∧
        ∀ qR gradθ gradθdot : Vec3,
          let qRdot := -τ⁻¹ • (qR + matAct ξ gradθ + τ • matAct κ gradθdot)
          ρR * ⟪gradScalar3 (fun q ↦ ψ q gradθ) qR, qRdot⟫_ℝ +
            ρR * ⟪gradScalar3 (fun g ↦ ψ qR g) gradθ, gradθdot⟫_ℝ +
            θ⁻¹ * ⟪qR, gradθ⟫_ℝ ≤ 0) ↔
      κ.PosSemidef := by
  have hρR_ne : ρR ≠ 0 := ne_of_gt hρR
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ
  constructor
  · rintro ⟨ψ, hψ_diff, hineq⟩
    have hineq' : ∀ q g gdot : Vec3,
        ρR * ⟪gradScalar3 (fun q' ↦ ψ q' g) q, -τ⁻¹ • (q + matAct ξ g) - matAct κ gdot⟫_ℝ +
          ρR * ⟪gradScalar3 (fun g' ↦ ψ q g') g, gdot⟫_ℝ + θ⁻¹ * ⟪q, g⟫_ℝ ≤ 0 := by
      intro q g gdot
      have h := hineq q g gdot
      have hsplit : -τ⁻¹ • (q + matAct ξ g + τ • matAct κ gdot) =
          -τ⁻¹ • (q + matAct ξ g) - matAct κ gdot := by
        ext i; simp; field_simp [hτ_ne]; ring
      dsimp only at h; rwa [hsplit] at h
    obtain ⟨_, _, hmaster⟩ := heat_rate_characteristic_reduction hψ_diff hineq'
    rw [posSemidef_iff_inner_matAct]
    refine ⟨hκ_symm, fun u ↦ ?_⟩
    have hq : ∀ s : ℝ, 0 ≤ (θ⁻¹ * ⟪u, matAct κ u⟫_ℝ) * s ^ 2 +
        (τ⁻¹ * ⟪gradScalar3 (fun w ↦ ρR * ψ w 0) 0, matAct (ξ - κ) u⟫_ℝ) * s + 0 := by
      intro s
      have hm := hmaster 0 (s • u)
      have hsub_u : (0 : Vec3) - matAct κ (s • u) + matAct ξ (s • u) = s • matAct (ξ - κ) u := by
        rw [zero_sub, matAct_smul_right, matAct_smul_right, matAct_sub_left, smul_sub]; abel
      rw [hsub_u, zero_sub, matAct_smul_right, neg_smul, real_inner_smul_right, inner_neg_right,
        real_inner_smul_right, inner_neg_left, real_inner_smul_left, real_inner_smul_right,
        inner_matAct_symm hκ_symm u u] at hm
      linarith
    exact nonneg_of_mul_nonneg_right (quad_nonneg_props hq).1 (inv_pos.mpr hθ)
  · intro hκ_psd
    have hξκ_pd : (ξ + κ).PosDef := posDef_add_posSemidef hξ hκ_psd
    have hξκ_ns := posDef_isSymmNonSingular hξκ_pd
    obtain ⟨_, _, _, _, hdiff⟩ := quadFreeEnergy_gradients_aux hξκ_ns.inv.isSymm hκ_symm 0
      (τ / (2 * ρR * θ)) 0 0
    refine ⟨fun q g ↦ jeffreysFreeEnergy ρR τ (fun _ ↦ 0) ξ κ θ q g, hdiff,
      fun qR gradθ gradθdot ↦ ?_⟩
    intro qRdot
    have hJ : τ • qRdot + qR = -matAct ξ gradθ - τ • matAct κ gradθdot := by
      ext i; simp only [qRdot, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.sub_apply,
        smul_eq_mul]; field_simp [hτ_ne]; ring
    have heq := jeffreys_heat_rate_satisfaction (ψ₀ := fun _ ↦ 0) hρR_ne hθ_ne hξκ_ns hκ_symm hJ
    have hnn := jeffreysEntropyProd_nonneg hρR hθ hξ.posSemidef hκ_psd hξκ_pd qR gradθ
    have hprod : 0 ≤ ρR * θ * jeffreysEntropyProd ρR ξ κ θ qR gradθ :=
      mul_nonneg (mul_nonneg (le_of_lt hρR) (le_of_lt hθ)) hnn
    linarith

/-- **Anisotropic 3D counterexample**: $\boldsymbol{\xi} = \mathrm{diag}(2, 3, 4) \in
\mathrm{Sym}^+$ and $\boldsymbol{\kappa} = \mathbf{1} \in \mathrm{Sym}^+$ satisfy every standing
assumption of the Jeffreys constitutive model and admit non-negative entropy production under both
$(\psi, \sigma)$ and $(\psi^*, \sigma^*)$, yet no scalar $\beta \in \mathbb{R}$ satisfies
$\boldsymbol{\kappa} = \beta \boldsymbol{\xi}$. -/
theorem jeffreys_anisotropic_counterexample :
    let ξ : Mat3 := Matrix.diagonal ![2, 3, 4]
    let κ : Mat3 := 1
    ξ.PosDef ∧ κ.PosDef ∧ (ξ - κ).PosDef ∧
      (¬ ∃ β : ℝ, κ = β • ξ) ∧
      (∀ (ρR τ θ : ℝ) (ψ₀ : ℝ → ℝ) (qR qRdot gradθ gradθdot : Vec3),
        0 < ρR → 0 < θ →
        τ • qRdot + qR = -matAct ξ gradθ - τ • matAct κ gradθdot →
        (ρR * ⟪gradScalar3 (fun q ↦ jeffreysFreeEnergy ρR τ ψ₀ ξ κ θ q gradθ) qR, qRdot⟫_ℝ +
          ρR * ⟪gradScalar3 (fun g ↦ jeffreysFreeEnergy ρR τ ψ₀ ξ κ θ qR g) gradθ, gradθdot⟫_ℝ +
          θ⁻¹ * ⟪qR, gradθ⟫_ℝ = -ρR * θ * jeffreysEntropyProd ρR ξ κ θ qR gradθ ∧
          0 ≤ jeffreysEntropyProd ρR ξ κ θ qR gradθ) ∧
        (ρR * ⟪gradScalar3 (fun q ↦ jeffreysFreeEnergyStar ρR τ ψ₀ ξ κ θ q gradθ) qR, qRdot⟫_ℝ +
          ρR * ⟪gradScalar3 (fun g ↦ jeffreysFreeEnergyStar ρR τ ψ₀ ξ κ θ qR g) gradθ,
            gradθdot⟫_ℝ +
          θ⁻¹ * ⟪qR, gradθ⟫_ℝ = -ρR * θ * jeffreysEntropyProdStar ρR ξ κ θ qR gradθ ∧
          0 ≤ jeffreysEntropyProdStar ρR ξ κ θ qR gradθ)) := by
  intro ξ κ
  have hξ : ξ.PosDef := posDef_diagonal3 (by norm_num) (by norm_num) (by norm_num)
  have hκ_eq : κ = Matrix.diagonal ![1, 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [κ]
  have hκ : κ.PosDef := hκ_eq ▸ posDef_diagonal3 (by norm_num) (by norm_num) (by norm_num)
  have hsub_eq : ξ - κ = Matrix.diagonal ![1, 2, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ξ, κ] <;> norm_num
  have hsub : (ξ - κ).PosDef :=
    hsub_eq ▸ posDef_diagonal3 (by norm_num) (by norm_num) (by norm_num)
  have hnoprop : ¬ ∃ β : ℝ, κ = β • ξ := by
    rintro ⟨β, hβ⟩
    have h00 := congrArg (fun M : Mat3 ↦ M 0 0) hβ
    have h11 := congrArg (fun M : Mat3 ↦ M 1 1) hβ
    simp [ξ, κ] at h00 h11; linarith
  refine ⟨hξ, hκ, hsub, hnoprop, fun ρR τ θ ψ₀ qR qRdot gradθ gradθdot hρR hθ hJ ↦ ?_⟩
  have hplus := posDef_add_posSemidef hξ hκ.posSemidef
  obtain ⟨hstar_eq, hstar_nn⟩ := jeffreysStar_heat_rate_and_nonneg (ψ₀ := ψ₀) hρR hθ
    (posDef_isSymmNonSingular hsub) Matrix.isSymm_one hJ
  exact ⟨⟨jeffreys_heat_rate_satisfaction (ne_of_gt hρR) (ne_of_gt hθ)
    (posDef_isSymmNonSingular hplus) Matrix.isSymm_one hJ,
    jeffreysEntropyProd_nonneg hρR hθ hξ.posSemidef hκ.posSemidef hplus qR gradθ⟩,
    ⟨hstar_eq, hstar_nn hsub hκ.posSemidef⟩⟩

/-- **Sharp isotropic thermodynamic consistency of the Jeffreys model**: for $\tau > 0$,
$\rho_{\mathrm{R}} > 0$, $\theta > 0$, and arbitrary real scalars $\xi, \kappa \in \mathbb{R}$, a
differentiable free energy $\psi(\mathbf{q}_{\mathrm{R}}, \nabla_{\mathrm{R}}\theta)$ satisfying
the first-order heat-rate dissipation inequality along $\tau \dot{\mathbf{q}}_{\mathrm{R}} +
\mathbf{q}_{\mathrm{R}} = -\xi \nabla_{\mathrm{R}}\theta - \tau \kappa \nabla_{\mathrm{R}}
\dot{\theta}$ exists if and only if $(\xi > 0 \land \kappa \ge 0) \lor (\xi = 0 \land \kappa > 0)$
(reducing to $\kappa \ge 0$ when $\xi > 0$). -/
theorem jeffreys_isotropic_consistency_iff
    {ρR τ θ ξ κ : ℝ} (hρR : 0 < ρR) (hτ : 0 < τ) (hθ : 0 < θ) :
    (∃ ψ : Vec3 → Vec3 → ℝ,
        Differentiable ℝ (fun p : Vec3 × Vec3 ↦ ψ p.1 p.2) ∧
        ∀ qR gradθ gradθdot : Vec3,
          let qRdot := -τ⁻¹ • (qR + ξ • gradθ + (τ * κ) • gradθdot)
          ρR * ⟪gradScalar3 (fun q ↦ ψ q gradθ) qR, qRdot⟫_ℝ +
            ρR * ⟪gradScalar3 (fun g ↦ ψ qR g) gradθ, gradθdot⟫_ℝ +
            θ⁻¹ * ⟪qR, gradθ⟫_ℝ ≤ 0) ↔
      (0 < ξ ∧ 0 ≤ κ) ∨ (ξ = 0 ∧ 0 < κ) := by
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ
  have hρR_ne : ρR ≠ 0 := ne_of_gt hρR
  constructor
  · rintro ⟨ψ, hψ_diff, hineq⟩
    have hineq' : ∀ q g gdot : Vec3,
        ρR * ⟪gradScalar3 (fun q' ↦ ψ q' g) q,
            -τ⁻¹ • (q + ξ • g) - matAct (κ • (1 : Mat3)) gdot⟫_ℝ +
          ρR * ⟪gradScalar3 (fun g' ↦ ψ q g') g, gdot⟫_ℝ + θ⁻¹ * ⟪q, g⟫_ℝ ≤ 0 := by
      intro q g gdot
      have h := hineq q g gdot
      have hsplit : -τ⁻¹ • (q + ξ • g + (τ * κ) • gdot) =
          -τ⁻¹ • (q + ξ • g) - matAct (κ • (1 : Mat3)) gdot := by
        ext i; simp [matAct_smul_left]; field_simp [hτ_ne]; ring
      dsimp only at h; rwa [hsplit] at h
    obtain ⟨_, _, hraw⟩ := heat_rate_characteristic_reduction hψ_diff hineq'
    let f : Vec3 → ℝ := fun u ↦ ρR * ψ u 0
    let e0 : Vec3 := EuclideanSpace.single 0 1
    have he0_sq : ⟪e0, e0⟫_ℝ = 1 := by simp [e0]
    let c1 : ℝ := ⟪gradScalar3 f e0, e0⟫_ℝ
    have hquad_e0 : ∀ s : ℝ,
        0 ≤ (θ⁻¹ * κ) * s ^ 2 + (τ⁻¹ * (ξ - κ) * c1 - θ⁻¹) * s + τ⁻¹ * c1 := by
      intro s
      have hm := hraw e0 (s • e0)
      rw [matAct_smul_left, matAct_one] at hm
      have hlin : -τ⁻¹ • (e0 - κ • (s • e0) + ξ • (s • e0)) =
          -τ⁻¹ • e0 - (τ⁻¹ * (ξ - κ) * s) • e0 := by
        ext i; simp; ring
      rw [hlin, inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
        he0_sq, mul_one] at hm
      change (-τ⁻¹ * c1 - τ⁻¹ * (ξ - κ) * s * c1) + θ⁻¹ * (s - s * (κ * s)) ≤ 0 at hm
      linarith
    obtain ⟨hκ_scaled_nn, hκ_zero, hκ_pos_case⟩ := quad_nonneg_props hquad_e0
    have hκ_nn : 0 ≤ κ := nonneg_of_mul_nonneg_right hκ_scaled_nn (inv_pos.mpr hθ)
    rcases eq_or_lt_of_le hκ_nn with rfl | hκ_pos
    · left; refine ⟨?_, le_rfl⟩
      obtain ⟨hb0, _⟩ := hκ_zero (by simp)
      have hprod : ξ * c1 = τ * θ⁻¹ := by
        have h1 := congrArg (τ * ·) hb0
        have h2 : τ * (τ⁻¹ * (ξ - 0) * c1 - θ⁻¹) = ξ * c1 - τ * θ⁻¹ := by
          field_simp [hτ_ne]; ring
        linarith
      have hprod_pos : 0 < ξ * c1 := by rw [hprod]; positivity
      have hc1_nn : 0 ≤ c1 := nonneg_of_mul_nonneg_right (hκ_zero (by simp)).2 (inv_pos.mpr hτ)
      by_contra hξ_le; push Not at hξ_le; nlinarith
    · have ha_pos : 0 < θ⁻¹ * κ := mul_pos (inv_pos.mpr hθ) hκ_pos
      have hdisc := hκ_pos_case ha_pos
      have hc1_nn : 0 ≤ c1 := by
        have h1 : 0 ≤ 4 * (θ⁻¹ * κ) * (τ⁻¹ * c1) := le_trans (sq_nonneg _) hdisc
        exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h1 (by positivity))
          (inv_pos.mpr hτ)
      have hc1_pos : 0 < c1 := lt_of_le_of_ne hc1_nn (fun hc0 ↦ by
        rw [← hc0] at hdisc
        have hsq : (τ⁻¹ * (ξ - κ) * 0 - θ⁻¹) ^ 2 = (θ⁻¹) ^ 2 := by ring
        rw [hsq] at hdisc; linarith [sq_pos_of_ne_zero (inv_ne_zero hθ_ne)])
      have hdiff_le : (τ⁻¹ * (ξ + κ) * c1 - θ⁻¹) ^ 2 - 4 * τ⁻¹ ^ 2 * ξ * κ * c1 ^ 2 ≤ 0 := by
        have hm := mul_le_mul_of_nonneg_left hdisc (le_of_lt hθ)
        have h1 : θ * (τ⁻¹ * (ξ - κ) * c1 - θ⁻¹) ^ 2 =
            θ * ((τ⁻¹ * (ξ + κ) * c1 - θ⁻¹) ^ 2 - 4 * τ⁻¹ ^ 2 * ξ * κ * c1 ^ 2) +
              4 * κ * (τ⁻¹ * c1) := by field_simp [hθ_ne, hτ_ne]; ring
        have h2 : θ * (4 * (θ⁻¹ * κ) * (τ⁻¹ * c1)) = 4 * κ * (τ⁻¹ * c1) := by
          field_simp [hθ_ne]
        rw [h1, h2] at hm
        have h3 : θ * ((τ⁻¹ * (ξ + κ) * c1 - θ⁻¹) ^ 2 - 4 * τ⁻¹ ^ 2 * ξ * κ * c1 ^ 2) ≤ 0 := by
          linarith
        exact nonpos_of_mul_nonpos_right h3 hθ
      have hξ_nn : 0 ≤ ξ := by
        by_contra hξ_neg; push Not at hξ_neg
        have hterm_pos : 0 < 4 * τ⁻¹ ^ 2 * (-ξ) * κ * c1 ^ 2 :=
          mul_pos (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4)
            (sq_pos_of_ne_zero (inv_ne_zero hτ_ne))) (neg_pos.mpr hξ_neg)) hκ_pos)
            (sq_pos_of_ne_zero (ne_of_gt hc1_pos))
        linarith [sq_nonneg (τ⁻¹ * (ξ + κ) * c1 - θ⁻¹)]
      rcases eq_or_lt_of_le hξ_nn with rfl | hξ_pos
      · exact Or.inr ⟨rfl, hκ_pos⟩
      · exact Or.inl ⟨hξ_pos, le_of_lt hκ_pos⟩
  · intro hcond
    have hsum_pos : 0 < ξ + κ := by rcases hcond with ⟨h1, h2⟩ | ⟨rfl, h2⟩ <;> linarith
    have hξ_nn : 0 ≤ ξ := by rcases hcond with ⟨h1, _⟩ | ⟨rfl, _⟩ <;> linarith
    have hκ_nn : 0 ≤ κ := by rcases hcond with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
    let Ξ : Mat3 := ξ • 1
    let Κ : Mat3 := κ • 1
    have hΞ_psd : Ξ.PosSemidef := posSemidef_iff_inner_matAct.mpr ⟨Matrix.isSymm_one.smul ξ,
      fun u : Vec3 ↦ by
        rw [matAct_smul_left, matAct_one, real_inner_smul_right]
        exact mul_nonneg hξ_nn real_inner_self_nonneg⟩
    have hΚ_psd : Κ.PosSemidef := posSemidef_iff_inner_matAct.mpr ⟨Matrix.isSymm_one.smul κ,
      fun u : Vec3 ↦ by
        rw [matAct_smul_left, matAct_one, real_inner_smul_right]
        exact mul_nonneg hκ_nn real_inner_self_nonneg⟩
    have hsum_eq : Ξ + Κ = (ξ + κ) • (1 : Mat3) := by dsimp only [Ξ, Κ]; rw [add_smul]
    have hΞΚ_pd : (Ξ + Κ).PosDef := by
      rw [hsum_eq, posDef_iff_inner_matAct]
      refine ⟨Matrix.isSymm_one.smul (ξ + κ), fun u : Vec3 ↦ fun hu ↦ ?_⟩
      rw [matAct_smul_left, matAct_one, real_inner_smul_right]
      exact mul_pos hsum_pos (real_inner_self_pos.mpr hu)
    have hΞΚ_ns := posDef_isSymmNonSingular hΞΚ_pd
    obtain ⟨_, _, _, _, hdiff⟩ := quadFreeEnergy_gradients_aux hΞΚ_ns.inv.isSymm
      (Matrix.isSymm_one.smul κ) 0 (τ / (2 * ρR * θ)) 0 0
    refine ⟨fun q g ↦ jeffreysFreeEnergy ρR τ (fun _ ↦ 0) Ξ Κ θ q g, hdiff,
      fun qR gradθ gradθdot ↦ ?_⟩
    intro qRdot
    have hJ : τ • qRdot + qR = -matAct Ξ gradθ - τ • matAct Κ gradθdot := by
      ext i; simp only [qRdot, Ξ, Κ, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
        PiLp.sub_apply, matAct_smul_left, matAct_one, smul_eq_mul]; field_simp [hτ_ne]; ring
    have heq := jeffreys_heat_rate_satisfaction (ψ₀ := fun _ ↦ 0) hρR_ne hθ_ne hΞΚ_ns
      (Matrix.isSymm_one.smul κ) hJ
    have hnn := jeffreysEntropyProd_nonneg hρR hθ hΞ_psd hΚ_psd hΞΚ_pd qR gradθ
    have hprod : 0 ≤ ρR * θ * jeffreysEntropyProd ρR Ξ Κ θ qR gradθ :=
      mul_nonneg (mul_nonneg (le_of_lt hρR) (le_of_lt hθ)) hnn
    linarith

/-- Degenerate isotropic counterexample ($\xi = 0$, $\kappa = 1 > 0$) when $\xi > 0$ is not
imposed as a standing hypothesis: $\xi = 0$ violates $\xi > 0$, yet the isotropic rate equation
$\tau \dot{\mathbf{q}}_{\mathrm{R}} + \mathbf{q}_{\mathrm{R}} = -\tau \nabla_{\mathrm{R}}
\dot{\theta}$ is thermodynamically consistent. -/
theorem jeffreys_isotropic_zero_xi_counterexample :
    let ξ : ℝ := 0
    let κ : ℝ := 1
    ¬ (0 < ξ) ∧ 0 < κ ∧
      ∀ {ρR τ θ : ℝ}, 0 < ρR → 0 < τ → 0 < θ →
        ∃ ψ : Vec3 → Vec3 → ℝ,
          Differentiable ℝ (fun p : Vec3 × Vec3 ↦ ψ p.1 p.2) ∧
          ∀ qR gradθ gradθdot : Vec3,
            let qRdot := -τ⁻¹ • (qR + ξ • gradθ + (τ * κ) • gradθdot)
            ρR * ⟪gradScalar3 (fun q ↦ ψ q gradθ) qR, qRdot⟫_ℝ +
              ρR * ⟪gradScalar3 (fun g ↦ ψ qR g) gradθ, gradθdot⟫_ℝ +
              θ⁻¹ * ⟪qR, gradθ⟫_ℝ ≤ 0 :=
  ⟨by norm_num, by norm_num, fun hρR hτ hθ ↦
    (jeffreys_isotropic_consistency_iff hρR hτ hθ).mpr (Or.inr ⟨rfl, by norm_num⟩)⟩


/-- **Anisotropic Jeffreys temperature equation with heat source**: combining the rigid-body
energy balance $\rho_{\mathrm{R}} c_v \dot{\theta} = -\nabla_{\mathrm{R}} \cdot
\mathbf{q}_{\mathrm{R}}
+ \rho_{\mathrm{R}} r$ with the Jeffreys constitutive law yields
$\rho_{\mathrm{R}} c_v (\tau \ddot{\theta} + \dot{\theta}) = \nabla_{\mathrm{R}} \cdot
(\boldsymbol{\xi} \nabla_{\mathrm{R}}\theta + \tau \boldsymbol{\kappa} \nabla_{\mathrm{R}}
\dot{\theta}) + \rho_{\mathrm{R}} (r + \tau \dot{r})$. -/
theorem jeffreys_temperature_pde_anisotropic
    {θ r : Vec3 → ℝ → ℝ} {qR : Vec3 → ℝ → Vec3} {ξ κ : Mat3} {ρR cv τ : ℝ}
    (hθ : ContDiff ℝ 3 (fun p : Vec3 × ℝ ↦ θ p.1 p.2))
    (hqR : ∀ j : Fin 3, ContDiff ℝ 2 (fun p : Vec3 × ℝ ↦ qR p.1 p.2 j))
    (hr : ∀ X t, DifferentiableAt ℝ (fun s ↦ r X s) t)
    (henergy : ∀ X t, ρR * cv * deriv (fun s ↦ θ X s) t =
      -divVec3 (fun Y ↦ qR Y t) X + ρR * r X t)
    (hJ : ∀ X t, τ • deriv (fun s ↦ qR X s) t + qR X t =
      -matAct ξ (gradScalar3 (fun Y ↦ θ Y t) X) -
        τ • matAct κ (deriv (fun s ↦ gradScalar3 (fun Y ↦ θ Y s) X) t))
    (X : Vec3) (t : ℝ) :
    let θdot := fun Y s ↦ deriv (fun u ↦ θ Y u) s
    ρR * cv * (τ * deriv (fun s ↦ θdot X s) t + θdot X t) =
      divVec3 (fun Y ↦ matAct ξ (gradScalar3 (fun Z ↦ θ Z t) Y) +
        τ • matAct κ (gradScalar3 (fun Z ↦ θdot Z t) Y)) X +
        ρR * (r X t + τ * deriv (fun s ↦ r X s) t) := by
  intro θdot
  have hθ_C2 : ContDiff ℝ 2 (fun p : Vec3 × ℝ ↦ θ p.1 p.2) := hθ.of_le (by decide)
  have hθdot_t : DifferentiableAt ℝ (fun s ↦ θdot X s) t := by
    let G : Vec3 × ℝ → ℝ := fun p ↦ θ p.1 p.2
    have hfn : (fun s ↦ θdot X s) = fun s ↦ fderiv ℝ G (X, s) (0, 1) := by
      ext s
      have hs : DifferentiableAt ℝ G (X, s) := hθ_C2.contDiffAt.differentiableAt (by decide)
      exact (hs.hasFDerivAt.comp_hasDerivAt s
        (HasDerivAt.prodMk (hasDerivAt_const s X) (hasDerivAt_id' s))).deriv
    rw [hfn]
    exact ((hθ_C2.contDiffAt.hasFDerivAt_fderiv_apply le_rfl (0, 1)).comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_const t X) (hasDerivAt_id' t))).differentiableAt
  have hdiv_diff : DifferentiableAt ℝ (fun s ↦ divVec3 (fun Y ↦ qR Y s) X) t := by
    have hfn : (fun s ↦ divVec3 (fun Y ↦ qR Y s) X) =
        fun s ↦ ρR * r X s - ρR * cv * θdot X s := by ext s; linarith [henergy X s]
    rw [hfn]; exact ((hr X t).const_mul ρR).sub (hθdot_t.const_mul (ρR * cv))
  have hd_energy : ρR * cv * deriv (fun s ↦ θdot X s) t =
      -divVec3 (fun Y ↦ deriv (fun s ↦ qR Y s) t) X + ρR * deriv (fun s ↦ r X s) t := by
    have h1 := hdiv_diff.hasDerivAt.neg.fun_add ((hr X t).hasDerivAt.const_mul ρR)
    have h2 := hθdot_t.hasDerivAt.const_mul (ρR * cv)
    have hfn : (fun s ↦ ρR * cv * θdot X s) =
        fun s ↦ -divVec3 (fun Y ↦ qR Y s) X + ρR * r X s := funext fun s ↦ henergy X s
    rw [hfn] at h2; rw [← deriv_divVec3_comm hqR]; exact h2.unique h1
  have hq_diff_Y : ∀ j : Fin 3, DifferentiableAt ℝ (fun Y ↦ qR Y t j) X := fun j ↦
    ((hqR j).comp (contDiff_id.prodMk contDiff_const)).contDiffAt.differentiableAt (by decide)
  have hqd_diff_Y : ∀ j : Fin 3, DifferentiableAt ℝ (fun Y ↦ deriv (fun s ↦ qR Y s) t j) X := by
    intro j
    have hcoord : ∀ Y, deriv (fun s ↦ qR Y s) t j = deriv (fun s ↦ qR Y s j) t := fun Y ↦
      deriv_coord3 (fun k ↦
        (((hqR k).contDiffAt.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
          (HasDerivAt.prodMk (hasDerivAt_const t Y) (hasDerivAt_id' t))).differentiableAt) j
    have hqR_j : ContDiff ℝ ((1 : ℕ) + 1) (fun p : Vec3 × ℝ ↦ qR p.1 p.2 j) := hqR j
    rw [funext hcoord]
    exact (contDiff_time_deriv_spatial hqR_j t).contDiffAt.differentiableAt (by decide)
  have hcomb := divVec3_linear_comb (X := X) τ (1 : ℝ) hqd_diff_Y hq_diff_Y
  have hfn_J : (fun Y ↦ τ • deriv (fun s ↦ qR Y s) t + (1 : ℝ) • qR Y t) =
      fun Y ↦ (-1 : ℝ) • (matAct ξ (gradScalar3 (fun Z ↦ θ Z t) Y) +
        τ • matAct κ (gradScalar3 (fun Z ↦ θdot Z t) Y)) := by
    ext Y i
    have hY := congrArg (fun v : Vec3 ↦ v i) (hJ Y t)
    rw [← gradScalar3_deriv_comm hθ_C2 Y t] at hY
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply,
      smul_eq_mul, one_smul, θdot] at hY ⊢
    linarith
  have hw_diff : ∀ j : Fin 3, DifferentiableAt ℝ
      (fun Y ↦ (matAct ξ (gradScalar3 (fun Z ↦ θ Z t) Y) +
        τ • matAct κ (gradScalar3 (fun Z ↦ θdot Z t) Y)) j) X := by
    intro j
    have hg1 := diffAt_gradScalar3_coord (hθ_C2.comp (contDiff_id.prodMk (contDiff_const (c :=
      t)))) X
    have hg2 := diffAt_gradScalar3_coord (contDiff_time_deriv_spatial (m := 2) hθ t) X
    have hfn : (fun Y ↦ (matAct ξ (gradScalar3 (fun Z ↦ θ Z t) Y) +
          τ • matAct κ (gradScalar3 (fun Z ↦ θdot Z t) Y)) j) =
        fun Y ↦ (∑ k : Fin 3, ξ j k * gradScalar3 (fun Z ↦ θ Z t) Y k) +
          τ * ∑ k : Fin 3, κ j k * gradScalar3 (fun Z ↦ θdot Z t) Y k := by
      ext Y; simp [matAct_apply]
    rw [hfn]
    exact (DifferentiableAt.fun_sum fun k _ ↦ (hg1 k).const_mul (ξ j k)).add
      ((DifferentiableAt.fun_sum fun k _ ↦ (hg2 k).const_mul (κ j k)).const_mul τ)
  have hzero_diff : ∀ j : Fin 3, DifferentiableAt ℝ (fun Y : Vec3 ↦ (0 : Vec3) j) X := fun _ ↦
    differentiableAt_const (0 : ℝ)
  have hneg_div := divVec3_linear_comb (X := X) (-1) 0 hw_diff hzero_diff
  simp only [zero_smul, add_zero, zero_mul] at hneg_div
  have hlhs_div := congrArg (fun F : Vec3 → Vec3 ↦ divVec3 F X) hfn_J
  have hcomb' := hlhs_div.symm.trans hcomb
  rw [hneg_div] at hcomb'
  have h1 := henergy X t; dsimp only [θdot] at hd_energy ⊢
  linear_combination h1 + τ * hd_energy + hcomb'

/-- **Isotropic source-free Jeffreys temperature equation**: for a rigid isotropic Jeffreys
conductor ($\boldsymbol{\xi} = \xi \mathbf{1}$, $\boldsymbol{\kappa} = \kappa \mathbf{1}$,
$r = 0$, $\rho_{\mathrm{R}} c_v \neq 0$), temperature satisfies
$\tau \ddot{\theta} + \dot{\theta} = (\rho_{\mathrm{R}} c_v)^{-1} (\xi \nabla_{\mathrm{R}}^2
\theta + \tau \kappa \nabla_{\mathrm{R}}^2 \dot{\theta})$. -/
theorem jeffreys_temperature_pde
    {θ : Vec3 → ℝ → ℝ} {qR : Vec3 → ℝ → Vec3} {ξ κ ρR cv τ : ℝ}
    (hρRcv : ρR * cv ≠ 0)
    (hθ : ContDiff ℝ 3 (fun p : Vec3 × ℝ ↦ θ p.1 p.2))
    (hqR : ∀ j : Fin 3, ContDiff ℝ 2 (fun p : Vec3 × ℝ ↦ qR p.1 p.2 j))
    (henergy : ∀ X t, ρR * cv * deriv (fun s ↦ θ X s) t = -divVec3 (fun Y ↦ qR Y t) X)
    (hJ : ∀ X t, τ • deriv (fun s ↦ qR X s) t + qR X t =
      -ξ • gradScalar3 (fun Y ↦ θ Y t) X -
        (τ * κ) • deriv (fun s ↦ gradScalar3 (fun Y ↦ θ Y s) X) t)
    (X : Vec3) (t : ℝ) :
    let θdot := fun Y s ↦ deriv (fun u ↦ θ Y u) s
    τ * deriv (fun s ↦ θdot X s) t + θdot X t =
      (ρR * cv)⁻¹ * (ξ * laplacianScalar3 (fun Z ↦ θ Z t) X +
        τ * κ * laplacianScalar3 (fun Z ↦ θdot Z t) X) := by
  intro θdot
  have hpde := jeffreys_temperature_pde_anisotropic (ξ := ξ • (1 : Mat3)) (κ :=
    κ • (1 : Mat3)) (τ := τ)
    hθ hqR (fun _ _ ↦ differentiableAt_const (0 : ℝ))
    (fun Y s ↦ by rw [henergy Y s]; ring)
    (fun Y s ↦ by simp_rw [matAct_smul_left, matAct_one, smul_smul, ← neg_smul]; exact hJ Y s) X t
  dsimp only at hpde
  rw [deriv_const, mul_zero, add_zero, mul_zero, add_zero] at hpde
  have hg1 : ∀ k : Fin 3, DifferentiableAt ℝ (fun Y ↦ gradScalar3 (fun Z ↦ θ Z t) Y k) X :=
    diffAt_gradScalar3_coord
      ((hθ.of_le (by decide)).comp (contDiff_id.prodMk (contDiff_const (c := t)))) X
  have hg2 : ∀ k : Fin 3, DifferentiableAt ℝ (fun Y ↦ gradScalar3 (fun Z ↦ θdot Z t) Y k) X :=
    diffAt_gradScalar3_coord (contDiff_time_deriv_spatial (m := 2) hθ t) X
  have hfn : (fun Y ↦ matAct (ξ • 1) (gradScalar3 (fun Z ↦ θ Z t) Y) +
        τ • matAct (κ • 1) (gradScalar3 (fun Z ↦ θdot Z t) Y)) =
      fun Y ↦ ξ • gradScalar3 (fun Z ↦ θ Z t) Y +
        (τ * κ) • gradScalar3 (fun Z ↦ θdot Z t) Y := by
    ext Y i; simp [matAct_smul_left, mul_assoc]
  have hdiv_eq : divVec3 (fun Y ↦ matAct (ξ • 1) (gradScalar3 (fun Z ↦ θ Z t) Y) +
        τ • matAct (κ • 1) (gradScalar3 (fun Z ↦ θdot Z t) Y)) X =
      ξ * laplacianScalar3 (fun Z ↦ θ Z t) X +
        τ * κ * laplacianScalar3 (fun Z ↦ θdot Z t) X := by
    rw [hfn, divVec3_linear_comb ξ (τ * κ) hg1 hg2, ← laplacianScalar3_def, ← laplacianScalar3_def]
  rw [hdiv_eq] at hpde
  have hmul := congrArg ((ρR * cv)⁻¹ * ·) hpde
  have hcancel : (ρR * cv)⁻¹ * (ρR * cv * (τ * deriv (fun s ↦ θdot X s) t + θdot X t)) =
      τ * deriv (fun s ↦ θdot X s) t + θdot X t := by
    rw [← mul_assoc, inv_mul_cancel₀ hρRcv, one_mul]
  rwa [hcancel] at hmul

/-- **Separation of variables for the Jeffreys temperature equation**: setting
$\theta(\mathbf{X}, t) = T(t) Y(\mathbf{X})$ with $-\nabla_{\mathrm{R}}^2 Y(\mathbf{X}) =
\Lambda Y(\mathbf{X})$ and $Y(\mathbf{X}) \neq 0$ reduces the isotropic Jeffreys PDE to the modal
second-order ODE $\tau \ddot{T}(t) + \dot{T}(t) = -\tilde{\Lambda}(\xi T(t) + \tau \kappa
\dot{T}(t))$ with $\tilde{\Lambda} = \Lambda / (\rho_{\mathrm{R}} c_v)$. -/
theorem jeffreys_separation_of_variables
    {T : ℝ → ℝ} {Y_sp : Vec3 → ℝ} {ξ κ ρR cv τ Λ : ℝ} {X : Vec3} {t : ℝ}
    (hY0 : Y_sp X ≠ 0)
    (hT : ContDiff ℝ 2 T)
    (hY : ContDiff ℝ 2 Y_sp)
    (heig : -laplacianScalar3 Y_sp X = Λ * Y_sp X) :
    let θ := fun Z s ↦ T s * Y_sp Z
    let θdot := fun Z s ↦ deriv (fun u ↦ θ Z u) s
    let Λ_tilde := Λ / (ρR * cv)
    (τ * deriv (fun s ↦ θdot X s) t + θdot X t =
      (ρR * cv)⁻¹ * (ξ * laplacianScalar3 (fun Z ↦ θ Z t) X +
        τ * κ * laplacianScalar3 (fun Z ↦ θdot Z t) X)) ↔
      τ * deriv (deriv T) t + deriv T t = -Λ_tilde * (ξ * T t + τ * κ * deriv T t) := by
  intro θ θdot Λ_tilde
  have hT1 : ∀ s, DifferentiableAt ℝ T s := fun s ↦
    ((hT.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable (by decide)).differentiableAt
  have hT2 : DifferentiableAt ℝ (deriv T) t :=
    (hT.contDiffAt.hasFDerivAt_fderiv_apply le_rfl (1 : ℝ)).differentiableAt
  have hY1 : ∀ Z, DifferentiableAt ℝ Y_sp Z := fun Z ↦
    ((hY.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable (by decide)).differentiableAt
  have hd1 : ∀ s, θdot X s = deriv T s * Y_sp X := fun s ↦
    ((hT1 s).hasDerivAt.mul_const (Y_sp X)).deriv
  have hd2 : deriv (fun s ↦ θdot X s) t = deriv (deriv T) t * Y_sp X := by
    rw [funext hd1]; exact (hT2.hasDerivAt.mul_const (Y_sp X)).deriv
  have hgrad_scale : ∀ c : ℝ,
      gradScalar3 (fun Z ↦ c * Y_sp Z) = fun Z ↦ c • gradScalar3 Y_sp Z := by
    intro c; ext Z j
    rw [gradScalar3_apply, partialScalar3_smul j c (hY1 Z), PiLp.smul_apply, smul_eq_mul,
      gradScalar3_apply]
  have hlap_t : laplacianScalar3 (fun Z ↦ θ Z t) X = T t * laplacianScalar3 Y_sp X := by
    rw [laplacianScalar3_def, hgrad_scale (T t)]
    exact divVec3_smul_gradScalar3 hY (T t) X
  have hlap_dt : laplacianScalar3 (fun Z ↦ θdot Z t) X = deriv T t * laplacianScalar3 Y_sp X := by
    have hfn : (fun Z ↦ θdot Z t) = fun Z ↦ deriv T t * Y_sp Z := by
      ext Z; exact ((hT1 t).hasDerivAt.mul_const (Y_sp Z)).deriv
    rw [laplacianScalar3_def, hfn, hgrad_scale (deriv T t)]
    exact divVec3_smul_gradScalar3 hY (deriv T t) X
  have hlapY : laplacianScalar3 Y_sp X = -(Λ * Y_sp X) := by linarith
  rw [hd2, hd1 t, hlap_t, hlap_dt, hlapY]
  have hlhs_eq : τ * (deriv (deriv T) t * Y_sp X) + deriv T t * Y_sp X =
      (τ * deriv (deriv T) t + deriv T t) * Y_sp X := by ring
  have hrhs_eq : (ρR * cv)⁻¹ *
      (ξ * (T t * -(Λ * Y_sp X)) + τ * κ * (deriv T t * -(Λ * Y_sp X))) =
      (-Λ_tilde * (ξ * T t + τ * κ * deriv T t)) * Y_sp X := by
    dsimp only [Λ_tilde]; ring
  rw [hlhs_eq, hrhs_eq]
  exact ⟨fun h ↦ mul_right_cancel₀ hY0 h, fun h ↦ by rw [h]⟩

/-- **Exponential mode quadratic dispersion relation**: for $w \in \mathbb{C}$, the modal function
$T(t) = e^{wt}$ satisfies the separated Jeffreys ODE $\tau \ddot{T} + \dot{T} =
-\tilde{\Lambda}(\xi T + \tau \kappa \dot{T})$ at time $t$ if and only if
$\tau w^2 + (1 + \tau \kappa \tilde{\Lambda}) w + \xi \tilde{\Lambda} = 0$. -/
theorem jeffreys_exp_mode_iff (τ ξ κ Λ_tilde t : ℝ) (w : ℂ) :
    let T : ℝ → ℂ := fun s ↦ Complex.exp (w * (s : ℂ))
    ((τ : ℂ) * deriv (deriv T) t + deriv T t =
      -((Λ_tilde : ℂ) * ((ξ : ℂ) * T t + ((τ * κ : ℝ) : ℂ) * deriv T t))) ↔
      (τ : ℂ) * w ^ 2 + ((1 + τ * κ * Λ_tilde : ℝ) : ℂ) * w + ((ξ * Λ_tilde : ℝ) : ℂ) = 0 := by
  intro T
  have hd1 : ∀ s : ℝ, deriv T s = w * T s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ ↦ w * (u : ℂ)) w s := by
      simpa using (hasDerivAt_id' s).ofReal_comp.const_mul w
    have h2 : HasDerivAt T (Complex.exp (w * (s : ℂ)) * w) s :=
      (Complex.hasDerivAt_exp (w * (s : ℂ))).comp s h1
    simpa [T, mul_comm] using h2.deriv
  have hd2 : deriv (deriv T) t = w ^ 2 * T t := by
    rw [funext hd1]
    have h1 : HasDerivAt (fun u : ℝ ↦ w * (u : ℂ)) w t := by
      simpa using (hasDerivAt_id' t).ofReal_comp.const_mul w
    have h2 : HasDerivAt (fun s : ℝ ↦ w * T s) (w * (Complex.exp (w * (t : ℂ)) * w)) t :=
      ((Complex.hasDerivAt_exp (w * (t : ℂ))).comp t h1).const_mul w
    rw [h2.deriv]; dsimp only [T]; ring
  rw [hd2, hd1 t]
  have hexp_ne : T t ≠ 0 := Complex.exp_ne_zero _
  have hfac : (τ : ℂ) * (w ^ 2 * T t) + w * T t +
      (Λ_tilde : ℂ) * ((ξ : ℂ) * T t + ((τ * κ : ℝ) : ℂ) * (w * T t)) =
      ((τ : ℂ) * w ^ 2 + ((1 + τ * κ * Λ_tilde : ℝ) : ℂ) * w + ((ξ * Λ_tilde : ℝ) : ℂ)) * T t := by
    push_cast; ring
  constructor
  · intro h
    have h0 : ((τ : ℂ) * w ^ 2 + ((1 + τ * κ * Λ_tilde : ℝ) : ℂ) * w +
        ((ξ * Λ_tilde : ℝ) : ℂ)) * T t = 0 := by
      rw [← hfac]; linear_combination h
    exact (mul_eq_zero.mp h0).resolve_right hexp_ne
  · intro h
    have h0 : ((τ : ℂ) * w ^ 2 + ((1 + τ * κ * Λ_tilde : ℝ) : ℂ) * w +
        ((ξ * Λ_tilde : ℝ) : ℂ)) * T t = 0 := by rw [h, zero_mul]
    rw [← hfac] at h0
    linear_combination h0

/-- **Hurwitz spectral stability over an unbounded Laplacian spectrum**: for $\tau > 0$,
$\rho_{\mathrm{R}} c_v > 0$, and an unbounded sequence of positive Laplacian eigenvalues
$\Lambda_n > 0$ ($\tilde{\Lambda}_n = \Lambda_n / (\rho_{\mathrm{R}} c_v)$), every exponential
mode root $w \in \mathbb{C}$ of $\tau w^2 + (1 + \tau \kappa \tilde{\Lambda}_n) w + \xi
\tilde{\Lambda}_n = 0$ has $\mathrm{Re}(w) < 0$ for all $n \in \mathbb{N}$ if and only if
$\xi > 0$ and $\kappa \ge 0$. Moreover, when $\kappa = 0$ and $\xi > 0$, for every sufficiently
large $n$ the characteristic equation admits a pair of non-real complex conjugate oscillatory roots
with negative real part $\mathrm{Re}(w) = -(2\tau)^{-1} < 0$. -/
theorem jeffreys_hurwitz_unbounded_spectrum_iff
    {τ ξ κ ρR cv : ℝ} {Λ : ℕ → ℝ}
    (hτ : 0 < τ) (hρcv : 0 < ρR * cv)
    (hΛ_pos : ∀ n : ℕ, 0 < Λ n)
    (hΛ_mono : Monotone Λ)
    (hΛ_unbdd : ∀ M : ℝ, ∃ n : ℕ, M < Λ n) :
    let Λ_tilde := fun n : ℕ ↦ Λ n / (ρR * cv)
    ((∀ n : ℕ, ∀ w : ℂ,
        (τ : ℂ) * w ^ 2 + ((1 + τ * κ * Λ_tilde n : ℝ) : ℂ) * w +
          ((ξ * Λ_tilde n : ℝ) : ℂ) = 0 → w.re < 0) ↔
      0 < ξ ∧ 0 ≤ κ) ∧
    (κ = 0 → 0 < ξ → ∃ N : ℕ, ∀ n ≥ N, ∃ w : ℂ,
      w.re = -(2 * τ)⁻¹ ∧ 0 < w.im ∧
      (τ : ℂ) * w ^ 2 + ((1 + τ * κ * Λ_tilde n : ℝ) : ℂ) * w +
        ((ξ * Λ_tilde n : ℝ) : ℂ) = 0 ∧
      (τ : ℂ) * (starRingEnd ℂ w) ^ 2 +
        ((1 + τ * κ * Λ_tilde n : ℝ) : ℂ) * (starRingEnd ℂ w) +
        ((ξ * Λ_tilde n : ℝ) : ℂ) = 0) := by
  intro Λ_tilde
  have hτ0 : τ ≠ 0 := ne_of_gt hτ
  have hΛt_pos : ∀ n : ℕ, 0 < Λ_tilde n := fun n ↦ div_pos (hΛ_pos n) hρcv
  have hquad_equiv : ∀ n : ℕ,
      (∀ w : ℂ, (τ : ℂ) * w ^ 2 + ((1 + τ * κ * Λ_tilde n : ℝ) : ℂ) * w +
        ((ξ * Λ_tilde n : ℝ) : ℂ) = 0 → w.re < 0) ↔
      0 < (1 + τ * κ * Λ_tilde n) / τ ∧ 0 < (ξ * Λ_tilde n) / τ := by
    intro n
    rw [← ODE.forall_re_neg_of_quadratic_iff]
    refine forall_congr' fun w ↦ ?_
    have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ0
    constructor
    · intro h h0
      apply h
      have hm := congrArg ((τ : ℂ) * ·) h0
      push_cast at hm ⊢; field_simp [hτc] at hm ⊢; linear_combination hm
    · intro h h0
      apply h
      have hm := congrArg ((τ : ℂ)⁻¹ * ·) h0
      push_cast at hm ⊢; field_simp [hτc] at hm ⊢; linear_combination hm
  refine ⟨?_, fun hκ0 hξ_pos ↦ ?_⟩
  · constructor
    · intro hall
      have h0 := (hquad_equiv 0).mp (hall 0)
      have hξ_pos : 0 < ξ := pos_of_mul_pos_left ((div_pos_iff_of_pos_right hτ).mp h0.2)
        (le_of_lt (hΛt_pos 0))
      have hκ_nn : 0 ≤ κ := by
        by_contra hκ_neg; push Not at hκ_neg
        have hneg_pos : 0 < -κ := neg_pos.mpr hκ_neg
        obtain ⟨n, hn⟩ := hΛ_unbdd (ρR * cv / (τ * (-κ)))
        have hlt : 1 < τ * (-κ) * Λ_tilde n := by
          dsimp only [Λ_tilde]
          have h1 : ρR * cv < Λ n * (τ * (-κ)) := (div_lt_iff₀ (mul_pos hτ hneg_pos)).mp hn
          have h2 : 1 < Λ n * (τ * (-κ)) / (ρR * cv) := (one_lt_div hρcv).mpr h1
          linarith [show Λ n * (τ * (-κ)) / (ρR * cv) = τ * (-κ) * (Λ n / (ρR * cv)) by ring]
        have hpos1 := (div_pos_iff_of_pos_right hτ).mp ((hquad_equiv n).mp (hall n)).1
        linarith
      exact ⟨hξ_pos, hκ_nn⟩
    · rintro ⟨hξ_pos, hκ_nn⟩ n
      rw [hquad_equiv n]
      refine ⟨div_pos ?_ hτ, div_pos (mul_pos hξ_pos (hΛt_pos n)) hτ⟩
      have hnn : 0 ≤ τ * κ * Λ_tilde n :=
        mul_nonneg (mul_nonneg (le_of_lt hτ) hκ_nn) (le_of_lt (hΛt_pos n))
      linarith
  · obtain ⟨N, hN⟩ := hΛ_unbdd (ρR * cv / (4 * τ * ξ))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hΛn_gt : ρR * cv / (4 * τ * ξ) < Λ n := lt_of_lt_of_le hN (hΛ_mono hn)
    have h4τξ : (0 : ℝ) < 4 * τ * ξ := by positivity
    have hdisc_pos : 0 < 4 * τ * ξ * Λ_tilde n - 1 := by
      dsimp only [Λ_tilde]
      have h1 : ρR * cv < Λ n * (4 * τ * ξ) := (div_lt_iff₀ h4τξ).mp hΛn_gt
      have h2 : 1 < Λ n * (4 * τ * ξ) / (ρR * cv) := (one_lt_div hρcv).mpr h1
      linarith [show Λ n * (4 * τ * ξ) / (ρR * cv) = 4 * τ * ξ * (Λ n / (ρR * cv)) by ring]
    let freq : ℝ := Real.sqrt (4 * τ * ξ * Λ_tilde n - 1) / (2 * τ)
    let w : ℂ := ((-(2 * τ)⁻¹ : ℝ) : ℂ) + (freq : ℂ) * Complex.I
    have hfreq_sq : freq ^ 2 = (4 * τ * ξ * Λ_tilde n - 1) / (4 * τ ^ 2) := by
      dsimp only [freq]; rw [div_pow, Real.sq_sqrt (le_of_lt hdisc_pos)]; ring
    have hw_root : (τ : ℂ) * w ^ 2 + ((1 + τ * κ * Λ_tilde n : ℝ) : ℂ) * w +
        ((ξ * Λ_tilde n : ℝ) : ℂ) = 0 := by
      rw [hκ0]; apply Complex.ext
      · simp only [w, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq,
          Complex.zero_re, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
        have hre : τ * (-(2 * τ)⁻¹ * -(2 * τ)⁻¹ - freq * freq) +
            1 * -(2 * τ)⁻¹ + ξ * Λ_tilde n =
            τ * ((2 * τ)⁻¹ ^ 2 - freq ^ 2) - (2 * τ)⁻¹ + ξ * Λ_tilde n := by ring
        rw [hre, hfreq_sq]; field_simp [hτ0]; ring
      · simp only [w, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq,
          Complex.zero_im, mul_zero, mul_one, zero_mul, add_zero, zero_add, sub_zero]
        have him : τ * (-(2 * τ)⁻¹ * freq + freq * -(2 * τ)⁻¹) +
            1 * freq = freq * (1 - 2 * τ * (2 * τ)⁻¹) := by ring
        rw [him]; field_simp [hτ0]; ring
    have hw_conj_root : (τ : ℂ) * (starRingEnd ℂ w) ^ 2 +
        ((1 + τ * κ * Λ_tilde n : ℝ) : ℂ) * (starRingEnd ℂ w) +
        ((ξ * Λ_tilde n : ℝ) : ℂ) = 0 := by
      have hconj := congrArg (starRingEnd ℂ) hw_root
      simpa [map_add, map_mul, map_pow, Complex.conj_ofReal] using hconj
    refine ⟨w, ?_, ?_, hw_root, hw_conj_root⟩
    · simp [w]
    · dsimp only [w, freq]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact div_pos (Real.sqrt_pos.mpr hdisc_pos) (mul_pos (by norm_num : (0 : ℝ) < 2) hτ)

end Papers.arxiv_2312_09892
