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

public import Papers.arxiv_2312_09892.BalanceLaws

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Burgers-Type Rate Heat Conductors and Thermodynamic Consistency

Formalization of Section 5.4 (`main.tex:1184-1363`) of Claudio Giorgi and Federico Zullo's
*Nonlinear and nonlocal models of heat conduction in continuum thermodynamics*
(`arXiv:2312.09892v1`), verified under standard Lean axioms:

* Anisotropic and isotropic Burgers heat-conduction rate laws (`\eqref{JCL}`,
  `\eqref{eq:BSE_iso}`), derivation from a two-substance Maxwell--Cattaneo--Vernotte mixture
  (`\eqref{Burg_parameters}`), and Jeffreys, MCV, and Fourier degeneracies;
* Coleman--Noll thermodynamic reduction (`\eqref{eq:resBur0}`, `\eqref{eq:redBur}`), quadratic
  free-energy compatibility relations (`\eqref{eq:eq}`), $3 \times 3$ dissipation matrix
  (`\eqref{ineq}`), and Proposition 5.4 (`\label{Burcon}`) characterizing positive-semidefinite
  solvability across all three parameter regimes (including $\nu \tau^2 = \lambda \mu$).

## Main declarations

* `Papers.arxiv_2312_09892.IsAnisotropicBurgersConductor`,
  `Papers.arxiv_2312_09892.IsIsotropicBurgersConductor`,
  `Papers.arxiv_2312_09892.isotropic_iff_anisotropic_burgers`,
  `Papers.arxiv_2312_09892.gradScalar3_deriv_comm_at`,
  `Papers.arxiv_2312_09892.burgers_from_two_mcv_mixture`,
  `Papers.arxiv_2312_09892.burgers_degeneracies`.
* `Papers.arxiv_2312_09892.burgers_coleman_noll_reduction`,
  `Papers.arxiv_2312_09892.burgersQuadraticPsi`,
  `Papers.arxiv_2312_09892.burgersQuadraticPsi_gradients`,
  `Papers.arxiv_2312_09892.burgers_quadratic_parameter_relations`,
  `Papers.arxiv_2312_09892.burgersDissipationMatrix`,
  `Papers.arxiv_2312_09892.burgers_quadratic_dissipation_form`,
  `Papers.arxiv_2312_09892.burgersDissipationMatrix_minor_d1`,
  `Papers.arxiv_2312_09892.burgersDissipationMatrix_posSemidef_iff`,
  `Papers.arxiv_2312_09892.burgers_quadratic_consistency_iff`.

## Source correspondence

* `main.tex` (`arXiv:2312.09892v1`):
  * Section 5.4 (`main.tex:1184-1363`): `\eqref{JCL}`, `\eqref{Burg_parameters}`,
    `\eqref{eq:BSE_iso}`, `\eqref{eq:resBur0}`, `\eqref{eq:redBur}`, `\eqref{eq:eq}`,
    `\eqref{ineq}`, Proposition 5.4 (`\label{Burcon}`).
-/

public section

namespace Papers.arxiv_2312_09892

open MeasureTheory
open scoped ContDiff InnerProductSpace Matrix

/-! ### Coordinate Time-Derivative Helpers on `Vec3` -/

private lemma hasDerivAt_vec3_of_coords {u : ℝ → Vec3} {u' : Vec3} {t : ℝ}
    (hu : ∀ i : Fin 3, HasDerivAt (fun s ↦ u s i) (u' i) t) : HasDerivAt u u' t := by
  have hfn : u = fun s ↦ ∑ i : Fin 3, u s i • EuclideanSpace.single i (1 : ℝ) := by
    ext s j; simp [Pi.single_apply]
  have hu' : u' = ∑ i : Fin 3, u' i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  rw [hfn, hu']
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
    (A := fun i s ↦ u s i • EuclideanSpace.single i (1 : ℝ))
    fun i _ ↦ (hu i).smul_const (EuclideanSpace.single i (1 : ℝ))
  convert hsum using 1; ext s j; simp

private lemma differentiableAt_vec3_iff {u : ℝ → Vec3} {t : ℝ} :
    DifferentiableAt ℝ u t ↔ ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ u s i) t :=
  ⟨fun hu i ↦ ((hasFDerivAt_coord3 i (u t)).comp_hasDerivAt t hu.hasDerivAt).differentiableAt,
   fun h ↦ (hasDerivAt_vec3_of_coords (u' := WithLp.toLp 2 fun i ↦ deriv (fun s ↦ u s i) t)
     fun i ↦ (h i).hasDerivAt).differentiableAt⟩

private lemma deriv_vec3_apply {u : ℝ → Vec3} {t : ℝ} (hu : DifferentiableAt ℝ u t) (i : Fin 3) :
    deriv u t i = deriv (fun s ↦ u s i) t :=
  (((hasFDerivAt_coord3 i (u t)).comp_hasDerivAt t hu.hasDerivAt).deriv).symm

/-! ### Section 5.4: Burgers-Type Rate Equations and Two-MCV Mixture Derivation -/

/-- Anisotropic Burgers-type rate constitutive relation (`\eqref{JCL}`)
$\lambda \ddot{\mathbf{q}}_{\mathrm{R}} + \tau \dot{\mathbf{q}}_{\mathrm{R}} +
\mathbf{q}_{\mathrm{R}} = -\boldsymbol{\mu} \nabla_{\mathrm{R}} \theta -
\tau \boldsymbol{\nu} \nabla_{\mathrm{R}} \dot{\theta}$. -/
def IsAnisotropicBurgersConductor (lam τ : ℝ) (μ ν : Mat3)
    (qR qR_dot qR_ddot gradθ gradθ_dot : Vec3) : Prop :=
  lam • qR_ddot + τ • qR_dot + qR = -matAct μ gradθ - τ • matAct ν gradθ_dot

lemma isAnisotropicBurgersConductor_def (lam τ : ℝ) (μ ν : Mat3)
    (qR qR_dot qR_ddot gradθ gradθ_dot : Vec3) :
    IsAnisotropicBurgersConductor lam τ μ ν qR qR_dot qR_ddot gradθ gradθ_dot =
      (lam • qR_ddot + τ • qR_dot + qR = -matAct μ gradθ - τ • matAct ν gradθ_dot) := by rfl

@[simp, grind =]
lemma isAnisotropicBurgersConductor_iff {lam τ : ℝ} {μ ν : Mat3}
    {qR qR_dot qR_ddot gradθ gradθ_dot : Vec3} :
    IsAnisotropicBurgersConductor lam τ μ ν qR qR_dot qR_ddot gradθ gradθ_dot ↔
      lam • qR_ddot + τ • qR_dot + qR = -matAct μ gradθ - τ • matAct ν gradθ_dot := by rfl

/-- Isotropic Burgers-type rate constitutive relation (`\eqref{eq:BSE_iso}`)
$\lambda \ddot{\mathbf{q}}_{\mathrm{R}} + \tau \dot{\mathbf{q}}_{\mathrm{R}} +
\mathbf{q}_{\mathrm{R}} = -\mu \nabla_{\mathrm{R}} \theta -
\tau \nu \nabla_{\mathrm{R}} \dot{\theta}$. -/
def IsIsotropicBurgersConductor (lam τ μ ν : ℝ)
    (qR qR_dot qR_ddot gradθ gradθ_dot : Vec3) : Prop :=
  lam • qR_ddot + τ • qR_dot + qR = -μ • gradθ - (τ * ν) • gradθ_dot

lemma isIsotropicBurgersConductor_def (lam τ μ ν : ℝ)
    (qR qR_dot qR_ddot gradθ gradθ_dot : Vec3) :
    IsIsotropicBurgersConductor lam τ μ ν qR qR_dot qR_ddot gradθ gradθ_dot =
      (lam • qR_ddot + τ • qR_dot + qR = -μ • gradθ - (τ * ν) • gradθ_dot) := by rfl

@[simp, grind =]
lemma isIsotropicBurgersConductor_iff {lam τ μ ν : ℝ}
    {qR qR_dot qR_ddot gradθ gradθ_dot : Vec3} :
    IsIsotropicBurgersConductor lam τ μ ν qR qR_dot qR_ddot gradθ gradθ_dot ↔
      lam • qR_ddot + τ • qR_dot + qR = -μ • gradθ - (τ * ν) • gradθ_dot := by rfl

/-- Setting $\boldsymbol{\mu} = \mu \mathbf{1}$ and $\boldsymbol{\nu} = \nu \mathbf{1}$ reduces the
anisotropic Burgers law to the isotropic Burgers law (`\eqref{eq:BSE_iso}`). -/
theorem isotropic_iff_anisotropic_burgers (lam τ μ ν : ℝ)
    (qR qR_dot qR_ddot gradθ gradθ_dot : Vec3) :
    IsAnisotropicBurgersConductor lam τ (μ • (1 : Mat3)) (ν • (1 : Mat3))
        qR qR_dot qR_ddot gradθ gradθ_dot ↔
      IsIsotropicBurgersConductor lam τ μ ν qR qR_dot qR_ddot gradθ gradθ_dot := by
  simp [matAct_smul_left, smul_smul]

private lemma differentiableAt_gradScalar3_time {θ : Vec3 → ℝ → ℝ} {X : Vec3} {t : ℝ}
    (hθ : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ θ p.1 p.2) (X, t)) :
    DifferentiableAt ℝ (fun s ↦ gradScalar3 (fun Y ↦ θ Y s) X) t := by
  rw [differentiableAt_vec3_iff]
  intro K
  let G : Vec3 × ℝ → ℝ := fun p ↦ θ p.1 p.2
  let eK : Vec3 × ℝ := (EuclideanSpace.single K 1, 0)
  have hopen : ∀ᶠ p in nhds (X, t), DifferentiableAt ℝ G p :=
    (hθ.eventually (by simp)).mp
      (Filter.Eventually.of_forall fun p hp ↦ hp.differentiableAt (by simp))
  have ht : ∀ᶠ s in nhds t, DifferentiableAt ℝ G (X, s) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hopen
  have hev : (fun s ↦ gradScalar3 (fun Y ↦ θ Y s) X K) =ᶠ[nhds t]
      fun s ↦ fderiv ℝ G (X, s) eK := by
    filter_upwards [ht] with s hs
    have h1 : HasFDerivAt (G ∘ fun Y : Vec3 ↦ (Y, s))
        ((fderiv ℝ G (X, s)).comp (ContinuousLinearMap.inl ℝ Vec3 ℝ)) X :=
      HasFDerivAt.comp X hs.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) X s)
    rw [gradScalar3_apply, partialScalar3_def]
    change fderiv ℝ (G ∘ fun Y : Vec3 ↦ (Y, s)) X (EuclideanSpace.single K 1) = _
    rw [h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  have hd : HasDerivAt (fun s ↦ fderiv ℝ G (X, s) eK)
      (fderiv ℝ (fderiv ℝ G) (X, t) (0, 1) eK) t :=
    (hθ.hasFDerivAt_fderiv_apply le_rfl eK).comp_hasDerivAt t
      ((hasDerivAt_const t X).prodMk (hasDerivAt_id t))
  exact (hd.congr_of_eventuallyEq hev).differentiableAt

/-- Commutation of reference gradient and time derivative
$\nabla_{\mathrm{R}} \dot{\theta} = (\nabla_{\mathrm{R}} \theta)^{\cdot}$ for a $C^2$ scalar
temperature field (`main.tex:1434`). -/
theorem gradScalar3_deriv_comm_at {θ : Vec3 → ℝ → ℝ} {X : Vec3} {t : ℝ}
    (hθ : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ θ p.1 p.2) (X, t)) :
    gradScalar3 (fun Y ↦ deriv (fun s ↦ θ Y s) t) X =
      deriv (fun s ↦ gradScalar3 (fun Y ↦ θ Y s) X) t := by
  have hg := differentiableAt_gradScalar3_time hθ
  ext K
  rw [gradScalar3_apply, partialScalar3_deriv_comm hθ K, deriv_vec3_apply hg K]
  simp [gradScalar3_apply]

private lemma deriv_neg_matAct_const (M : Mat3) {u : ℝ → Vec3} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) :
    deriv (fun s ↦ -matAct M (u s)) t = -matAct M (deriv u t) := by
  have hdiff_coord : ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ -matAct M (u s) i) t := fun i ↦ by
    have hfn : (fun s ↦ -matAct M (u s) i) = fun s ↦ -(∑ j : Fin 3, M i j * u s j) := by
      ext s; simp
    rw [hfn]
    exact (DifferentiableAt.fun_sum fun j _ ↦
      (differentiableAt_vec3_iff.mp hu j).const_mul (M i j)).neg
  ext i
  rw [deriv_vec3_apply (differentiableAt_vec3_iff.mpr hdiff_coord) i]
  have hfn : (fun s ↦ (-matAct M (u s)) i) = fun s ↦ -(∑ j : Fin 3, M i j * u s j) := by
    ext s; simp
  have hd_sum : HasDerivAt (fun s ↦ -(∑ j : Fin 3, M i j * u s j))
      (-(∑ j : Fin 3, M i j * deriv (fun s ↦ u s j) t)) t := by
    have hs := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
      (A := fun j s ↦ M i j * u s j)
      fun j _ ↦ ((differentiableAt_vec3_iff.mp hu j).hasDerivAt).const_mul (M i j)
    convert hs.neg using 1; ext s; simp
  rw [hfn, hd_sum.deriv, PiLp.neg_apply, matAct_apply]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [deriv_vec3_apply hu j]

/-- **Two-substance Maxwell--Cattaneo--Vernotte mixture derivation of the Burgers law**
(`\eqref{Burg_parameters}`): if $\mathbf{q}_{\mathrm{R}} = \mathbf{q}_{\mathrm{R}}^{(1)} +
\mathbf{q}_{\mathrm{R}}^{(2)}$ where each component obeys
$\tau_k \dot{\mathbf{q}}_{\mathrm{R}}^{(k)} + \mathbf{q}_{\mathrm{R}}^{(k)} =
-\boldsymbol{\kappa}^{(k)} \nabla_{\mathrm{R}} \theta$ ($k = 1, 2$), then
$\mathbf{q}_{\mathrm{R}}$ satisfies the Burgers rate equation with $\tau = \tau_1 + \tau_2$,
$\lambda = \tau_1 \tau_2$, $\boldsymbol{\mu} = \boldsymbol{\kappa}^{(1)} +
\boldsymbol{\kappa}^{(2)}$, and $\tau \boldsymbol{\nu} = \tau_1 \boldsymbol{\kappa}^{(2)} +
\tau_2 \boldsymbol{\kappa}^{(1)}$. -/
theorem burgers_from_two_mcv_mixture
    {q1 q2 : Vec3 → ℝ → Vec3} {θ : Vec3 → ℝ → ℝ}
    {τ1 τ2 : ℝ} {κ1 κ2 ν : Mat3} {X : Vec3} {t : ℝ}
    (hq1 : ContDiffAt ℝ 2 (fun s ↦ q1 X s) t)
    (hq2 : ContDiffAt ℝ 2 (fun s ↦ q2 X s) t)
    (hθ : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ θ p.1 p.2) (X, t))
    (hmcv1 : ∀ᶠ s in nhds t,
      τ1 • deriv (fun u ↦ q1 X u) s + q1 X s =
        -matAct κ1 (gradScalar3 (fun Y ↦ θ Y s) X))
    (hmcv2 : ∀ᶠ s in nhds t,
      τ2 • deriv (fun u ↦ q2 X u) s + q2 X s =
        -matAct κ2 (gradScalar3 (fun Y ↦ θ Y s) X))
    (hν : (τ1 + τ2) • ν = τ1 • κ2 + τ2 • κ1) :
    let qR := fun s ↦ q1 X s + q2 X s;
    IsAnisotropicBurgersConductor (τ1 * τ2) (τ1 + τ2) (κ1 + κ2) ν
      (qR t) (deriv qR t) (deriv (deriv qR) t)
      (gradScalar3 (fun Y ↦ θ Y t) X)
      (gradScalar3 (fun Y ↦ deriv (fun s ↦ θ Y s) t) X) := by
  intro qR
  have hq1_1 : DifferentiableAt ℝ (fun s ↦ q1 X s) t := hq1.differentiableAt (by simp)
  have hq2_1 : DifferentiableAt ℝ (fun s ↦ q2 X s) t := hq2.differentiableAt (by simp)
  have hq1_2 : DifferentiableAt ℝ (deriv (fun s ↦ q1 X s)) t :=
    (hq1.hasFDerivAt_fderiv_apply le_rfl (1 : ℝ)).differentiableAt
  have hq2_2 : DifferentiableAt ℝ (deriv (fun s ↦ q2 X s)) t :=
    (hq2.hasFDerivAt_fderiv_apply le_rfl (1 : ℝ)).differentiableAt
  have hg_diff := differentiableAt_gradScalar3_time hθ
  have hd1 : τ1 • deriv (deriv (fun u ↦ q1 X u)) t + deriv (fun u ↦ q1 X u) t =
      -matAct κ1 (deriv (fun s ↦ gradScalar3 (fun Y ↦ θ Y s) X) t) := by
    have hlhs : deriv (fun u ↦ τ1 • deriv (fun s ↦ q1 X s) u + q1 X u) t =
        τ1 • deriv (deriv (fun u ↦ q1 X u)) t + deriv (fun u ↦ q1 X u) t := by
      convert ((hq1_2.hasDerivAt.const_smul τ1).add hq1_1.hasDerivAt).deriv using 2
    rw [← hlhs, Filter.EventuallyEq.deriv_eq hmcv1, deriv_neg_matAct_const κ1 hg_diff]
  have hd2 : τ2 • deriv (deriv (fun u ↦ q2 X u)) t + deriv (fun u ↦ q2 X u) t =
      -matAct κ2 (deriv (fun s ↦ gradScalar3 (fun Y ↦ θ Y s) X) t) := by
    have hlhs : deriv (fun u ↦ τ2 • deriv (fun s ↦ q2 X s) u + q2 X u) t =
        τ2 • deriv (deriv (fun u ↦ q2 X u)) t + deriv (fun u ↦ q2 X u) t := by
      convert ((hq2_2.hasDerivAt.const_smul τ2).add hq2_1.hasDerivAt).deriv using 2
    rw [← hlhs, Filter.EventuallyEq.deriv_eq hmcv2, deriv_neg_matAct_const κ2 hg_diff]
  have hqR_deriv : deriv qR t = deriv (fun u ↦ q1 X u) t + deriv (fun u ↦ q2 X u) t :=
    (hq1_1.hasDerivAt.add hq2_1.hasDerivAt).deriv
  have hqR_deriv2 : deriv (deriv qR) t =
      deriv (deriv (fun u ↦ q1 X u)) t + deriv (deriv (fun u ↦ q2 X u)) t := by
    have ho1 : ∀ᶠ s in nhds t, DifferentiableAt ℝ (fun u ↦ q1 X u) s :=
      (hq1.eventually (by simp)).mp
        (Filter.Eventually.of_forall fun s hs ↦ hs.differentiableAt (by simp))
    have ho2 : ∀ᶠ s in nhds t, DifferentiableAt ℝ (fun u ↦ q2 X u) s :=
      (hq2.eventually (by simp)).mp
        (Filter.Eventually.of_forall fun s hs ↦ hs.differentiableAt (by simp))
    have hev : deriv qR =ᶠ[nhds t]
        fun s ↦ deriv (fun u ↦ q1 X u) s + deriv (fun u ↦ q2 X u) s := by
      filter_upwards [ho1, ho2] with s hs1 hs2
      exact (hs1.hasDerivAt.add hs2.hasDerivAt).deriv
    rw [hev.deriv_eq]; exact (hq1_2.hasDerivAt.add hq2_2.hasDerivAt).deriv
  rw [isAnisotropicBurgersConductor_iff, gradScalar3_deriv_comm_at hθ, hqR_deriv, hqR_deriv2]
  have hν_act : (τ1 + τ2) • matAct ν (deriv (fun s ↦ gradScalar3 (fun Y ↦ θ Y s) X) t) =
      τ1 • matAct κ2 (deriv (fun s ↦ gradScalar3 (fun Y ↦ θ Y s) X) t) +
        τ2 • matAct κ1 (deriv (fun s ↦ gradScalar3 (fun Y ↦ θ Y s) X) t) := by
    rw [← matAct_smul_left, hν, matAct_add_left, matAct_smul_left, matAct_smul_left]
  ext i
  have hi1 := congrArg (fun v : Vec3 ↦ v i) hmcv1.self_of_nhds
  have hi2 := congrArg (fun v : Vec3 ↦ v i) hmcv2.self_of_nhds
  have hid1 := congrArg (fun v : Vec3 ↦ v i) (congrArg (τ2 • ·) hd1)
  have hid2 := congrArg (fun v : Vec3 ↦ v i) (congrArg (τ1 • ·) hd2)
  have hiν := congrArg (fun v : Vec3 ↦ v i) hν_act
  simp only [qR, PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    matAct_add_left] at hi1 hi2 hid1 hid2 hiν ⊢
  linarith

/-- **Special-case degeneracies of the Burgers model** (`main.tex:1215-1216`): setting $\lambda = 0$
recovers the Jeffreys law, setting $\lambda = 0$ and $\boldsymbol{\nu} = \mathbf{0}$ recovers the
Maxwell--Cattaneo law, and additionally setting $\tau = 0$ recovers the Fourier law. -/
theorem burgers_degeneracies (τ : ℝ) (μ ν : Mat3) (qR qR_dot qR_ddot gradθ gradθ_dot : Vec3) :
    (IsAnisotropicBurgersConductor 0 τ μ ν qR qR_dot qR_ddot gradθ gradθ_dot ↔
      τ • qR_dot + qR = -matAct μ gradθ - τ • matAct ν gradθ_dot) ∧
    (IsAnisotropicBurgersConductor 0 τ μ 0 qR qR_dot qR_ddot gradθ gradθ_dot ↔
      τ • qR_dot + qR = -matAct μ gradθ) ∧
    (IsAnisotropicBurgersConductor 0 0 μ 0 qR qR_dot qR_ddot gradθ gradθ_dot ↔
      qR = -matAct μ gradθ) := by
  simp

/-! ### Coleman--Noll Reduction and Quadratic Free-Energy Characterization -/

/-- **Coleman--Noll reduction for the isotropic Burgers model** (`\eqref{eq:resBur0}`,
`\eqref{eq:redBur}`): when $\lambda \neq 0$ and $\rho_{\mathrm{R}} > 0$, substituting
$\ddot{\mathbf{q}}_{\mathrm{R}}$ from the isotropic Burgers equation into the reduced dissipation
inequality holds for all $\nabla_{\mathrm{R}} \dot{\theta} \in \mathbb{R}^3$ if and only if
$\partial_{\nabla_{\mathrm{R}} \theta} \psi = (\tau \nu / \lambda)
\partial_{\dot{\mathbf{q}}_{\mathrm{R}}} \psi$ and the residual inequality in
$(\mathbf{q}_{\mathrm{R}}, \dot{\mathbf{q}}_{\mathrm{R}}, \nabla_{\mathrm{R}} \theta)$ holds. -/
theorem burgers_coleman_noll_reduction
    {lam τ μ ν ρR θ : ℝ} (hlam : lam ≠ 0) (hρR : 0 < ρR)
    (ψ : ℝ → Vec3 → Vec3 → Vec3 → ℝ) (qR qR_dot gradθ : Vec3) :
    let dq := gradScalar3 (fun q ↦ ψ θ q qR_dot gradθ) qR;
    let dqd := gradScalar3 (fun qd ↦ ψ θ qR qd gradθ) qR_dot;
    let dg := gradScalar3 (fun gr ↦ ψ θ qR qR_dot gr) gradθ;
    (∀ qR_ddot gradθ_dot : Vec3,
      IsIsotropicBurgersConductor lam τ μ ν qR qR_dot qR_ddot gradθ gradθ_dot →
        ρR * ⟪dq, qR_dot⟫_ℝ + ρR * ⟪dqd, qR_ddot⟫_ℝ + ρR * ⟪dg, gradθ_dot⟫_ℝ +
          θ⁻¹ * ⟪qR, gradθ⟫_ℝ ≤ 0) ↔
      dg = (τ * ν / lam) • dqd ∧
        ρR * ⟪dq - (τ / lam) • dqd, qR_dot⟫_ℝ - ρR * (1 / lam) * ⟪dqd, qR⟫_ℝ +
          ⟪θ⁻¹ • qR - (μ / lam * ρR) • dqd, gradθ⟫_ℝ ≤ 0 := by
  intro dq dqd dg
  let R : ℝ := ρR * ⟪dq - (τ / lam) • dqd, qR_dot⟫_ℝ - ρR * (1 / lam) * ⟪dqd, qR⟫_ℝ +
    ⟪θ⁻¹ • qR - (μ / lam * ρR) • dqd, gradθ⟫_ℝ
  let V : Vec3 := dg - (τ * ν / lam) • dqd
  have hsub : ∀ qR_ddot gradθ_dot : Vec3,
      IsIsotropicBurgersConductor lam τ μ ν qR qR_dot qR_ddot gradθ gradθ_dot →
        ρR * ⟪dq, qR_dot⟫_ℝ + ρR * ⟪dqd, qR_ddot⟫_ℝ + ρR * ⟪dg, gradθ_dot⟫_ℝ +
          θ⁻¹ * ⟪qR, gradθ⟫_ℝ = R + ρR * ⟪V, gradθ_dot⟫_ℝ := by
    intro qR_ddot gradθ_dot hburg
    rw [isIsotropicBurgersConductor_iff] at hburg
    have hqddot : qR_ddot =
        -(τ / lam) • qR_dot - (1 / lam) • qR - (μ / lam) • gradθ -
          (τ * ν / lam) • gradθ_dot := by
      ext i
      have hi := congrArg (fun w : Vec3 ↦ w i) hburg
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      field_simp [hlam] at hi ⊢; linarith
    rw [hqddot]; dsimp only [R, V]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]; ring
  constructor
  · intro hall
    have hlin : ∀ w : Vec3, R + ρR * ⟪V, w⟫_ℝ ≤ 0 := by
      intro w
      let qdd : Vec3 :=
        -(τ / lam) • qR_dot - (1 / lam) • qR - (μ / lam) • gradθ - (τ * ν / lam) • w
      have hburg : IsIsotropicBurgersConductor lam τ μ ν qR qR_dot qdd gradθ w := by
        rw [isIsotropicBurgersConductor_iff]; ext i
        simp only [qdd, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hlam]; ring
      rw [← hsub qdd w hburg]; exact hall qdd w hburg
    have hV : V = 0 := by
      by_contra hV0
      have hnorm_pos : 0 < ‖V‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hV0)
      let c : ℝ := (|R| + 1) / (ρR * ‖V‖ ^ 2)
      have hw := hlin (c • V)
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hw
      have hcalc : ρR * (c * ‖V‖ ^ 2) = |R| + 1 := by
        dsimp only [c]; field_simp [ne_of_gt hρR, ne_of_gt hnorm_pos]
      rw [hcalc] at hw; linarith [neg_abs_le R]
    refine ⟨sub_eq_zero.mp hV, ?_⟩
    have h0 := hlin 0; rw [inner_zero_right, mul_zero, add_zero] at h0; exact h0
  · rintro ⟨hdg, hR⟩ qR_ddot gradθ_dot hburg
    rw [hsub qR_ddot gradθ_dot hburg]
    have hV : V = 0 := sub_eq_zero.mpr hdg
    rw [hV, inner_zero_left, mul_zero, add_zero]
    exact hR

/-- Quadratic free-energy ansatz (`main.tex:1237`)
$\rho_{\mathrm{R}} \psi = \rho_{\mathrm{R}} \psi_0 + \tfrac{1}{2} \alpha_1
\|\mathbf{q}_{\mathrm{R}}\|^2 + \tfrac{1}{2} \alpha_2 \|\dot{\mathbf{q}}_{\mathrm{R}}\|^2 +
\tfrac{1}{2} \alpha_3 \|\nabla_{\mathrm{R}} \theta\|^2 +
\gamma_1 \langle \dot{\mathbf{q}}_{\mathrm{R}}, \mathbf{q}_{\mathrm{R}} \rangle +
\gamma_2 \langle \mathbf{q}_{\mathrm{R}}, \nabla_{\mathrm{R}} \theta \rangle +
\gamma_3 \langle \dot{\mathbf{q}}_{\mathrm{R}}, \nabla_{\mathrm{R}} \theta \rangle$. -/
noncomputable def burgersQuadraticPsi (ρR ψ0 α1 α2 α3 γ1 γ2 γ3 : ℝ)
    (qR qR_dot gradθ : Vec3) : ℝ :=
  ψ0 + ρR⁻¹ * (α1 / 2 * ‖qR‖ ^ 2 + α2 / 2 * ‖qR_dot‖ ^ 2 + α3 / 2 * ‖gradθ‖ ^ 2 +
    γ1 * ⟪qR_dot, qR⟫_ℝ + γ2 * ⟪qR, gradθ⟫_ℝ + γ3 * ⟪qR_dot, gradθ⟫_ℝ)

lemma burgersQuadraticPsi_def (ρR ψ0 α1 α2 α3 γ1 γ2 γ3 : ℝ) (qR qR_dot gradθ : Vec3) :
    burgersQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qR_dot gradθ =
      ψ0 + ρR⁻¹ * (α1 / 2 * ‖qR‖ ^ 2 + α2 / 2 * ‖qR_dot‖ ^ 2 + α3 / 2 * ‖gradθ‖ ^ 2 +
        γ1 * ⟪qR_dot, qR⟫_ℝ + γ2 * ⟪qR, gradθ⟫_ℝ + γ3 * ⟪qR_dot, gradθ⟫_ℝ) := by rfl

private lemma gradScalar3_quad_slot (c0 c1 a b1 b2 : ℝ) (v1 v2 x : Vec3) :
    gradScalar3 (fun y : Vec3 ↦ c0 + c1 * (a / 2 * ‖y‖ ^ 2 + b1 * ⟪y, v1⟫_ℝ + b2 * ⟪y, v2⟫_ℝ)) x =
      c1 • (a • x + b1 • v1 + b2 • v2) := by
  have hfn : (fun y : Vec3 ↦ c0 + c1 * (a / 2 * ‖y‖ ^ 2 + b1 * ⟪y, v1⟫_ℝ + b2 * ⟪y, v2⟫_ℝ)) =
      fun y : Vec3 ↦ c0 + c1 * (a / 2 * ⟪y, y⟫_ℝ + b1 * ⟪y, v1⟫_ℝ + b2 * ⟪y, v2⟫_ℝ) := by
    ext y; rw [real_inner_self_eq_norm_sq]
  have hd_sq := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (a / 2)
  have hd_1 := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_const v1 x)).const_mul b1
  have hd_2 := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_const v2 x)).const_mul b2
  have hsum := (hasFDerivAt_const c0 x).add (((hd_sq.add hd_1).add hd_2).const_mul c1)
  have hfd : fderiv ℝ (fun y : Vec3 ↦ c0 + c1 * (a / 2 * ⟪y, y⟫_ℝ + b1 * ⟪y, v1⟫_ℝ +
      b2 * ⟪y, v2⟫_ℝ)) x = _ := hsum.fderiv
  ext j
  rw [hfn, gradScalar3_apply, partialScalar3_def, hfd]
  simp only [id_eq, add_apply, zero_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    inner_zero_right, zero_add, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    starRingEnd_apply, star_trivial, one_mul]
  ring

/-- Partial gradients $\rho_{\mathrm{R}} \partial_{\mathbf{q}_{\mathrm{R}}} \psi$,
$\rho_{\mathrm{R}} \partial_{\dot{\mathbf{q}}_{\mathrm{R}}} \psi$, and
$\rho_{\mathrm{R}} \partial_{\nabla_{\mathrm{R}} \theta} \psi$ of the quadratic free energy. -/
theorem burgersQuadraticPsi_gradients
    {ρR ψ0 α1 α2 α3 γ1 γ2 γ3 : ℝ} (hρR : ρR ≠ 0) (qR qR_dot gradθ : Vec3) :
    ρR • gradScalar3 (fun q ↦ burgersQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 q qR_dot gradθ) qR =
        α1 • qR + γ1 • qR_dot + γ2 • gradθ ∧
      ρR • gradScalar3 (fun qd ↦ burgersQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qd gradθ) qR_dot =
        γ1 • qR + α2 • qR_dot + γ3 • gradθ ∧
      ρR • gradScalar3 (fun gr ↦ burgersQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qR_dot gr) gradθ =
        γ2 • qR + γ3 • qR_dot + α3 • gradθ := by
  have h1 : (fun q ↦ burgersQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 q qR_dot gradθ) =
      fun q ↦ (ψ0 + ρR⁻¹ * (α2 / 2 * ‖qR_dot‖ ^ 2 + α3 / 2 * ‖gradθ‖ ^ 2 +
        γ3 * ⟪qR_dot, gradθ⟫_ℝ)) +
        ρR⁻¹ * (α1 / 2 * ‖q‖ ^ 2 + γ1 * ⟪q, qR_dot⟫_ℝ + γ2 * ⟪q, gradθ⟫_ℝ) := by
    ext q; rw [burgersQuadraticPsi_def, real_inner_comm qR_dot q]; ring
  have h2 : (fun qd ↦ burgersQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qd gradθ) =
      fun qd ↦ (ψ0 + ρR⁻¹ * (α1 / 2 * ‖qR‖ ^ 2 + α3 / 2 * ‖gradθ‖ ^ 2 +
        γ2 * ⟪qR, gradθ⟫_ℝ)) +
        ρR⁻¹ * (α2 / 2 * ‖qd‖ ^ 2 + γ1 * ⟪qd, qR⟫_ℝ + γ3 * ⟪qd, gradθ⟫_ℝ) := by
    ext qd; rw [burgersQuadraticPsi_def]; ring
  have h3 : (fun gr ↦ burgersQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qR_dot gr) =
      fun gr ↦ (ψ0 + ρR⁻¹ * (α1 / 2 * ‖qR‖ ^ 2 + α2 / 2 * ‖qR_dot‖ ^ 2 +
        γ1 * ⟪qR_dot, qR⟫_ℝ)) +
        ρR⁻¹ * (α3 / 2 * ‖gr‖ ^ 2 + γ2 * ⟪gr, qR⟫_ℝ + γ3 * ⟪gr, qR_dot⟫_ℝ) := by
    ext gr; rw [burgersQuadraticPsi_def, real_inner_comm qR gr, real_inner_comm qR_dot gr]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, gradScalar3_quad_slot, smul_smul, mul_inv_cancel₀ hρR, one_smul]
  · rw [h2, gradScalar3_quad_slot, smul_smul, mul_inv_cancel₀ hρR, one_smul]; abel
  · rw [h3, gradScalar3_quad_slot, smul_smul, mul_inv_cancel₀ hρR, one_smul]; abel

/-- Parameter compatibility equations (`\eqref{eq:eq}`) $\gamma_2 = \tfrac{\tau \nu}{\lambda}
\gamma_1$, $\gamma_3 = \tfrac{\tau \nu}{\lambda} \alpha_2$, and $\alpha_3 =
\tfrac{\tau \nu}{\lambda} \gamma_3$ characterizing $\partial_{\nabla_{\mathrm{R}} \theta} \psi =
\tfrac{\tau \nu}{\lambda} \partial_{\dot{\mathbf{q}}_{\mathrm{R}}} \psi$. -/
theorem burgers_quadratic_parameter_relations
    {lam τ ν ρR ψ0 α1 α2 α3 γ1 γ2 γ3 : ℝ} (hρR : ρR ≠ 0) :
    (∀ qR qR_dot gradθ : Vec3,
      gradScalar3 (fun gr ↦ burgersQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qR_dot gr) gradθ =
        (τ * ν / lam) •
          gradScalar3 (fun qd ↦ burgersQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qd gradθ) qR_dot) ↔
      γ2 = τ * ν / lam * γ1 ∧ γ3 = τ * ν / lam * α2 ∧ α3 = τ * ν / lam * γ3 := by
  constructor
  · intro hall
    let e0 : Vec3 := EuclideanSpace.single 0 1
    have he0 : e0 0 = 1 := by simp [e0]
    have h_eq : ∀ qR qR_dot gradθ : Vec3,
        γ2 • qR + γ3 • qR_dot + α3 • gradθ =
          (τ * ν / lam) • (γ1 • qR + α2 • qR_dot + γ3 • gradθ) := by
      intro qR qR_dot gradθ
      rcases burgersQuadraticPsi_gradients (ψ0 := ψ0) (α1 := α1) (α2 := α2) (α3 := α3)
        (γ1 := γ1) (γ2 := γ2) (γ3 := γ3) hρR qR qR_dot gradθ with ⟨_, hqd, hgr⟩
      rw [← hgr, hall qR qR_dot gradθ, smul_comm ρR, hqd]
    have h1 := congrArg (fun v : Vec3 ↦ v 0) (h_eq e0 0 0)
    have h2 := congrArg (fun v : Vec3 ↦ v 0) (h_eq 0 e0 0)
    have h3 := congrArg (fun v : Vec3 ↦ v 0) (h_eq 0 0 e0)
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, he0, mul_one,
      mul_zero, add_zero, zero_add] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨hγ2, hγ3, hα3⟩ qR qR_dot gradθ
    rcases burgersQuadraticPsi_gradients (ψ0 := ψ0) (α1 := α1) (α2 := α2) (α3 := α3)
      (γ1 := γ1) (γ2 := γ2) (γ3 := γ3) hρR qR qR_dot gradθ with ⟨_, hqd, hgr⟩
    have hmul : ρR • gradScalar3
        (fun gr ↦ burgersQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qR_dot gr) gradθ =
        ρR • ((τ * ν / lam) • gradScalar3
          (fun qd ↦ burgersQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qd gradθ) qR_dot) := by
      rw [hgr, smul_comm ρR, hqd, hγ2, hα3, hγ3]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    ext i
    have hi := congrArg (fun v : Vec3 ↦ v i) hmul
    simp only [PiLp.smul_apply, smul_eq_mul] at hi ⊢
    exact mul_left_cancel₀ hρR hi

/-- Symmetric $3 \times 3$ dissipation matrix $A = (A_{ij})$ associated with the Burgers model under
the quadratic free-energy ansatz (`\eqref{ineq}`). -/
noncomputable def burgersDissipationMatrix (lam τ μ θ α1 α2 γ1 γ2 γ3 : ℝ) : Mat3 :=
  !![γ1 / lam,
     (τ / lam * γ1 + α2 / lam - α1) / 2,
     (-θ⁻¹ + γ3 / lam + μ / lam * γ1) / 2;
     (τ / lam * γ1 + α2 / lam - α1) / 2,
     τ / lam * α2 - γ1,
     (τ / lam * γ3 - γ2 + μ / lam * α2) / 2;
     (-θ⁻¹ + γ3 / lam + μ / lam * γ1) / 2,
     (τ / lam * γ3 - γ2 + μ / lam * α2) / 2,
     μ / lam * γ3]

lemma burgersDissipationMatrix_def (lam τ μ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3 =
      !![γ1 / lam,
         (τ / lam * γ1 + α2 / lam - α1) / 2,
         (-θ⁻¹ + γ3 / lam + μ / lam * γ1) / 2;
         (τ / lam * γ1 + α2 / lam - α1) / 2,
         τ / lam * α2 - γ1,
         (τ / lam * γ3 - γ2 + μ / lam * α2) / 2;
         (-θ⁻¹ + γ3 / lam + μ / lam * γ1) / 2,
         (τ / lam * γ3 - γ2 + μ / lam * α2) / 2,
         μ / lam * γ3] := by rfl

@[simp] lemma burgersDissipationMatrix_00 (lam τ μ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3 0 0 = γ1 / lam := by rfl
@[simp] lemma burgersDissipationMatrix_01 (lam τ μ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3 0 1 =
      (τ / lam * γ1 + α2 / lam - α1) / 2 := by rfl
@[simp] lemma burgersDissipationMatrix_02 (lam τ μ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3 0 2 =
      (-θ⁻¹ + γ3 / lam + μ / lam * γ1) / 2 := by rfl
@[simp] lemma burgersDissipationMatrix_10 (lam τ μ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3 1 0 =
      (τ / lam * γ1 + α2 / lam - α1) / 2 := by rfl
@[simp] lemma burgersDissipationMatrix_11 (lam τ μ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3 1 1 = τ / lam * α2 - γ1 := by rfl
@[simp] lemma burgersDissipationMatrix_12 (lam τ μ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3 1 2 =
      (τ / lam * γ3 - γ2 + μ / lam * α2) / 2 := by rfl
@[simp] lemma burgersDissipationMatrix_20 (lam τ μ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3 2 0 =
      (-θ⁻¹ + γ3 / lam + μ / lam * γ1) / 2 := by rfl
@[simp] lemma burgersDissipationMatrix_21 (lam τ μ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3 2 1 =
      (τ / lam * γ3 - γ2 + μ / lam * α2) / 2 := by rfl
@[simp] lemma burgersDissipationMatrix_22 (lam τ μ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3 2 2 = μ / lam * γ3 := by rfl

lemma burgersDissipationMatrix_isSymm (lam τ μ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    (burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Evaluation of the residual Burgers dissipation $\rho_{\mathrm{R}} \theta \sigma$ as the
quadratic form governed by `burgersDissipationMatrix`, together with equivalence between global
nonnegativity on $(\mathbb{R}^3)^3$ and positive semidefiniteness of $A$. -/
theorem burgers_quadratic_dissipation_form
    {lam τ μ θ ρR ψ0 α1 α2 α3 γ1 γ2 γ3 : ℝ} (hρR : ρR ≠ 0) :
    let A := burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3;
    (∀ qR qR_dot gradθ : Vec3,
      let dq := gradScalar3
        (fun q ↦ burgersQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 q qR_dot gradθ) qR;
      let dqd := gradScalar3
        (fun qd ↦ burgersQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qd gradθ) qR_dot;
      -(ρR * ⟪dq - (τ / lam) • dqd, qR_dot⟫_ℝ - ρR * (1 / lam) * ⟪dqd, qR⟫_ℝ +
          ⟪θ⁻¹ • qR - (μ / lam * ρR) • dqd, gradθ⟫_ℝ) =
        A 0 0 * ‖qR‖ ^ 2 + A 1 1 * ‖qR_dot‖ ^ 2 + A 2 2 * ‖gradθ‖ ^ 2 +
          2 * A 0 1 * ⟪qR_dot, qR⟫_ℝ + 2 * A 0 2 * ⟪qR, gradθ⟫_ℝ +
          2 * A 1 2 * ⟪qR_dot, gradθ⟫_ℝ) ∧
    ((∀ qR qR_dot gradθ : Vec3,
      0 ≤ A 0 0 * ‖qR‖ ^ 2 + A 1 1 * ‖qR_dot‖ ^ 2 + A 2 2 * ‖gradθ‖ ^ 2 +
        2 * A 0 1 * ⟪qR_dot, qR⟫_ℝ + 2 * A 0 2 * ⟪qR, gradθ⟫_ℝ +
        2 * A 1 2 * ⟪qR_dot, gradθ⟫_ℝ) ↔ A.PosSemidef) := by
  intro A
  have hform : ∀ qR qR_dot gradθ : Vec3,
      let dq := gradScalar3
        (fun q ↦ burgersQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 q qR_dot gradθ) qR;
      let dqd := gradScalar3
        (fun qd ↦ burgersQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qd gradθ) qR_dot;
      -(ρR * ⟪dq - (τ / lam) • dqd, qR_dot⟫_ℝ - ρR * (1 / lam) * ⟪dqd, qR⟫_ℝ +
          ⟪θ⁻¹ • qR - (μ / lam * ρR) • dqd, gradθ⟫_ℝ) =
        A 0 0 * ‖qR‖ ^ 2 + A 1 1 * ‖qR_dot‖ ^ 2 + A 2 2 * ‖gradθ‖ ^ 2 +
          2 * A 0 1 * ⟪qR_dot, qR⟫_ℝ + 2 * A 0 2 * ⟪qR, gradθ⟫_ℝ +
          2 * A 1 2 * ⟪qR_dot, gradθ⟫_ℝ := by
    intro qR qR_dot gradθ dq dqd
    rcases burgersQuadraticPsi_gradients (ψ0 := ψ0) (α1 := α1) (α2 := α2) (α3 := α3)
      (γ1 := γ1) (γ2 := γ2) (γ3 := γ3) hρR qR qR_dot gradθ with ⟨hdq, hdqd, _⟩
    have hdq' : dq = ρR⁻¹ • (α1 • qR + γ1 • qR_dot + γ2 • gradθ) := by
      rw [← hdq, smul_smul, inv_mul_cancel₀ hρR, one_smul]
    have hdqd' : dqd = ρR⁻¹ • (γ1 • qR + α2 • qR_dot + γ3 • gradθ) := by
      rw [← hdqd, smul_smul, inv_mul_cancel₀ hρR, one_smul]
    rw [hdq', hdqd']
    simp only [A, burgersDissipationMatrix_00, burgersDissipationMatrix_01,
      burgersDissipationMatrix_02, burgersDissipationMatrix_11, burgersDissipationMatrix_12,
      burgersDissipationMatrix_22, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm qR qR_dot, real_inner_comm gradθ qR,
      real_inner_comm gradθ qR_dot]
    field_simp [hρR]; ring
  have hsum_coord : ∀ qR qR_dot gradθ : Vec3,
      A 0 0 * ‖qR‖ ^ 2 + A 1 1 * ‖qR_dot‖ ^ 2 + A 2 2 * ‖gradθ‖ ^ 2 +
          (2 : ℝ) * A 0 1 * ⟪qR_dot, qR⟫_ℝ + (2 : ℝ) * A 0 2 * ⟪qR, gradθ⟫_ℝ +
          (2 : ℝ) * A 1 2 * ⟪qR_dot, gradθ⟫_ℝ =
        ∑ k : Fin 3,
          let v : Vec3 := WithLp.toLp 2 fun i : Fin 3 ↦
            match i with | 0 => qR k | 1 => qR_dot k | 2 => gradθ k
          ⟪v, matAct A v⟫_ℝ := by
    intro qR qR_dot gradθ
    have h10 : A 1 0 = A 0 1 := by simp [A]
    have h20 : A 2 0 = A 0 2 := by simp [A]
    have h21 : A 2 1 = A 1 2 := by simp [A]
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      matAct_apply, h10, h20, h21]
    ring
  refine ⟨hform, ?_⟩
  rw [posSemidef_iff_inner_matAct]
  refine ⟨fun hall ↦ ⟨burgersDissipationMatrix_isSymm _ _ _ _ _ _ _ _ _, fun u ↦ ?_⟩,
    fun ⟨_, hpsd⟩ qR qR_dot gradθ ↦ ?_⟩
  · let e0 : Vec3 := EuclideanSpace.single 0 1
    have h0 := hall (u 0 • e0) (u 1 • e0) (u 2 • e0)
    rw [hsum_coord, Fin.sum_univ_three] at h0
    have hu : (WithLp.toLp 2 fun i : Fin 3 ↦
        match i with | 0 => (u 0 • e0) 0 | 1 => (u 1 • e0) 0 | 2 => (u 2 • e0) 0) = u := by
      ext i; fin_cases i <;> simp [e0]
    have hz1 : (WithLp.toLp 2 fun i : Fin 3 ↦
        match i with | 0 => (u 0 • e0) 1 | 1 => (u 1 • e0) 1 | 2 => (u 2 • e0) 1) = 0 := by
      ext i; fin_cases i <;> simp [e0]
    have hz2 : (WithLp.toLp 2 fun i : Fin 3 ↦
        match i with | 0 => (u 0 • e0) 2 | 1 => (u 1 • e0) 2 | 2 => (u 2 • e0) 2) = 0 := by
      ext i; fin_cases i <;> simp [e0]
    rw [hu, hz1, hz2] at h0
    dsimp only at h0
    rwa [matAct_zero_right, inner_zero_right, add_zero, add_zero] at h0
  · rw [hsum_coord]; exact Finset.sum_nonneg fun k _ ↦ hpsd _

/-! ### Principal Minors and Proposition 5.4 (Thermodynamic Consistency) -/

/-- Principal $2 \times 2$ minor identity (`main.tex:1267-1274`)
$d_1 = A_{22} A_{33} - A_{23}^2 = -\frac{1}{4 \lambda^2} \left(\frac{\nu \tau^2 - \mu \lambda}
{\lambda} \alpha_2 - \nu \tau \gamma_1\right)^2$ under the parameter compatibility relations. -/
theorem burgersDissipationMatrix_minor_d1
    {lam τ μ ν θ α1 α2 γ1 γ2 γ3 : ℝ} (hlam : lam ≠ 0)
    (hγ2 : γ2 = τ * ν / lam * γ1) (hγ3 : γ3 = τ * ν / lam * α2) :
    let A := burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3;
    A 1 1 * A 2 2 - A 1 2 ^ 2 =
      -(1 / (4 * lam ^ 2)) * ((ν * τ ^ 2 - μ * lam) / lam * α2 - ν * τ * γ1) ^ 2 := by
  intro A
  simp only [A, burgersDissipationMatrix_11, burgersDissipationMatrix_22,
    burgersDissipationMatrix_12, hγ2, hγ3]
  field_simp [hlam]; ring

private lemma psd3_diag_and_minor22 {A : Mat3} (hA : A.PosSemidef) :
    (∀ i : Fin 3, 0 ≤ A i i) ∧ ∀ i j : Fin 3, i ≠ j → 0 ≤ A i i * A j j - A i j ^ 2 := by
  rcases posSemidef_iff_inner_matAct.mp hA with ⟨hsymm, hquad⟩
  have hdiag : ∀ i : Fin 3, 0 ≤ A i i := fun i ↦ by
    simpa [EuclideanSpace.inner_single_left, matAct_apply] using hquad (EuclideanSpace.single i 1)
  refine ⟨hdiag, fun i j hij ↦ ?_⟩
  have h2 : ∀ s t : ℝ, 0 ≤ A i i * s ^ 2 + 2 * A i j * s * t + A j j * t ^ 2 := by
    intro s t
    let u : Vec3 := s • EuclideanSpace.single i 1 + t • EuclideanSpace.single j 1
    have hu := hquad u
    have hsym_ij : A j i = A i j := by
      simpa [Matrix.transpose_apply] using congrFun₂ hsymm.eq i j
    have hexp : ⟪u, matAct A u⟫_ℝ = A i i * s ^ 2 + 2 * A i j * s * t + A j j * t ^ 2 := by
      dsimp only [u]
      rw [matAct_add_right, matAct_smul_right, matAct_smul_right, inner_add_left,
        inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
      simp only [EuclideanSpace.inner_single_left, matAct_apply]
      fin_cases i <;> fin_cases j <;> simp_all <;> ring
    rwa [hexp] at hu
  by_cases hai : A i i = 0
  · have hbij : A i j = 0 := by
      by_contra hne
      have ht := h2 (-(A j j + 1) / (2 * A i j)) 1
      rw [hai] at ht
      have hsimp : 0 * (-(A j j + 1) / (2 * A i j)) ^ 2 +
          2 * A i j * (-(A j j + 1) / (2 * A i j)) * 1 + A j j * 1 ^ 2 = -1 := by
        field_simp [hne]; ring
      linarith
    simp [hai, hbij]
  · have hai_pos : 0 < A i i := lt_of_le_of_ne (hdiag i) (Ne.symm hai)
    have ht := h2 (-A i j) (A i i)
    have hfac : A i i * (-A i j) ^ 2 + 2 * A i j * (-A i j) * A i i + A j j * A i i ^ 2 =
        A i i * (A i i * A j j - A i j ^ 2) := by ring
    rw [hfac] at ht; nlinarith

private lemma burgers_psd_necessity
    {lam τ μ ν θ α1 α2 γ1 γ2 γ3 : ℝ} (hlam : lam ≠ 0) (hθ : 0 < θ)
    (hγ2 : γ2 = τ * ν / lam * γ1) (hγ3 : γ3 = τ * ν / lam * α2)
    (hpsd : (burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3).PosSemidef) :
    (τ * ν = 0 ∧ 0 < μ ∧ lam < 0) ∨
      (ν * τ ≠ 0 ∧ μ = 0 ∧ 0 < ν) ∨
      (ν * τ ≠ 0 ∧ 0 < μ ∧ lam * μ ≤ ν * τ ^ 2) := by
  have hθ0 : θ ≠ 0 := ne_of_gt hθ
  rcases psd3_diag_and_minor22 hpsd with ⟨hdiag, hmin⟩
  let A := burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3
  have hd1_nonneg : 0 ≤ A 1 1 * A 2 2 - A 1 2 ^ 2 := hmin 1 2 (by decide)
  rw [burgersDissipationMatrix_minor_d1 hlam hγ2 hγ3] at hd1_nonneg
  have hlam2_pos : 0 < 4 * lam ^ 2 := by positivity
  have hd1_eq : (ν * τ ^ 2 - μ * lam) / lam * α2 - ν * τ * γ1 = 0 := by
    have hsq_le : ((ν * τ ^ 2 - μ * lam) / lam * α2 - ν * τ * γ1) ^ 2 ≤ 0 := by
      have := mul_nonneg (le_of_lt hlam2_pos) hd1_nonneg
      have hsimp : 4 * lam ^ 2 *
          (-(1 / (4 * lam ^ 2)) * ((ν * τ ^ 2 - μ * lam) / lam * α2 - ν * τ * γ1) ^ 2) =
          -((ν * τ ^ 2 - μ * lam) / lam * α2 - ν * τ * γ1) ^ 2 := by field_simp [hlam]
      linarith
    exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
  have hd1_lin : (ν * τ ^ 2 - μ * lam) * α2 = lam * (ν * τ) * γ1 := by
    have := congrArg (lam * ·) hd1_eq; field_simp [hlam] at this; linarith
  have hd2_nonneg : 0 ≤ A 0 0 * A 2 2 - A 0 2 ^ 2 := hmin 0 2 (by decide)
  have hA00_nn : 0 ≤ A 0 0 := hdiag 0
  have hA11_nn : 0 ≤ A 1 1 := hdiag 1
  by_cases hτν : τ * ν = 0
  · have hντ : ν * τ = 0 := by linarith
    have hγ3_0 : γ3 = 0 := by rw [hγ3, hτν]; simp
    have hA22_0 : A 2 2 = 0 := by simp [A, hγ3_0]
    have hA02_0 : A 0 2 = 0 := by
      rw [hA22_0, mul_zero, zero_sub] at hd2_nonneg
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have hA02_eq : (-θ⁻¹ + μ / lam * γ1) / 2 = 0 := by simpa [A, hγ3_0] using hA02_0
    by_cases hμ : μ = 0
    · exfalso; rw [hμ, zero_div, zero_mul, add_zero] at hA02_eq
      exact inv_ne_zero hθ0 (by linarith)
    · left
      have hα2_0 : α2 = 0 := by
        have hvt2 : ν * τ ^ 2 = (ν * τ) * τ := by ring
        rw [hvt2, hντ, zero_mul, zero_sub] at hd1_lin
        exact (mul_eq_zero.mp (show μ * lam * α2 = 0 by linarith)).resolve_left
          (mul_ne_zero hμ hlam)
      have hγ1_eq : γ1 = lam / (μ * θ) := by
        have : μ / lam * γ1 = θ⁻¹ := by linarith
        field_simp [hlam, hμ, hθ0] at this ⊢; linarith
      have hA00_eq : A 0 0 = 1 / (μ * θ) := by
        simp only [A, burgersDissipationMatrix_00, hγ1_eq]; field_simp [hlam, hμ, hθ0]
      have hA11_eq : A 1 1 = -lam / (μ * θ) := by
        simp only [A, burgersDissipationMatrix_11, hα2_0, hγ1_eq]; ring
      rw [hA00_eq] at hA00_nn; rw [hA11_eq] at hA11_nn
      have hμθ_pos : 0 < μ * θ :=
        one_div_pos.mp (lt_of_le_of_ne hA00_nn (one_div_ne_zero (mul_ne_zero hμ hθ0)).symm)
      have hμ_pos : 0 < μ := by nlinarith
      have hlam_neg : lam < 0 := by
        have := mul_nonneg hA11_nn (le_of_lt hμθ_pos)
        have hsimp : -lam / (μ * θ) * (μ * θ) = -lam := by field_simp [hμ, hθ0]
        exact lt_of_le_of_ne (by linarith) hlam
      exact ⟨hτν, hμ_pos, hlam_neg⟩
  · have hντ : ν * τ ≠ 0 := fun h0 ↦ hτν (by linarith)
    have hν0 : ν ≠ 0 := left_ne_zero_of_mul hντ
    have hτ0 : τ ≠ 0 := right_ne_zero_of_mul hντ
    by_cases hμ : μ = 0
    · right; left
      have hγ1_eq : γ1 = τ / lam * α2 := by
        rw [hμ, zero_mul, sub_zero] at hd1_lin
        have : ν * τ * (τ * α2 - lam * γ1) = 0 := by linear_combination hd1_lin
        have hlin := (mul_eq_zero.mp this).resolve_left hντ
        field_simp [hlam]; linarith
      have hA22_0 : A 2 2 = 0 := by simp [A, hμ]
      have hA02_0 : A 0 2 = 0 := by
        rw [hA22_0, mul_zero, zero_sub] at hd2_nonneg
        exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hA02_eq : (-θ⁻¹ + γ3 / lam) / 2 = 0 := by simpa [A, hμ] using hA02_0
      have hα2_eq : α2 = lam ^ 2 / (ν * τ * θ) := by
        rw [hγ3] at hA02_eq; field_simp [hlam, hν0, hτ0, hθ0] at hA02_eq ⊢; linarith
      have hA00_eq : A 0 0 = 1 / (ν * θ) := by
        simp only [A, burgersDissipationMatrix_00, hγ1_eq, hα2_eq]
        field_simp [hlam, hν0, hτ0, hθ0]
      rw [hA00_eq] at hA00_nn
      have hνθ_pos : 0 < ν * θ :=
        one_div_pos.mp (lt_of_le_of_ne hA00_nn (one_div_ne_zero (mul_ne_zero hν0 hθ0)).symm)
      exact ⟨hντ, hμ, by nlinarith⟩
    · right; right
      have hγ1_eq : γ1 = (ν * τ ^ 2 - μ * lam) / (ν * τ * lam) * α2 := by
        field_simp [hν0, hτ0, hlam]; linarith
      let u : ℝ := α2 / (ν * τ * lam ^ 2)
      have hα2_u : α2 = ν * τ * lam ^ 2 * u := by dsimp only [u]; field_simp [hν0, hτ0, hlam]
      have hA00_u : A 0 0 = (ν * τ ^ 2 - μ * lam) * u := by
        simp only [A, burgersDissipationMatrix_00, hγ1_eq, hα2_u]; field_simp [hν0, hτ0, hlam]
      have hA11_u : A 1 1 = μ * lam ^ 2 * u := by
        simp only [A, burgersDissipationMatrix_11, hγ1_eq, hα2_u]; field_simp [hν0, hτ0, hlam]; ring
      have hA22_u : A 2 2 = μ * (ν * τ) ^ 2 * u := by
        simp only [A, burgersDissipationMatrix_22, hγ3, hα2_u]; field_simp [hlam]
      let P : ℝ := (ν * τ) ^ 2
      let Q : ℝ := μ * (ν * τ ^ 2 - μ * lam)
      have hP_pos : 0 < P := sq_pos_of_ne_zero hντ
      have hA02_u : 2 * A 0 2 = -θ⁻¹ + (P + Q) * u := by
        simp only [A, burgersDissipationMatrix_02, hγ3, hγ1_eq, hα2_u, P, Q]
        field_simp [hν0, hτ0, hlam]; ring
      have hdisc : (-θ⁻¹ + (P + Q) * u) ^ 2 ≤ 4 * P * Q * u ^ 2 := by
        have h4 : 0 ≤ 4 * (A 0 0 * A 2 2 - A 0 2 ^ 2) := by linarith
        have hid : 4 * (A 0 0 * A 2 2 - A 0 2 ^ 2) = 4 * P * Q * u ^ 2 - (2 * A 0 2) ^ 2 := by
          rw [hA00_u, hA22_u]; dsimp only [P, Q]; ring
        rw [hid, hA02_u] at h4; linarith
      rw [hA00_u] at hA00_nn; rw [hA11_u] at hA11_nn
      have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
      have hu_pos : 0 < u := by
        by_contra hu_le; push Not at hu_le
        rcases lt_or_eq_of_le hu_le with hu_neg | hu0
        · have hμl_nn : μ * lam ^ 2 ≤ 0 := nonpos_of_mul_nonneg_left hA11_nn hu_neg
          have hμ_neg : μ < 0 := lt_of_le_of_ne (nonpos_of_mul_nonpos_left hμl_nn hlam2_pos) hμ
          have hdiff_le : ν * τ ^ 2 - μ * lam ≤ 0 := nonpos_of_mul_nonneg_left hA00_nn hu_neg
          have hQ_nn : 0 ≤ Q := mul_nonneg_of_nonpos_of_nonpos (le_of_lt hμ_neg) hdiff_le
          have hPQu_neg : (P + Q) * u < 0 := mul_neg_of_pos_of_neg (by linarith) hu_neg
          have hθinv_pos : 0 < θ⁻¹ := inv_pos.mpr hθ
          have hsq_gt : (P + Q) ^ 2 * u ^ 2 < (-θ⁻¹ + (P + Q) * u) ^ 2 := by
            have hdiff_eq : (-θ⁻¹ + (P + Q) * u) ^ 2 - (P + Q) ^ 2 * u ^ 2 =
                θ⁻¹ ^ 2 - 2 * θ⁻¹ * ((P + Q) * u) := by ring
            have h1 : 0 < θ⁻¹ ^ 2 := sq_pos_of_pos hθinv_pos
            have h2 : θ⁻¹ * ((P + Q) * u) < 0 := mul_neg_of_pos_of_neg hθinv_pos hPQu_neg
            linarith
          have hPQ_diff : 4 * P * Q * u ^ 2 ≤ (P + Q) ^ 2 * u ^ 2 := by
            have hdiff_eq : (P + Q) ^ 2 * u ^ 2 - 4 * P * Q * u ^ 2 = ((P - Q) * u) ^ 2 := by ring
            have hsq : 0 ≤ ((P - Q) * u) ^ 2 := sq_nonneg _; linarith
          linarith
        · rw [hu0] at hdisc
          have h1 : 0 < θ⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hθ)
          have hsq0 : (-θ⁻¹ + (P + Q) * 0) ^ 2 = θ⁻¹ ^ 2 := by ring
          have hrhs0 : 4 * P * Q * (0 : ℝ) ^ 2 = 0 := by ring
          linarith
      have hμl_nn : 0 ≤ μ * lam ^ 2 := nonneg_of_mul_nonneg_left hA11_nn hu_pos
      have hμ_pos : 0 < μ :=
        lt_of_le_of_ne (nonneg_of_mul_nonneg_left hμl_nn hlam2_pos) (Ne.symm hμ)
      have hdiff_nn : 0 ≤ ν * τ ^ 2 - μ * lam := nonneg_of_mul_nonneg_left hA00_nn hu_pos
      exact ⟨hντ, hμ_pos, by linarith⟩

private lemma burgers_psd_sufficiency_case1
    {lam τ μ ν θ : ℝ} (hlam : lam ≠ 0) (hθ : 0 < θ)
    (hτν : τ * ν = 0) (hμ_pos : 0 < μ) (hlam_neg : lam < 0) :
    ∃ α1 α2 α3 γ1 γ2 γ3 : ℝ,
      (γ2 = τ * ν / lam * γ1 ∧ γ3 = τ * ν / lam * α2 ∧ α3 = τ * ν / lam * γ3) ∧
        (burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3).PosSemidef := by
  have hθ0 : θ ≠ 0 := ne_of_gt hθ
  have hμ0 : μ ≠ 0 := ne_of_gt hμ_pos
  refine ⟨τ / (μ * θ), 0, 0, lam / (μ * θ), 0, 0, ⟨by simp [hτν], ?_⟩⟩
  rw [posSemidef_iff_inner_matAct]
  refine ⟨burgersDissipationMatrix_isSymm _ _ _ _ _ _ _ _ _, fun u ↦ ?_⟩
  have hexp : ⟪u, matAct (burgersDissipationMatrix lam τ μ θ
      (τ / (μ * θ)) 0 (lam / (μ * θ)) 0 0) u⟫_ℝ =
      1 / (μ * θ) * u 0 ^ 2 + (-lam / (μ * θ)) * u 1 ^ 2 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, matAct_apply, burgersDissipationMatrix_00,
      burgersDissipationMatrix_01, burgersDissipationMatrix_02, burgersDissipationMatrix_10,
      burgersDissipationMatrix_11, burgersDissipationMatrix_12, burgersDissipationMatrix_20,
      burgersDissipationMatrix_21, burgersDissipationMatrix_22]
    field_simp [hlam, hμ0, hθ0]; ring
  rw [hexp]
  have h1 : 0 ≤ 1 / (μ * θ) := by positivity
  have h2 : 0 ≤ -lam / (μ * θ) := div_nonneg (by linarith) (by positivity)
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

private lemma burgers_psd_sufficiency_case2
    {lam τ μ ν θ : ℝ} (hlam : lam ≠ 0) (hθ : 0 < θ)
    (hντ : ν * τ ≠ 0) (hμ0 : μ = 0) (hν_pos : 0 < ν) :
    ∃ α1 α2 α3 γ1 γ2 γ3 : ℝ,
      (γ2 = τ * ν / lam * γ1 ∧ γ3 = τ * ν / lam * α2 ∧ α3 = τ * ν / lam * γ3) ∧
        (burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3).PosSemidef := by
  have hθ0 : θ ≠ 0 := ne_of_gt hθ
  have hν0 : ν ≠ 0 := left_ne_zero_of_mul hντ
  have hτ0 : τ ≠ 0 := right_ne_zero_of_mul hντ
  let α2 : ℝ := lam ^ 2 / (ν * τ * θ)
  let α1 : ℝ := (τ ^ 2 + lam) / lam ^ 2 * α2
  let γ1 : ℝ := τ / lam * α2
  let γ2 : ℝ := τ * ν / lam * γ1
  let γ3 : ℝ := τ * ν / lam * α2
  let α3 : ℝ := τ * ν / lam * γ3
  refine ⟨α1, α2, α3, γ1, γ2, γ3, ⟨⟨rfl, rfl, rfl⟩, ?_⟩⟩
  rw [posSemidef_iff_inner_matAct]
  refine ⟨burgersDissipationMatrix_isSymm _ _ _ _ _ _ _ _ _, fun u ↦ ?_⟩
  have hexp : ⟪u, matAct (burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3) u⟫_ℝ =
      1 / (ν * θ) * u 0 ^ 2 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, matAct_apply, burgersDissipationMatrix_00,
      burgersDissipationMatrix_01, burgersDissipationMatrix_02, burgersDissipationMatrix_10,
      burgersDissipationMatrix_11, burgersDissipationMatrix_12, burgersDissipationMatrix_20,
      burgersDissipationMatrix_21, burgersDissipationMatrix_22, hμ0, α1, α2, γ1, γ2, γ3]
    field_simp [hlam, hν0, hτ0, hθ0]; ring
  rw [hexp]; positivity

private lemma burgers_psd_sufficiency_case3
    {lam τ μ ν θ : ℝ} (hlam : lam ≠ 0) (hθ : 0 < θ)
    (hντ : ν * τ ≠ 0) (hμ_pos : 0 < μ) (hineq : lam * μ ≤ ν * τ ^ 2) :
    ∃ α1 α2 α3 γ1 γ2 γ3 : ℝ,
      (γ2 = τ * ν / lam * γ1 ∧ γ3 = τ * ν / lam * α2 ∧ α3 = τ * ν / lam * γ3) ∧
        (burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3).PosSemidef := by
  have hθ0 : θ ≠ 0 := ne_of_gt hθ
  have hν0 : ν ≠ 0 := left_ne_zero_of_mul hντ
  have hτ0 : τ ≠ 0 := right_ne_zero_of_mul hντ
  let D : ℝ := θ * (ν ^ 2 * τ ^ 2 + μ * (ν * τ ^ 2 - μ * lam))
  have hvt_pos : 0 < ν ^ 2 * τ ^ 2 := by
    have : ν ^ 2 * τ ^ 2 = (ν * τ) ^ 2 := by ring
    exact this ▸ sq_pos_of_ne_zero hντ
  have hdiff_nn : 0 ≤ ν * τ ^ 2 - μ * lam := by linarith
  have hD_pos : 0 < D := mul_pos hθ (add_pos_of_pos_of_nonneg hvt_pos
    (mul_nonneg (le_of_lt hμ_pos) hdiff_nn))
  have hD0 : D ≠ 0 := ne_of_gt hD_pos
  let α2 : ℝ := ν * τ * lam ^ 2 / D
  let α1 : ℝ := (ν * τ ^ 2 + (ν - μ) * lam) / (ν * lam ^ 2) * α2
  let γ1 : ℝ := (ν * τ ^ 2 - μ * lam) / (ν * τ * lam) * α2
  let γ2 : ℝ := τ * ν / lam * γ1
  let γ3 : ℝ := τ * ν / lam * α2
  let α3 : ℝ := τ * ν / lam * γ3
  refine ⟨α1, α2, α3, γ1, γ2, γ3, ⟨⟨rfl, rfl, rfl⟩, ?_⟩⟩
  rw [posSemidef_iff_inner_matAct]
  refine ⟨burgersDissipationMatrix_isSymm _ _ _ _ _ _ _ _ _, fun u ↦ ?_⟩
  have hexp : ⟪u, matAct (burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3) u⟫_ℝ =
      (ν * τ ^ 2 - μ * lam) / D * u 0 ^ 2 +
        μ / D * (lam * u 1 + ν * τ * u 2) ^ 2 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, matAct_apply, burgersDissipationMatrix_00,
      burgersDissipationMatrix_01, burgersDissipationMatrix_02, burgersDissipationMatrix_10,
      burgersDissipationMatrix_11, burgersDissipationMatrix_12, burgersDissipationMatrix_20,
      burgersDissipationMatrix_21, burgersDissipationMatrix_22, α1, α2, γ1, γ2, γ3]
    have hD_def : θ * (ν ^ 2 * τ ^ 2 + μ * (ν * τ ^ 2 - μ * lam)) = D := rfl
    field_simp [hlam, hν0, hτ0, hθ0, hD0]
    linear_combination (u 0 * u 2 * 2 * (ν * τ * lam ^ 2)) * hD_def
  rw [hexp]
  have h1 : 0 ≤ (ν * τ ^ 2 - μ * lam) / D := div_nonneg hdiff_nn (le_of_lt hD_pos)
  have h2 : 0 ≤ μ / D := div_nonneg (le_of_lt hμ_pos) (le_of_lt hD_pos)
  nlinarith [sq_nonneg (u 0), sq_nonneg (lam * u 1 + ν * τ * u 2)]

/-- **Positive-semidefinite solvability of `burgersDissipationMatrix`** (Proposition 5.4,
`\label{Burcon}`): for $\theta > 0$ and $\lambda \neq 0$, there exist free-energy parameters
$(\alpha_1, \alpha_2, \alpha_3, \gamma_1, \gamma_2, \gamma_3)$ satisfying the Coleman--Noll
compatibility equations and making `burgersDissipationMatrix` positive semidefinite if and only
if one of the three Burgers consistency regimes holds (including the boundary case
$\nu \tau^2 = \lambda \mu$ in Case (iii)). -/
theorem burgersDissipationMatrix_posSemidef_iff
    {lam τ μ ν θ : ℝ} (hlam : lam ≠ 0) (hθ : 0 < θ) :
    (∃ α1 α2 α3 γ1 γ2 γ3 : ℝ,
      (γ2 = τ * ν / lam * γ1 ∧ γ3 = τ * ν / lam * α2 ∧ α3 = τ * ν / lam * γ3) ∧
        (burgersDissipationMatrix lam τ μ θ α1 α2 γ1 γ2 γ3).PosSemidef) ↔
      (τ * ν = 0 ∧ 0 < μ ∧ lam < 0) ∨
        (ν * τ ≠ 0 ∧ μ = 0 ∧ 0 < ν) ∨
        (ν * τ ≠ 0 ∧ 0 < μ ∧ lam * μ ≤ ν * τ ^ 2) :=
  ⟨fun ⟨_, _, _, _, _, _, ⟨hγ2, hγ3, _⟩, hpsd⟩ ↦ burgers_psd_necessity hlam hθ hγ2 hγ3 hpsd,
   fun h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ burgers_psd_sufficiency_case1 hlam hθ h1 h2 h3)
     (fun h' ↦ h'.elim (fun ⟨h1, h2, h3⟩ ↦ burgers_psd_sufficiency_case2 hlam hθ h1 h2 h3)
       (fun ⟨h1, h2, h3⟩ ↦ burgers_psd_sufficiency_case3 hlam hθ h1 h2 h3))⟩

/-- **Thermodynamic consistency of the isotropic Burgers model** (Proposition 5.4,
`\label{Burcon}`): for $\rho_{\mathrm{R}} > 0$, $\theta > 0$, and $\lambda \neq 0$, there exist
parameters $(\psi_0, \alpha_1, \alpha_2, \alpha_3, \gamma_1, \gamma_2, \gamma_3)$ making the
quadratic free energy thermodynamically consistent with the isotropic Burgers equation if and
only if one of the three Burgers parameter regimes holds. -/
theorem burgers_quadratic_consistency_iff
    {lam τ μ ν ρR θ : ℝ} (hlam : lam ≠ 0) (hρR : 0 < ρR) (hθ : 0 < θ) :
    (∃ ψ0 α1 α2 α3 γ1 γ2 γ3 : ℝ,
      ∀ qR qR_dot qR_ddot gradθ gradθ_dot : Vec3,
        IsIsotropicBurgersConductor lam τ μ ν qR qR_dot qR_ddot gradθ gradθ_dot →
          ρR * ⟪gradScalar3 (fun q ↦ burgersQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 q qR_dot gradθ)
              qR, qR_dot⟫_ℝ +
            ρR * ⟪gradScalar3 (fun qd ↦ burgersQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qd gradθ)
              qR_dot, qR_ddot⟫_ℝ +
            ρR * ⟪gradScalar3 (fun gr ↦ burgersQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qR_dot gr)
              gradθ, gradθ_dot⟫_ℝ +
            θ⁻¹ * ⟪qR, gradθ⟫_ℝ ≤ 0) ↔
      (τ * ν = 0 ∧ 0 < μ ∧ lam < 0) ∨
        (ν * τ ≠ 0 ∧ μ = 0 ∧ 0 < ν) ∨
        (ν * τ ≠ 0 ∧ 0 < μ ∧ lam * μ ≤ ν * τ ^ 2) := by
  rw [← burgersDissipationMatrix_posSemidef_iff hlam hθ]
  have hρR0 : ρR ≠ 0 := ne_of_gt hρR
  constructor
  · rintro ⟨ψ0, α1, α2, α3, γ1, γ2, γ3, hall⟩
    let Ψ : ℝ → Vec3 → Vec3 → Vec3 → ℝ :=
      fun _ q qd gr ↦ burgersQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 q qd gr
    have hboth := fun qR qR_dot gradθ ↦
      (burgers_coleman_noll_reduction hlam hρR Ψ qR qR_dot gradθ).mp
        fun qdd gd hb ↦ hall qR qR_dot qdd gradθ gd hb
    rcases burgers_quadratic_dissipation_form (lam := lam) (τ := τ) (μ := μ) (θ := θ)
      (ψ0 := ψ0) (α1 := α1) (α2 := α2) (α3 := α3) (γ1 := γ1) (γ2 := γ2) (γ3 := γ3) hρR0 with
      ⟨hform, hpsd_iff⟩
    refine ⟨α1, α2, α3, γ1, γ2, γ3,
      (burgers_quadratic_parameter_relations hρR0).mp fun q qd gr ↦ (hboth q qd gr).1,
      hpsd_iff.mp fun q qd gr ↦ ?_⟩
    rw [← hform q qd gr]; linarith [(hboth q qd gr).2]
  · rintro ⟨α1, α2, α3, γ1, γ2, γ3, hparams, hpsd⟩
    let Ψ : ℝ → Vec3 → Vec3 → Vec3 → ℝ :=
      fun _ q qd gr ↦ burgersQuadraticPsi ρR 0 α1 α2 α3 γ1 γ2 γ3 q qd gr
    rcases burgers_quadratic_dissipation_form (lam := lam) (τ := τ) (μ := μ) (θ := θ)
      (ψ0 := 0) (α1 := α1) (α2 := α2) (α3 := α3) (γ1 := γ1) (γ2 := γ2) (γ3 := γ3) hρR0 with
      ⟨hform, hpsd_iff⟩
    refine ⟨0, α1, α2, α3, γ1, γ2, γ3, fun qR qR_dot qR_ddot gradθ gradθ_dot hburg ↦ ?_⟩
    refine (burgers_coleman_noll_reduction hlam hρR Ψ qR qR_dot gradθ).mpr ⟨?_, ?_⟩
      qR_ddot gradθ_dot hburg
    · exact (burgers_quadratic_parameter_relations hρR0).mpr hparams qR qR_dot gradθ
    · have hq := hpsd_iff.mpr hpsd qR qR_dot gradθ; rw [← hform qR qR_dot gradθ] at hq; linarith

end Papers.arxiv_2312_09892
