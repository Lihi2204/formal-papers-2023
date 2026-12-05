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

public import Papers.arxiv_2312_09892.GreenNaghdiTypeIII

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Quintanilla's Rate-Type Heat Conduction Model and Proposition 5.3

Formalization of Section 5.3 (constitutive theory, `main.tex:1000-1133`) of Claudio Giorgi and
Federico Zullo's *Nonlinear and nonlocal models of heat conduction in continuum thermodynamics*
(`arXiv:2312.09892v1`): thermal-displacement derivation of Quintanilla's rate equation
(`\eqref{eq:Q}`), $\tau = 0$ recovery of Green--Naghdi Type III, Coleman--Noll reduction
(`\eqref{eq:resQ0}`--`\eqref{eq:redQ}`), quadratic free-energy ansatz (`\eqref{eq:psi_Q}`),
$3 \times 3$ dissipation matrix $A$ and principal minors $d_3, d_2, d_1$, sharp Proposition 5.3
characterization in both isotropic and full 3D anisotropic generality (`\label{qprop}`), and
explicit anisotropic free energy and entropy production (`main.tex:1119-1129`), verified under
standard Lean axioms. (The Moore--Gibson--Thompson temperature PDE and spectral analysis are in
`Papers.«arxiv-2312.09892».QuintanillaMGT`.)

## Main declarations

* `Papers.«arxiv-2312.09892».quintanilla_rate_from_thermal_displacement`,
  `Papers.«arxiv-2312.09892».quintanilla_zero_tau_gnIII`: derivation of
  $\tau \ddot{\mathbf{q}}_{\mathrm{R}} + \dot{\mathbf{q}}_{\mathrm{R}} = -\boldsymbol{\xi}
  \nabla_{\mathrm{R}}\theta - \boldsymbol{\kappa}\nabla_{\mathrm{R}}\dot{\theta}$ (`\eqref{eq:Q}`)
  from thermal displacement and recovery of GN III at $\tau = 0$.
* `Papers.«arxiv-2312.09892».quintanilla_coleman_noll_reduction`,
  `Papers.«arxiv-2312.09892».quintanillaQuadraticPsi`,
  `Papers.«arxiv-2312.09892».quintanillaQuadraticPsi_gradients`,
  `Papers.«arxiv-2312.09892».quintanilla_quadratic_parameter_relations`,
  `Papers.«arxiv-2312.09892».quintanillaDissipationMatrix`,
  `Papers.«arxiv-2312.09892».quintanilla_quadratic_dissipation_form`,
  `Papers.«arxiv-2312.09892».quintanillaDissipationMatrix_minors`: Coleman--Noll reduction,
  quadratic free energy, and $3 \times 3$ dissipation matrix analysis.
* `Papers.«arxiv-2312.09892».quintanilla_isotropic_quadratic_consistency_iff`,
  `Papers.«arxiv-2312.09892».counterexample_quintanilla_zero_kappa_branch`,
  `Papers.«arxiv-2312.09892».quintanillaAnisotropicFreeEnergy`,
  `Papers.«arxiv-2312.09892».quintanillaAnisotropicEntropyProd`,
  `Papers.«arxiv-2312.09892».quintanilla_anisotropic_consistency`,
  `Papers.«arxiv-2312.09892».quintanilla_anisotropic_consistency_iff`,
  `Papers.«arxiv-2312.09892».counterexample_quintanilla_anisotropic_noncommuting`,
  `Papers.«arxiv-2312.09892».nonvacuity_quintanilla_anisotropic`: sharp isotropic and full
  anisotropic consistency equivalences, non-commuting matrix counterexample, zero-$\kappa$ branch
  witness, and non-degenerate anisotropic witness.

## Source correspondence

* `main.tex` (`arXiv:2312.09892v1`):
  * Section 5.3 (`main.tex:1000-1133`): `\eqref{eq:Q}`, Proposition 5.3 (`\label{qprop}`),
    `\eqref{eq:Q_iso}`, `\eqref{eq:resQ0}`, `\eqref{eq:redQ}`, `\eqref{eq:psi_Q}`,
    `\eqref{eq_Q}`, `\eqref{ineq_Q}`, `\eqref{eq:summ}`, and anisotropic potentials
    (`main.tex:1119-1129`).

## Formalization notes

* **Proposition 5.3 (`\label{qprop}`, `main.tex:1014-1020, 1099-1114`)**: In the proof
  (`main.tex:1099-1108`), Giorgi and Zullo explicitly establish two branches for positive
  semidefiniteness of the dissipation matrix $A$: Branch (i) ($\kappa = 0$ and $\tau \xi < 0$) and
  Branch (ii) ($\kappa \neq 0$ and $\kappa > \tau \xi$). Their summary in `main.tex:1114` restricts
  to $\kappa \neq 0$, whereas the full solvability equivalence is
  $\xi \neq 0 \land ((\kappa = 0 \land \tau\xi < 0) \lor (\kappa \neq 0 \land \tau\xi < \kappa))$
  (`quintanilla_isotropic_quadratic_consistency_iff`,
  `counterexample_quintanilla_zero_kappa_branch`). In the general anisotropic case (`\tau \neq 0`),
  `quintanilla_anisotropic_consistency_iff` establishes the full `iff` with
  $\boldsymbol{\xi} \in \mathrm{Sym}^*$ and $\boldsymbol{\kappa} - \tau\boldsymbol{\xi} \in
  \mathrm{Sym}^+$.
* **Anisotropic free energy (`main.tex:1125-1128`)**: The paper writes the quadratic kernel
  $\boldsymbol{\kappa}(\boldsymbol{\kappa} - \tau\boldsymbol{\xi})^{-1}\boldsymbol{\xi}^{-1}$,
  which fails to be symmetric and fails `\eqref{eq:ine1}` when $\boldsymbol{\kappa}$ and
  $\boldsymbol{\xi}$ do not commute (`counterexample_quintanilla_anisotropic_noncommuting`); writing
  the algebraically equivalent kernel $\boldsymbol{\xi}^{-1} + \tau(\boldsymbol{\kappa} -
  \tau\boldsymbol{\xi})^{-1}$ (`quintanillaAnisotropicFreeEnergy`) yields unconditional symmetry
  and exact dissipation for all $\boldsymbol{\xi} \in \mathrm{Sym}^*$, $\boldsymbol{\kappa} -
  \tau\boldsymbol{\xi} \in \mathrm{Sym}^+$ (`quintanilla_anisotropic_consistency`).
-/

public section

namespace Papers.arxiv_2312_09892

open scoped ContDiff InnerProductSpace Matrix

/-! ### Internal Calculus and Linear Algebra Helpers -/

private lemma quint_hasFDerivAt_matAct (A : Mat3) (x : Vec3) :
    HasFDerivAt (matAct A) (Matrix.toEuclideanLin A).toContinuousLinearMap x := by
  have hlin : matAct A = (Matrix.toEuclideanLin A).toContinuousLinearMap := by
    ext y i; exact matAct_def A y ▸ rfl
  rw [hlin]; exact (Matrix.toEuclideanLin A).toContinuousLinearMap.hasFDerivAt

private lemma quint_gradScalar3_eq_of_hasFDerivAt {f : Vec3 → ℝ} {x g : Vec3} {L : Vec3 →L[ℝ] ℝ}
    (hf : HasFDerivAt f L x) (hL : ∀ v : Vec3, L v = ⟪g, v⟫_ℝ) :
    gradScalar3 f x = g := by
  apply ext_inner_right ℝ; intro v; rw [inner_gradScalar3_left, hf.fderiv, hL]

private lemma quint_gradScalar3_quad_slot (c0 c1 a b1 b2 : ℝ) (v1 v2 x : Vec3) :
    gradScalar3 (fun y : Vec3 ↦ c0 + c1 * (a / 2 * ‖y‖ ^ 2 + b1 * ⟪y, v1⟫_ℝ + b2 * ⟪y, v2⟫_ℝ)) x =
      c1 • (a • x + b1 • v1 + b2 • v2) := by
  have hfn : (fun y : Vec3 ↦ c0 + c1 * (a / 2 * ‖y‖ ^ 2 + b1 * ⟪y, v1⟫_ℝ + b2 * ⟪y, v2⟫_ℝ)) =
      fun y : Vec3 ↦ c0 + c1 * (a / 2 * ⟪y, y⟫_ℝ + b1 * ⟪y, v1⟫_ℝ + b2 * ⟪y, v2⟫_ℝ) := by
    ext y; rw [real_inner_self_eq_norm_sq]
  have hd_sq := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (a / 2)
  have hd_1 := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_const v1 x)).const_mul b1
  have hd_2 := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_const v2 x)).const_mul b2
  have hsum : HasFDerivAt
      (fun y : Vec3 ↦ c0 + c1 * (a / 2 * ⟪y, y⟫_ℝ + b1 * ⟪y, v1⟫_ℝ + b2 * ⟪y, v2⟫_ℝ))
      (0 + c1 • ((a / 2) • ((fderivInnerCLM ℝ (x, x)).comp
          ((ContinuousLinearMap.id ℝ Vec3).prod (ContinuousLinearMap.id ℝ Vec3))) +
        b1 • ((fderivInnerCLM ℝ (x, v1)).comp
          ((ContinuousLinearMap.id ℝ Vec3).prod 0)) +
        b2 • ((fderivInnerCLM ℝ (x, v2)).comp
          ((ContinuousLinearMap.id ℝ Vec3).prod 0)))) x :=
    (hasFDerivAt_const c0 x).add (((hd_sq.add hd_1).add hd_2).const_mul c1)
  ext j
  rw [hfn, gradScalar3_apply, partialScalar3_def, hsum.fderiv]
  simp only [add_apply, zero_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    inner_zero_right, zero_add, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    conj_trivial, one_mul]
  ring

private lemma quint_psd3_diag_and_minor22 {A : Mat3} (hA : A.PosSemidef) :
    (∀ i : Fin 3, 0 ≤ A i i) ∧ ∀ i j : Fin 3, i ≠ j → 0 ≤ A i i * A j j - A i j ^ 2 := by
  rcases posSemidef_iff_inner_matAct.mp hA with ⟨hsymm, hquad⟩
  have hdiag : ∀ i : Fin 3, 0 ≤ A i i := fun i ↦ by
    simpa [EuclideanSpace.inner_single_left, matAct_apply] using
      hquad (EuclideanSpace.single i 1)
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
    rw [hfac] at ht
    nlinarith

private lemma quint_hasDerivAt_vec3_of_coords {u : ℝ → Vec3} {u' : Vec3} {t : ℝ}
    (hu : ∀ i : Fin 3, HasDerivAt (fun s ↦ u s i) (u' i) t) :
    HasDerivAt u u' t := by
  have hfn : u = fun s ↦ ∑ i : Fin 3, u s i • EuclideanSpace.single i (1 : ℝ) := by
    ext s j; simp [Pi.single_apply]
  have hu' : u' = ∑ i : Fin 3, u' i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  rw [hfn, hu']
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin 3)))
    (A := fun i s ↦ u s i • EuclideanSpace.single i (1 : ℝ))
    fun i _ ↦ (hu i).smul_const (EuclideanSpace.single i (1 : ℝ))
  convert hsum using 1; ext s j; simp

private lemma quint_differentiableAt_vec3_iff {u : ℝ → Vec3} {t : ℝ} :
    DifferentiableAt ℝ u t ↔ ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ u s i) t := by
  refine ⟨fun hu i ↦
      ((hasFDerivAt_coord3 i (u t)).comp_hasDerivAt t hu.hasDerivAt).differentiableAt,
    fun h ↦ (quint_hasDerivAt_vec3_of_coords
      (u' := WithLp.toLp 2 fun i ↦ deriv (fun s ↦ u s i) t)
      fun i ↦ (h i).hasDerivAt).differentiableAt⟩

private lemma quint_deriv_vec3_apply {u : ℝ → Vec3} {t : ℝ} (hu : DifferentiableAt ℝ u t)
    (i : Fin 3) :
    deriv u t i = deriv (fun s ↦ u s i) t :=
  (((hasFDerivAt_coord3 i (u t)).comp_hasDerivAt t hu.hasDerivAt).deriv).symm

/-! ### Section 5.3: Quintanilla Rate Equation and Coleman--Noll Reduction -/

/-- **Thermal-displacement derivation of Quintanilla's rate equation** (`\eqref{eq:Q}`,
`main.tex:1004-1012`): differentiating $\tau \dot{\mathbf{q}}_{\mathrm{R}} + \mathbf{q}_{\mathrm{R}}
= -\boldsymbol{\kappa}\nabla_{\mathrm{R}}\theta - \boldsymbol{\xi}\nabla_{\mathrm{R}}\alpha$
with respect to time when $\dot{\alpha} = \theta$ ($\partial_t \nabla_{\mathrm{R}}\alpha =
\nabla_{\mathrm{R}}\theta$) and $\tau, \boldsymbol{\xi}, \boldsymbol{\kappa}$ are constant yields
$\tau \ddot{\mathbf{q}}_{\mathrm{R}} + \dot{\mathbf{q}}_{\mathrm{R}} =
-\boldsymbol{\xi}\nabla_{\mathrm{R}}\theta - \boldsymbol{\kappa}\nabla_{\mathrm{R}}\dot{\theta}$. -/
theorem quintanilla_rate_from_thermal_displacement
    {qR qRdot gradθ gradα : ℝ → Vec3} {τ : ℝ} {ξ κ : Mat3} {t : ℝ}
    (hrel : ∀ s, τ • qRdot s + qR s = -matAct κ (gradθ s) - matAct ξ (gradα s))
    (hqR : DifferentiableAt ℝ qR t)
    (hqRdot : DifferentiableAt ℝ qRdot t)
    (hgradθ : DifferentiableAt ℝ gradθ t)
    (hgradα : HasDerivAt gradα (gradθ t) t) :
    τ • deriv qRdot t + deriv qR t =
      -matAct ξ (gradθ t) - matAct κ (deriv gradθ t) := by
  have hd_lhs : HasDerivAt (fun s ↦ τ • qRdot s + qR s) (τ • deriv qRdot t + deriv qR t) t :=
    (hqRdot.hasDerivAt.const_smul τ).add hqR.hasDerivAt
  have hdκ : HasDerivAt (fun s ↦ matAct κ (gradθ s)) (matAct κ (deriv gradθ t)) t :=
    ((quint_hasFDerivAt_matAct κ (gradθ t)).comp_hasDerivAt t hgradθ.hasDerivAt).congr_deriv
      (matAct_def κ (deriv gradθ t)).symm
  have hdξ : HasDerivAt (fun s ↦ matAct ξ (gradα s)) (matAct ξ (gradθ t)) t :=
    ((quint_hasFDerivAt_matAct ξ (gradα t)).comp_hasDerivAt t hgradα).congr_deriv
      (matAct_def ξ (gradθ t)).symm
  have hd_rhs : HasDerivAt (fun s ↦ -matAct κ (gradθ s) - matAct ξ (gradα s))
      (-matAct κ (deriv gradθ t) - matAct ξ (gradθ t)) t := hdκ.neg.sub hdξ
  have heq_fn : (fun s ↦ τ • qRdot s + qR s) = fun s ↦ -matAct κ (gradθ s) - matAct ξ (gradα s) :=
    funext hrel
  have hd_rhs' : HasDerivAt (fun s ↦ τ • qRdot s + qR s)
      (-matAct κ (deriv gradθ t) - matAct ξ (gradθ t)) t := by rwa [heq_fn]
  rw [hd_lhs.unique hd_rhs']; abel

/-- **Zero-$\tau$ recovery of Green--Naghdi Type III** (`main.tex:1013`): setting $\tau = 0$ in
Quintanilla's rate equation `\eqref{eq:Q}` recovers `\eqref{eq:GNIII}`
$\dot{\mathbf{q}}_{\mathrm{R}} = -\boldsymbol{\xi}\nabla_{\mathrm{R}}\theta -
\boldsymbol{\kappa}\nabla_{\mathrm{R}}\dot{\theta}$. -/
theorem quintanilla_zero_tau_gnIII (ξ κ : Mat3) (qRdot qRddot gradθ gradθdot : Vec3) :
    ((0 : ℝ) • qRddot + qRdot = -matAct ξ gradθ - matAct κ gradθdot) ↔
      qRdot = -matAct ξ gradθ - matAct κ gradθdot := by
  simp

/-- **Coleman--Noll reduction for the isotropic Quintanilla model** (`\eqref{eq:resQ0}` and
`\eqref{eq:redQ}`, `main.tex:1032-1040`): for $\tau \neq 0$ and $\rho_{\mathrm{R}} > 0$,
substituting $\ddot{\mathbf{q}}_{\mathrm{R}}$ from $\tau \ddot{\mathbf{q}}_{\mathrm{R}} +
\dot{\mathbf{q}}_{\mathrm{R}} = -\xi \nabla_{\mathrm{R}}\theta - \kappa \nabla_{\mathrm{R}}
\dot{\theta}$ into the reduced thermodynamic inequality holds for all
$\nabla_{\mathrm{R}}\dot{\theta} \in \mathbb{R}^3$ if and only if
$\partial_{\nabla_{\mathrm{R}}\theta}\psi = (\kappa/\tau)\partial_{\dot{\mathbf{q}}_{\mathrm{R}}}
\psi$ and the residual inequality in $(\mathbf{q}_{\mathrm{R}}, \dot{\mathbf{q}}_{\mathrm{R}},
\nabla_{\mathrm{R}}\theta)$ holds. -/
theorem quintanilla_coleman_noll_reduction
    {τ ξ κ ρR θ : ℝ} (hτ : τ ≠ 0) (hρR : 0 < ρR)
    (ψ : ℝ → Vec3 → Vec3 → Vec3 → ℝ) (qR qR_dot gradθ : Vec3) :
    let dq := gradScalar3 (fun q ↦ ψ θ q qR_dot gradθ) qR
    let dqd := gradScalar3 (fun qd ↦ ψ θ qR qd gradθ) qR_dot
    let dg := gradScalar3 (fun gr ↦ ψ θ qR qR_dot gr) gradθ
    (∀ qR_ddot gradθ_dot : Vec3,
      τ • qR_ddot + qR_dot = -ξ • gradθ - κ • gradθ_dot →
        ρR * ⟪dq, qR_dot⟫_ℝ + ρR * ⟪dqd, qR_ddot⟫_ℝ + ρR * ⟪dg, gradθ_dot⟫_ℝ +
          θ⁻¹ * ⟪qR, gradθ⟫_ℝ ≤ 0) ↔
      dg = (κ / τ) • dqd ∧
        0 ≤ ρR * ⟪τ⁻¹ • dqd - dq, qR_dot⟫_ℝ + ⟪(ξ / τ * ρR) • dqd - θ⁻¹ • qR, gradθ⟫_ℝ := by
  intro dq dqd dg
  let R : ℝ := ρR * ⟪dq - τ⁻¹ • dqd, qR_dot⟫_ℝ + ⟪θ⁻¹ • qR - (ξ / τ * ρR) • dqd, gradθ⟫_ℝ
  let V : Vec3 := dg - (κ / τ) • dqd
  have hsub : ∀ qR_ddot gradθ_dot : Vec3,
      τ • qR_ddot + qR_dot = -ξ • gradθ - κ • gradθ_dot →
        ρR * ⟪dq, qR_dot⟫_ℝ + ρR * ⟪dqd, qR_ddot⟫_ℝ + ρR * ⟪dg, gradθ_dot⟫_ℝ +
          θ⁻¹ * ⟪qR, gradθ⟫_ℝ = R + ρR * ⟪V, gradθ_dot⟫_ℝ := by
    intro qR_ddot gradθ_dot hQ
    have hqddot : qR_ddot = -τ⁻¹ • qR_dot - (ξ / τ) • gradθ - (κ / τ) • gradθ_dot := by
      ext i
      have hi := congrArg (fun w : Vec3 ↦ w i) hQ
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      field_simp [hτ] at hi ⊢; linarith
    rw [hqddot]; dsimp only [R, V]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]; ring
  have hR_flip : (0 ≤ ρR * ⟪τ⁻¹ • dqd - dq, qR_dot⟫_ℝ +
      ⟪(ξ / τ * ρR) • dqd - θ⁻¹ • qR, gradθ⟫_ℝ) ↔ R ≤ 0 := by
    dsimp only [R]
    have hneg : ρR * ⟪τ⁻¹ • dqd - dq, qR_dot⟫_ℝ +
        ⟪(ξ / τ * ρR) • dqd - θ⁻¹ • qR, gradθ⟫_ℝ =
        -(ρR * ⟪dq - τ⁻¹ • dqd, qR_dot⟫_ℝ + ⟪θ⁻¹ • qR - (ξ / τ * ρR) • dqd, gradθ⟫_ℝ) := by
      simp only [inner_sub_left, real_inner_smul_left]; ring
    rw [hneg]; constructor <;> intro h <;> linarith
  rw [hR_flip]
  constructor
  · intro hall
    have hlin : ∀ w : Vec3, R + ρR * ⟪V, w⟫_ℝ ≤ 0 := by
      intro w
      let qdd : Vec3 := -τ⁻¹ • qR_dot - (ξ / τ) • gradθ - (κ / τ) • w
      have hQ : τ • qdd + qR_dot = -ξ • gradθ - κ • w := by
        ext i; simp only [qdd, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hτ]; ring
      rw [← hsub qdd w hQ]; exact hall qdd w hQ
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
  · rintro ⟨hdg, hR⟩ qR_ddot gradθ_dot hQ
    rw [hsub qR_ddot gradθ_dot hQ]
    dsimp only [V]
    rw [sub_eq_zero.mpr hdg, inner_zero_left, mul_zero, add_zero]
    exact hR

/-! ### Quadratic Free-Energy Ansatz and $3 \times 3$ Dissipation Matrix (`\eqref{eq:psi_Q}`) -/

/-- Quadratic free-energy ansatz `\eqref{eq:psi_Q}` (`main.tex:1042`):
$\rho_{\mathrm{R}}\psi = \rho_{\mathrm{R}}\psi_0 + \tfrac{1}{2}\alpha_1
\|\mathbf{q}_{\mathrm{R}}\|^2
+ \tfrac{1}{2}\alpha_2 \|\dot{\mathbf{q}}_{\mathrm{R}}\|^2 + \tfrac{1}{2}\alpha_3
\|\nabla_{\mathrm{R}}\theta\|^2 + \gamma_1 \langle \dot{\mathbf{q}}_{\mathrm{R}},
\mathbf{q}_{\mathrm{R}} \rangle + \gamma_2 \langle \mathbf{q}_{\mathrm{R}},
\nabla_{\mathrm{R}}\theta \rangle + \gamma_3 \langle \dot{\mathbf{q}}_{\mathrm{R}},
\nabla_{\mathrm{R}}\theta \rangle$. -/
noncomputable def quintanillaQuadraticPsi (ρR ψ0 α1 α2 α3 γ1 γ2 γ3 : ℝ)
    (qR qR_dot gradθ : Vec3) : ℝ :=
  ψ0 + ρR⁻¹ * (α1 / 2 * ‖qR‖ ^ 2 + α2 / 2 * ‖qR_dot‖ ^ 2 + α3 / 2 * ‖gradθ‖ ^ 2 +
    γ1 * ⟪qR_dot, qR⟫_ℝ + γ2 * ⟪qR, gradθ⟫_ℝ + γ3 * ⟪qR_dot, gradθ⟫_ℝ)

lemma quintanillaQuadraticPsi_def (ρR ψ0 α1 α2 α3 γ1 γ2 γ3 : ℝ) (qR qR_dot gradθ : Vec3) :
    quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qR_dot gradθ =
      ψ0 + ρR⁻¹ * (α1 / 2 * ‖qR‖ ^ 2 + α2 / 2 * ‖qR_dot‖ ^ 2 + α3 / 2 * ‖gradθ‖ ^ 2 +
        γ1 * ⟪qR_dot, qR⟫_ℝ + γ2 * ⟪qR, gradθ⟫_ℝ + γ3 * ⟪qR_dot, gradθ⟫_ℝ) := by
  rfl

/-- Partial gradients $\rho_{\mathrm{R}}\partial_{\mathbf{q}_{\mathrm{R}}}\psi$,
$\rho_{\mathrm{R}}\partial_{\dot{\mathbf{q}}_{\mathrm{R}}}\psi$, and
$\rho_{\mathrm{R}}\partial_{\nabla_{\mathrm{R}}\theta}\psi$ (`main.tex:1045-1048`). -/
theorem quintanillaQuadraticPsi_gradients
    {ρR ψ0 α1 α2 α3 γ1 γ2 γ3 : ℝ} (hρR : ρR ≠ 0) (qR qR_dot gradθ : Vec3) :
    ρR • gradScalar3 (fun q ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 q qR_dot gradθ) qR =
        α1 • qR + γ1 • qR_dot + γ2 • gradθ ∧
      ρR • gradScalar3 (fun qd ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qd gradθ)
          qR_dot =
        γ1 • qR + α2 • qR_dot + γ3 • gradθ ∧
      ρR • gradScalar3 (fun gr ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qR_dot gr)
          gradθ =
        γ2 • qR + γ3 • qR_dot + α3 • gradθ := by
  have h1 : (fun q ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 q qR_dot gradθ) =
      fun q ↦ (ψ0 + ρR⁻¹ * (α2 / 2 * ‖qR_dot‖ ^ 2 + α3 / 2 * ‖gradθ‖ ^ 2 +
        γ3 * ⟪qR_dot, gradθ⟫_ℝ)) +
        ρR⁻¹ * (α1 / 2 * ‖q‖ ^ 2 + γ1 * ⟪q, qR_dot⟫_ℝ + γ2 * ⟪q, gradθ⟫_ℝ) := by
    ext q; rw [quintanillaQuadraticPsi_def, real_inner_comm qR_dot q]; ring
  have h2 : (fun qd ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qd gradθ) =
      fun qd ↦ (ψ0 + ρR⁻¹ * (α1 / 2 * ‖qR‖ ^ 2 + α3 / 2 * ‖gradθ‖ ^ 2 +
        γ2 * ⟪qR, gradθ⟫_ℝ)) +
        ρR⁻¹ * (α2 / 2 * ‖qd‖ ^ 2 + γ1 * ⟪qd, qR⟫_ℝ + γ3 * ⟪qd, gradθ⟫_ℝ) := by
    ext qd; rw [quintanillaQuadraticPsi_def]; ring
  have h3 : (fun gr ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qR_dot gr) =
      fun gr ↦ (ψ0 + ρR⁻¹ * (α1 / 2 * ‖qR‖ ^ 2 + α2 / 2 * ‖qR_dot‖ ^ 2 +
        γ1 * ⟪qR_dot, qR⟫_ℝ)) +
        ρR⁻¹ * (α3 / 2 * ‖gr‖ ^ 2 + γ2 * ⟪gr, qR⟫_ℝ + γ3 * ⟪gr, qR_dot⟫_ℝ) := by
    ext gr; rw [quintanillaQuadraticPsi_def, real_inner_comm qR gr, real_inner_comm qR_dot gr]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, quint_gradScalar3_quad_slot, smul_smul, mul_inv_cancel₀ hρR, one_smul]
  · rw [h2, quint_gradScalar3_quad_slot, smul_smul, mul_inv_cancel₀ hρR, one_smul]; abel
  · rw [h3, quint_gradScalar3_quad_slot, smul_smul, mul_inv_cancel₀ hρR, one_smul]; abel

/-- Parameter compatibility relations `\eqref{eq_Q}` (`main.tex:1052-1053`):
$\gamma_2 = (\kappa/\tau)\gamma_1$, $\gamma_3 = (\kappa/\tau)\alpha_2$,
$\alpha_3 = (\kappa/\tau)\gamma_3$. -/
theorem quintanilla_quadratic_parameter_relations
    {τ κ ρR ψ0 α1 α2 α3 γ1 γ2 γ3 : ℝ} (hρR : ρR ≠ 0) :
    (∀ qR qR_dot gradθ : Vec3,
      gradScalar3 (fun gr ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qR_dot gr) gradθ =
        (κ / τ) •
          gradScalar3 (fun qd ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qd gradθ)
            qR_dot) ↔
      γ2 = κ / τ * γ1 ∧ γ3 = κ / τ * α2 ∧ α3 = κ / τ * γ3 := by
  constructor
  · intro hall
    let e0 : Vec3 := EuclideanSpace.single 0 1
    have he0 : e0 0 = 1 := by simp [e0]
    have h_eq : ∀ qR qR_dot gradθ : Vec3,
        γ2 • qR + γ3 • qR_dot + α3 • gradθ = (κ / τ) • (γ1 • qR + α2 • qR_dot + γ3 • gradθ) := by
      intro qR qR_dot gradθ
      rcases quintanillaQuadraticPsi_gradients (ψ0 := ψ0) (α1 := α1) (α2 := α2) (α3 := α3)
        (γ1 := γ1) (γ2 := γ2) (γ3 := γ3) hρR qR qR_dot gradθ with ⟨_, hqd, hgr⟩
      rw [← hgr, hall qR qR_dot gradθ, smul_comm ρR, hqd]
    have h1 := congrArg (fun v : Vec3 ↦ v 0) (h_eq e0 0 0)
    have h2 := congrArg (fun v : Vec3 ↦ v 0) (h_eq 0 e0 0)
    have h3 := congrArg (fun v : Vec3 ↦ v 0) (h_eq 0 0 e0)
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, he0, mul_one,
      mul_zero, add_zero, zero_add] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨hγ2, hγ3, hα3⟩ qR qR_dot gradθ
    rcases quintanillaQuadraticPsi_gradients (ψ0 := ψ0) (α1 := α1) (α2 := α2) (α3 := α3)
      (γ1 := γ1) (γ2 := γ2) (γ3 := γ3) hρR qR qR_dot gradθ with ⟨_, hqd, hgr⟩
    have hmul : ρR • gradScalar3
        (fun gr ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qR_dot gr) gradθ =
        ρR • ((κ / τ) • gradScalar3
          (fun qd ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qd gradθ) qR_dot) := by
      rw [hgr, smul_comm ρR, hqd, hγ2, hα3, hγ3]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    ext i
    have hi := congrArg (fun v : Vec3 ↦ v i) hmul
    simp only [PiLp.smul_apply, smul_eq_mul] at hi ⊢
    exact mul_left_cancel₀ hρR hi

/-- Symmetric $3 \times 3$ dissipation matrix $A = (A_{ij})$ associated with the isotropic
Quintanilla model under the quadratic free-energy ansatz (`main.tex:1060-1065`). -/
noncomputable def quintanillaDissipationMatrix (τ ξ θ α1 α2 γ1 γ2 γ3 : ℝ) : Mat3 :=
  !![0,
     (γ1 / τ - α1) / 2,
     (-θ⁻¹ + ξ / τ * γ1) / 2;
     (γ1 / τ - α1) / 2,
     α2 / τ - γ1,
     (γ3 / τ - γ2 + ξ / τ * α2) / 2;
     (-θ⁻¹ + ξ / τ * γ1) / 2,
     (γ3 / τ - γ2 + ξ / τ * α2) / 2,
     ξ / τ * γ3]

lemma quintanillaDissipationMatrix_def (τ ξ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    quintanillaDissipationMatrix τ ξ θ α1 α2 γ1 γ2 γ3 =
      !![0,
         (γ1 / τ - α1) / 2,
         (-θ⁻¹ + ξ / τ * γ1) / 2;
         (γ1 / τ - α1) / 2,
         α2 / τ - γ1,
         (γ3 / τ - γ2 + ξ / τ * α2) / 2;
         (-θ⁻¹ + ξ / τ * γ1) / 2,
         (γ3 / τ - γ2 + ξ / τ * α2) / 2,
         ξ / τ * γ3] := by rfl

@[simp] lemma quintanillaDissipationMatrix_00 (τ ξ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    quintanillaDissipationMatrix τ ξ θ α1 α2 γ1 γ2 γ3 0 0 = 0 := by rfl

@[simp] lemma quintanillaDissipationMatrix_01 (τ ξ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    quintanillaDissipationMatrix τ ξ θ α1 α2 γ1 γ2 γ3 0 1 = (γ1 / τ - α1) / 2 := by rfl

@[simp] lemma quintanillaDissipationMatrix_02 (τ ξ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    quintanillaDissipationMatrix τ ξ θ α1 α2 γ1 γ2 γ3 0 2 = (-θ⁻¹ + ξ / τ * γ1) / 2 := by rfl

@[simp] lemma quintanillaDissipationMatrix_10 (τ ξ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    quintanillaDissipationMatrix τ ξ θ α1 α2 γ1 γ2 γ3 1 0 = (γ1 / τ - α1) / 2 := by rfl

@[simp] lemma quintanillaDissipationMatrix_11 (τ ξ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    quintanillaDissipationMatrix τ ξ θ α1 α2 γ1 γ2 γ3 1 1 = α2 / τ - γ1 := by rfl

@[simp] lemma quintanillaDissipationMatrix_12 (τ ξ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    quintanillaDissipationMatrix τ ξ θ α1 α2 γ1 γ2 γ3 1 2 =
      (γ3 / τ - γ2 + ξ / τ * α2) / 2 := by rfl

@[simp] lemma quintanillaDissipationMatrix_20 (τ ξ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    quintanillaDissipationMatrix τ ξ θ α1 α2 γ1 γ2 γ3 2 0 = (-θ⁻¹ + ξ / τ * γ1) / 2 := by rfl

@[simp] lemma quintanillaDissipationMatrix_21 (τ ξ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    quintanillaDissipationMatrix τ ξ θ α1 α2 γ1 γ2 γ3 2 1 =
      (γ3 / τ - γ2 + ξ / τ * α2) / 2 := by rfl

@[simp] lemma quintanillaDissipationMatrix_22 (τ ξ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    quintanillaDissipationMatrix τ ξ θ α1 α2 γ1 γ2 γ3 2 2 = ξ / τ * γ3 := by rfl

lemma quintanillaDissipationMatrix_isSymm (τ ξ θ α1 α2 γ1 γ2 γ3 : ℝ) :
    (quintanillaDissipationMatrix τ ξ θ α1 α2 γ1 γ2 γ3).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Quadratic form representation `\eqref{ineq_Q}` (`main.tex:1056-1059`) and positive
semidefiniteness equivalence on $(\mathbb{R}^3)^3$. -/
theorem quintanilla_quadratic_dissipation_form
    {τ ξ θ ρR ψ0 α1 α2 α3 γ1 γ2 γ3 : ℝ} (hρR : ρR ≠ 0) :
    let A := quintanillaDissipationMatrix τ ξ θ α1 α2 γ1 γ2 γ3
    (∀ qR qR_dot gradθ : Vec3,
      let dq := gradScalar3
        (fun q ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 q qR_dot gradθ) qR
      let dqd := gradScalar3
        (fun qd ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qd gradθ) qR_dot
      ρR * ⟪τ⁻¹ • dqd - dq, qR_dot⟫_ℝ + ⟪(ξ / τ * ρR) • dqd - θ⁻¹ • qR, gradθ⟫_ℝ =
        A 1 1 * ‖qR_dot‖ ^ 2 + A 2 2 * ‖gradθ‖ ^ 2 +
          2 * A 0 1 * ⟪qR_dot, qR⟫_ℝ + 2 * A 0 2 * ⟪qR, gradθ⟫_ℝ +
          2 * A 1 2 * ⟪qR_dot, gradθ⟫_ℝ) ∧
    ((∀ qR qR_dot gradθ : Vec3,
      0 ≤ A 1 1 * ‖qR_dot‖ ^ 2 + A 2 2 * ‖gradθ‖ ^ 2 +
        2 * A 0 1 * ⟪qR_dot, qR⟫_ℝ + 2 * A 0 2 * ⟪qR, gradθ⟫_ℝ +
        2 * A 1 2 * ⟪qR_dot, gradθ⟫_ℝ) ↔ A.PosSemidef) := by
  intro A
  have hform : ∀ qR qR_dot gradθ : Vec3,
      let dq := gradScalar3
        (fun q ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 q qR_dot gradθ) qR
      let dqd := gradScalar3
        (fun qd ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qd gradθ) qR_dot
      ρR * ⟪τ⁻¹ • dqd - dq, qR_dot⟫_ℝ + ⟪(ξ / τ * ρR) • dqd - θ⁻¹ • qR, gradθ⟫_ℝ =
        A 1 1 * ‖qR_dot‖ ^ 2 + A 2 2 * ‖gradθ‖ ^ 2 +
          2 * A 0 1 * ⟪qR_dot, qR⟫_ℝ + 2 * A 0 2 * ⟪qR, gradθ⟫_ℝ +
          2 * A 1 2 * ⟪qR_dot, gradθ⟫_ℝ := by
    intro qR qR_dot gradθ dq dqd
    rcases quintanillaQuadraticPsi_gradients (ψ0 := ψ0) (α1 := α1) (α2 := α2) (α3 := α3)
      (γ1 := γ1) (γ2 := γ2) (γ3 := γ3) hρR qR qR_dot gradθ with ⟨hdq, hdqd, _⟩
    have hdq' : dq = ρR⁻¹ • (α1 • qR + γ1 • qR_dot + γ2 • gradθ) := by
      rw [← hdq, smul_smul, inv_mul_cancel₀ hρR, one_smul]
    have hdqd' : dqd = ρR⁻¹ • (γ1 • qR + α2 • qR_dot + γ3 • gradθ) := by
      rw [← hdqd, smul_smul, inv_mul_cancel₀ hρR, one_smul]
    rw [hdq', hdqd']
    simp only [A, quintanillaDissipationMatrix_01, quintanillaDissipationMatrix_02,
      quintanillaDissipationMatrix_11, quintanillaDissipationMatrix_12,
      quintanillaDissipationMatrix_22, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm qR qR_dot, real_inner_comm gradθ qR,
      real_inner_comm gradθ qR_dot]
    field_simp [hρR]; ring
  have hsum_coord : ∀ qR qR_dot gradθ : Vec3,
      A 1 1 * ‖qR_dot‖ ^ 2 + A 2 2 * ‖gradθ‖ ^ 2 +
          2 * A 0 1 * ⟪qR_dot, qR⟫_ℝ + 2 * A 0 2 * ⟪qR, gradθ⟫_ℝ +
          2 * A 1 2 * ⟪qR_dot, gradθ⟫_ℝ =
        ∑ k : Fin 3, ⟪WithLp.toLp 2 ![qR k, qR_dot k, gradθ k],
          matAct A (WithLp.toLp 2 ![qR k, qR_dot k, gradθ k])⟫_ℝ := by
    intro qR qR_dot gradθ
    have h00 : A 0 0 = 0 := by simp [A]
    have h10 : A 1 0 = A 0 1 := by simp [A]
    have h20 : A 2 0 = A 0 2 := by simp [A]
    have h21 : A 2 1 = A 1 2 := by simp [A]
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three,
      matAct_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, h00, h10, h20, h21]
    ring
  refine ⟨hform, ?_⟩
  rw [posSemidef_iff_inner_matAct]
  constructor
  · intro hall
    refine ⟨quintanillaDissipationMatrix_isSymm τ ξ θ α1 α2 γ1 γ2 γ3, fun u ↦ ?_⟩
    let e0 : Vec3 := EuclideanSpace.single 0 1
    have h0 := hall (u 0 • e0) (u 1 • e0) (u 2 • e0)
    rw [hsum_coord, Fin.sum_univ_three] at h0
    have h_u : WithLp.toLp 2 ![(u 0 • e0) 0, (u 1 • e0) 0, (u 2 • e0) 0] = u := by
      ext i; fin_cases i <;> simp [e0]
    have h_z1 : WithLp.toLp 2 ![(u 0 • e0) 1, (u 1 • e0) 1, (u 2 • e0) 1] = 0 := by
      ext i; fin_cases i <;> simp [e0]
    have h_z2 : WithLp.toLp 2 ![(u 0 • e0) 2, (u 1 • e0) 2, (u 2 • e0) 2] = 0 := by
      ext i; fin_cases i <;> simp [e0]
    rw [h_u, h_z1, h_z2, matAct_zero_right, inner_zero_right, add_zero, add_zero] at h0
    exact h0
  · rintro ⟨_, hpsd⟩ qR qR_dot gradθ
    rw [hsum_coord]; exact Finset.sum_nonneg fun k _ ↦ hpsd _

/-- Principal $2 \times 2$ minors $d_3, d_2, d_1$ of `quintanillaDissipationMatrix`
(`main.tex:1068-1096`). -/
theorem quintanillaDissipationMatrix_minors
    {τ ξ κ θ α1 α2 γ1 γ2 γ3 : ℝ} (hτ : τ ≠ 0) (hξ : ξ ≠ 0) (hθ : θ ≠ 0) :
    let A := quintanillaDissipationMatrix τ ξ θ α1 α2 γ1 γ2 γ3
    (A 0 0 * A 1 1 - A 0 1 ^ 2 = -(1 / (4 * τ ^ 2)) * (γ1 - τ * α1) ^ 2) ∧
    (A 0 0 * A 2 2 - A 0 2 ^ 2 = -(1 / (4 * θ ^ 2 * τ ^ 2)) * (ξ * θ * γ1 - τ) ^ 2) ∧
    (γ1 = τ / (ξ * θ) → γ2 = κ / (ξ * θ) → γ3 = κ / τ * α2 →
      A 1 1 * A 2 2 - A 1 2 ^ 2 =
        -(1 / 4 : ℝ) * (κ / τ ^ 2 * α2 - κ / (ξ * θ) - ξ / τ * α2) ^ 2) := by
  intro A
  refine ⟨?_, ?_, fun hγ1 hγ2 hγ3 ↦ ?_⟩
  · simp only [A, quintanillaDissipationMatrix_00, quintanillaDissipationMatrix_11,
      quintanillaDissipationMatrix_01]
    field_simp [hτ]; ring
  · simp only [A, quintanillaDissipationMatrix_00, quintanillaDissipationMatrix_22,
      quintanillaDissipationMatrix_02]
    field_simp [hτ, hθ]; ring
  · simp only [A, quintanillaDissipationMatrix_11, quintanillaDissipationMatrix_22,
      quintanillaDissipationMatrix_12, hγ1, hγ2, hγ3]
    field_simp [hτ, hξ, hθ]; ring

/-! ### Sharp Proposition 5.3, Zero-$\kappa$ Branch Witness, and Anisotropic Consistency -/

/-- **Sharp isotropic thermodynamic consistency of Quintanilla's model** (`Proposition 5.3`,
`\label{qprop}`, `main.tex:1014-1020, 1099-1114`): for $\tau \neq 0$, $\rho_{\mathrm{R}} > 0$,
and $\theta > 0$, there exist quadratic free-energy parameters
$(\psi_0, \alpha_1, \alpha_2, \alpha_3, \gamma_1, \gamma_2, \gamma_3)$ satisfying the reduced
thermodynamic inequality along all isotropic Quintanilla processes if and only if $\xi \neq 0$ and
either ($\kappa = 0$ and $\tau\xi < 0$) or ($\kappa \neq 0$ and $\tau\xi < \kappa$) — equivalently
$\xi \neq 0$ and $\tau\xi < \kappa$. -/
theorem quintanilla_isotropic_quadratic_consistency_iff
    {τ ξ κ ρR θ : ℝ} (hτ : τ ≠ 0) (hρR : 0 < ρR) (hθ : 0 < θ) :
    (∃ ψ0 α1 α2 α3 γ1 γ2 γ3 : ℝ,
      ∀ qR qR_dot qR_ddot gradθ gradθ_dot : Vec3,
        τ • qR_ddot + qR_dot = -ξ • gradθ - κ • gradθ_dot →
          ρR * ⟪gradScalar3 (fun q ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 q qR_dot gradθ)
              qR, qR_dot⟫_ℝ +
            ρR * ⟪gradScalar3 (fun qd ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qd gradθ)
              qR_dot, qR_ddot⟫_ℝ +
            ρR * ⟪gradScalar3
                (fun gr ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qR_dot gr)
              gradθ, gradθ_dot⟫_ℝ +
            θ⁻¹ * ⟪qR, gradθ⟫_ℝ ≤ 0) ↔
      ξ ≠ 0 ∧ ((κ = 0 ∧ τ * ξ < 0) ∨ (κ ≠ 0 ∧ τ * ξ < κ)) := by
  have hρR0 : ρR ≠ 0 := ne_of_gt hρR
  have hθ0 : θ ≠ 0 := ne_of_gt hθ
  constructor
  · rintro ⟨ψ0, α1, α2, α3, γ1, γ2, γ3, hall⟩
    let Ψ : ℝ → Vec3 → Vec3 → Vec3 → ℝ :=
      fun _ q qd gr ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 q qd gr
    have hboth := fun qR qR_dot gradθ ↦
      (quintanilla_coleman_noll_reduction hτ hρR Ψ qR qR_dot gradθ).mp
        fun qdd gd hQ ↦ hall qR qR_dot qdd gradθ gd hQ
    obtain ⟨hγ2, hγ3, hα3⟩ :=
      (quintanilla_quadratic_parameter_relations hρR0).mp fun q qd gr ↦ (hboth q qd gr).1
    rcases quintanilla_quadratic_dissipation_form (τ := τ) (ξ := ξ) (θ := θ) (ψ0 := ψ0)
      (α1 := α1) (α2 := α2) (α3 := α3) (γ1 := γ1) (γ2 := γ2) (γ3 := γ3) hρR0 with
      ⟨hform, hpsd_iff⟩
    have hpsd : (quintanillaDissipationMatrix τ ξ θ α1 α2 γ1 γ2 γ3).PosSemidef :=
      hpsd_iff.mp fun q qd gr ↦ by rw [← hform q qd gr]; exact (hboth q qd gr).2
    rcases quint_psd3_diag_and_minor22 hpsd with ⟨hdiag, hmin⟩
    let A := quintanillaDissipationMatrix τ ξ θ α1 α2 γ1 γ2 γ3
    have hd3 : 0 ≤ A 0 0 * A 1 1 - A 0 1 ^ 2 := hmin 0 1 (by decide)
    have hd2 : 0 ≤ A 0 0 * A 2 2 - A 0 2 ^ 2 := hmin 0 2 (by decide)
    have hd1 : 0 ≤ A 1 1 * A 2 2 - A 1 2 ^ 2 := hmin 1 2 (by decide)
    have hA01 : A 0 1 = 0 := by
      simp only [A, quintanillaDissipationMatrix_00, zero_mul, zero_sub] at hd3
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have hA02 : A 0 2 = 0 := by
      simp only [A, quintanillaDissipationMatrix_00, zero_mul, zero_sub] at hd2
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have hξ0 : ξ ≠ 0 := by
      intro hξ_eq
      simp only [A, quintanillaDissipationMatrix_02, hξ_eq, zero_div, zero_mul, add_zero] at hA02
      exact inv_ne_zero hθ0 (by linarith)
    have hγ1 : γ1 = τ / (ξ * θ) := by
      simp only [A, quintanillaDissipationMatrix_02] at hA02
      have h1 : ξ / τ * γ1 = θ⁻¹ := by linarith
      field_simp [hτ, hξ0, hθ0] at h1 ⊢; linarith
    have hγ2' : γ2 = κ / (ξ * θ) := by rw [hγ2, hγ1]; field_simp [hτ, hξ0, hθ0]
    obtain ⟨_, _, hm1⟩ := quintanillaDissipationMatrix_minors (α1 := α1) (α2 := α2) (γ1 := γ1)
      (γ2 := γ2) (γ3 := γ3) (κ := κ) hτ hξ0 hθ0
    have hd1_eq := hm1 hγ1 hγ2' hγ3
    dsimp only [A] at hd1 hd1_eq
    rw [hd1_eq] at hd1
    have hbr_zero : κ / τ ^ 2 * α2 - κ / (ξ * θ) - ξ / τ * α2 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have hA11_nn : 0 ≤ α2 / τ - γ1 := by simpa [A] using hdiag 1
    refine ⟨hξ0, ?_⟩
    by_cases hκ0 : κ = 0
    · left
      have hα2_0 : α2 = 0 := by
        rw [hκ0, zero_div, zero_mul, zero_div, sub_zero, zero_sub, neg_eq_zero] at hbr_zero
        exact (mul_eq_zero.mp hbr_zero).resolve_left (div_ne_zero hξ0 hτ)
      rw [hα2_0, zero_div, zero_sub, hγ1] at hA11_nn
      have hτξ_ne : τ * ξ ≠ 0 := mul_ne_zero hτ hξ0
      have hpos_quot : 0 < -(τ / (ξ * θ)) :=
        lt_of_le_of_ne hA11_nn (by
          intro h0
          exact hτ ((div_eq_zero_iff.mp (neg_eq_zero.mp h0.symm)).resolve_right
            (mul_ne_zero hξ0 hθ0)))
      have hmul_pos := mul_pos hpos_quot (mul_pos (sq_pos_of_ne_zero hξ0) hθ)
      have hsimp : -(τ / (ξ * θ)) * (ξ ^ 2 * θ) = -(τ * ξ) := by field_simp [hξ0, hθ0]
      rw [hsimp] at hmul_pos
      exact ⟨hκ0, by linarith⟩
    · right
      have hdiff_ne : κ - τ * ξ ≠ 0 := by
        intro heq
        have hκ_eq : κ = τ * ξ := sub_eq_zero.mp heq
        rw [hκ_eq] at hbr_zero
        have hcancel : τ * ξ / τ ^ 2 * α2 - τ * ξ / (ξ * θ) - ξ / τ * α2 = -(τ / θ) := by
          field_simp [hτ, hξ0, hθ0]; ring
        rw [hcancel] at hbr_zero
        exact hτ ((div_eq_zero_iff.mp (neg_eq_zero.mp hbr_zero)).resolve_right hθ0)
      have hα2_eq : α2 = κ * τ ^ 2 / (ξ * θ * (κ - τ * ξ)) := by
        have hm := congrArg (fun z ↦ τ ^ 2 * (ξ * θ) * z) hbr_zero
        field_simp [hτ, hξ0, hθ0] at hm
        have hlin : (κ - τ * ξ) * (ξ * θ) * α2 = κ * τ ^ 2 := by linarith
        field_simp [hξ0, hθ0, hdiff_ne] at hlin ⊢; linarith
      have hA11_eq : α2 / τ - γ1 = τ ^ 2 / (θ * (κ - τ * ξ)) := by
        rw [hα2_eq, hγ1]; field_simp [hτ, hξ0, hθ0, hdiff_ne]; ring
      rw [hA11_eq] at hA11_nn
      have hpos_quot : 0 < τ ^ 2 / (θ * (κ - τ * ξ)) :=
        lt_of_le_of_ne hA11_nn (div_ne_zero (pow_ne_zero 2 hτ)
          (mul_ne_zero hθ0 hdiff_ne)).symm
      have hdenom_pos : 0 < θ * (κ - τ * ξ) :=
        (div_pos_iff_of_pos_left (sq_pos_of_ne_zero hτ)).mp hpos_quot
      have hk_gt : 0 < κ - τ * ξ := pos_of_mul_pos_right hdenom_pos (le_of_lt hθ)
      exact ⟨hκ0, by linarith⟩
  · rintro ⟨hξ0, hcases⟩
    rcases hcases with ⟨rfl, hτξ_neg⟩ | ⟨hκ0, hτξ_lt⟩
    · refine ⟨0, (ξ * θ)⁻¹, 0, 0, τ / (ξ * θ), 0, 0, fun qR qR_dot qR_ddot gradθ gradθ_dot hQ ↦ ?_⟩
      let Ψ : ℝ → Vec3 → Vec3 → Vec3 → ℝ :=
        fun _ q qd gr ↦ quintanillaQuadraticPsi ρR 0 (ξ * θ)⁻¹ 0 0 (τ / (ξ * θ)) 0 0 q qd gr
      refine (quintanilla_coleman_noll_reduction hτ hρR Ψ qR qR_dot gradθ).mpr ⟨?_, ?_⟩
        qR_ddot gradθ_dot hQ
      · exact (quintanilla_quadratic_parameter_relations hρR0).mpr ⟨by simp, by simp, by simp⟩
          qR qR_dot gradθ
      · rcases quintanilla_quadratic_dissipation_form (τ := τ) (ξ := ξ) (θ := θ) (ψ0 := 0)
          (α1 := (ξ * θ)⁻¹) (α2 := 0) (α3 := 0) (γ1 := τ / (ξ * θ)) (γ2 := 0) (γ3 := 0) hρR0 with
          ⟨hform, _⟩
        rw [hform]
        simp only [quintanillaDissipationMatrix_01, quintanillaDissipationMatrix_02,
          quintanillaDissipationMatrix_11, quintanillaDissipationMatrix_12,
          quintanillaDissipationMatrix_22]
        have h01 : (τ / (ξ * θ) / τ - (ξ * θ)⁻¹) / 2 = 0 := by field_simp [hτ, hξ0, hθ0]; ring
        have h02 : (-θ⁻¹ + ξ / τ * (τ / (ξ * θ))) / 2 = 0 := by field_simp [hτ, hξ0, hθ0]; ring
        rw [h01, h02]
        simp only [zero_div, zero_mul, mul_zero, zero_sub, neg_zero, add_zero]
        have hneg_pos : 0 < -(τ * ξ) := by linarith
        have hcoeff_pos : 0 < -(τ / (ξ * θ)) := by
          have h1 : -(τ / (ξ * θ)) = -(τ * ξ) / (ξ ^ 2 * θ) := by field_simp [hξ0, hθ0]
          rw [h1]; exact div_pos hneg_pos (mul_pos (sq_pos_of_ne_zero hξ0) hθ)
        exact mul_nonneg (le_of_lt hcoeff_pos) (sq_nonneg _)
    · have hdiff_pos : 0 < κ - τ * ξ := by linarith
      have hdiff_ne : κ - τ * ξ ≠ 0 := ne_of_gt hdiff_pos
      let α1 : ℝ := (ξ * θ)⁻¹
      let γ1 : ℝ := τ / (ξ * θ)
      let γ2 : ℝ := κ / (ξ * θ)
      let α2 : ℝ := κ * τ ^ 2 / (ξ * θ * (κ - τ * ξ))
      let γ3 : ℝ := κ ^ 2 * τ / (ξ * θ * (κ - τ * ξ))
      let α3 : ℝ := κ ^ 3 / (ξ * θ * (κ - τ * ξ))
      refine ⟨0, α1, α2, α3, γ1, γ2, γ3, fun qR qR_dot qR_ddot gradθ gradθ_dot hQ ↦ ?_⟩
      let Ψ : ℝ → Vec3 → Vec3 → Vec3 → ℝ :=
        fun _ q qd gr ↦ quintanillaQuadraticPsi ρR 0 α1 α2 α3 γ1 γ2 γ3 q qd gr
      refine (quintanilla_coleman_noll_reduction hτ hρR Ψ qR qR_dot gradθ).mpr ⟨?_, ?_⟩
        qR_ddot gradθ_dot hQ
      · refine (quintanilla_quadratic_parameter_relations hρR0).mpr ⟨?_, ?_, ?_⟩ qR qR_dot gradθ
        · dsimp only [γ2, γ1]; field_simp [hτ, hξ0, hθ0]
        · dsimp only [γ3, α2]; field_simp [hτ, hξ0, hθ0, hdiff_ne]
        · dsimp only [α3, γ3]; field_simp [hτ, hξ0, hθ0, hdiff_ne]
      · rcases quintanilla_quadratic_dissipation_form (τ := τ) (ξ := ξ) (θ := θ) (ψ0 := 0)
          (α1 := α1) (α2 := α2) (α3 := α3) (γ1 := γ1) (γ2 := γ2) (γ3 := γ3) hρR0 with
          ⟨hform, _⟩
        rw [hform]
        simp only [quintanillaDissipationMatrix_01, quintanillaDissipationMatrix_02,
          quintanillaDissipationMatrix_11, quintanillaDissipationMatrix_12,
          quintanillaDissipationMatrix_22]
        have h01 : (γ1 / τ - α1) / 2 = 0 := by
          dsimp only [γ1, α1]; field_simp [hτ, hξ0, hθ0]; ring
        have h02 : (-θ⁻¹ + ξ / τ * γ1) / 2 = 0 := by
          dsimp only [γ1]; field_simp [hτ, hξ0, hθ0]; ring
        have h11 : α2 / τ - γ1 = τ ^ 2 / (θ * (κ - τ * ξ)) := by
          dsimp only [α2, γ1]; field_simp [hτ, hξ0, hθ0, hdiff_ne]; ring
        have h22 : ξ / τ * γ3 = κ ^ 2 / (θ * (κ - τ * ξ)) := by
          dsimp only [γ3]; field_simp [hτ, hξ0, hθ0, hdiff_ne]
        have h12 : (γ3 / τ - γ2 + ξ / τ * α2) / 2 = κ * τ / (θ * (κ - τ * ξ)) := by
          dsimp only [γ3, γ2, α2]; field_simp [hτ, hξ0, hθ0, hdiff_ne]; ring
        rw [h01, h02, h11, h22, h12]
        have hsq : τ ^ 2 / (θ * (κ - τ * ξ)) * ‖qR_dot‖ ^ 2 +
            κ ^ 2 / (θ * (κ - τ * ξ)) * ‖gradθ‖ ^ 2 + 2 * 0 * ⟪qR_dot, qR⟫_ℝ +
            2 * 0 * ⟪qR, gradθ⟫_ℝ + 2 * (κ * τ / (θ * (κ - τ * ξ))) * ⟪qR_dot, gradθ⟫_ℝ =
            (θ * (κ - τ * ξ))⁻¹ * ‖τ • qR_dot + κ • gradθ‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq (τ • qR_dot + κ • gradθ), inner_add_left,
            inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
            real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
            real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm gradθ qR_dot]
          field_simp [hθ0, hdiff_ne]; ring
        rw [hsq]
        exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (le_of_lt hθ) (le_of_lt hdiff_pos)))
          (sq_nonneg _)

/-- **Genuine counterexample for the zero-$\kappa$ branch (`main.tex:1099-1114`)**: for $\tau = 1$,
$\xi = -1$, and $\kappa = 0$, the nonzero-conductivity regime $\kappa \neq 0 \land \kappa > \tau\xi$
(`main.tex:1114`) fails because $\kappa = 0$, yet Branch (i) ($\kappa = 0 \land \tau\xi < 0$) holds
and admits the explicit quadratic free energy with $\alpha_1 = \gamma_1 = -\theta^{-1}$ and
$\alpha_2 = \alpha_3 = \gamma_2 = \gamma_3 = 0$, yielding nonnegative dissipation
$\theta^{-1} \|\dot{\mathbf{q}}_{\mathrm{R}}\|^2 \ge 0$. -/
theorem counterexample_quintanilla_zero_kappa_branch :
    let τ : ℝ := 1
    let ξ : ℝ := -1
    let κ : ℝ := 0
    τ ≠ 0 ∧ ξ ≠ 0 ∧ ¬ (κ ≠ 0 ∧ τ * ξ < κ) ∧ (κ = 0 ∧ τ * ξ < 0) ∧
      ∀ {ρR θ : ℝ}, 0 < ρR → 0 < θ →
        ∃ ψ0 α1 α2 α3 γ1 γ2 γ3 : ℝ,
          ∀ qR qR_dot qR_ddot gradθ gradθ_dot : Vec3,
            τ • qR_ddot + qR_dot = -ξ • gradθ - κ • gradθ_dot →
              ρR * ⟪gradScalar3
                  (fun q ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 q qR_dot gradθ) qR,
                  qR_dot⟫_ℝ +
                ρR * ⟪gradScalar3
                  (fun qd ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qd gradθ) qR_dot,
                  qR_ddot⟫_ℝ +
                ρR * ⟪gradScalar3
                  (fun gr ↦ quintanillaQuadraticPsi ρR ψ0 α1 α2 α3 γ1 γ2 γ3 qR qR_dot gr) gradθ,
                  gradθ_dot⟫_ℝ +
                θ⁻¹ * ⟪qR, gradθ⟫_ℝ ≤ 0 := by
  intro τ ξ κ
  refine ⟨by norm_num, by norm_num, fun ⟨h, _⟩ ↦ h rfl, ⟨rfl, by norm_num⟩, fun hρR hθ ↦ ?_⟩
  exact (quintanilla_isotropic_quadratic_consistency_iff (by norm_num) hρR hθ).mpr
    ⟨by norm_num, Or.inl ⟨rfl, by norm_num⟩⟩

/-- Anisotropic Helmholtz free energy density $\psi$ for Quintanilla's rate-type heat conductor
(`main.tex:1125-1128`), written with the symmetric kernel $\mathbf{M} = \boldsymbol{\xi}^{-1} +
\tau(\boldsymbol{\kappa} - \tau\boldsymbol{\xi})^{-1}$ (which coincides with
$\boldsymbol{\kappa}(\boldsymbol{\kappa} - \tau\boldsymbol{\xi})^{-1}\boldsymbol{\xi}^{-1}$
whenever $\boldsymbol{\kappa}$ and $\boldsymbol{\xi}$ commute). -/
noncomputable def quintanillaAnisotropicFreeEnergy
    (ρR τ : ℝ) (ψ₀ : ℝ → ℝ) (ξ κ : Mat3) (θ : ℝ) (qR qR_dot gradθ : Vec3) : ℝ :=
  let w := τ • qR_dot + matAct κ gradθ
  let M := ξ⁻¹ + τ • (κ - τ • ξ)⁻¹
  ψ₀ θ + (2 * ρR * θ)⁻¹ * (⟪w, matAct M w⟫_ℝ +
    ⟪qR + (2 : ℝ) • w, matAct ξ⁻¹ qR⟫_ℝ)

lemma quintanillaAnisotropicFreeEnergy_def
    (ρR τ : ℝ) (ψ₀ : ℝ → ℝ) (ξ κ : Mat3) (θ : ℝ) (qR qR_dot gradθ : Vec3) :
    quintanillaAnisotropicFreeEnergy ρR τ ψ₀ ξ κ θ qR qR_dot gradθ =
      let w := τ • qR_dot + matAct κ gradθ
      let M := ξ⁻¹ + τ • (κ - τ • ξ)⁻¹
      ψ₀ θ + (2 * ρR * θ)⁻¹ * (⟪w, matAct M w⟫_ℝ +
        ⟪qR + (2 : ℝ) • w, matAct ξ⁻¹ qR⟫_ℝ) := by rfl

/-- Anisotropic entropy production density $\sigma$ associated with
`quintanillaAnisotropicFreeEnergy` (`main.tex:1119-1120`). -/
noncomputable def quintanillaAnisotropicEntropyProd
    (ρR τ : ℝ) (ξ κ : Mat3) (θ : ℝ) (qR_dot gradθ : Vec3) : ℝ :=
  let w := τ • qR_dot + matAct κ gradθ
  (ρR * θ ^ 2)⁻¹ * ⟪w, matAct (κ - τ • ξ)⁻¹ w⟫_ℝ

lemma quintanillaAnisotropicEntropyProd_def
    (ρR τ : ℝ) (ξ κ : Mat3) (θ : ℝ) (qR_dot gradθ : Vec3) :
    quintanillaAnisotropicEntropyProd ρR τ ξ κ θ qR_dot gradθ =
      let w := τ • qR_dot + matAct κ gradθ
      (ρR * θ ^ 2)⁻¹ * ⟪w, matAct (κ - τ • ξ)⁻¹ w⟫_ℝ := by rfl

/-- **Anisotropic Quintanilla thermodynamic consistency and $\tau = 0$ GN III recovery**
(`main.tex:1117-1129`): for $\rho_{\mathrm{R}} > 0$, $\theta > 0$, $\boldsymbol{\xi} \in
\mathrm{Sym}^*$, and $\boldsymbol{\kappa} - \tau\boldsymbol{\xi} \in \mathrm{Sym}^+$,
`quintanillaAnisotropicFreeEnergy` and `quintanillaAnisotropicEntropyProd` satisfy
the reduced dissipation equation `\eqref{eq:ine1}` with $\sigma \ge 0$ along every solution of
`\eqref{eq:Q}`, and setting $\tau = 0$ recovers `gnIIIFreeEnergy` and `gnIIIEntropyProd`. -/
theorem quintanilla_anisotropic_consistency
    {ρR τ θ : ℝ} {ψ₀ : ℝ → ℝ} {ξ κ : Mat3}
    (hρR : 0 < ρR) (hθ : 0 < θ)
    (hξ : IsSymmNonSingular ξ) (hκτξ : (κ - τ • ξ).PosDef) :
    (∀ qR qR_dot qR_ddot gradθ gradθ_dot : Vec3,
      τ • qR_ddot + qR_dot = -matAct ξ gradθ - matAct κ gradθ_dot →
        ρR * ⟪gradScalar3
            (fun q ↦ quintanillaAnisotropicFreeEnergy ρR τ ψ₀ ξ κ θ q qR_dot gradθ) qR,
            qR_dot⟫_ℝ +
          ρR * ⟪gradScalar3
            (fun qd ↦ quintanillaAnisotropicFreeEnergy ρR τ ψ₀ ξ κ θ qR qd gradθ) qR_dot,
            qR_ddot⟫_ℝ +
          ρR * ⟪gradScalar3
            (fun gr ↦ quintanillaAnisotropicFreeEnergy ρR τ ψ₀ ξ κ θ qR qR_dot gr) gradθ,
            gradθ_dot⟫_ℝ +
          θ⁻¹ * ⟪qR, gradθ⟫_ℝ =
            -ρR * θ * quintanillaAnisotropicEntropyProd ρR τ ξ κ θ qR_dot gradθ ∧
        0 ≤ quintanillaAnisotropicEntropyProd ρR τ ξ κ θ qR_dot gradθ) ∧
    (τ = 0 → ∀ qR qR_dot gradθ : Vec3,
      quintanillaAnisotropicFreeEnergy ρR τ ψ₀ ξ κ θ qR qR_dot gradθ =
        gnIIIFreeEnergy ρR ψ₀ ξ κ θ qR gradθ ∧
      quintanillaAnisotropicEntropyProd ρR τ ξ κ θ qR_dot gradθ =
        gnIIIEntropyProd ρR κ θ gradθ) := by
  have hρR0 : ρR ≠ 0 := ne_of_gt hρR
  have hθ0 : θ ≠ 0 := ne_of_gt hθ
  have hκτξ_ns := posDef_isSymmNonSingular hκτξ
  have hκ : κ.IsSymm := by
    have hsum : κ = (κ - τ • ξ) + τ • ξ := by abel
    rw [hsum]
    exact hκτξ_ns.isSymm.add (hξ.isSymm.smul τ)
  let M : Mat3 := ξ⁻¹ + τ • (κ - τ • ξ)⁻¹
  have hM_symm : M.IsSymm := hξ.inv.isSymm.add (hκτξ_ns.inv.isSymm.smul τ)
  refine ⟨fun qR qR_dot qR_ddot gradθ gradθ_dot hQ ↦ ?_, fun hτ0 qR qR_dot gradθ ↦ ?_⟩
  · let w : Vec3 := τ • qR_dot + matAct κ gradθ
    let c : ℝ := (2 * ρR * θ)⁻¹
    have hgrad_q : gradScalar3
        (fun q ↦ quintanillaAnisotropicFreeEnergy ρR τ ψ₀ ξ κ θ q qR_dot gradθ) qR =
        (2 * c) • (matAct ξ⁻¹ qR + matAct ξ⁻¹ w) := by
      have hfn : (fun q ↦ quintanillaAnisotropicFreeEnergy ρR τ ψ₀ ξ κ θ q qR_dot gradθ) =
          fun q ↦ (ψ₀ θ + c * ⟪w, matAct M w⟫_ℝ) + c * ⟪q + (2 : ℝ) • w, matAct ξ⁻¹ q⟫_ℝ := by
        ext q; rw [quintanillaAnisotropicFreeEnergy_def]; dsimp only [w, M, c]; ring
      rw [hfn]
      have h2 := (hasFDerivAt_const (ψ₀ θ + c * ⟪w, matAct M w⟫_ℝ) qR).add
        ((((hasFDerivAt_id qR).add_const ((2 : ℝ) • w)).inner ℝ
          (quint_hasFDerivAt_matAct ξ⁻¹ qR)).const_mul c)
      refine quint_gradScalar3_eq_of_hasFDerivAt h2 fun v ↦ ?_
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
        LinearMap.coe_toContinuousLinearMap', smul_eq_mul, zero_add]
      dsimp only [id]
      rw [← matAct_def ξ⁻¹ v, inner_add_left, real_inner_smul_left,
        ← inner_matAct_symm hξ.inv.isSymm qR v, ← inner_matAct_symm hξ.inv.isSymm w v,
        real_inner_comm (matAct ξ⁻¹ qR) v, real_inner_smul_left, inner_add_left]
      ring
    have hgrad_qd : gradScalar3
        (fun qd ↦ quintanillaAnisotropicFreeEnergy ρR τ ψ₀ ξ κ θ qR qd gradθ) qR_dot =
        (2 * c * τ) • (matAct M w + matAct ξ⁻¹ qR) := by
      have hfn : (fun qd ↦ quintanillaAnisotropicFreeEnergy ρR τ ψ₀ ξ κ θ qR qd gradθ) =
          fun qd ↦ ψ₀ θ + c * (⟪τ • qd + matAct κ gradθ, matAct M (τ • qd + matAct κ gradθ)⟫_ℝ +
            ⟪qR + (2 : ℝ) • (τ • qd + matAct κ gradθ), matAct ξ⁻¹ qR⟫_ℝ) := by
        ext qd; rw [quintanillaAnisotropicFreeEnergy_def]
      rw [hfn]
      have hw_fd : HasFDerivAt (fun qd : Vec3 ↦ τ • qd + matAct κ gradθ)
          (τ • ContinuousLinearMap.id ℝ Vec3) qR_dot :=
        ((hasFDerivAt_id qR_dot).const_smul τ).add_const (matAct κ gradθ)
      have hMw_fd := (quint_hasFDerivAt_matAct M w).comp qR_dot hw_fd
      have hterm1 := hw_fd.inner ℝ hMw_fd
      have hterm2 := ((hw_fd.const_smul (2 : ℝ)).const_add qR).inner ℝ
        (hasFDerivAt_const (matAct ξ⁻¹ qR) qR_dot)
      have hfull := (hasFDerivAt_const (ψ₀ θ) qR_dot).add ((hterm1.add hterm2).const_mul c)
      refine quint_gradScalar3_eq_of_hasFDerivAt hfull fun v ↦ ?_
      simp only [add_apply, zero_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
        LinearMap.coe_toContinuousLinearMap', Function.comp_apply, smul_eq_mul, zero_add,
        inner_zero_right]
      change c * (⟪w, Matrix.toEuclideanLin M (τ • v)⟫_ℝ + ⟪τ • v, matAct M w⟫_ℝ +
          ⟪(2 : ℝ) • (τ • v), matAct ξ⁻¹ qR⟫_ℝ) = _
      rw [← matAct_def M (τ • v), matAct_smul_right, real_inner_smul_right,
        ← inner_matAct_symm hM_symm w v, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_comm (matAct M w) v, real_inner_comm (matAct ξ⁻¹ qR) v,
        real_inner_smul_left, inner_add_left]
      ring
    have hgrad_gr : gradScalar3
        (fun gr ↦ quintanillaAnisotropicFreeEnergy ρR τ ψ₀ ξ κ θ qR qR_dot gr) gradθ =
        (2 * c) • matAct κ (matAct M w + matAct ξ⁻¹ qR) := by
      have hfn : (fun gr ↦ quintanillaAnisotropicFreeEnergy ρR τ ψ₀ ξ κ θ qR qR_dot gr) =
          fun gr ↦ ψ₀ θ + c * (⟪τ • qR_dot + matAct κ gr, matAct M (τ • qR_dot + matAct κ gr)⟫_ℝ +
            ⟪qR + (2 : ℝ) • (τ • qR_dot + matAct κ gr), matAct ξ⁻¹ qR⟫_ℝ) := by
        ext gr; rw [quintanillaAnisotropicFreeEnergy_def]
      rw [hfn]
      have hw_fd : HasFDerivAt (fun gr : Vec3 ↦ τ • qR_dot + matAct κ gr)
          (Matrix.toEuclideanLin κ).toContinuousLinearMap gradθ :=
        (quint_hasFDerivAt_matAct κ gradθ).const_add (τ • qR_dot)
      have hMw_fd := (quint_hasFDerivAt_matAct M w).comp gradθ hw_fd
      have hterm1 := hw_fd.inner ℝ hMw_fd
      have hterm2 := ((hw_fd.const_smul (2 : ℝ)).const_add qR).inner ℝ
        (hasFDerivAt_const (matAct ξ⁻¹ qR) gradθ)
      have hfull := (hasFDerivAt_const (ψ₀ θ) gradθ).add ((hterm1.add hterm2).const_mul c)
      refine quint_gradScalar3_eq_of_hasFDerivAt hfull fun v ↦ ?_
      simp only [add_apply, zero_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
        LinearMap.coe_toContinuousLinearMap', Function.comp_apply, smul_eq_mul, zero_add,
        inner_zero_right]
      change c * (⟪w, Matrix.toEuclideanLin M (Matrix.toEuclideanLin κ v)⟫_ℝ +
          ⟪Matrix.toEuclideanLin κ v, matAct M w⟫_ℝ +
          ⟪(2 : ℝ) • Matrix.toEuclideanLin κ v, matAct ξ⁻¹ qR⟫_ℝ) = _
      rw [← matAct_def κ v, ← matAct_def M (matAct κ v), ← inner_matAct_symm hM_symm w (matAct κ v),
        real_inner_smul_left, real_inner_comm (matAct κ v) (matAct M w),
        inner_matAct_symm hκ v (matAct M w), inner_matAct_symm hκ v (matAct ξ⁻¹ qR),
        real_inner_comm (matAct κ (matAct M w)) v, real_inner_comm (matAct κ (matAct ξ⁻¹ qR)) v,
        real_inner_smul_left, matAct_add_right κ (matAct M w) (matAct ξ⁻¹ qR), inner_add_left]
      ring
    have h2c' : ρR * 2 * c = θ⁻¹ := by dsimp only [c]; field_simp [hρR0, hθ0]
    have hM_diff : matAct ξ⁻¹ w - matAct M w = -τ • matAct (κ - τ • ξ)⁻¹ w := by
      dsimp only [M]; rw [matAct_add_left, matAct_smul_left, neg_smul]; abel
    have hM_ξ : matAct M (matAct ξ gradθ) = matAct (κ - τ • ξ)⁻¹ (matAct κ gradθ) := by
      have hmat : M * ξ = (κ - τ • ξ)⁻¹ * κ := by
        dsimp only [M]
        calc (ξ⁻¹ + τ • (κ - τ • ξ)⁻¹) * ξ
            = ξ⁻¹ * ξ + τ • ((κ - τ • ξ)⁻¹ * ξ) := by rw [add_mul, smul_mul_assoc]
          _ = 1 + (κ - τ • ξ)⁻¹ * (τ • ξ) := by rw [hξ.inv_mul_cancel, mul_smul_comm]
          _ = (κ - τ • ξ)⁻¹ * ((κ - τ • ξ) + τ • ξ) := by
              rw [mul_add, hκτξ_ns.inv_mul_cancel]
          _ = (κ - τ • ξ)⁻¹ * κ := by congr 1; abel
      rw [← matAct_mul, hmat, matAct_mul]
    refine ⟨?_, ?_⟩
    · rw [hgrad_q, hgrad_qd, hgrad_gr, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left]
      simp only [← mul_assoc, h2c']
      have hqd_combine : θ⁻¹ * τ * ⟪matAct M w + matAct ξ⁻¹ qR, qR_ddot⟫_ℝ =
          θ⁻¹ * ⟪matAct M w + matAct ξ⁻¹ qR, τ • qR_ddot⟫_ℝ := by
        rw [real_inner_smul_right]; ring
      have hτqdd : τ • qR_ddot = -qR_dot - matAct ξ gradθ - matAct κ gradθ_dot := by
        rw [eq_sub_of_add_eq hQ]; abel
      rw [hqd_combine, hτqdd, inner_matAct_symm hκ (matAct M w + matAct ξ⁻¹ qR) gradθ_dot]
      simp only [inner_add_left, inner_sub_right, inner_neg_right]
      have hξ_cancel : ⟪matAct ξ⁻¹ qR, matAct ξ gradθ⟫_ℝ = ⟪qR, gradθ⟫_ℝ := by
        rw [inner_matAct_symm hξ.inv.isSymm, ← matAct_mul, hξ.inv_mul_cancel, matAct_one]
      rw [hξ_cancel]
      have hrem : ⟪matAct ξ⁻¹ w, qR_dot⟫_ℝ - ⟪matAct M w, qR_dot⟫_ℝ -
          ⟪matAct M w, matAct ξ gradθ⟫_ℝ = -⟪w, matAct (κ - τ • ξ)⁻¹ w⟫_ℝ := by
        have h1 : ⟪matAct ξ⁻¹ w, qR_dot⟫_ℝ - ⟪matAct M w, qR_dot⟫_ℝ =
            ⟪matAct ξ⁻¹ w - matAct M w, qR_dot⟫_ℝ := (inner_sub_left _ _ _).symm
        have h2 : ⟪matAct M w, matAct ξ gradθ⟫_ℝ =
            ⟪w, matAct (κ - τ • ξ)⁻¹ (matAct κ gradθ)⟫_ℝ := by
          rw [inner_matAct_symm hM_symm w (matAct ξ gradθ), hM_ξ]
        have h3 : ⟪w, matAct (κ - τ • ξ)⁻¹ w⟫_ℝ =
            τ * ⟪w, matAct (κ - τ • ξ)⁻¹ qR_dot⟫_ℝ +
              ⟪w, matAct (κ - τ • ξ)⁻¹ (matAct κ gradθ)⟫_ℝ := by
          dsimp only [w]
          rw [matAct_add_right, matAct_smul_right, inner_add_right, real_inner_smul_right]
        rw [h1, hM_diff, real_inner_smul_left,
          inner_matAct_symm hκτξ_ns.inv.isSymm w qR_dot, h2, h3]
        ring
      have hσ_eq : -ρR * θ * quintanillaAnisotropicEntropyProd ρR τ ξ κ θ qR_dot gradθ =
          θ⁻¹ * (-⟪w, matAct (κ - τ • ξ)⁻¹ w⟫_ℝ) := by
        rw [quintanillaAnisotropicEntropyProd_def]; dsimp only [w]; field_simp [hρR0, hθ0]
      rw [hσ_eq, ← hrem]
      ring
    · rw [quintanillaAnisotropicEntropyProd_def]
      exact mul_nonneg (inv_nonneg.mpr (by positivity))
        ((posSemidef_iff_inner_matAct.mp (posDef_inv hκτξ).posSemidef).2 _)
  · rw [hτ0]
    refine ⟨?_, ?_⟩
    · simp only [quintanillaAnisotropicFreeEnergy_def, gnIIIFreeEnergy_def, zero_smul, zero_add,
        add_zero]
      have hinner_eq : ⟪matAct κ gradθ, matAct ξ⁻¹ (matAct κ gradθ)⟫_ℝ +
          ⟪qR + (2 : ℝ) • matAct κ gradθ, matAct ξ⁻¹ qR⟫_ℝ =
          ⟪qR + matAct κ gradθ, matAct ξ⁻¹ (qR + matAct κ gradθ)⟫_ℝ := by
        simp only [matAct_add_right, inner_add_left, inner_add_right, real_inner_smul_left]
        rw [← inner_matAct_symm hξ.inv.isSymm qR (matAct κ gradθ),
          real_inner_comm (matAct ξ⁻¹ qR) (matAct κ gradθ)]
        ring
      rw [hinner_eq]
    · have hκ_ns : IsSymmNonSingular κ := by simpa [hτ0] using hκτξ_ns
      simp only [quintanillaAnisotropicEntropyProd_def, gnIIIEntropyProd_def, zero_smul, zero_add,
        sub_zero]
      rw [← matAct_mul, hκ_ns.inv_mul_cancel, matAct_one, real_inner_comm]

end Papers.arxiv_2312_09892
