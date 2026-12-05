module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes G. Borgqvist, Fredrik Ohlsson,
Xingjian Zhou, Ruth E. Baker, "Construction of integrable generalised travelling wave models and
analytical solutions using Lie symmetries", arXiv:2310.08296 (v1),
https://arxiv.org/abs/2310.08296. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_08296.AutonomousODEClass

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# State-Shift Conjugation and Necessity of the Integrable ODE Class

This module formalizes Footnote 1 of Section 2.3 and the necessity arguments of Sections 2.1 and
3.1 from Borgqvist, Ohlsson, Zhou, and Baker (`arXiv:2310.08296v1`):

1. **State-shift conjugation (Section 2.3, Footnote 1)**:
   Formalizes $X_{G,\lambda} = -K\exp(pz)\partial_z + (u + \lambda)\exp(pz)\partial_u$, its
   commutation relation $[X_z, X_{G,\lambda}] = p X_{G,\lambda}$, and its exact conjugation with
   $X_G$ under $u \mapsto u + \lambda$.
2. **Necessity of the invariant-function representation (Sections 2.1 and 3.1)**:
   Proves that any invariant second-order ODE $w = G(s, r, v)$ under a planar generator $X$
   satisfying $X(s) = 1$, $X(r) = 0$, $X^{(1)}(v) = 0$, $X^{(2)}(w) = 0$ has $\partial_s G = 0$
   on-shell, and that any differentiable solved ODE $u_{zz} = \Phi(z, u, u_z)$ on $\{u > 0\}$
   invariant under $X_z^{(2)}$ and $X_G^{(2)}$ has the exact form
   $\Phi(z, u, u_z) = u^{2Kp + 1} F_{zG}(r_1(u, u_z)) - \frac{2 + Kp}{K}u_z - \frac{1 + Kp}{K^2}u$.

## Source correspondence

* Section 2.3, Footnote 1 (line 211):
  `Papers.«arxiv-2310.08296».shiftedGeneralisedGenerator` and associated conjugation lemmas.
* Section 2.1, display (`\label{eq:general_ODE}`, line 160):
  `Papers.«arxiv-2310.08296».deriv_eq_zero_of_isInvariant_generalODE`.
* Section 3.1, display (`\label{eq:general_class_autonomous}`, line 225):
  `Papers.«arxiv-2310.08296».exists_function_of_invariant_translation_generalised`.
-/

public section

namespace Papers.arxiv_2310_08296

/-! ### 1. Footnote 1: State-Shift Conjugation of $X_G$ -/

/-- State-shifted generalised symmetry generator
$X_{G,\lambda} = -K\exp(pz)\partial_z + (u + \lambda)\exp(pz)\partial_u$ from Section 2.3
Footnote 1, obtained by shifting the dependent variable $u \mapsto u + \lambda$. -/
noncomputable def shiftedGeneralisedGenerator (K p lam : ℝ) : Manifold.PointVectorField 1 :=
  planarField (fun z _ ↦ generalisedXi K p z) (fun z u ↦ (u + lam) * Real.exp (p * z))

theorem shiftedGeneralisedGenerator_def (K p lam : ℝ) :
    shiftedGeneralisedGenerator K p lam =
      planarField (fun z _ ↦ generalisedXi K p z) (fun z u ↦ (u + lam) * Real.exp (p * z)) := by
  rfl

@[simp, grind =]
theorem planarXi_shiftedGeneralisedGenerator (K p lam z u : ℝ) :
    planarXi (shiftedGeneralisedGenerator K p lam) z u = generalisedXi K p z := by
  rw [shiftedGeneralisedGenerator_def, planarXi_planarField]

@[simp, grind =]
theorem planarEta_shiftedGeneralisedGenerator (K p lam z u : ℝ) :
    planarEta (shiftedGeneralisedGenerator K p lam) z u = (u + lam) * Real.exp (p * z) := by
  rw [shiftedGeneralisedGenerator_def, planarEta_planarField]

@[simp]
theorem shiftedGeneralisedGenerator_zero (K p : ℝ) :
    shiftedGeneralisedGenerator K p 0 = generalisedGenerator K p := by
  apply planarField_ext <;> intro z u <;> simp [generalisedEta_def]

private lemma differentiableAt_shiftedXi (K p lam z u : ℝ) :
    DifferentiableAt ℝ
      (Function.uncurry (planarXi (shiftedGeneralisedGenerator K p lam))) (z, u) := by
  have hfn : Function.uncurry (planarXi (shiftedGeneralisedGenerator K p lam)) =
      fun q : ℝ × ℝ ↦ -K * Real.exp (p * q.1) := by
    ext q; simp [Function.uncurry, generalisedXi_def]
  rw [hfn]
  exact (differentiableAt_const (-K)).mul ((differentiableAt_const p).mul differentiableAt_fst).exp

private lemma differentiableAt_shiftedEta (K p lam z u : ℝ) :
    DifferentiableAt ℝ
      (Function.uncurry (planarEta (shiftedGeneralisedGenerator K p lam))) (z, u) := by
  have hfn : Function.uncurry (planarEta (shiftedGeneralisedGenerator K p lam)) =
      fun q : ℝ × ℝ ↦ (q.2 + lam) * Real.exp (p * q.1) := by
    ext q; simp [Function.uncurry]
  rw [hfn]
  exact (differentiableAt_snd.add (differentiableAt_const lam)).mul
    ((differentiableAt_const p).mul differentiableAt_fst).exp

private lemma deriv_mul_exp_const (a p z : ℝ) :
    deriv (fun z' : ℝ ↦ a * Real.exp (p * z')) z = a * p * Real.exp (p * z) := by
  have hd : HasDerivAt (fun z' : ℝ ↦ a * Real.exp (p * z')) (a * (Real.exp (p * z) * p)) z := by
    simpa using (((hasDerivAt_id z).const_mul p).exp).const_mul a
  rw [hd.deriv]; ring

private lemma deriv_add_const_mul_val (a b u : ℝ) :
    deriv (fun u' : ℝ ↦ (u' + a) * b) u = b := by
  simp

/-- Commutation relation $[X_z, X_{G,\lambda}] = p X_{G,\lambda}$ for the state-shifted
generalised generator $X_{G,\lambda}$. -/
theorem lieBracket_translation_shiftedGeneralised (K p lam : ℝ) :
    translationGenerator.lieBracket (shiftedGeneralisedGenerator K p lam) =
      p • shiftedGeneralisedGenerator K p lam := by
  have hxi_T : ∀ z u : ℝ, DifferentiableAt ℝ
      (Function.uncurry (planarXi translationGenerator)) (z, u) := by
    intro z u
    have hfn : Function.uncurry (planarXi translationGenerator) = fun _ : ℝ × ℝ ↦ (1 : ℝ) := by
      ext q; simp [Function.uncurry]
    rw [hfn]; exact differentiableAt_const 1
  have heta_T : ∀ z u : ℝ, DifferentiableAt ℝ
      (Function.uncurry (planarEta translationGenerator)) (z, u) := by
    intro z u
    have hfn : Function.uncurry (planarEta translationGenerator) = fun _ : ℝ × ℝ ↦ (0 : ℝ) := by
      ext q; simp [Function.uncurry]
    rw [hfn]; exact differentiableAt_const 0
  apply planarField_ext <;> intro z u
  · rw [planarXi_lieBracket_eq_coord_sum (hxi_T z u) (differentiableAt_shiftedXi K p lam z u)]
    simp only [planarXi_translationGenerator, planarEta_translationGenerator,
      planarXi_shiftedGeneralisedGenerator, deriv_const, mul_zero, add_zero, sub_zero,
      one_mul, planarXi_smul, generalisedXi_def]
    rw [deriv_mul_exp_const]; ring
  · rw [planarEta_lieBracket_eq_coord_sum (heta_T z u) (differentiableAt_shiftedEta K p lam z u)]
    simp only [planarXi_translationGenerator, planarEta_translationGenerator,
      planarEta_shiftedGeneralisedGenerator, deriv_const, mul_zero, add_zero, sub_zero,
      one_mul, planarEta_smul]
    rw [deriv_mul_exp_const]; ring

/-- State-shift conjugation for `planarAct`: acting with $X_{G,\lambda}$ on $F(z, u)$ at
$(z, u)$ equals acting with $X_G$ on $(z, \tilde{u}) \mapsto F(z, \tilde{u} - \lambda)$ at
$(z, u + \lambda)$. -/
theorem planarAct_shiftedGeneralisedGenerator (K p lam : ℝ) (F : ℝ → ℝ → ℝ) (z u : ℝ) :
    planarAct (shiftedGeneralisedGenerator K p lam) F z u =
      planarAct (generalisedGenerator K p) (fun z' u' ↦ F z' (u' - lam)) z (u + lam) := by
  rw [planarAct_def, planarAct_def, Manifold.PointVectorField.actionBase_def,
    Manifold.PointVectorField.actionBase_def]
  have hshift :
      (fun q : ℝ × (Fin 1 → ℝ) ↦ F q.1 (q.2 0)) =
        fun q : ℝ × (Fin 1 → ℝ) ↦
          (fun p' : ℝ × (Fin 1 → ℝ) ↦ F p'.1 (p'.2 0 - lam)) (q + (0, fun _ ↦ lam)) := by
    ext q; simp
  have hxi : (shiftedGeneralisedGenerator K p lam).xi z (fun _ ↦ u) =
      (generalisedGenerator K p).xi z (fun _ ↦ u + lam) := by
    rw [xi_eq_planarXi, xi_eq_planarXi]; simp
  have heta : (shiftedGeneralisedGenerator K p lam).eta z (fun _ ↦ u) =
      (generalisedGenerator K p).eta z (fun _ ↦ u + lam) := by
    ext μ; rw [eta_eq_planarEta, eta_eq_planarEta]; simp [generalisedEta_def]
  have hp : (z, fun _ : Fin 1 ↦ u) + ((0 : ℝ), fun _ : Fin 1 ↦ lam) =
      (z, fun _ : Fin 1 ↦ u + lam) := by
    ext <;> simp
  have hfc := fderiv_comp_add_right (𝕜 := ℝ)
    (f := fun p' : ℝ × (Fin 1 → ℝ) ↦ F p'.1 (p'.2 0 - lam))
    (x := (z, fun _ : Fin 1 ↦ u)) ((0 : ℝ), fun _ : Fin 1 ↦ lam)
  rw [hshift, hfc, hp, hxi, heta]

/-- The first prolonged infinitesimal of $X_{G,\lambda}$ at $(z, u, u_z)$ equals that of
$X_G$ at $(z, u + \lambda, u_z)$. -/
@[simp, grind =]
theorem prolongedEta1_shiftedGeneralisedGenerator (K p lam z u uz : ℝ) :
    prolongedEta1 (shiftedGeneralisedGenerator K p lam) z u uz =
      prolongedEta1 (generalisedGenerator K p) z (u + lam) uz := by
  rw [prolongedEta1_eq_coord_sum _ (differentiableAt_shiftedXi K p lam z u)
    (differentiableAt_shiftedEta K p lam z u),
    prolongedEta1_generalisedGenerator, generalisedEta1_def]
  have hz : deriv (fun z' ↦ planarEta (shiftedGeneralisedGenerator K p lam) z' u) z =
      (u + lam) * p * Real.exp (p * z) := by
    simp only [planarEta_shiftedGeneralisedGenerator]; exact deriv_mul_exp_const (u + lam) p z
  have hu : deriv (fun u' ↦ planarEta (shiftedGeneralisedGenerator K p lam) z u') u =
      Real.exp (p * z) := by
    simp only [planarEta_shiftedGeneralisedGenerator]; exact deriv_add_const_mul_val lam _ u
  have hxiz : deriv (fun z' ↦ planarXi (shiftedGeneralisedGenerator K p lam) z' u) z =
      -K * p * Real.exp (p * z) := by
    simp only [planarXi_shiftedGeneralisedGenerator, generalisedXi_def]
    exact deriv_mul_exp_const (-K) p z
  have hxiu : deriv (fun u' ↦ planarXi (shiftedGeneralisedGenerator K p lam) z u') u = 0 := by
    simp
  rw [hz, hu, hxiz, hxiu]
  ring

/-- The second prolonged infinitesimal of $X_{G,\lambda}$ at $(z, u, u_z, u_{zz})$ equals that
of $X_G$ at $(z, u + \lambda, u_z, u_{zz})$. -/
@[simp, grind =]
theorem prolongedEta2_shiftedGeneralisedGenerator (K p lam z u uz uzz : ℝ) :
    prolongedEta2 (shiftedGeneralisedGenerator K p lam) z u uz uzz =
      prolongedEta2 (generalisedGenerator K p) z (u + lam) uz uzz := by
  have hxi_c : ContDiffAt ℝ 2
      (Function.uncurry (planarXi (shiftedGeneralisedGenerator K p lam))) (z, u) := by
    have hfn : Function.uncurry (planarXi (shiftedGeneralisedGenerator K p lam)) =
        fun q : ℝ × ℝ ↦ -K * Real.exp (p * q.1) := by
      ext q; simp [Function.uncurry, generalisedXi_def]
    rw [hfn]
    exact (contDiff_const.mul ((contDiff_const.mul contDiff_fst).exp)).contDiffAt
  have heta_c : ContDiffAt ℝ 2
      (Function.uncurry (planarEta (shiftedGeneralisedGenerator K p lam))) (z, u) := by
    have hfn : Function.uncurry (planarEta (shiftedGeneralisedGenerator K p lam)) =
        fun q : ℝ × ℝ ↦ (q.2 + lam) * Real.exp (p * q.1) := by
      ext q; simp [Function.uncurry]
    rw [hfn]
    exact ((contDiff_snd.add contDiff_const).mul
      ((contDiff_const.mul contDiff_fst).exp)).contDiffAt
  rw [prolongedEta2_eq_coord_sum _ hxi_c heta_c, prolongedEta2_generalisedGenerator,
    generalisedEta2_def]
  have heta_zz :
      deriv (deriv (fun z' ↦ planarEta (shiftedGeneralisedGenerator K p lam) z' u)) z =
        p ^ 2 * (u + lam) * Real.exp (p * z) := by
    have h1 : deriv (fun z' ↦ planarEta (shiftedGeneralisedGenerator K p lam) z' u) =
        fun z' ↦ ((u + lam) * p) * Real.exp (p * z') := by
      ext z'
      simp only [planarEta_shiftedGeneralisedGenerator]
      exact deriv_mul_exp_const (u + lam) p z'
    rw [h1, deriv_mul_exp_const]; ring
  have heta_zu :
      deriv (fun z' ↦ deriv (fun u' ↦
        planarEta (shiftedGeneralisedGenerator K p lam) z' u') u) z = p * Real.exp (p * z) := by
    have h1 : (fun z' ↦ deriv (fun u' ↦
        planarEta (shiftedGeneralisedGenerator K p lam) z' u') u) =
        fun z' ↦ 1 * Real.exp (p * z') := by
      ext z'
      simp only [planarEta_shiftedGeneralisedGenerator, one_mul]
      exact deriv_add_const_mul_val lam (Real.exp (p * z')) u
    rw [h1, deriv_mul_exp_const]; ring
  have hxi_zz :
      deriv (deriv (fun z' ↦ planarXi (shiftedGeneralisedGenerator K p lam) z' u)) z =
        -K * p ^ 2 * Real.exp (p * z) := by
    have h1 : deriv (fun z' ↦ planarXi (shiftedGeneralisedGenerator K p lam) z' u) =
        fun z' ↦ (-K * p) * Real.exp (p * z') := by
      ext z'
      simp only [planarXi_shiftedGeneralisedGenerator, generalisedXi_def]
      exact deriv_mul_exp_const (-K) p z'
    rw [h1, deriv_mul_exp_const]; ring
  have heta_uu :
      deriv (deriv (fun u' ↦ planarEta (shiftedGeneralisedGenerator K p lam) z u')) u = 0 := by
    have h1 : deriv (fun u' ↦ planarEta (shiftedGeneralisedGenerator K p lam) z u') =
        fun _ ↦ Real.exp (p * z) := by
      ext u'
      simp only [planarEta_shiftedGeneralisedGenerator]
      exact deriv_add_const_mul_val lam (Real.exp (p * z)) u'
    rw [h1, deriv_const]
  have hxi_uu :
      deriv (deriv (fun u' ↦ planarXi (shiftedGeneralisedGenerator K p lam) z u')) u = 0 := by
    simp only [planarXi_shiftedGeneralisedGenerator]
    rw [deriv_const', deriv_const]
  have heta_u : deriv (fun u' ↦ planarEta (shiftedGeneralisedGenerator K p lam) z u') u =
      Real.exp (p * z) := by
    simp only [planarEta_shiftedGeneralisedGenerator]
    exact deriv_add_const_mul_val lam (Real.exp (p * z)) u
  have hxi_z : deriv (fun z' ↦ planarXi (shiftedGeneralisedGenerator K p lam) z' u) z =
      -K * p * Real.exp (p * z) := by
    simp only [planarXi_shiftedGeneralisedGenerator, generalisedXi_def]
    exact deriv_mul_exp_const (-K) p z
  rw [heta_zz, heta_zu, hxi_zz, heta_uu, hxi_uu, heta_u, hxi_z]
  simp only [planarXi_shiftedGeneralisedGenerator, deriv_const, mul_zero, sub_zero]
  ring

/-- State-shift conjugation for `prolongation2`: acting with $X_{G,\lambda}^{(2)}$ on
$I(z, u, u_z, u_{zz})$ equals acting with $X_G^{(2)}$ on
$(z, \tilde{u}, u_z, u_{zz}) \mapsto I(z, \tilde{u} - \lambda, u_z, u_{zz})$ at
$(z, u + \lambda, u_z, u_{zz})$. -/
theorem prolongation2_shiftedGeneralisedGenerator (K p lam : ℝ) (I : ℝ → ℝ → ℝ → ℝ → ℝ)
    (z u uz uzz : ℝ) :
    prolongation2 (shiftedGeneralisedGenerator K p lam) I z u uz uzz =
      prolongation2 (generalisedGenerator K p)
        (fun z' u' uz' uzz' ↦ I z' (u' - lam) uz' uzz') z (u + lam) uz uzz := by
  rw [prolongation2_def, prolongation2_def, Manifold.PointVectorField.prolong2Action_def,
    Manifold.PointVectorField.prolong2Action_def]
  have hshift :
      (fun q : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        I q.1 (q.2.1 0) (q.2.2.1 0) (q.2.2.2 0)) =
        fun q ↦
          (fun p' : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
            I p'.1 (p'.2.1 0 - lam) (p'.2.2.1 0) (p'.2.2.2 0))
            (q + ((0 : ℝ), (fun _ ↦ lam), 0, 0)) := by
    ext q; simp
  have hp :
      (z, (fun _ : Fin 1 ↦ u), (fun _ : Fin 1 ↦ uz), (fun _ : Fin 1 ↦ uzz)) +
        ((0 : ℝ), (fun _ : Fin 1 ↦ lam), 0, 0) =
      (z, (fun _ : Fin 1 ↦ u + lam), (fun _ : Fin 1 ↦ uz), (fun _ : Fin 1 ↦ uzz)) := by
    ext <;> simp
  have hxi : (shiftedGeneralisedGenerator K p lam).xi z (fun _ ↦ u) =
      (generalisedGenerator K p).xi z (fun _ ↦ u + lam) := by
    rw [xi_eq_planarXi, xi_eq_planarXi]; simp
  have heta : (shiftedGeneralisedGenerator K p lam).eta z (fun _ ↦ u) =
      (generalisedGenerator K p).eta z (fun _ ↦ u + lam) := by
    ext μ; rw [eta_eq_planarEta, eta_eq_planarEta]; simp [generalisedEta_def]
  have hc1 : (shiftedGeneralisedGenerator K p lam).prolong1Coeff z (fun _ ↦ u) (fun _ ↦ uz) =
      (generalisedGenerator K p).prolong1Coeff z (fun _ ↦ u + lam) (fun _ ↦ uz) := by
    ext μ
    obtain rfl : μ = 0 := Subsingleton.elim μ 0
    rw [← prolongedEta1_def, ← prolongedEta1_def, prolongedEta1_shiftedGeneralisedGenerator]
  have hc2 : (shiftedGeneralisedGenerator K p lam).prolong2Coeff z (fun _ ↦ u) (fun _ ↦ uz)
      (fun _ ↦ uzz) =
      (generalisedGenerator K p).prolong2Coeff z (fun _ ↦ u + lam) (fun _ ↦ uz)
        (fun _ ↦ uzz) := by
    ext μ
    obtain rfl : μ = 0 := Subsingleton.elim μ 0
    rw [← prolongedEta2_def, ← prolongedEta2_def, prolongedEta2_shiftedGeneralisedGenerator]
  have hfc := fderiv_comp_add_right (𝕜 := ℝ)
    (f := fun p' : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      I p'.1 (p'.2.1 0 - lam) (p'.2.2.1 0) (p'.2.2.2 0))
    (x := (z, (fun _ : Fin 1 ↦ u), (fun _ : Fin 1 ↦ uz), (fun _ : Fin 1 ↦ uzz)))
    ((0 : ℝ), (fun _ : Fin 1 ↦ lam), 0, 0)
  rw [hshift, hfc, hp, hxi, heta, hc1, hc2]

/-! ### 2. Necessity of the Invariant-Function Representation (Sections 2.1 and 3.1) -/

/-- **Necessity of independence from the canonical coordinate $s$ (Section 2.1)**: if $X(s) = 1$,
$X(r) = 0$, $X^{(1)}(v) = 0$, and $X^{(2)}(w) = 0$, and the second-order ODE
$w(z, u, u_z, u_{zz}) = G(s(z, u), r(z, u), v(z, u, u_z))$ satisfies the linearised symmetry
condition `SatisfiesLinearisedSymmetry X (w - G(s, r, v))`, then $\partial_s G(s, r, v) = 0$
on-shell. -/
theorem deriv_eq_zero_of_isInvariant_generalODE
    (X : Manifold.PointVectorField 1) (s r : ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℝ → ℝ)
    (w : ℝ → ℝ → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℝ) (z u uz uzz : ℝ)
    (hG : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2) (s z u, r z u, v z u uz))
    (hs : DifferentiableAt ℝ (Function.uncurry s) (z, u))
    (hr : DifferentiableAt ℝ (Function.uncurry r) (z, u))
    (hv : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2) (z, u, uz))
    (hw : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ w q.1 q.2.1 q.2.2.1 q.2.2.2)
      (z, u, uz, uzz))
    (hs_act : planarAct X s z u = 1)
    (hr_inv : planarAct X r z u = 0)
    (hv_inv : prolongation1 X v z u uz = 0)
    (hw_inv : prolongation2 X w z u uz uzz = 0)
    (hsym : SatisfiesLinearisedSymmetry X
      (fun z' u' uz' uzz' ↦ w z' u' uz' uzz' - G (s z' u') (r z' u') (v z' u' uz')))
    (heq : w z u uz uzz = G (s z u) (r z u) (v z u uz)) :
    deriv (fun s' ↦ G s' (r z u) (v z u uz)) (s z u) = 0 := by
  have hz2 : HasDerivAt (fun z' : ℝ ↦ (z', u)) ((1 : ℝ), (0 : ℝ)) z :=
    HasFDerivAtFilter.prodMk (hasDerivAt_id z) (hasDerivAt_const z u)
  have hu2 : HasDerivAt (fun u' : ℝ ↦ (z, u')) ((0 : ℝ), (1 : ℝ)) u :=
    HasFDerivAtFilter.prodMk (hasDerivAt_const u z) (hasDerivAt_id u)
  have hz3 : HasDerivAt (fun z' : ℝ ↦ (z', u, uz)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) z :=
    HasFDerivAtFilter.prodMk (hasDerivAt_id z) (hasDerivAt_const z (u, uz))
  have hu3 : HasDerivAt (fun u' : ℝ ↦ (z, u', uz)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) u :=
    HasFDerivAtFilter.prodMk (hasDerivAt_const u z)
      (HasFDerivAtFilter.prodMk (hasDerivAt_id u) (hasDerivAt_const u uz))
  have huz3 : HasDerivAt (fun uz' : ℝ ↦ (z, u, uz')) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) uz :=
    HasFDerivAtFilter.prodMk (hasDerivAt_const uz z)
      (HasFDerivAtFilter.prodMk (hasDerivAt_const uz u) (hasDerivAt_id uz))
  have hz4 : HasDerivAt (fun z' : ℝ ↦ (z', u, uz, uzz))
      ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) z :=
    HasFDerivAtFilter.prodMk (hasDerivAt_id z) (hasDerivAt_const z (u, uz, uzz))
  have hu4 : HasDerivAt (fun u' : ℝ ↦ (z, u', uz, uzz))
      ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) u :=
    HasFDerivAtFilter.prodMk (hasDerivAt_const u z)
      (HasFDerivAtFilter.prodMk (hasDerivAt_id u) (hasDerivAt_const u (uz, uzz)))
  have huz4 : HasDerivAt (fun uz' : ℝ ↦ (z, u, uz', uzz))
      ((0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)) uz :=
    HasFDerivAtFilter.prodMk (hasDerivAt_const uz z)
      (HasFDerivAtFilter.prodMk (hasDerivAt_const uz u)
        (HasFDerivAtFilter.prodMk (hasDerivAt_id uz) (hasDerivAt_const uz uzz)))
  have hsz : DifferentiableAt ℝ (fun z' ↦ s z' u) z := by
    change DifferentiableAt ℝ (Function.uncurry s ∘ fun z' : ℝ ↦ (z', u)) z
    exact hs.comp z hz2.differentiableAt
  have hsu : DifferentiableAt ℝ (fun u' ↦ s z u') u := by
    change DifferentiableAt ℝ (Function.uncurry s ∘ fun u' : ℝ ↦ (z, u')) u
    exact hs.comp u hu2.differentiableAt
  have hrz : DifferentiableAt ℝ (fun z' ↦ r z' u) z := by
    change DifferentiableAt ℝ (Function.uncurry r ∘ fun z' : ℝ ↦ (z', u)) z
    exact hr.comp z hz2.differentiableAt
  have hru : DifferentiableAt ℝ (fun u' ↦ r z u') u := by
    change DifferentiableAt ℝ (Function.uncurry r ∘ fun u' : ℝ ↦ (z, u')) u
    exact hr.comp u hu2.differentiableAt
  have hvz : DifferentiableAt ℝ (fun z' ↦ v z' u uz) z := by
    change DifferentiableAt ℝ
      ((fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2) ∘ fun z' : ℝ ↦ (z', u, uz)) z
    exact hv.comp z hz3.differentiableAt
  have hvu : DifferentiableAt ℝ (fun u' ↦ v z u' uz) u := by
    change DifferentiableAt ℝ
      ((fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2) ∘ fun u' : ℝ ↦ (z, u', uz)) u
    exact hv.comp u hu3.differentiableAt
  have hvuz : DifferentiableAt ℝ (fun uz' ↦ v z u uz') uz := by
    change DifferentiableAt ℝ
      ((fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2) ∘ fun uz' : ℝ ↦ (z, u, uz')) uz
    exact hv.comp uz huz3.differentiableAt
  have hwz : DifferentiableAt ℝ (fun z' ↦ w z' u uz uzz) z := by
    change DifferentiableAt ℝ
      ((fun q : ℝ × ℝ × ℝ × ℝ ↦ w q.1 q.2.1 q.2.2.1 q.2.2.2) ∘
        fun z' : ℝ ↦ (z', u, uz, uzz)) z
    exact hw.comp z hz4.differentiableAt
  have hwu : DifferentiableAt ℝ (fun u' ↦ w z u' uz uzz) u := by
    change DifferentiableAt ℝ
      ((fun q : ℝ × ℝ × ℝ × ℝ ↦ w q.1 q.2.1 q.2.2.1 q.2.2.2) ∘
        fun u' : ℝ ↦ (z, u', uz, uzz)) u
    exact hw.comp u hu4.differentiableAt
  have hwuz : DifferentiableAt ℝ (fun uz' ↦ w z u uz' uzz) uz := by
    change DifferentiableAt ℝ
      ((fun q : ℝ × ℝ × ℝ × ℝ ↦ w q.1 q.2.1 q.2.2.1 q.2.2.2) ∘
        fun uz' : ℝ ↦ (z, u, uz', uzz)) uz
    exact hw.comp uz huz4.differentiableAt
  let L := fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2) (s z u, r z u, v z u uz)
  have hG' : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2) L (s z u, r z u, v z u uz) :=
    hG.hasFDerivAt
  have hline_s : HasDerivAt (fun s' : ℝ ↦ (s', r z u, v z u uz)) ((1 : ℝ), (0 : ℝ), (0 : ℝ))
      (s z u) :=
    HasFDerivAtFilter.prodMk (hasDerivAt_id (s z u)) (hasDerivAt_const (s z u) (r z u, v z u uz))
  have hline_z : HasDerivAt (fun z' : ℝ ↦ (s z' u, r z' u, v z' u uz))
      (deriv (fun z' ↦ s z' u) z, deriv (fun z' ↦ r z' u) z, deriv (fun z' ↦ v z' u uz) z) z :=
    HasFDerivAtFilter.prodMk hsz.hasDerivAt
      (HasFDerivAtFilter.prodMk hrz.hasDerivAt hvz.hasDerivAt)
  have hline_u : HasDerivAt (fun u' : ℝ ↦ (s z u', r z u', v z u' uz))
      (deriv (fun u' ↦ s z u') u, deriv (fun u' ↦ r z u') u, deriv (fun u' ↦ v z u' uz) u) u :=
    HasFDerivAtFilter.prodMk hsu.hasDerivAt
      (HasFDerivAtFilter.prodMk hru.hasDerivAt hvu.hasDerivAt)
  have hline_uz : HasDerivAt (fun uz' : ℝ ↦ (s z u, r z u, v z u uz'))
      ((0 : ℝ), (0 : ℝ), deriv (fun uz' ↦ v z u uz') uz) uz :=
    HasFDerivAtFilter.prodMk (hasDerivAt_const uz (s z u))
      (HasFDerivAtFilter.prodMk (hasDerivAt_const uz (r z u)) hvuz.hasDerivAt)
  have hGs : HasDerivAt (fun s' ↦ G s' (r z u) (v z u uz)) (L (1, 0, 0)) (s z u) := by
    simpa [Function.comp_def] using hG'.comp_hasDerivAt (s z u) hline_s
  have hGz : HasDerivAt (fun z' ↦ G (s z' u) (r z' u) (v z' u uz))
      (L (deriv (fun z' ↦ s z' u) z, deriv (fun z' ↦ r z' u) z,
        deriv (fun z' ↦ v z' u uz) z)) z := by
    simpa [Function.comp_def] using hG'.comp_hasDerivAt z hline_z
  have hGu : HasDerivAt (fun u' ↦ G (s z u') (r z u') (v z u' uz))
      (L (deriv (fun u' ↦ s z u') u, deriv (fun u' ↦ r z u') u,
        deriv (fun u' ↦ v z u' uz) u)) u := by
    simpa [Function.comp_def] using hG'.comp_hasDerivAt u hline_u
  have hGuz : HasDerivAt (fun uz' ↦ G (s z u) (r z u) (v z u uz'))
      (L (0, 0, deriv (fun uz' ↦ v z u uz') uz)) uz := by
    simpa [Function.comp_def] using hG'.comp_hasDerivAt uz hline_uz
  rw [planarAct_eq_coord_sum X hs] at hs_act
  rw [planarAct_eq_coord_sum X hr] at hr_inv
  rw [prolongation1_eq_coord_sum X hv] at hv_inv
  have hvec :
      planarXi X z u •
          (deriv (fun z' ↦ s z' u) z, deriv (fun z' ↦ r z' u) z, deriv (fun z' ↦ v z' u uz) z) +
        planarEta X z u •
          (deriv (fun u' ↦ s z u') u, deriv (fun u' ↦ r z u') u, deriv (fun u' ↦ v z u' uz) u) +
        prolongedEta1 X z u uz • (0, 0, deriv (fun uz' ↦ v z u uz') uz) = (1, 0, 0) := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_zero, add_zero]
    · linear_combination hs_act
    · linear_combination hr_inv
    · linear_combination hv_inv
  have hL_comb :
      planarXi X z u *
          L (deriv (fun z' ↦ s z' u) z, deriv (fun z' ↦ r z' u) z, deriv (fun z' ↦ v z' u uz) z) +
        planarEta X z u *
          L (deriv (fun u' ↦ s z u') u, deriv (fun u' ↦ r z u') u, deriv (fun u' ↦ v z u' uz) u) +
        prolongedEta1 X z u uz * L (0, 0, deriv (fun uz' ↦ v z u uz') uz) = L (1, 0, 0) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← smul_eq_mul,
      ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, hvec]
  let p2r : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))
  let p2v : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))
  have hdiff_sub : DifferentiableAt ℝ
      (fun q : ℝ × ℝ × ℝ × ℝ ↦
        w q.1 q.2.1 q.2.2.1 q.2.2.2 - G (s q.1 q.2.1) (r q.1 q.2.1) (v q.1 q.2.1 q.2.2.1))
      (z, u, uz, uzz) := by
    have hs4 := hs.comp (z, u, uz, uzz) p2r.differentiableAt
    have hr4 := hr.comp (z, u, uz, uzz) p2r.differentiableAt
    have hv4 := hv.comp (z, u, uz, uzz) p2v.differentiableAt
    have hG4 : DifferentiableAt ℝ
        (fun q : ℝ × ℝ × ℝ × ℝ ↦ G (s q.1 q.2.1) (r q.1 q.2.1) (v q.1 q.2.1 q.2.2.1))
        (z, u, uz, uzz) := by
      change DifferentiableAt ℝ
        ((fun p : ℝ × ℝ × ℝ ↦ G p.1 p.2.1 p.2.2) ∘
          fun q : ℝ × ℝ × ℝ × ℝ ↦ (s q.1 q.2.1, r q.1 q.2.1, v q.1 q.2.1 q.2.2.1))
        (z, u, uz, uzz)
      exact hG.comp (z, u, uz, uzz) (hs4.prodMk (hr4.prodMk hv4))
    exact hw.sub hG4
  rw [satisfiesLinearisedSymmetry_iff] at hsym
  have hp2 := hsym z u uz uzz (sub_eq_zero.mpr heq)
  rw [prolongation2_eq_coord_sum X hdiff_sub] at hp2
  have hdz : deriv (fun z' ↦ w z' u uz uzz - G (s z' u) (r z' u) (v z' u uz)) z =
      deriv (fun z' ↦ w z' u uz uzz) z -
        L (deriv (fun z' ↦ s z' u) z, deriv (fun z' ↦ r z' u) z,
          deriv (fun z' ↦ v z' u uz) z) := (hwz.hasDerivAt.sub hGz).deriv
  have hdu : deriv (fun u' ↦ w z u' uz uzz - G (s z u') (r z u') (v z u' uz)) u =
      deriv (fun u' ↦ w z u' uz uzz) u -
        L (deriv (fun u' ↦ s z u') u, deriv (fun u' ↦ r z u') u,
          deriv (fun u' ↦ v z u' uz) u) := (hwu.hasDerivAt.sub hGu).deriv
  have hduz : deriv (fun uz' ↦ w z u uz' uzz - G (s z u) (r z u) (v z u uz')) uz =
      deriv (fun uz' ↦ w z u uz' uzz) uz -
        L (0, 0, deriv (fun uz' ↦ v z u uz') uz) := (hwuz.hasDerivAt.sub hGuz).deriv
  have hduzz : deriv (fun uzz' ↦ w z u uz uzz' - G (s z u) (r z u) (v z u uz)) uzz =
      deriv (fun uzz' ↦ w z u uz uzz') uzz := by
    rw [deriv_sub_const]
  rw [hdz, hdu, hduz, hduzz] at hp2
  rw [hGs.deriv]
  rw [prolongation2_eq_coord_sum X hw] at hw_inv
  linear_combination -hp2 + hw_inv - hL_comb

/-- **Necessity of the autonomous integrable ODE class (Section 3.1)**: any differentiable
second-order ODE $u_{zz} = \Phi(z, u, u_z)$ on $\{u > 0\}$ whose second prolongations $X_z^{(2)}$
and $X_G^{(2)}$ vanish on-shell must belong to the autonomous invariant class
$$\Phi(z, u, u_z) = u^{2Kp + 1} F_{zG}(r_1(u, u_z)) - \frac{2 + Kp}{K}u_z
  - \frac{1 + Kp}{K^2}u$$
for a continuous function $F_{zG} \in \mathcal{C}(\mathbb{R})$. -/
theorem exists_function_of_invariant_translation_generalised
    {K p : ℝ} (hK : K ≠ 0) (Φ : ℝ → ℝ → ℝ → ℝ)
    (hΦ : ∀ z u uz : ℝ, 0 < u →
      DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ Φ q.1 q.2.1 q.2.2) (z, u, uz))
    (hXz : ∀ z u uz : ℝ, 0 < u →
      prolongation2 translationGenerator
        (fun z' u' uz' uzz' ↦ uzz' - Φ z' u' uz') z u uz (Φ z u uz) = 0)
    (hXG : ∀ z u uz : ℝ, 0 < u →
      prolongation2 (generalisedGenerator K p)
        (fun z' u' uz' uzz' ↦ uzz' - Φ z' u' uz') z u uz (Φ z u uz) = 0) :
    ∃ F_zG : ℝ → ℝ, Continuous F_zG ∧ ∀ z u uz : ℝ, 0 < u →
      Φ z u uz =
        u ^ (2 * K * p + 1) * F_zG (invariantR1 K p u uz) -
          ((2 + K * p) / K) * uz - ((1 + K * p) / K ^ 2) * u := by
  have hΔ_diff : ∀ z u uz uzz : ℝ, 0 < u →
      DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2 - Φ q.1 q.2.1 q.2.2.1)
        (z, u, uz, uzz) := by
    intro z u uz uzz hu
    let p3 : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))
    have quzz : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2) (z, u, uz, uzz) :=
      differentiableAt_snd.comp (z, u, uz, uzz)
        (differentiableAt_snd.comp (z, u, uz, uzz) differentiableAt_snd)
    have hΦ_comp : DifferentiableAt ℝ
        (fun q : ℝ × ℝ × ℝ × ℝ ↦ Φ q.1 q.2.1 q.2.2.1) (z, u, uz, uzz) := by
      change DifferentiableAt ℝ ((fun q : ℝ × ℝ × ℝ ↦ Φ q.1 q.2.1 q.2.2) ∘ p3) (z, u, uz, uzz)
      exact (hΦ z u uz hu).comp (z, u, uz, uzz) p3.differentiableAt
    exact quzz.sub hΦ_comp
  have hΦ_z : ∀ z u uz : ℝ, 0 < u → deriv (fun z' ↦ Φ z' u uz) z = 0 := by
    intro z u uz hu
    have h := hXz z u uz hu
    rw [prolongation2_eq_coord_sum translationGenerator (hΔ_diff z u uz (Φ z u uz) hu)] at h
    have hline_z : HasDerivAt (fun z' : ℝ ↦ (z', u, uz)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) z :=
      HasFDerivAtFilter.prodMk (hasDerivAt_id z) (hasDerivAt_const z (u, uz))
    have h1 : HasDerivAt (fun z' ↦ Φ z' u uz)
        (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ Φ q.1 q.2.1 q.2.2) (z, u, uz) (1, 0, 0)) z := by
      simpa [Function.comp_def] using (hΦ z u uz hu).hasFDerivAt.comp_hasDerivAt z hline_z
    have h0 : HasDerivAt (fun z' ↦ Φ z u uz - Φ z' u uz)
        (0 - fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ Φ q.1 q.2.1 q.2.2) (z, u, uz) (1, 0, 0)) z :=
      (hasDerivAt_const z (Φ z u uz)).sub h1
    have hd_z : deriv (fun z' ↦ Φ z u uz - Φ z' u uz) z = -deriv (fun z' ↦ Φ z' u uz) z := by
      rw [h0.deriv, h1.deriv]; ring
    simp only [planarXi_translationGenerator, planarEta_translationGenerator,
      prolongedEta1_translationGenerator, prolongedEta2_translationGenerator,
      one_mul, zero_mul, add_zero] at h
    rw [hd_z] at h
    linarith
  have hΦ_diff_z : ∀ u uz : ℝ, 0 < u → Differentiable ℝ (fun z' ↦ Φ z' u uz) := by
    intro u uz hu z
    have hline_z : HasDerivAt (fun z' : ℝ ↦ (z', u, uz)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) z :=
      HasFDerivAtFilter.prodMk (hasDerivAt_id z) (hasDerivAt_const z (u, uz))
    have h1 : HasDerivAt (fun z' ↦ Φ z' u uz)
        (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ Φ q.1 q.2.1 q.2.2) (z, u, uz) (1, 0, 0)) z := by
      simpa [Function.comp_def] using (hΦ z u uz hu).hasFDerivAt.comp_hasDerivAt z hline_z
    exact h1.differentiableAt
  have hΦ_indep_z : ∀ z u uz : ℝ, 0 < u → Φ z u uz = Φ 0 u uz :=
    fun z u uz hu ↦ is_const_of_deriv_eq_zero (hΦ_diff_z u uz hu) (fun z' ↦ hΦ_z z' u uz hu) z 0
  let uzCurve : ℝ → ℝ → ℝ := fun r₁ u ↦ r₁ * u ^ (K * p + 1) - (1 / K) * u
  let W : ℝ → ℝ → ℝ := fun r₁ u ↦ invariantW K p u (uzCurve r₁ u) (Φ 0 u (uzCurve r₁ u))
  have h_uzCurve_deriv : ∀ r₁ u : ℝ, 0 < u →
      HasDerivAt (uzCurve r₁) (r₁ * ((K * p + 1) * u ^ (K * p)) - 1 / K) u := by
    intro r₁ u hu
    have hr : HasDerivAt (fun y : ℝ ↦ r₁ * y ^ (K * p + 1))
        (r₁ * ((K * p + 1) * u ^ (K * p))) u := by
      have hp := (Real.hasDerivAt_rpow_const (p := K * p + 1) (Or.inl hu.ne')).const_mul r₁
      simpa [add_sub_cancel_right] using hp
    have hl : HasDerivAt (fun y : ℝ ↦ (1 / K) * y) (1 / K) u := by
      simpa using (hasDerivAt_id u).const_mul (1 / K)
    exact hr.sub hl
  have h_inv_rpow_deriv : ∀ u : ℝ, 0 < u →
      HasDerivAt (fun y : ℝ ↦ 1 / y ^ (2 * K * p + 1))
        (-(2 * K * p + 1) / u ^ (2 * K * p + 2)) u := by
    intro u hu
    have hpow := Real.hasDerivAt_rpow_const (p := 2 * K * p + 1) (Or.inl hu.ne')
    have hinv := hpow.inv (Real.rpow_pos_of_pos hu _).ne'
    have hfn : (fun y : ℝ ↦ 1 / y ^ (2 * K * p + 1)) = (fun y : ℝ ↦ (y ^ (2 * K * p + 1))⁻¹) := by
      ext y; exact one_div _
    rw [hfn]
    refine hinv.congr_deriv ?_
    have h1 : u ^ (2 * K * p + 1 - 1) = u ^ (2 * K * p) := by ring_nf
    have h2 : u ^ (2 * K * p + 1) = u ^ (2 * K * p) * u := by
      rw [Real.rpow_add hu, Real.rpow_one]
    have h3 : u ^ (2 * K * p + 2) = (u ^ (2 * K * p) * u) * u := by
      have he : 2 * K * p + 2 = (2 * K * p + 1) + 1 := by ring
      rw [he, Real.rpow_add hu, Real.rpow_one, h2]
    have hpow_ne : u ^ (2 * K * p) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
    have hu_ne : u ≠ 0 := hu.ne'
    rw [h1, h2, h3]; field_simp
  have hW_hasDeriv : ∀ r₁ u : ℝ, 0 < u → HasDerivAt (W r₁) 0 u := by
    intro r₁ u hu
    have hu_ne : u ≠ 0 := hu.ne'
    have hpow_kp1 : u ^ (K * p + 1) = u ^ (K * p) * u := by
      rw [Real.rpow_add hu, Real.rpow_one]
    have hpow_2kp2 : u ^ (2 * K * p + 2) = u ^ (2 * K * p + 1) * u := by
      have h2 : 2 * K * p + 2 = (2 * K * p + 1) + 1 := by ring
      rw [h2, Real.rpow_add hu, Real.rpow_one]
    set uz := uzCurve r₁ u
    set uzz := Φ 0 u uz
    set duz := r₁ * ((K * p + 1) * u ^ (K * p)) - 1 / K
    have h_uz_d : HasDerivAt (uzCurve r₁) duz u := h_uzCurve_deriv r₁ u hu
    have h_Φ0 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ Φ q.1 q.2.1 q.2.2)
        (fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ Φ q.1 q.2.1 q.2.2) (0, u, uz)) (0, u, uz) :=
      (hΦ 0 u uz hu).hasFDerivAt
    let M := fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ Φ q.1 q.2.1 q.2.2) (0, u, uz)
    have h_uzz_d : HasDerivAt (fun u' ↦ Φ 0 u' (uzCurve r₁ u')) (M (0, 1, duz)) u := by
      have hp : HasDerivAt (fun u' : ℝ ↦ ((0 : ℝ), u', uzCurve r₁ u')) (0, 1, duz) u :=
        HasFDerivAtFilter.prodMk (hasDerivAt_const u (0 : ℝ))
          (HasFDerivAtFilter.prodMk (hasDerivAt_id u) h_uz_d)
      simpa [Function.comp_def] using h_Φ0.comp_hasDerivAt u hp
    have hG0 := hXG 0 u uz hu
    rw [prolongation2_eq_coord_sum (generalisedGenerator K p) (hΔ_diff 0 u uz (Φ 0 u uz) hu),
      planarXi_generalisedGenerator, planarEta_generalisedGenerator,
      prolongedEta1_generalisedGenerator, prolongedEta2_generalisedGenerator,
      generalisedXi_def, generalisedEta_def, generalisedEta1_def, generalisedEta2_def] at hG0
    simp only [mul_zero, Real.exp_zero, mul_one] at hG0
    have hΦ_z0 : deriv (fun z' ↦ Φ 0 u uz - Φ z' u uz) 0 = 0 := by
      have h0 : HasDerivAt (fun z' ↦ Φ 0 u uz - Φ z' u uz)
          (0 - deriv (fun z' ↦ Φ z' u uz) 0) 0 :=
        (hasDerivAt_const (0 : ℝ) (Φ 0 u uz)).sub (hΦ_diff_z u uz hu 0).hasDerivAt
      rw [h0.deriv, hΦ_z 0 u uz hu, sub_zero]
    have hΦ_u0 : deriv (fun u' ↦ Φ 0 u uz - Φ 0 u' uz) u = -M (0, 1, 0) := by
      have hp : HasDerivAt (fun u' : ℝ ↦ ((0 : ℝ), u', uz)) (0, 1, 0) u :=
        HasFDerivAtFilter.prodMk (hasDerivAt_const u (0 : ℝ))
          (HasFDerivAtFilter.prodMk (hasDerivAt_id u) (hasDerivAt_const u uz))
      have h0 : HasDerivAt (fun u' ↦ Φ 0 u uz - Φ 0 u' uz) (0 - M (0, 1, 0)) u := by
        refine (hasDerivAt_const u (Φ 0 u uz)).sub ?_
        simpa [Function.comp_def] using h_Φ0.comp_hasDerivAt u hp
      rw [h0.deriv, zero_sub]
    have hΦ_uz0 : deriv (fun uz' ↦ Φ 0 u uz - Φ 0 u uz') uz = -M (0, 0, 1) := by
      have hp : HasDerivAt (fun uz' : ℝ ↦ ((0 : ℝ), u, uz')) (0, 0, 1) uz :=
        HasFDerivAtFilter.prodMk (hasDerivAt_const uz (0 : ℝ))
          (HasFDerivAtFilter.prodMk (hasDerivAt_const uz u) (hasDerivAt_id uz))
      have h0 : HasDerivAt (fun uz' ↦ Φ 0 u uz - Φ 0 u uz') (0 - M (0, 0, 1)) uz := by
        refine (hasDerivAt_const uz (Φ 0 u uz)).sub ?_
        simpa [Function.comp_def] using h_Φ0.comp_hasDerivAt uz hp
      rw [h0.deriv, zero_sub]
    have hΦ_uzz0 : deriv (fun uzz' ↦ uzz' - Φ 0 u uz) (Φ 0 u uz) = 1 :=
      ((hasDerivAt_id (Φ 0 u uz)).sub_const (Φ 0 u uz)).deriv
    rw [hΦ_z0, hΦ_u0, hΦ_uz0, hΦ_uzz0] at hG0
    have h_eta1_rel : p * u + uz * (K * p + 1) = u * duz := by
      dsimp only [uz, duz, uzCurve]
      rw [hpow_kp1]; field_simp; ring
    have hM_split : M (0, 1, duz) = M (0, 1, 0) + duz * M (0, 0, 1) := by
      have hvec : ((0 : ℝ), (1 : ℝ), duz) =
          ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + duz • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, smul_eq_mul]
    have hM_val : M (0, 1, duz) * u =
        (2 * K * p + 1) * (uzz + ((2 + K * p) / K) * uz + ((1 + K * p) / K ^ 2) * u) -
          ((2 + K * p) / K) * (duz * u) - ((1 + K * p) / K ^ 2) * u := by
      have h1 : u * M (0, 1, 0) + (u * duz) * M (0, 0, 1) =
          p ^ 2 * u + p * uz * (K * p + 2) + uzz * (2 * K * p + 1) := by
        rw [← h_eta1_rel]; linarith
      rw [hM_split]
      have h2 : (M (0, 1, 0) + duz * M (0, 0, 1)) * u =
          u * M (0, 1, 0) + (u * duz) * M (0, 0, 1) := by ring
      rw [h2, h1]
      dsimp only [uz, duz, uzCurve]
      rw [hpow_kp1]; field_simp; ring
    have h_num_d : HasDerivAt
        (fun u' ↦ Φ 0 u' (uzCurve r₁ u') + ((2 + K * p) / K) * uzCurve r₁ u' +
          ((1 + K * p) / K ^ 2) * u')
        (M (0, 1, duz) + ((2 + K * p) / K) * duz + (1 + K * p) / K ^ 2) u := by
      have h1 := h_uzz_d.add (h_uz_d.const_mul ((2 + K * p) / K))
      have h2 : HasDerivAt (fun u' : ℝ ↦ ((1 + K * p) / K ^ 2) * u') ((1 + K * p) / K ^ 2) u := by
        simpa using (hasDerivAt_id u).const_mul ((1 + K * p) / K ^ 2)
      exact h1.add h2
    have h_inv_d := h_inv_rpow_deriv u hu
    have hW_fn : W r₁ = fun u' ↦
        (1 / u' ^ (2 * K * p + 1)) *
          (Φ 0 u' (uzCurve r₁ u') + ((2 + K * p) / K) * uzCurve r₁ u' +
            ((1 + K * p) / K ^ 2) * u') := by
      ext u'; simp [W, invariantW_def]
    rw [hW_fn]
    refine (h_inv_d.mul h_num_d).congr_deriv ?_
    have hM_div : M (0, 1, duz) =
        ((2 * K * p + 1) * (uzz + ((2 + K * p) / K) * uz + ((1 + K * p) / K ^ 2) * u) -
          ((2 + K * p) / K) * (duz * u) - ((1 + K * p) / K ^ 2) * u) / u :=
      (eq_div_iff hu_ne).mpr hM_val
    rw [hM_div, hpow_2kp2]
    have hrpow_2kp1_ne : u ^ (2 * K * p + 1) ≠ 0 := (Real.rpow_pos_of_pos hu _).ne'
    field_simp; ring
  have hW_const : ∀ r₁ u : ℝ, 0 < u → W r₁ u = W r₁ 1 := by
    intro r₁ u hu
    have hcomp_deriv : ∀ t : ℝ, deriv (fun s : ℝ ↦ W r₁ (Real.exp s)) t = 0 := by
      intro t
      have hc : HasDerivAt (fun s : ℝ ↦ W r₁ (Real.exp s)) (0 * Real.exp t) t := by
        simpa [Function.comp_def] using
          (hW_hasDeriv r₁ (Real.exp t) (Real.exp_pos t)).comp t (Real.hasDerivAt_exp t)
      rw [hc.deriv, zero_mul]
    have hcomp_diff : Differentiable ℝ (fun s : ℝ ↦ W r₁ (Real.exp s)) :=
      fun t ↦ ((hW_hasDeriv r₁ (Real.exp t) (Real.exp_pos t)).comp t
        (Real.hasDerivAt_exp t)).differentiableAt
    have h_eq := is_const_of_deriv_eq_zero hcomp_diff hcomp_deriv (Real.log u) 0
    simpa [Real.exp_log hu, Real.exp_zero] using h_eq
  have hF_cont : Continuous (fun r₁ ↦ W r₁ 1) := by
    have huz_cont : Continuous (fun r₁ ↦ uzCurve r₁ 1) := by
      dsimp only [uzCurve]
      exact (continuous_id.mul continuous_const).sub continuous_const
    have hcurve_cont : Continuous (fun r₁ : ℝ ↦ ((0 : ℝ), (1 : ℝ), uzCurve r₁ 1)) :=
      continuous_const.prodMk (continuous_const.prodMk huz_cont)
    have hPhi_cont : Continuous (fun r₁ ↦ Φ 0 1 (uzCurve r₁ 1)) := by
      rw [continuous_iff_continuousAt]
      intro r₁
      have hΦat := (hΦ 0 1 (uzCurve r₁ 1) zero_lt_one).continuousAt
      exact hΦat.comp (f := fun t : ℝ ↦ ((0 : ℝ), (1 : ℝ), uzCurve t 1))
        (x := r₁) hcurve_cont.continuousAt
    have hW_eq : (fun r₁ ↦ W r₁ 1) = fun r₁ ↦
        (1 / (1 : ℝ) ^ (2 * K * p + 1)) *
          (Φ 0 1 (uzCurve r₁ 1) + ((2 + K * p) / K) * uzCurve r₁ 1 +
            ((1 + K * p) / K ^ 2) * (1 : ℝ)) := by
      ext r₁
      dsimp only [W]
      rw [invariantW_def]
    rw [hW_eq]
    exact continuous_const.mul
      ((hPhi_cont.add (continuous_const.mul huz_cont)).add continuous_const)
  refine ⟨fun r₁ ↦ W r₁ 1, hF_cont, fun z u uz hu ↦ ?_⟩
  have h_uz_eq : uzCurve (invariantR1 K p u uz) u = uz := by
    have hu_ne : u ≠ 0 := hu.ne'
    have hrpow_ne : u ^ (K * p) ≠ 0 := (Real.rpow_pos_of_pos hu (K * p)).ne'
    have hpow_kp1 : u ^ (K * p + 1) = u ^ (K * p) * u := by
      rw [Real.rpow_add hu, Real.rpow_one]
    dsimp only [uzCurve]
    rw [invariantR1_def, hpow_kp1]; field_simp; ring
  have hW_eval : W (invariantR1 K p u uz) u = invariantW K p u uz (Φ z u uz) := by
    dsimp only [W]; rw [h_uz_eq, hΦ_indep_z z u uz hu]
  have h_eq := hW_const (invariantR1 K p u uz) u hu
  rw [hW_eval] at h_eq
  have hrpow_ne : u ^ (2 * K * p + 1) ≠ 0 := (Real.rpow_pos_of_pos hu (2 * K * p + 1)).ne'
  rw [invariantW_def] at h_eq
  have h_mul : Φ z u uz + ((2 + K * p) / K) * uz + ((1 + K * p) / K ^ 2) * u =
      u ^ (2 * K * p + 1) * W (invariantR1 K p u uz) 1 := by
    have h1 := congrArg (fun t ↦ u ^ (2 * K * p + 1) * t) h_eq
    rw [← mul_assoc, mul_one_div_cancel hrpow_ne, one_mul] at h1
    exact h1
  linarith

end Papers.arxiv_2310_08296
