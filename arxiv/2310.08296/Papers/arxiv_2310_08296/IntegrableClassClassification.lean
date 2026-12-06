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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Classification of the Fibre-Preserving Integrable Second-Order ODE Class

This module formalizes the general $C^2$ fibre-preserving integrable ODE classification from
Section 2.3 and Section 3.1 of Borgqvist, Ohlsson, Zhou, and Baker (`arXiv:2310.08296v1`):

1. **General $C^2$ fibre-preserving integrable ODE class (Section 2.3)**:
   Proves that for any $C^2$ functions $\xi, f : \mathbb{R} \to \mathbb{R}$ with $\xi(z) \neq 0$
   and any integrating factor $\nu(z) \neq 0$ satisfying `QCalculus.IsClassicalIntegratingFactor`
   for $f / \xi$, the second prolongation $X^{(2)}$ of
   $X = \xi(z)\partial_z + f(z)u\partial_u$ annihilates
   `fibrePreservingInvariantW ξ f ν = (ξ^2 / ν) * fibrePreservingClassLHS ξ f` and therefore
   satisfies the linearised symmetry condition on-shell for
   $$\Delta_{\mathrm{fibre}}(z, u, u_z, u_{zz})
     = u_{zz} + \xi^{-1}(\xi_z - 2f)u_z + \xi^{-2}(f^2 - \xi f_z)u
       - \frac{\nu(z)}{\xi(z)^2}H(r(z, u), v(z, u, u_z))$$
   for any invariants $r, v$ of $X$. Specializing to
   $X_G = -K\exp(pz)\partial_z + u\exp(pz)\partial_u$, $\nu(z) = \exp(-z / K)$, and
   $H(r_2, v) = K^2 r_2^{2Kp + 1} F_{zG}(v)$ recovers the autonomous ODE class $w = F_{zG}(r_1)$.
2. **Counterexample to the printed factor $H / (\nu\xi^2)$ (Section 2.3)**:
   Refutes the printed denominator factor for $\nu$ at $K = 1, p = 1, H \equiv 1$ on-shell.

## Source correspondence

* Section 2.3, displays (`\label{eq:class_fibre}`, `\label{eq:nu}`, lines 188–196) and Section 3.1
  (`\label{eq:general_class_autonomous}`, line 225):
  `Papers.«arxiv-2310.08296».fibrePreservingInvariantW`,
  `Papers.«arxiv-2310.08296».prolongation2_fibrePreservingInvariantW_eq_zero`,
  `Papers.«arxiv-2310.08296».prolongation2_fibrePreservingClass_general_onShell`,
  `Papers.«arxiv-2310.08296».prolongation2_fibrePreservingClass_onShell`,
  `Papers.«arxiv-2310.08296».fibrePreservingClassRHS_generalised`,
  `Papers.«arxiv-2310.08296».prolongation2_fibrePreservingClass_counterexample`.

## Formalization notes

* In Section 2.3 (displays at lines 189 and 194 of `arXiv:2310.08296v1`), the non-homogeneous term
  of the fibre-preserving ODE class is printed as $H(r, v) / (\nu\xi^2)$ (alongside $u_x$ for
  $u_z$), rather than $\nu H(r, v) / \xi^2$ with $\nu$ in the numerator (refuted on-shell in
  `Papers.«arxiv-2310.08296».prolongation2_fibrePreservingClass_counterexample`). Placing $\nu(z)$
  in the numerator restores exact $X^{(2)}$ linearised symmetry invariance for general $C^2$
  fibre-preserving generators and bridges Eq. `eq:class_fibre` directly to
  $w = F_{zG}(r_1)$.
-/

public section

namespace Papers.arxiv_2310_08296

/-! ### 1. General $C^2$ Fibre-Preserving Integrable ODE Class (Section 2.3) -/

/-- The second-order differential invariant
$W_{\mathrm{fibre}}(z, u, u_z, u_{zz}) = \frac{\xi(z)^2}{\nu(z)}
\left(u_{zz} + \xi^{-1}(\xi_z - 2f)u_z + \xi^{-2}(f^2 - \xi f_z)u\right)$
for a general fibre-preserving symmetry $X = \xi(z)\partial_z + f(z)u\partial_u$ with
integrating factor $\nu(z)$. -/
noncomputable def fibrePreservingInvariantW (ξ f ν : ℝ → ℝ) (z u uz uzz : ℝ) : ℝ :=
  (ξ z ^ 2 / ν z) * fibrePreservingClassLHS ξ f z u uz uzz

theorem fibrePreservingInvariantW_def (ξ f ν : ℝ → ℝ) (z u uz uzz : ℝ) :
    fibrePreservingInvariantW ξ f ν z u uz uzz =
      (ξ z ^ 2 / ν z) * fibrePreservingClassLHS ξ f z u uz uzz := by rfl

@[simp, grind =]
theorem fibrePreservingInvariantW_apply (ξ f ν : ℝ → ℝ) (z u uz uzz : ℝ) :
    fibrePreservingInvariantW ξ f ν z u uz uzz =
      (ξ z ^ 2 / ν z) * fibrePreservingClassLHS ξ f z u uz uzz := by rfl

private lemma differentiableAt_deriv_of_contDiffAt2 {f : ℝ → ℝ} {z : ℝ}
    (hf : ContDiffAt ℝ 2 f z) : DifferentiableAt ℝ (deriv f) z := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fun z' ↦ fderiv ℝ f z' 1) z :=
    h1.clm_apply (differentiableAt_const (1 : ℝ))
  simpa only [fderiv_apply_one_eq_deriv] using h2

private lemma deriv_const_mul_var (c x : ℝ) : deriv (fun y : ℝ ↦ c * y) x = c := by
  simp

private noncomputable def fibrePreservingPoly (ξ f : ℝ → ℝ) (z u uz uzz : ℝ) : ℝ :=
  ξ z ^ 2 * uzz + ξ z * (deriv ξ z - 2 * f z) * uz + (f z ^ 2 - ξ z * deriv f z) * u

private lemma fibrePreservingInvariantW_eq_inv_mul_poly {ξ f ν : ℝ → ℝ} {z : ℝ}
    (u uz uzz : ℝ) (hξ0 : ξ z ≠ 0) :
    fibrePreservingInvariantW ξ f ν z u uz uzz =
      (ν z)⁻¹ * fibrePreservingPoly ξ f z u uz uzz := by
  rw [fibrePreservingInvariantW_def, fibrePreservingClassLHS_def, fibrePreservingPoly]
  field_simp

private lemma differentiableAt_fibrePreservingPoly {ξ f : ℝ → ℝ} {z u uz uzz : ℝ}
    (hξ : ContDiffAt ℝ 2 ξ z) (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ
      (fun q : ℝ × ℝ × ℝ × ℝ ↦ fibrePreservingPoly ξ f q.1 q.2.1 q.2.2.1 q.2.2.2)
      (z, u, uz, uzz) := by
  have hξ0 : DifferentiableAt ℝ ξ z := hξ.differentiableAt (by norm_num)
  have hf0 : DifferentiableAt ℝ f z := hf.differentiableAt (by norm_num)
  have hξ1 : DifferentiableAt ℝ (deriv ξ) z := differentiableAt_deriv_of_contDiffAt2 hξ
  have hf1 : DifferentiableAt ℝ (deriv f) z := differentiableAt_deriv_of_contDiffAt2 hf
  have qz : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.1) (z, u, uz, uzz) :=
    differentiableAt_fst
  have qu : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.1) (z, u, uz, uzz) :=
    differentiableAt_fst.comp (z, u, uz, uzz) differentiableAt_snd
  have quz : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.1) (z, u, uz, uzz) :=
    differentiableAt_fst.comp (z, u, uz, uzz)
      (differentiableAt_snd.comp (z, u, uz, uzz) differentiableAt_snd)
  have quzz : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2) (z, u, uz, uzz) :=
    differentiableAt_snd.comp (z, u, uz, uzz)
      (differentiableAt_snd.comp (z, u, uz, uzz) differentiableAt_snd)
  have cξ : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ ξ q.1) (z, u, uz, uzz) :=
    hξ0.comp (z, u, uz, uzz) qz
  have cf : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ f q.1) (z, u, uz, uzz) :=
    hf0.comp (z, u, uz, uzz) qz
  have cξ' : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ deriv ξ q.1) (z, u, uz, uzz) := by
    change DifferentiableAt ℝ (deriv ξ ∘ fun q : ℝ × ℝ × ℝ × ℝ ↦ q.1) (z, u, uz, uzz)
    exact hξ1.comp (z, u, uz, uzz) qz
  have cf' : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ deriv f q.1) (z, u, uz, uzz) := by
    change DifferentiableAt ℝ (deriv f ∘ fun q : ℝ × ℝ × ℝ × ℝ ↦ q.1) (z, u, uz, uzz)
    exact hf1.comp (z, u, uz, uzz) qz
  unfold fibrePreservingPoly
  exact (((cξ.pow 2).mul quzz).add ((cξ.mul (cξ'.sub (cf.const_mul 2))).mul quz)).add
    (((cf.pow 2).sub (cξ.mul cf')).mul qu)

/-- Joint differentiability of `fibrePreservingInvariantW ξ f ν` at `(z, u, uz, uzz)` when
$\xi, f$ are $C^2$ at $z$ with $\xi(z) \neq 0$, and $\nu$ is differentiable and non-zero at $z$.
-/
theorem differentiableAt_fibrePreservingInvariantW {ξ f ν : ℝ → ℝ} {z u uz uzz : ℝ}
    (hξ : ContDiffAt ℝ 2 ξ z) (hf : ContDiffAt ℝ 2 f z) (hξ0 : ξ z ≠ 0)
    (hν : DifferentiableAt ℝ ν z) (hν0 : ν z ≠ 0) :
    DifferentiableAt ℝ
      (fun q : ℝ × ℝ × ℝ × ℝ ↦ fibrePreservingInvariantW ξ f ν q.1 q.2.1 q.2.2.1 q.2.2.2)
      (z, u, uz, uzz) := by
  have hpoly := differentiableAt_fibrePreservingPoly (u := u) (uz := uz) (uzz := uzz) hξ hf
  have hν_inv :
      DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ (ν q.1)⁻¹) (z, u, uz, uzz) := by
    change DifferentiableAt ℝ ((fun z' ↦ (ν z')⁻¹) ∘ Prod.fst) (z, u, uz, uzz)
    exact (hν.inv hν0).comp (z, u, uz, uzz) differentiableAt_fst
  have hprod : DifferentiableAt ℝ
      (fun q : ℝ × ℝ × ℝ × ℝ ↦
        (ν q.1)⁻¹ * fibrePreservingPoly ξ f q.1 q.2.1 q.2.2.1 q.2.2.2) (z, u, uz, uzz) :=
    hν_inv.mul hpoly
  have hev_z : ∀ᶠ z' in nhds z, ξ z' ≠ 0 := hξ.continuousAt.eventually_ne hξ0
  have hev_q :
      (fun q : ℝ × ℝ × ℝ × ℝ ↦ fibrePreservingInvariantW ξ f ν q.1 q.2.1 q.2.2.1 q.2.2.2)
        =ᶠ[nhds (z, u, uz, uzz)]
      (fun q : ℝ × ℝ × ℝ × ℝ ↦
        (ν q.1)⁻¹ * fibrePreservingPoly ξ f q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    filter_upwards [continuousAt_fst.eventually hev_z] with q hq
    exact fibrePreservingInvariantW_eq_inv_mul_poly q.2.1 q.2.2.1 q.2.2.2 hq
  exact hprod.congr_of_eventuallyEq hev_q

private lemma contDiffAt_fibrePreservingXi (ξ f : ℝ → ℝ) {z u : ℝ}
    (hξ : ContDiffAt ℝ 2 ξ z) :
    ContDiffAt ℝ 2 (Function.uncurry (planarXi (fibrePreservingGenerator ξ f))) (z, u) := by
  have hfn : Function.uncurry (planarXi (fibrePreservingGenerator ξ f)) =
      fun q : ℝ × ℝ ↦ ξ q.1 := by
    ext q; simp [Function.uncurry]
  rw [hfn]
  exact hξ.comp (z, u) contDiff_fst.contDiffAt

private lemma contDiffAt_fibrePreservingEta (ξ f : ℝ → ℝ) {z u : ℝ}
    (hf : ContDiffAt ℝ 2 f z) :
    ContDiffAt ℝ 2 (Function.uncurry (planarEta (fibrePreservingGenerator ξ f))) (z, u) := by
  have hfn : Function.uncurry (planarEta (fibrePreservingGenerator ξ f)) =
      fun q : ℝ × ℝ ↦ f q.1 * q.2 := by
    ext q; simp [Function.uncurry]
  rw [hfn]
  exact (hf.comp (z, u) contDiff_fst.contDiffAt).mul contDiff_snd.contDiffAt

private lemma prolongedEta1_fibrePreservingGenerator {ξ f : ℝ → ℝ} {z u uz : ℝ}
    (hξ : DifferentiableAt ℝ ξ z) (hf : DifferentiableAt ℝ f z) :
    prolongedEta1 (fibrePreservingGenerator ξ f) z u uz =
      deriv f z * u + (f z - deriv ξ z) * uz := by
  have hxi_d : DifferentiableAt ℝ
      (Function.uncurry (planarXi (fibrePreservingGenerator ξ f))) (z, u) := by
    have hfn : Function.uncurry (planarXi (fibrePreservingGenerator ξ f)) =
        fun q : ℝ × ℝ ↦ ξ q.1 := by
      ext q; simp [Function.uncurry]
    rw [hfn]; exact hξ.comp (z, u) differentiableAt_fst
  have heta_d : DifferentiableAt ℝ
      (Function.uncurry (planarEta (fibrePreservingGenerator ξ f))) (z, u) := by
    have hfn : Function.uncurry (planarEta (fibrePreservingGenerator ξ f)) =
        fun q : ℝ × ℝ ↦ f q.1 * q.2 := by
      ext q; simp [Function.uncurry]
    rw [hfn]; exact (hf.comp (z, u) differentiableAt_fst).mul differentiableAt_snd
  rw [prolongedEta1_eq_coord_sum _ hxi_d heta_d]
  have h1 : deriv (fun z' ↦ planarEta (fibrePreservingGenerator ξ f) z' u) z =
      deriv f z * u := by
    simp only [planarEta_fibrePreservingGenerator]
    exact (hf.hasDerivAt.mul_const u).deriv
  have h2 : deriv (fun u' ↦ planarEta (fibrePreservingGenerator ξ f) z u') u = f z := by
    simp only [planarEta_fibrePreservingGenerator]
    exact deriv_const_mul_var (f z) u
  have h3 : deriv (fun z' ↦ planarXi (fibrePreservingGenerator ξ f) z' u) z = deriv ξ z := by
    simp
  have h4 : deriv (fun u' ↦ planarXi (fibrePreservingGenerator ξ f) z u') u = 0 := by
    simp
  rw [h1, h2, h3, h4]
  ring

private lemma prolongedEta2_fibrePreservingGenerator {ξ f : ℝ → ℝ} {z u uz uzz : ℝ}
    (hξ : ContDiffAt ℝ 2 ξ z) (hf : ContDiffAt ℝ 2 f z) :
    prolongedEta2 (fibrePreservingGenerator ξ f) z u uz uzz =
      deriv (deriv f) z * u + (2 * deriv f z - deriv (deriv ξ) z) * uz +
        (f z - 2 * deriv ξ z) * uzz := by
  rw [prolongedEta2_eq_coord_sum _ (contDiffAt_fibrePreservingXi ξ f hξ)
    (contDiffAt_fibrePreservingEta ξ f hf)]
  have heta_zz :
      deriv (deriv (fun z' ↦ planarEta (fibrePreservingGenerator ξ f) z' u)) z =
        deriv (deriv f) z * u := by
    have hfn : (fun z' ↦ planarEta (fibrePreservingGenerator ξ f) z' u) =
        fun z' ↦ f z' * u := by
      ext z'; simp
    rw [hfn]
    have hd : deriv (fun z' ↦ f z' * u) =ᶠ[nhds z] fun z' ↦ deriv f z' * u := by
      filter_upwards [(hf.eventually (by norm_num))] with z' hz'
      exact ((hz'.differentiableAt (by norm_num)).hasDerivAt.mul_const u).deriv
    rw [hd.deriv_eq]
    exact ((differentiableAt_deriv_of_contDiffAt2 hf).hasDerivAt.mul_const u).deriv
  have heta_zu :
      deriv (fun z' ↦ deriv (fun u' ↦ planarEta (fibrePreservingGenerator ξ f) z' u') u) z =
        deriv f z := by
    have hfn : (fun z' ↦ deriv (fun u' ↦ planarEta (fibrePreservingGenerator ξ f) z' u') u) =
        f := by
      ext z'
      simp only [planarEta_fibrePreservingGenerator]
      exact deriv_const_mul_var (f z') u
    rw [hfn]
  have heta_uu :
      deriv (deriv (fun u' ↦ planarEta (fibrePreservingGenerator ξ f) z u')) u = 0 := by
    have hfn : deriv (fun u' ↦ planarEta (fibrePreservingGenerator ξ f) z u') =
        fun _ ↦ f z := by
      ext u'
      simp only [planarEta_fibrePreservingGenerator]
      exact deriv_const_mul_var (f z) u'
    rw [hfn, deriv_const]
  have heta_u : deriv (fun u' ↦ planarEta (fibrePreservingGenerator ξ f) z u') u = f z := by
    simp only [planarEta_fibrePreservingGenerator]
    exact deriv_const_mul_var (f z) u
  have hxi_zz :
      deriv (deriv (fun z' ↦ planarXi (fibrePreservingGenerator ξ f) z' u)) z =
        deriv (deriv ξ) z := by
    simp
  have hxi_zu :
      deriv (fun z' ↦ deriv (fun u' ↦ planarXi (fibrePreservingGenerator ξ f) z' u') u) z =
        0 := by
    simp
  have hxi_uu :
      deriv (deriv (fun u' ↦ planarXi (fibrePreservingGenerator ξ f) z u')) u = 0 := by
    simp
  have hxi_z : deriv (fun z' ↦ planarXi (fibrePreservingGenerator ξ f) z' u) z = deriv ξ z := by
    simp
  have hxi_u : deriv (fun u' ↦ planarXi (fibrePreservingGenerator ξ f) z u') u = 0 := by
    simp
  rw [heta_zz, heta_zu, heta_uu, heta_u, hxi_zz, hxi_zu, hxi_uu, hxi_z, hxi_u]
  ring

/-- **General $C^2$ Güngör differential invariant theorem (Section 2.3)**: for any $C^2$
functions $\xi, f : \mathbb{R} \to \mathbb{R}$ with $\xi(z) \neq 0$ and any integrating factor
$\nu$ satisfying `QCalculus.IsClassicalIntegratingFactor (fun z' ↦ f z' / ξ z') ν {z}` with
$\nu(z) \neq 0$, the second prolongation of $X = \xi(z)\partial_z + f(z)u\partial_u$ annihilates
`fibrePreservingInvariantW ξ f ν` at `(z, u, uz, uzz)`. -/
theorem prolongation2_fibrePreservingInvariantW_eq_zero {ξ f ν : ℝ → ℝ} {z u uz uzz : ℝ}
    (hξ : ContDiffAt ℝ 2 ξ z) (hf : ContDiffAt ℝ 2 f z) (hξ0 : ξ z ≠ 0)
    (hν : DifferentiableAt ℝ ν z) (hν0 : ν z ≠ 0)
    (hIF : QCalculus.IsClassicalIntegratingFactor (fun z' ↦ f z' / ξ z') ν {z}) :
    prolongation2 (fibrePreservingGenerator ξ f)
      (fibrePreservingInvariantW ξ f ν) z u uz uzz = 0 := by
  have hξd : DifferentiableAt ℝ ξ z := hξ.differentiableAt (by norm_num)
  have hfd : DifferentiableAt ℝ f z := hf.differentiableAt (by norm_num)
  have hξ'd : DifferentiableAt ℝ (deriv ξ) z := differentiableAt_deriv_of_contDiffAt2 hξ
  have hf'd : DifferentiableAt ℝ (deriv f) z := differentiableAt_deriv_of_contDiffAt2 hf
  have hW_diff := differentiableAt_fibrePreservingInvariantW (u := u) (uz := uz) (uzz := uzz)
    hξ hf hξ0 hν hν0
  have hev_z : ∀ᶠ z' in nhds z, ξ z' ≠ 0 := hξ.continuousAt.eventually_ne hξ0
  have hd_poly_z :
      HasDerivAt (fun z' ↦ fibrePreservingPoly ξ f z' u uz uzz)
        (2 * ξ z * deriv ξ z * uzz +
          (deriv ξ z * (deriv ξ z - 2 * f z) + ξ z * (deriv (deriv ξ) z - 2 * deriv f z)) * uz +
          (2 * f z * deriv f z - (deriv ξ z * deriv f z + ξ z * deriv (deriv f) z)) * u) z := by
    have h1 : HasDerivAt (fun z' ↦ ξ z' ^ 2 * uzz) (2 * ξ z * deriv ξ z * uzz) z := by
      have hp := hξd.hasDerivAt.pow 2
      have hc := hp.mul_const uzz
      convert hc using 1
      ring
    have h2 : HasDerivAt (fun z' ↦ ξ z' * (deriv ξ z' - 2 * f z') * uz)
        ((deriv ξ z * (deriv ξ z - 2 * f z) +
          ξ z * (deriv (deriv ξ) z - 2 * deriv f z)) * uz) z := by
      have hlin := hξ'd.hasDerivAt.sub (hfd.hasDerivAt.const_mul 2)
      exact (hξd.hasDerivAt.mul hlin).mul_const uz
    have h3 : HasDerivAt (fun z' ↦ (f z' ^ 2 - ξ z' * deriv f z') * u)
        ((2 * f z * deriv f z - (deriv ξ z * deriv f z + ξ z * deriv (deriv f) z)) * u) z := by
      have hf2 := hfd.hasDerivAt.pow 2
      have hxf' := hξd.hasDerivAt.mul hf'd.hasDerivAt
      have hm := (hf2.sub hxf').mul_const u
      convert hm using 1
      ring
    exact (h1.add h2).add h3
  have hd_Wz :
      deriv (fun z' ↦ fibrePreservingInvariantW ξ f ν z' u uz uzz) z =
        (-(deriv ν z / ν z ^ 2)) * fibrePreservingPoly ξ f z u uz uzz +
          (ν z)⁻¹ *
            (2 * ξ z * deriv ξ z * uzz +
              (deriv ξ z * (deriv ξ z - 2 * f z) +
                ξ z * (deriv (deriv ξ) z - 2 * deriv f z)) * uz +
              (2 * f z * deriv f z -
                (deriv ξ z * deriv f z + ξ z * deriv (deriv f) z)) * u) := by
    have hev : (fun z' ↦ fibrePreservingInvariantW ξ f ν z' u uz uzz) =ᶠ[nhds z]
        (fun z' ↦ (ν z')⁻¹ * fibrePreservingPoly ξ f z' u uz uzz) := by
      filter_upwards [hev_z] with z' hz'
      exact fibrePreservingInvariantW_eq_inv_mul_poly u uz uzz hz'
    have hinv : HasDerivAt (fun z' ↦ (ν z')⁻¹) (-(deriv ν z) / ν z ^ 2) z :=
      hν.hasDerivAt.inv hν0
    have hprod := (hinv.mul hd_poly_z).deriv
    change deriv (fun z' ↦ (ν z')⁻¹ * fibrePreservingPoly ξ f z' u uz uzz) z = _ at hprod
    rw [hev.deriv_eq, hprod]
    ring
  have hd_Wu :
      deriv (fun u' ↦ fibrePreservingInvariantW ξ f ν z u' uz uzz) u =
        (ν z)⁻¹ * (f z ^ 2 - ξ z * deriv f z) := by
    have hfn : (fun u' ↦ fibrePreservingInvariantW ξ f ν z u' uz uzz) =
        fun u' ↦ (ν z)⁻¹ * fibrePreservingPoly ξ f z u' uz uzz := by
      ext u'; exact fibrePreservingInvariantW_eq_inv_mul_poly u' uz uzz hξ0
    rw [hfn]
    have hd : HasDerivAt (fun u' ↦ (ν z)⁻¹ * fibrePreservingPoly ξ f z u' uz uzz)
        ((ν z)⁻¹ * (0 + 0 + (f z ^ 2 - ξ z * deriv f z) * 1)) u := by
      unfold fibrePreservingPoly
      exact (((hasDerivAt_const u _).add (hasDerivAt_const u _)).add
        ((hasDerivAt_id u).const_mul _)).const_mul _
    rw [hd.deriv]; ring
  have hd_Wuz :
      deriv (fun uz' ↦ fibrePreservingInvariantW ξ f ν z u uz' uzz) uz =
        (ν z)⁻¹ * (ξ z * (deriv ξ z - 2 * f z)) := by
    have hfn : (fun uz' ↦ fibrePreservingInvariantW ξ f ν z u uz' uzz) =
        fun uz' ↦ (ν z)⁻¹ * fibrePreservingPoly ξ f z u uz' uzz := by
      ext uz'; exact fibrePreservingInvariantW_eq_inv_mul_poly u uz' uzz hξ0
    rw [hfn]
    have hd : HasDerivAt (fun uz' ↦ (ν z)⁻¹ * fibrePreservingPoly ξ f z u uz' uzz)
        ((ν z)⁻¹ * (0 + (ξ z * (deriv ξ z - 2 * f z)) * 1 + 0)) uz := by
      unfold fibrePreservingPoly
      exact (((hasDerivAt_const uz _).add ((hasDerivAt_id uz).const_mul _)).add
        (hasDerivAt_const uz _)).const_mul _
    rw [hd.deriv]; ring
  have hd_Wuzz :
      deriv (fun uzz' ↦ fibrePreservingInvariantW ξ f ν z u uz uzz') uzz =
        (ν z)⁻¹ * ξ z ^ 2 := by
    have hfn : (fun uzz' ↦ fibrePreservingInvariantW ξ f ν z u uz uzz') =
        fun uzz' ↦ (ν z)⁻¹ * fibrePreservingPoly ξ f z u uz uzz' := by
      ext uzz'; exact fibrePreservingInvariantW_eq_inv_mul_poly u uz uzz' hξ0
    rw [hfn]
    have hd : HasDerivAt (fun uzz' ↦ (ν z)⁻¹ * fibrePreservingPoly ξ f z u uz uzz')
        ((ν z)⁻¹ * (ξ z ^ 2 * 1 + 0 + 0)) uzz := by
      unfold fibrePreservingPoly
      exact (((((hasDerivAt_id uzz).const_mul _)).add (hasDerivAt_const uzz _)).add
        (hasDerivAt_const uzz _)).const_mul _
    rw [hd.deriv]; ring
  have hν_eq : deriv ν z = (f z / ξ z) * ν z := hIF z (Set.mem_singleton z)
  rw [prolongation2_eq_coord_sum (fibrePreservingGenerator ξ f) hW_diff,
    planarXi_fibrePreservingGenerator, planarEta_fibrePreservingGenerator,
    prolongedEta1_fibrePreservingGenerator hξd hfd,
    prolongedEta2_fibrePreservingGenerator hξ hf,
    hd_Wz, hd_Wu, hd_Wuz, hd_Wuzz, hν_eq]
  unfold fibrePreservingPoly
  field_simp
  ring

/-- **General $C^2$ fibre-preserving on-shell ODE invariance theorem (Section 2.3)**: for any
$C^2$ functions $\xi, f : \mathbb{R} \to \mathbb{R}$ with $\xi(z) \neq 0$, integrating factor
$\nu(z) \neq 0$ satisfying `QCalculus.IsClassicalIntegratingFactor (fun z' ↦ f z' / ξ z') ν {z}`,
and jointly differentiable invariants $r(z, u)$ and $v(z, u, u_z)$ of
$X = \xi(z)\partial_z + f(z)u\partial_u$, any differentiable $H(r, v)$ yields an ODE
`fibrePreservingClassLHS ξ f = fibrePreservingClassRHS ξ ν r v H` annihilated on-shell by
$X^{(2)}$. -/
theorem prolongation2_fibrePreservingClass_general_onShell
    {ξ f ν : ℝ → ℝ} {r : ℝ → ℝ → ℝ} {v : ℝ → ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {z u uz uzz : ℝ}
    (hξ : ContDiffAt ℝ 2 ξ z) (hf : ContDiffAt ℝ 2 f z) (hξ0 : ξ z ≠ 0)
    (hν : DifferentiableAt ℝ ν z) (hν0 : ν z ≠ 0)
    (hIF : QCalculus.IsClassicalIntegratingFactor (fun z' ↦ f z' / ξ z') ν {z})
    (hr : DifferentiableAt ℝ (Function.uncurry r) (z, u))
    (hv : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2) (z, u, uz))
    (hH : DifferentiableAt ℝ (Function.uncurry H) (r z u, v z u uz))
    (hr_inv : planarAct (fibrePreservingGenerator ξ f) r z u = 0)
    (hv_inv : prolongation1 (fibrePreservingGenerator ξ f) v z u uz = 0)
    (hshell :
      fibrePreservingClassLHS ξ f z u uz uzz = fibrePreservingClassRHS ξ ν r v H z u uz) :
    prolongation2 (fibrePreservingGenerator ξ f)
      (fun z' u' uz' uzz' ↦
        fibrePreservingClassLHS ξ f z' u' uz' uzz' -
          fibrePreservingClassRHS ξ ν r v H z' u' uz')
      z u uz uzz = 0 := by
  let X := fibrePreservingGenerator ξ f
  let J : ℝ → ℝ → ℝ → ℝ → ℝ := fun z' u' uz' uzz' ↦
    fibrePreservingInvariantW ξ f ν z' u' uz' uzz' - H (r z' u') (v z' u' uz')
  let Δ : ℝ → ℝ → ℝ → ℝ → ℝ := fun z' u' uz' uzz' ↦
    fibrePreservingClassLHS ξ f z' u' uz' uzz' - fibrePreservingClassRHS ξ ν r v H z' u' uz'
  have hW_diff := differentiableAt_fibrePreservingInvariantW (u := u) (uz := uz) (uzz := uzz)
    hξ hf hξ0 hν hν0
  have hJ_inv : prolongation2 X J z u uz uzz = 0 :=
    prolongation2_sub_comp_eq_zero X r v (fibrePreservingInvariantW ξ f ν) H z u uz uzz
      hH hr hv hW_diff hr_inv hv_inv
      (prolongation2_fibrePreservingInvariantW_eq_zero hξ hf hξ0 hν hν0 hIF)
  have hJ_zero : J z u uz uzz = 0 := by
    dsimp only [J]
    rw [fibrePreservingInvariantW_def, hshell, fibrePreservingClassRHS_def]
    field_simp
    ring
  let p₂ : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
    (z, fun _ ↦ u, fun _ ↦ uz, fun _ ↦ uzz)
  let ξvec := (X.xi z (fun _ ↦ u), X.eta z (fun _ ↦ u),
    X.prolong1Coeff z (fun _ ↦ u) (fun _ ↦ uz),
    X.prolong2Coeff z (fun _ ↦ u) (fun _ ↦ uz) (fun _ ↦ uzz))
  let liftΔ : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ :=
    fun q ↦ Δ q.1 (q.2.1 0) (q.2.2.1 0) (q.2.2.2 0)
  let liftJ : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ :=
    fun q ↦ J q.1 (q.2.1 0) (q.2.2.1 0) (q.2.2.2 0)
  let μ : ℝ → ℝ := fun z' ↦ ν z' / ξ z' ^ 2
  have hμ_diff : DifferentiableAt ℝ μ z :=
    hν.div ((hξ.differentiableAt (by norm_num)).pow 2) (pow_ne_zero 2 hξ0)
  have hμ_lift : DifferentiableAt ℝ
      (fun q : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ μ q.1) p₂ := by
    change DifferentiableAt ℝ (μ ∘ Prod.fst) p₂
    exact hμ_diff.comp p₂ differentiableAt_fst
  have hJ_lift : DifferentiableAt ℝ liftJ p₂ := by
    let p2q : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ × ℝ × ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ))).prod
        (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
            ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))).comp
              (ContinuousLinearMap.snd ℝ ℝ
                ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ))))).prod
          (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
              ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
                ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))).comp
                  (ContinuousLinearMap.snd ℝ ℝ
                    ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)))))).prod
            ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
              ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
                ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))).comp
                  (ContinuousLinearMap.snd ℝ ℝ
                    ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ))))))))
    let p2r : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))
    let p2v : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))))
    have hr_q : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ r q.1 q.2.1) (z, u, uz, uzz) := by
      change DifferentiableAt ℝ (Function.uncurry r ∘ p2r) (z, u, uz, uzz)
      exact hr.comp (z, u, uz, uzz) p2r.differentiableAt
    have hv_q : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2.1)
        (z, u, uz, uzz) := by
      change DifferentiableAt ℝ ((fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2) ∘ p2v) (z, u, uz, uzz)
      exact hv.comp (z, u, uz, uzz) p2v.differentiableAt
    have hH_q : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ H (r q.1 q.2.1) (v q.1 q.2.1 q.2.2.1))
        (z, u, uz, uzz) := by
      change DifferentiableAt ℝ
        (Function.uncurry H ∘ fun q ↦ (r q.1 q.2.1, v q.1 q.2.1 q.2.2.1))
        (z, u, uz, uzz)
      exact hH.comp (z, u, uz, uzz) (hr_q.prodMk hv_q)
    have hJ_q : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ J q.1 q.2.1 q.2.2.1 q.2.2.2)
        (z, u, uz, uzz) := hW_diff.sub hH_q
    change DifferentiableAt ℝ
      ((fun q : ℝ × ℝ × ℝ × ℝ ↦ J q.1 q.2.1 q.2.2.1 q.2.2.2) ∘ p2q) p₂
    exact hJ_q.comp p₂ p2q.differentiableAt
  have hev_ξ : ∀ᶠ z' in nhds z, ξ z' ≠ 0 := hξ.continuousAt.eventually_ne hξ0
  have hev_ν : ∀ᶠ z' in nhds z, ν z' ≠ 0 := hν.continuousAt.eventually_ne hν0
  have hev_lift : liftΔ =ᶠ[nhds p₂] fun q ↦ μ q.1 * liftJ q := by
    filter_upwards [continuousAt_fst.eventually (hev_ξ.and hev_ν)] with q ⟨hqξ, hqν⟩
    dsimp only [liftΔ, liftJ, Δ, J, μ]
    rw [fibrePreservingInvariantW_def, fibrePreservingClassRHS_def]
    field_simp
  have hmul_fderiv :
      HasFDerivAt (fun q ↦ μ q.1 * liftJ q)
        ((μ z) • fderiv ℝ liftJ p₂ + (liftJ p₂) • fderiv ℝ (fun q ↦ μ q.1) p₂) p₂ :=
    hμ_lift.hasFDerivAt.mul hJ_lift.hasFDerivAt
  rw [prolongation2_def, Manifold.PointVectorField.prolong2Action_def]
  change fderiv ℝ liftΔ p₂ ξvec = 0
  rw [hev_lift.fderiv_eq, hmul_fderiv.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change (μ z) * fderiv ℝ liftJ p₂ ξvec + J z u uz uzz * _ = 0
  rw [hJ_zero, zero_mul, add_zero]
  rw [prolongation2_def, Manifold.PointVectorField.prolong2Action_def] at hJ_inv
  change fderiv ℝ liftJ p₂ ξvec = 0 at hJ_inv
  rw [hJ_inv, mul_zero]

/-- Specializing $H(r_2, v) = K^2 r_2^{2Kp + 1} F_{zG}(v)$ in the fibre-preserving right-hand side
`fibrePreservingClassRHS` recovers the autonomous ODE right-hand side
$u^{2Kp + 1} F_{zG}(r_1(u, u_z))$ identically for $K \neq 0$ and $u > 0$. -/
theorem fibrePreservingClassRHS_generalised {K p z u uz : ℝ} (F_zG : ℝ → ℝ)
    (_hK : K ≠ 0) (hu : 0 < u) :
    fibrePreservingClassRHS (generalisedXi K p) (fibrePreservingIntegratingFactor K)
        (invariantR2 K) (fun _ u' uz' ↦ invariantR1 K p u' uz')
        (fun r₂ v ↦ K ^ 2 * r₂ ^ (2 * K * p + 1) * F_zG v) z u uz =
      autonomousClassRHS K p F_zG u uz := by
  rw [fibrePreservingClassRHS_def, autonomousClassRHS_def,
    fibrePreservingIntegratingFactor_def, generalisedXi_def, invariantR2_def]
  have hexp_pos : 0 < Real.exp (z / K) := Real.exp_pos _
  have hmul : (u * Real.exp (z / K)) ^ (2 * K * p + 1) =
      u ^ (2 * K * p + 1) * (Real.exp (z / K)) ^ (2 * K * p + 1) :=
    Real.mul_rpow hu.le hexp_pos.le
  have hexp_pow : (Real.exp (z / K)) ^ (2 * K * p + 1) =
      Real.exp ((z / K) * (2 * K * p + 1)) :=
    (Real.exp_mul (z / K) (2 * K * p + 1)).symm
  have hexp_prod : Real.exp (-(z / K)) * Real.exp ((z / K) * (2 * K * p + 1)) =
      Real.exp (p * z) ^ 2 := by
    rw [← Real.exp_add, sq, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hexp_pz_ne : Real.exp (p * z) ≠ 0 := Real.exp_ne_zero _
  rw [hmul, hexp_pow]
  calc
    (Real.exp (-(z / K)) / (-K * Real.exp (p * z)) ^ 2) *
        (K ^ 2 * (u ^ (2 * K * p + 1) * Real.exp ((z / K) * (2 * K * p + 1))) *
          F_zG (invariantR1 K p u uz))
      = ((Real.exp (-(z / K)) * Real.exp ((z / K) * (2 * K * p + 1))) / Real.exp (p * z) ^ 2) *
          (u ^ (2 * K * p + 1) * F_zG (invariantR1 K p u uz)) := by
        field_simp
    _ = u ^ (2 * K * p + 1) * F_zG (invariantR1 K p u uz) := by
        rw [hexp_prod, div_self (pow_ne_zero 2 hexp_pz_ne), one_mul]

/-- **Linearised symmetry invariance of the fibre-preserving ODE class for $X_G$**: for any
differentiable $H(r_2, v)$, $K \neq 0$, and $u > 0$, on the solution locus
`fibrePreservingClassLHS = fibrePreservingClassRHS`, the second prolongation $X_G^{(2)}$
annihilates the fibre-preserving ODE operator. -/
theorem prolongation2_fibrePreservingClass_onShell {K p z u uz uzz : ℝ}
    {H : ℝ → ℝ → ℝ}
    (hH : DifferentiableAt ℝ (Function.uncurry H)
      (invariantR2 K z u, invariantR1 K p u uz))
    (hK : K ≠ 0) (hu : 0 < u)
    (hshell :
      fibrePreservingClassLHS (generalisedXi K p) (fun z' ↦ Real.exp (p * z')) z u uz uzz =
        fibrePreservingClassRHS (generalisedXi K p) (fibrePreservingIntegratingFactor K)
          (invariantR2 K) (fun _ u' uz' ↦ invariantR1 K p u' uz') H z u uz) :
    prolongation2 (generalisedGenerator K p)
      (fun z' u' uz' uzz' ↦
        fibrePreservingClassLHS (generalisedXi K p) (fun s ↦ Real.exp (p * s)) z' u' uz' uzz' -
          fibrePreservingClassRHS (generalisedXi K p) (fibrePreservingIntegratingFactor K)
            (invariantR2 K) (fun _ u'' uz'' ↦ invariantR1 K p u'' uz'') H z' u' uz')
      z u uz uzz = 0 := by
  have hξ_fn : generalisedXi K p = fun z' ↦ -K * Real.exp (p * z') := by
    ext z'; rw [generalisedXi_def]
  have hξ : ContDiffAt ℝ 2 (generalisedXi K p) z := by
    rw [hξ_fn]
    exact (contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)).contDiffAt
  have hf : ContDiffAt ℝ 2 (fun z' ↦ Real.exp (p * z')) z :=
    ((contDiff_const.mul contDiff_id).exp).contDiffAt
  have hξ0 : generalisedXi K p z ≠ 0 := by
    rw [generalisedXi_def]
    exact mul_ne_zero (neg_ne_zero.mpr hK) (Real.exp_ne_zero _)
  have hν : DifferentiableAt ℝ (fibrePreservingIntegratingFactor K) z := by
    have hν_fn : fibrePreservingIntegratingFactor K = fun z' ↦ Real.exp (-(z' / K)) := by
      ext z'; rw [fibrePreservingIntegratingFactor_def]
    rw [hν_fn]
    exact (((hasDerivAt_id z).div_const K).neg.exp).differentiableAt
  have hν0 : fibrePreservingIntegratingFactor K z ≠ 0 := by
    rw [fibrePreservingIntegratingFactor_def]
    exact Real.exp_ne_zero _
  have hIF : QCalculus.IsClassicalIntegratingFactor
      (fun z' ↦ Real.exp (p * z') / generalisedXi K p z')
      (fibrePreservingIntegratingFactor K) {z} :=
    isClassicalIntegratingFactor_fibrePreserving p {z} hK
  have hgen := generalisedGenerator_eq_fibrePreserving K p
  have hr_inv : planarAct (fibrePreservingGenerator (generalisedXi K p)
      (fun z' ↦ Real.exp (p * z'))) (invariantR2 K) z u = 0 := by
    rw [← hgen]; exact generalisedGenerator_act_invariantR2 p z u hK
  have hv_inv : prolongation1 (fibrePreservingGenerator (generalisedXi K p)
      (fun z' ↦ Real.exp (p * z'))) (fun _ u' uz' ↦ invariantR1 K p u' uz') z u uz = 0 := by
    rw [← hgen]; exact prolongation1_generalisedGenerator_invariantR1 p z uz hK hu
  rw [hgen]
  exact prolongation2_fibrePreservingClass_general_onShell hξ hf hξ0 hν hν0 hIF
    (differentiableAt_invariantR2 K z u) (differentiableAt_invariantR1 hu) hH
    hr_inv hv_inv hshell

/-- **Counterexample to the printed factor $H / (\nu\xi^2)$ in Section 2.3**: with
$\nu(z) = \exp(-z / K)$ and $\xi(z) = -K\exp(pz)$, placing $\nu(z)$ in the denominator as
$H(r_2, v) / (\nu(z)\xi(z)^2)$ breaks $X_G^{(2)}$ invariance even on-shell (witnessed at
$K = 1, p = 1, H \equiv 1, z = 0, u = 1, u_z = 0, u_{zz} = -1$, where
$\Delta_{\mathrm{printed}} = 0$ but $X_G^{(2)}(\Delta_{\mathrm{printed}}) = 2 \neq 0$). -/
theorem prolongation2_fibrePreservingClass_counterexample :
    let K : ℝ := 1
    let p : ℝ := 1
    let Δ_printed : ℝ → ℝ → ℝ → ℝ → ℝ := fun z u uz uzz ↦
      fibrePreservingClassLHS (generalisedXi K p) (fun s ↦ Real.exp (p * s)) z u uz uzz -
        1 / (fibrePreservingIntegratingFactor K z * generalisedXi K p z ^ 2)
    Δ_printed 0 1 0 (-1) = 0 ∧
      prolongation2 (generalisedGenerator K p) Δ_printed 0 1 0 (-1) ≠ 0 := by
  intro K p Δ_printed
  have hLHS : ∀ z u uz uzz : ℝ,
      fibrePreservingClassLHS (generalisedXi 1 1) (fun s ↦ Real.exp (1 * s)) z u uz uzz =
        uzz + 3 * uz + 2 * u := by
    intro z u uz uzz
    rw [fibrePreservingClassLHS_generalised (hK := one_ne_zero), autonomousClassLHS_def]
    norm_num
  have hΔ_eq : Δ_printed = fun z u uz uzz ↦ uzz + 3 * uz + 2 * u - Real.exp (-z) := by
    ext z u uz uzz
    dsimp only [Δ_printed, K, p]
    rw [hLHS, fibrePreservingIntegratingFactor_def, generalisedXi_def]
    have hexp : Real.exp (-z) * Real.exp z ^ 2 = Real.exp z := by
      rw [sq, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    simp only [div_one, one_mul, neg_mul, even_two, Even.neg_pow]
    rw [hexp, Real.exp_neg, one_div]
  have hd_z : deriv (fun z' : ℝ ↦ (-1 : ℝ) + 3 * 0 + 2 * 1 - Real.exp (-z')) 0 = 1 := by
    have h1 : HasDerivAt (fun z' : ℝ ↦ Real.exp (-z')) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
    have h2 : HasDerivAt (fun z' : ℝ ↦ (-1 : ℝ) + 3 * 0 + 2 * 1 + -Real.exp (-z')) 1 0 := by
      simpa using h1.neg.const_add ((-1 : ℝ) + 3 * 0 + 2 * 1)
    simpa [sub_eq_add_neg] using h2.deriv
  have h_diff : DifferentiableAt ℝ
      (fun q : ℝ × ℝ × ℝ × ℝ ↦ Δ_printed q.1 q.2.1 q.2.2.1 q.2.2.2) (0, 1, 0, -1) := by
    rw [hΔ_eq]
    have qz : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.1) (0, 1, 0, -1) :=
      differentiableAt_fst
    have qu : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.1) (0, 1, 0, -1) :=
      differentiableAt_fst.comp (0, 1, 0, -1) differentiableAt_snd
    have quz : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.1) (0, 1, 0, -1) :=
      differentiableAt_fst.comp (0, 1, 0, -1)
        (differentiableAt_snd.comp (0, 1, 0, -1) differentiableAt_snd)
    have quzz : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2) (0, 1, 0, -1) :=
      differentiableAt_snd.comp (0, 1, 0, -1)
        (differentiableAt_snd.comp (0, 1, 0, -1) differentiableAt_snd)
    exact ((quzz.add (quz.const_mul 3)).add (qu.const_mul 2)).sub qz.neg.exp
  have h_val0 : Δ_printed 0 1 0 (-1) = 0 := by
    rw [hΔ_eq]; norm_num
  refine ⟨h_val0, ?_⟩
  rw [prolongation2_eq_coord_sum (generalisedGenerator K p) h_diff, hΔ_eq]
  have hd_u : deriv (fun u' : ℝ ↦ (-1 : ℝ) + 3 * 0 + 2 * u' - Real.exp (-0)) 1 = 2 := by
    have hd : HasDerivAt (fun u' : ℝ ↦ (-1 : ℝ) + 3 * 0 + 2 * u' - Real.exp (-0)) 2 1 := by
      simpa using ((hasDerivAt_const (1 : ℝ) ((-1 : ℝ) + 3 * 0)).add
        ((hasDerivAt_id (1 : ℝ)).const_mul 2)).sub_const (Real.exp (-0))
    exact hd.deriv
  have hd_uz : deriv (fun uz' : ℝ ↦ (-1 : ℝ) + 3 * uz' + 2 * 1 - Real.exp (-0)) 0 = 3 := by
    have hd : HasDerivAt (fun uz' : ℝ ↦ (-1 : ℝ) + 3 * uz' + 2 * 1 - Real.exp (-0)) 3 0 := by
      simpa using (((hasDerivAt_const (0 : ℝ) (-1 : ℝ)).add
        ((hasDerivAt_id (0 : ℝ)).const_mul 3)).add_const (2 * 1)).sub_const (Real.exp (-0))
    exact hd.deriv
  have hd_uzz : deriv (fun uzz' : ℝ ↦ uzz' + 3 * 0 + 2 * 1 - Real.exp (-0)) (-1) = 1 := by
    have hd : HasDerivAt (fun uzz' : ℝ ↦ uzz' + 3 * 0 + 2 * 1 - Real.exp (-0)) 1 (-1) := by
      simpa using (((hasDerivAt_id (-1 : ℝ)).add_const (3 * 0)).add_const (2 * 1)).sub_const
        (Real.exp (-0))
    exact hd.deriv
  rw [hd_z, hd_u, hd_uz, hd_uzz]
  simp only [K, p, planarXi_generalisedGenerator, planarEta_generalisedGenerator,
    prolongedEta1_generalisedGenerator, prolongedEta2_generalisedGenerator,
    generalisedXi_def, generalisedEta_def, generalisedEta1_def, generalisedEta2_def,
    mul_zero, Real.exp_zero, mul_one]
  norm_num

end Papers.arxiv_2310_08296
