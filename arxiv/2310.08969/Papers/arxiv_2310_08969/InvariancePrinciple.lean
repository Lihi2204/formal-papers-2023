module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo
   González, Mechthild Thalhammer, "Generalization of splitting methods based on modified
   potentials to nonlinear evolution equations of parabolic and Schr\"odinger type",
   arXiv:2310.08969, https://arxiv.org/abs/2310.08969. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2310_08969.ModifiedPotential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Invariance Principle for Modified Potentials in the Gross–Pitaevskii Equation

This module formalizes the invariance principle and exact exponential solution representations
from Section 5 of Blanes, Casas, González, and Thalhammer (`arXiv:2310.08969`) for the nonlinear
modified-potential subproblem
$$\frac{\mathrm{d}}{\mathrm{d}t}\psi(t) = -\mathrm{i}\, f(\psi(t))\,\psi(t),
  \qquad t \in [0, \tau],$$
building on the modified potential functionals and Gâteaux annihilation identities from
`Papers.arxiv_2310_08969.ModifiedPotential`, under standard Lean axioms.

## Main declarations

* `hasDerivAt_invG₁`, `hasDerivAt_invG₂`, `hasDerivAt_invG₃`, `hasDerivAt_invG₄`, and
  `hasDerivAt_modPotF`: exact `HasDerivAt` Gâteaux derivative theorems for $g_1, g_2, g_3, g_4$,
  and $f$ along perturbations $v + \varepsilon w$.
* `hasDerivAt_modPotF_along_solution`, `invariance_principle`, and `gpe_modified_step_exact`:
  vanishing of $\frac{\mathrm{d}}{\mathrm{d}t} f(\psi(t))$ along $C^4$ solutions, conservation
  $f(\psi(t)) = f(\psi_0)$ on $[0, \tau]$, and the exact pointwise exponential flow
  $\psi(t) = \mathrm{e}^{-\mathrm{i} t f(\psi_0)} \psi_0$ (`\eqref{eq:EF2G2GPE}`).
* `nls_cubic_invariance`, `nls_cubic_step_exact`, and `nls_cubic_step_exact_from`: the cubic
  Schrödinger specialization $\beta_2 = 0$ on $[0, \tau]$ and the repaired
  $[t_n, t_n + \tau]$ formula ($V = 0$, $\vartheta = 1$) with the elapsed-time factor $(t - t_n)$
  restored (`\eqref{eq:NLS2}`).
* `nls_cubic_step_time_factor_counterexample`: concrete disproof showing that the literal line-583
  formula omitting $(t - t_n)$ fails both the initial condition at $t = t_n$ and the ODE.
* `gaussian_wavepacket_witness`: concrete non-degenerate 1D Gaussian wavepacket solution in a
  harmonic trap verifying joint satisfiability of all hypotheses of `invariance_principle`.

## Source correspondence

* Section 5, equation `\eqref{eq:NLS2}` (lines 542–585 of
  `DoubleCommmutator_GPE_Parabolic_October2023.tex`): cubic nonlinear subproblem invariance and
  exponential flow representation.
* Section 5, Theorem (Invariance principle) and Proof (lines 618–699): Gâteaux derivative
  chain rule and time invariance $f(\psi(t)) = f(\psi_0)$.
* Section 5, Summary, equation `\eqref{eq:EF2G2GPE}` (lines 721–725): exact exponential flow
  representation $\mathcal{E}_{\tau, \beta_1 F_2 + \beta_2 \tau^2 G_2}(\psi_0)
  = \mathrm{e}^{-\mathrm{i}\tau(\beta_1 f_1(\psi_0) + \beta_2 \tau^2 f_2(\psi_0))} \psi_0$.

## Formalization Notes

* Section 5, equation `\eqref{eq:NLS2}` (line 583 of
  `DoubleCommmutator_GPE_Parabolic_October2023.tex`): the manuscript literally writes
  $\Psi_2(x, t) = \mathrm{e}^{-\mathrm{i} \beta_1 |\Psi_2(x, t_n)|^2} \Psi_2(x, t_n)$ for
  $(x, t) \in \Omega \times [t_n, t_n + \tau]$, omitting the elapsed-time factor $(t - t_n)$ in
  the exponent. For $\beta_1 = 1$, $\Psi_0(x) = 1$, $t_n = 0$, and $\tau = 1$, the literal formula
  evaluates to the constant $\mathrm{e}^{-\mathrm{i}}$, which fails both the initial condition at
  $t = t_n$ ($\mathrm{e}^{-\mathrm{i}} \neq 1$) and the ODE
  $\mathrm{i}\,\partial_t \Psi_2 = \beta_1 |\Psi_2(\cdot, t_n)|^2 \Psi_2$ (left-hand side $0$
  versus non-zero right-hand side $\mathrm{e}^{-\mathrm{i}}$ of squared modulus $1$, and $1$ at
  $\Psi_0$). See `nls_cubic_step_time_factor_counterexample` for the disproof and
  `nls_cubic_step_exact_from` for the repaired statement on $[t_n, t_n + \tau]$.
-/

public section

namespace Papers.arxiv_2310_08969

open scoped ContDiff
open InnerProductSpace Laplacian LineDeriv

section CalculusHelpers

private lemma lineDeriv_star_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) (w : E) :
    lineDeriv ℝ (fun y ↦ star (f y)) x w = star (lineDeriv ℝ f x w) := by
  have h1 : HasFDerivAt (fun y ↦ Complex.conjCLE (f y))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x)) x :=
    Complex.conjCLE.hasFDerivAt.comp x hf.hasFDerivAt
  change lineDeriv ℝ (fun y ↦ Complex.conjCLE (f y)) x w = Complex.conjCLE (lineDeriv ℝ f x w)
  rw [h1.differentiableAt.lineDeriv_eq_fderiv, hf.lineDeriv_eq_fderiv, h1.fderiv]
  rfl

private lemma re_neg_I_mul_ofReal (r : ℝ) : (-Complex.I * (r : ℂ)).re = 0 := by simp

private lemma re_star_mul_eq (a b : ℂ) : (star a * b).re = (star b * a).re := by
  have h : star a * b = star (star b * a) := by rw [star_mul, star_star, mul_comm]
  rw [h, Complex.star_def, Complex.conj_re]

private lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm]; exact Complex.mul_conj z

private lemma hasDerivAt_ofReal_id (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
  have h : HasDerivAt (fun s : ℝ ↦ Complex.ofRealCLM s) (Complex.ofRealCLM 1) t :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  simpa using h

private lemma hasDerivAt_conj_comp {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ star (f s)) (star f') t := by
  have h1 : HasDerivAt (fun s ↦ Complex.conjCLE (f s)) (Complex.conjCLE f') t :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h
  simpa using h1

private lemma hasDerivAt_re_comp {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s).re) (f'.re) t := by
  have h1 : HasDerivAt (fun s ↦ Complex.reCLM (f s)) (Complex.reCLM f') t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  simpa using h1

private lemma is_const_on_Icc_of_hasDerivAt_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} {τ : ℝ}
    (hd : ∀ s ∈ Set.Icc 0 τ, HasDerivAt g 0 s) {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    g t = g 0 := by
  rcases eq_or_lt_of_le (le_trans ht.1 ht.2) with hτ0 | hτ_pos
  · subst hτ0; rw [le_antisymm ht.2 ht.1]
  · have h0 : (0 : ℝ) ∈ Set.Icc 0 τ := ⟨le_rfl, le_of_lt hτ_pos⟩
    have hunique : UniqueDiffOn ℝ (Set.Icc 0 τ) := uniqueDiffOn_Icc hτ_pos
    refine (convex_Icc 0 τ).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) ht h0
    rw [(hd s hs).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (hunique s hs),
      ContinuousLinearMap.toSpanSingleton_zero]

private lemma contDiff_ofReal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun y ↦ (f y : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

end CalculusHelpers

section GateauxDerivatives

private lemma hasDerivAt_invG₁_along {E : Type*} (u : ℝ → E → ℂ) (w : E → ℂ) (x : E) (t : ℝ)
    (hu0 : HasDerivAt (fun s ↦ u s x) (w x) t) :
    HasDerivAt (fun s ↦ invG₁ (u s) x) (gateauxInvG₁ (u t) w x) t := by
  have hre := hasDerivAt_re_comp ((hasDerivAt_conj_comp hu0).mul hu0)
  rw [show (fun s ↦ invG₁ (u s) x) = fun s ↦ (star (u s x) * u s x).re from
    funext fun s ↦ by rw [invG₁_def, star_mul_self_eq_normSq, Complex.ofReal_re]]
  have hval : (star (w x) * u t x + star (u t x) * w x).re = gateauxInvG₁ (u t) w x := by
    rw [Complex.add_re, re_star_mul_eq (w x) (u t x), gateauxInvG₁_def]; ring
  rwa [hval] at hre

private lemma hasDerivAt_invG₂_along {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u : ℝ → E → ℂ) (w : E → ℂ) (x : E) (t : ℝ)
    (hu0 : HasDerivAt (fun s ↦ u s x) (w x) t)
    (hu2 : HasDerivAt (fun s ↦ Δ (u s) x) (Δ w x) t) :
    HasDerivAt (fun s ↦ invG₂ (u s) x) (gateauxInvG₂ (u t) w x) t := by
  have hre := hasDerivAt_re_comp ((hasDerivAt_conj_comp hu0).mul hu2)
  rw [show (fun s ↦ invG₂ (u s) x) = fun s ↦ (star (u s x) * Δ (u s) x).re from
    funext fun s ↦ invG₂_def (u s) x]
  have hval : (star (w x) * Δ (u t) x + star (u t x) * Δ w x).re = gateauxInvG₂ (u t) w x := by
    rw [Complex.add_re, re_star_mul_eq (w x) (Δ (u t) x), ← laplacian_star, gateauxInvG₂_def]
  rwa [hval] at hre

private lemma hasDerivAt_invG₃_along {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u : ℝ → E → ℂ) (w : E → ℂ) (x : E) (t : ℝ)
    (hu_diff : ∀ s, DifferentiableAt ℝ (u s) x)
    (hu1 : ∀ e, HasDerivAt (fun s ↦ lineDeriv ℝ (u s) x e) (lineDeriv ℝ w x e) t) :
    HasDerivAt (fun s ↦ invG₃ (u s) x) (gateauxInvG₃ (u t) w x) t := by
  let b := stdOrthonormalBasis ℝ E
  have hsum : HasDerivAt
      (fun s ↦ ∑ i, lineDeriv ℝ (fun y ↦ star (u s y)) x (b i) * lineDeriv ℝ (u s) x (b i))
      (∑ i, (star (lineDeriv ℝ w x (b i)) * lineDeriv ℝ (u t) x (b i) +
        star (lineDeriv ℝ (u t) x (b i)) * lineDeriv ℝ w x (b i))) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hfn : (fun s ↦ lineDeriv ℝ (fun y ↦ star (u s y)) x (b i)) =
        fun s ↦ star (lineDeriv ℝ (u s) x (b i)) :=
      funext fun s ↦ lineDeriv_star_complex (hu_diff s) (b i)
    rw [show (fun s ↦ lineDeriv ℝ (fun y ↦ star (u s y)) x (b i) * lineDeriv ℝ (u s) x (b i)) =
      (fun s ↦ star (lineDeriv ℝ (u s) x (b i)) * lineDeriv ℝ (u s) x (b i)) from
        congr_arg (fun f s ↦ f s * lineDeriv ℝ (u s) x (b i)) hfn]
    exact (hasDerivAt_conj_comp (hu1 (b i))).mul (hu1 (b i))
  have hre := hasDerivAt_re_comp hsum
  rw [show (fun s ↦ invG₃ (u s) x) = fun s ↦
    (∑ i, lineDeriv ℝ (fun y ↦ star (u s y)) x (b i) * lineDeriv ℝ (u s) x (b i)).re from
      funext fun s ↦ by simp [invG₃_def, gradPair_def, b]]
  have hval :
      (∑ i, (star (lineDeriv ℝ w x (b i)) * lineDeriv ℝ (u t) x (b i) +
        star (lineDeriv ℝ (u t) x (b i)) * lineDeriv ℝ w x (b i))).re =
      gateauxInvG₃ (u t) w x := by
    simp only [Complex.add_re, Complex.re_sum, gateauxInvG₃_def, gradPair_def, b]
    have hterm : ∀ i,
        (star (lineDeriv ℝ w x (b i)) * lineDeriv ℝ (u t) x (b i)).re +
          (star (lineDeriv ℝ (u t) x (b i)) * lineDeriv ℝ w x (b i)).re =
        2 * (lineDeriv ℝ (fun y ↦ star (u t y)) x (b i) * lineDeriv ℝ w x (b i)).re := by
      intro i
      rw [re_star_mul_eq (lineDeriv ℝ w x (b i)) (lineDeriv ℝ (u t) x (b i)),
        lineDeriv_star_complex (hu_diff t) (b i)]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum]
  rwa [hval] at hre

private lemma hasDerivAt_invG₄_along {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u : ℝ → E → ℂ) (w : E → ℂ) (x : E) (t : ℝ)
    (hu0 : HasDerivAt (fun s ↦ u s x) (w x) t)
    (hu1 : ∀ e, HasDerivAt (fun s ↦ lineDeriv ℝ (u s) x e) (lineDeriv ℝ w x e) t) :
    HasDerivAt (fun s ↦ invG₄ (u s) x) (gateauxInvG₄ (u t) w x) t := by
  let b := stdOrthonormalBasis ℝ E
  have hstar := hasDerivAt_conj_comp hu0
  have hstar2 : HasDerivAt (fun s ↦ (star (u s x)) ^ 2) (2 * star (u t x) * star (w x)) t := by
    rw [show (fun s ↦ (star (u s x)) ^ 2) = fun s ↦ star (u s x) * star (u s x) from
      funext fun s ↦ sq _]
    convert hstar.mul hstar using 1; ring
  have hgp : HasDerivAt (fun s ↦ gradPair (u s) (u s) x) (2 * gradPair (u t) w x) t := by
    rw [show (fun s ↦ gradPair (u s) (u s) x) =
      fun s ↦ ∑ i, lineDeriv ℝ (u s) x (b i) * lineDeriv ℝ (u s) x (b i) from
        funext fun s ↦ gradPair_def (u s) (u s) x, gradPair_def, Finset.mul_sum]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    convert (hu1 (b i)).mul (hu1 (b i)) using 1; ring
  have hre := hasDerivAt_re_comp (hstar2.mul hgp)
  rw [show (fun s ↦ invG₄ (u s) x) = fun s ↦ ((star (u s x)) ^ 2 * gradPair (u s) (u s) x).re from
    funext fun s ↦ invG₄_def (u s) x]
  have hval :
      ((2 * star (u t x) * star (w x)) * gradPair (u t) (u t) x +
        (star (u t x)) ^ 2 * (2 * gradPair (u t) w x)).re = gateauxInvG₄ (u t) w x := by
    simp only [Complex.add_re, gateauxInvG₄_def]
    rw [show 2 * star (u t x) * star (w x) * gradPair (u t) (u t) x =
        ((2 : ℝ) : ℂ) * (star (u t x) * star (w x) * gradPair (u t) (u t) x) by push_cast; ring,
      show (star (u t x)) ^ 2 * (2 * gradPair (u t) w x) =
        ((2 : ℝ) : ℂ) * ((star (u t x)) ^ 2 * gradPair (u t) w x) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rwa [hval] at hre

private lemma hasDerivAt_modPotF_along {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ) (ϑ β₁ β₂ τ : ℝ)
    (u : ℝ → E → ℂ) (w : E → ℂ) (x : E) (t : ℝ)
    (hu_diff : ∀ s, DifferentiableAt ℝ (u s) x)
    (hu0 : HasDerivAt (fun s ↦ u s x) (w x) t)
    (hu1 : ∀ e, HasDerivAt (fun s ↦ lineDeriv ℝ (u s) x e) (lineDeriv ℝ w x e) t)
    (hu2 : HasDerivAt (fun s ↦ Δ (u s) x) (Δ w x) t) :
    HasDerivAt (fun s ↦ modPotF V ϑ β₁ β₂ τ (u s) x)
      (gateauxModPotF V ϑ β₁ β₂ τ (u t) w x) t := by
  have hg1 := hasDerivAt_invG₁_along u w x t hu0
  have hg2 := hasDerivAt_invG₂_along u w x t hu0 hu2
  have hg3 := hasDerivAt_invG₃_along u w x t hu_diff hu1
  have hg4 := hasDerivAt_invG₄_along u w x t hu0 hu1
  have hg5 : HasDerivAt (fun s ↦ invG₅ ϑ (u s) x) (gateauxInvG₅ ϑ (u t) w x) t := by
    rw [show (fun s ↦ invG₅ ϑ (u s) x) = _ from funext fun s ↦ invG₅_def ϑ (u s) x]
    convert ((hg2.const_mul 2).fun_add (hg3.const_mul 3)).const_mul ϑ using 1
    simp only [gateauxInvG₅_def]; ring
  have hg6 : HasDerivAt (fun s ↦ invG₆ V ϑ (u s) x) (gateauxInvG₆ V ϑ (u t) w x) t := by
    rw [show (fun s ↦ invG₆ V ϑ (u s) x) = _ from funext fun s ↦ invG₆_def V ϑ (u s) x]
    convert (hg1.fun_mul (hg5.const_add (Δ V x))).fun_add (hg4.const_mul ϑ) using 1
    simp only [gateauxInvG₆_def]; ring
  have hf1 : HasDerivAt (fun s ↦ invF₁ V ϑ (u s) x) (gateauxInvF₁ ϑ (u t) w x) t := by
    simpa only [invF₁_def, gateauxInvF₁_def] using (hg1.const_mul ϑ).const_add (V x)
  have hf2 : HasDerivAt (fun s ↦ invF₂ V ϑ (u s) x) (gateauxInvF₂ V ϑ (u t) w x) t := by
    rw [show (fun s ↦ invF₂ V ϑ (u s) x) = _ from funext fun s ↦ invF₂_def V ϑ (u s) x]
    convert (hg6.const_mul (4 * ϑ)).const_sub (2 * gradPair V V x) using 1
    simp only [gateauxInvF₂_def]; ring
  rw [show (fun s ↦ modPotF V ϑ β₁ β₂ τ (u s) x) = _ from
    funext fun s ↦ modPotF_def V ϑ β₁ β₂ τ (u s) x]
  convert (hf1.const_mul β₁).fun_add (hf2.const_mul (β₂ * τ ^ 2)) using 1
  simp only [gateauxModPotF_def]

private lemma hasDerivAt_perturb_zero {E : Type*} (v w : E → ℂ) (x : E) :
    HasDerivAt (fun ε : ℝ ↦ v x + (ε : ℂ) * w x) (w x) 0 := by
  simpa using ((hasDerivAt_ofReal_id 0).mul_const (w x)).const_add (v x)

private lemma hasDerivAt_perturb_lineDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v w : E → ℂ} (x e : E) (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    HasDerivAt (fun ε : ℝ ↦ lineDeriv ℝ (fun y ↦ v y + (ε : ℂ) * w y) x e)
      (lineDeriv ℝ w x e) 0 := by
  have heq : (fun ε : ℝ ↦ lineDeriv ℝ (fun y ↦ v y + (ε : ℂ) * w y) x e) =
      fun ε : ℝ ↦ lineDeriv ℝ v x e + (ε : ℂ) * lineDeriv ℝ w x e := funext fun ε ↦
    (hv.lineDifferentiableAt.hasLineDerivAt.add
      (hw.lineDifferentiableAt.hasLineDerivAt.const_mul (ε : ℂ))).deriv
  rw [heq]
  simpa using ((hasDerivAt_ofReal_id 0).mul_const (lineDeriv ℝ w x e)).const_add
    (lineDeriv ℝ v x e)

private lemma hasDerivAt_perturb_laplacian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {v w : E → ℂ} (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (x : E) :
    HasDerivAt (fun ε : ℝ ↦ Δ (fun y ↦ v y + (ε : ℂ) * w y) x) (Δ w x) 0 := by
  have heq : (fun ε : ℝ ↦ Δ (fun y ↦ v y + (ε : ℂ) * w y) x) =
      fun ε : ℝ ↦ Δ v x + (ε : ℂ) * Δ w x := funext fun ε ↦ by
    have hsmul : (fun y ↦ (ε : ℂ) * w y) = (ε : ℂ) • w := rfl
    rw [laplacian_add_apply hv (contDiff_const.mul hw) x, hsmul,
      InnerProductSpace.laplacian_smul (ε : ℂ) (hw.contDiffAt (x := x)), smul_eq_mul]
  rw [heq]
  simpa using ((hasDerivAt_ofReal_id 0).mul_const (Δ w x)).const_add (Δ v x)

/-- Exact Gâteaux derivative of $g_1$ at $v$ in direction $w$. -/
theorem hasDerivAt_invG₁ {E : Type*} (v w : E → ℂ) (x : E) :
    HasDerivAt (fun ε : ℝ ↦ invG₁ (fun y ↦ v y + (ε : ℂ) * w y) x)
      (gateauxInvG₁ v w x) 0 := by
  simpa using hasDerivAt_invG₁_along (fun ε y ↦ v y + (ε : ℂ) * w y) w x 0
    (hasDerivAt_perturb_zero v w x)

/-- Exact Gâteaux derivative of $g_2$ at $v$ in direction $w$. -/
theorem hasDerivAt_invG₂ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v w : E → ℂ} (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (x : E) :
    HasDerivAt (fun ε : ℝ ↦ invG₂ (fun y ↦ v y + (ε : ℂ) * w y) x)
      (gateauxInvG₂ v w x) 0 := by
  simpa using hasDerivAt_invG₂_along (fun ε y ↦ v y + (ε : ℂ) * w y) w x 0
    (hasDerivAt_perturb_zero v w x) (hasDerivAt_perturb_laplacian hv hw x)

/-- Exact Gâteaux derivative of $g_3$ at $v$ in direction $w$. -/
theorem hasDerivAt_invG₃ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v w : E → ℂ} (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (x : E) :
    HasDerivAt (fun ε : ℝ ↦ invG₃ (fun y ↦ v y + (ε : ℂ) * w y) x)
      (gateauxInvG₃ v w x) 0 := by
  have hv1 : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hw1 : Differentiable ℝ w := hw.differentiable (by norm_num)
  simpa using hasDerivAt_invG₃_along (fun ε y ↦ v y + (ε : ℂ) * w y) w x 0
    (fun ε ↦ (hv1 x).add ((hw1 x).const_mul (ε : ℂ)))
    (fun e ↦ hasDerivAt_perturb_lineDeriv x e (hv1 x) (hw1 x))

/-- Exact Gâteaux derivative of $g_4$ at $v$ in direction $w$. -/
theorem hasDerivAt_invG₄ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v w : E → ℂ} (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (x : E) :
    HasDerivAt (fun ε : ℝ ↦ invG₄ (fun y ↦ v y + (ε : ℂ) * w y) x)
      (gateauxInvG₄ v w x) 0 := by
  have hv1 : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hw1 : Differentiable ℝ w := hw.differentiable (by norm_num)
  simpa using hasDerivAt_invG₄_along (fun ε y ↦ v y + (ε : ℂ) * w y) w x 0
    (hasDerivAt_perturb_zero v w x) (fun e ↦ hasDerivAt_perturb_lineDeriv x e (hv1 x) (hw1 x))

/-- Exact Gâteaux derivative of the modified potential $f(v)$ at $v$ in direction $w$
(lines 633–643 of `arXiv:2310.08969`). -/
theorem hasDerivAt_modPotF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ) (ϑ β₁ β₂ τ : ℝ)
    {v w : E → ℂ} (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (x : E) :
    HasDerivAt (fun ε : ℝ ↦ modPotF V ϑ β₁ β₂ τ (fun y ↦ v y + (ε : ℂ) * w y) x)
      (gateauxModPotF V ϑ β₁ β₂ τ v w x) 0 := by
  have hv1 : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hw1 : Differentiable ℝ w := hw.differentiable (by norm_num)
  simpa using hasDerivAt_modPotF_along V ϑ β₁ β₂ τ (fun ε y ↦ v y + (ε : ℂ) * w y) w x 0
    (fun ε ↦ (hv1 x).add ((hw1 x).const_mul (ε : ℂ)))
    (hasDerivAt_perturb_zero v w x) (fun e ↦ hasDerivAt_perturb_lineDeriv x e (hv1 x) (hw1 x))
    (hasDerivAt_perturb_laplacian hv hw x)

end GateauxDerivatives

section InvarianceTheorem

/-- Along any `ContDiff ℝ 4` space-time solution $\psi$ of the nonlinear modified-potential
subproblem $\partial_t \psi = -\mathrm{i}\,f(\psi)\,\psi$, the pointwise time derivative of
$t \mapsto f(\psi(t))(x)$ vanishes identically on $[0, \tau]$ (line 694 of
`arXiv:2310.08969`). -/
theorem hasDerivAt_modPotF_along_solution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : E → ℝ} (hV : ContDiff ℝ 4 V) (ϑ β₁ β₂ τ : ℝ)
    {ψ : ℝ × E → ℂ} (hψ : ContDiff ℝ 4 ψ)
    (hsol : ∀ t ∈ Set.Icc 0 τ, ∀ x : E,
      HasDerivAt (fun s ↦ ψ (s, x))
        (-Complex.I * (modPotF V ϑ β₁ β₂ τ (fun y ↦ ψ (t, y)) x : ℂ) * ψ (t, x)) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) (x : E) :
    HasDerivAt (fun s ↦ modPotF V ϑ β₁ β₂ τ (fun y ↦ ψ (s, y)) x) 0 t := by
  have hψ3 : ContDiff ℝ 3 ψ := hψ.of_le (by norm_num)
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hψ1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hu_diff : ∀ s : ℝ, DifferentiableAt ℝ (fun y ↦ ψ (s, y)) x := fun s ↦
    (hψ1 (s, x)).comp x ((differentiableAt_const s).prodMk differentiableAt_id)
  let w : E → ℂ := fun y ↦ deriv (fun s ↦ ψ (s, y)) t
  have hu0 : HasDerivAt (fun s ↦ ψ (s, x)) (w x) t := by
    simpa only [w, (hsol t ht x).deriv] using hsol t ht x
  have hchain := hasDerivAt_modPotF_along V ϑ β₁ β₂ τ (fun s y ↦ ψ (s, y)) w x t
    hu_diff hu0 (fun e ↦ hasDerivAt_lineDeriv_spaceTime hψ2 t x e)
    (hasDerivAt_laplacian_spaceTime hψ3 t x)
  have hw_eq : w = fun y ↦
      -(Complex.I * (modPotF V ϑ β₁ β₂ τ (fun z ↦ ψ (t, z)) y : ℂ) * ψ (t, y)) := by
    ext y; simp only [w, (hsol t ht y).deriv]; ring
  have hψt : ContDiff ℝ 4 (fun y ↦ ψ (t, y)) := hψ.comp (contDiff_const.prodMk contDiff_id)
  have hgz : gateauxModPotF V ϑ β₁ β₂ τ (fun y ↦ ψ (t, y)) w x = 0 := by
    rw [hw_eq, gateauxModPotF_neg_dir, gateauxModPotF_self hV ϑ β₁ β₂ τ hψt x, neg_zero]
  rwa [hgz] at hchain

/-- **Theorem (Invariance principle)** (lines 618–629 of `arXiv:2310.08969`):
for any `ContDiff ℝ 4` space-time solution $\psi$ of
$\partial_t \psi = -\mathrm{i}\,f(\psi)\,\psi$ on $[0, \tau]$, the modified potential
$f(\psi(t))$ is invariant in time: $f(\psi(t))(x) = f(\psi(0))(x)$ for all $t \in [0, \tau]$
and $x \in E$. -/
theorem invariance_principle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V : E → ℝ} (hV : ContDiff ℝ 4 V) (ϑ β₁ β₂ τ : ℝ)
    {ψ : ℝ × E → ℂ} (hψ : ContDiff ℝ 4 ψ)
    (hsol : ∀ t ∈ Set.Icc 0 τ, ∀ x : E,
      HasDerivAt (fun s ↦ ψ (s, x))
        (-Complex.I * (modPotF V ϑ β₁ β₂ τ (fun y ↦ ψ (t, y)) x : ℂ) * ψ (t, x)) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) (x : E) :
    modPotF V ϑ β₁ β₂ τ (fun y ↦ ψ (t, y)) x =
      modPotF V ϑ β₁ β₂ τ (fun y ↦ ψ (0, y)) x :=
  is_const_on_Icc_of_hasDerivAt_zero
    (fun _ hs ↦ hasDerivAt_modPotF_along_solution hV ϑ β₁ β₂ τ hψ hsol hs x) ht

/-- **Exact exponential flow representation `\eqref{eq:EF2G2GPE}`** (line 722 of
`arXiv:2310.08969`): on $[0, \tau]$, the solution of the nonlinear modified-potential
subproblem is given by pointwise multiplication
$$\psi(t, x) = \mathrm{e}^{-\mathrm{i}\,t\,f(\psi_0)(x)} \, \psi(0, x).$$ -/
theorem gpe_modified_step_exact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V : E → ℝ} (hV : ContDiff ℝ 4 V) (ϑ β₁ β₂ τ : ℝ)
    {ψ : ℝ × E → ℂ} (hψ : ContDiff ℝ 4 ψ)
    (hsol : ∀ t ∈ Set.Icc 0 τ, ∀ x : E,
      HasDerivAt (fun s ↦ ψ (s, x))
        (-Complex.I * (modPotF V ϑ β₁ β₂ τ (fun y ↦ ψ (t, y)) x : ℂ) * ψ (t, x)) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) (x : E) :
    ψ (t, x) =
      Complex.exp (-Complex.I * (t : ℂ) *
        (modPotF V ϑ β₁ β₂ τ (fun y ↦ ψ (0, y)) x : ℂ)) * ψ (0, x) := by
  let f₀ : ℂ := (modPotF V ϑ β₁ β₂ τ (fun y ↦ ψ (0, y)) x : ℂ)
  let g : ℝ → ℂ := fun s ↦ ψ (s, x) * Complex.exp (Complex.I * (s : ℂ) * f₀)
  have hg_deriv : ∀ s ∈ Set.Icc 0 τ, HasDerivAt g 0 s := by
    intro s hs
    have hψ_s : HasDerivAt (fun r ↦ ψ (r, x)) (-Complex.I * f₀ * ψ (s, x)) s := by
      simpa only [f₀, invariance_principle hV ϑ β₁ β₂ τ hψ hsol hs x] using hsol s hs x
    have hexp_arg : HasDerivAt (fun r : ℝ ↦ Complex.I * (r : ℂ) * f₀) (Complex.I * f₀) s := by
      convert ((hasDerivAt_ofReal_id s).const_mul Complex.I).mul_const f₀ using 1; ring
    convert hψ_s.mul hexp_arg.cexp using 1; ring
  have hgt : g t = ψ (0, x) := by
    simpa [g] using is_const_on_Icc_of_hasDerivAt_zero hg_deriv ht
  calc
    ψ (t, x) = ψ (t, x) * (Complex.exp (Complex.I * (t : ℂ) * f₀) *
        Complex.exp (-Complex.I * (t : ℂ) * f₀)) := by
      rw [← Complex.exp_add, show Complex.I * (t : ℂ) * f₀ + -Complex.I * (t : ℂ) * f₀ = 0 by
        ring, Complex.exp_zero, mul_one]
    _ = g t * Complex.exp (-Complex.I * (t : ℂ) * f₀) := by simp only [g]; ring
    _ = ψ (0, x) * Complex.exp (-Complex.I * (t : ℂ) * f₀) := by rw [hgt]
    _ = Complex.exp (-Complex.I * (t : ℂ) * f₀) * ψ (0, x) := mul_comm _ _

/-- **Cubic Schrödinger density invariance `\eqref{eq:NLS2}`** (line 562 of
`arXiv:2310.08969`): in the cubic subproblem $\beta_2 = 0$, the pointwise squared modulus
$|\psi(t, x)|^2$ is preserved in time. -/
theorem nls_cubic_invariance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ) (ϑ β₁ τ : ℝ)
    {ψ : ℝ × E → ℂ}
    (hsol : ∀ t ∈ Set.Icc 0 τ, ∀ x : E,
      HasDerivAt (fun s ↦ ψ (s, x))
        (-Complex.I * (modPotF V ϑ β₁ 0 τ (fun y ↦ ψ (t, y)) x : ℂ) * ψ (t, x)) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) (x : E) :
    Complex.normSq (ψ (t, x)) = Complex.normSq (ψ (0, x)) := by
  have hnorm_deriv : ∀ s ∈ Set.Icc 0 τ, HasDerivAt (fun r ↦ invG₁ (fun y ↦ ψ (r, y)) x) 0 s := by
    intro s hs
    let ws : E → ℂ := fun y ↦
      -Complex.I * (modPotF V ϑ β₁ 0 τ (fun z ↦ ψ (s, z)) y : ℂ) * ψ (s, y)
    have hd := hasDerivAt_invG₁_along (fun r y ↦ ψ (r, y)) ws x s (hsol s hs x)
    have hzero : gateauxInvG₁ (fun y ↦ ψ (s, y)) ws x = 0 := by
      rw [gateauxInvG₁_def]
      have harg : star (ψ (s, x)) * ws x = -Complex.I *
          (((modPotF V ϑ β₁ 0 τ (fun y ↦ ψ (s, y)) x * Complex.normSq (ψ (s, x)) : ℝ) : ℂ)) := by
        simp only [ws]; rw [Complex.ofReal_mul, ← star_mul_self_eq_normSq]; ring
      rw [harg, re_neg_I_mul_ofReal, mul_zero]
    rwa [hzero] at hd
  simpa only [invG₁_def] using is_const_on_Icc_of_hasDerivAt_zero hnorm_deriv ht

/-- **Cubic Schrödinger exact exponential step `\eqref{eq:NLS2}`** (line 583 of
`arXiv:2310.08969`): specialization of `gpe_modified_step_exact` to $\beta_2 = 0$. -/
theorem nls_cubic_step_exact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V : E → ℝ} (hV : ContDiff ℝ 4 V) (ϑ β₁ τ : ℝ)
    {ψ : ℝ × E → ℂ} (hψ : ContDiff ℝ 4 ψ)
    (hsol : ∀ t ∈ Set.Icc 0 τ, ∀ x : E,
      HasDerivAt (fun s ↦ ψ (s, x))
        (-Complex.I * (modPotF V ϑ β₁ 0 τ (fun y ↦ ψ (t, y)) x : ℂ) * ψ (t, x)) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) (x : E) :
    ψ (t, x) =
      Complex.exp (-Complex.I * (t : ℂ) * (β₁ : ℂ) *
        (invF₁ V ϑ (fun y ↦ ψ (0, y)) x : ℂ)) * ψ (0, x) := by
  have h := gpe_modified_step_exact hV ϑ β₁ 0 τ hψ hsol ht x
  have hmod : (modPotF V ϑ β₁ 0 τ (fun y ↦ ψ (0, y)) x : ℂ) =
      (β₁ : ℂ) * (invF₁ V ϑ (fun y ↦ ψ (0, y)) x : ℂ) := by
    simp [modPotF_def]
  rw [h, hmod]; ring_nf

/-- **Repaired cubic Schrödinger exact exponential step `\eqref{eq:NLS2}`** (lines 542–584 of
`arXiv:2310.08969`): for $V = 0$ and $\vartheta = 1$ on an arbitrary interval $[t_n, t_n + \tau]$,
any solution of $\mathrm{i}\,\partial_t \Psi_2(x, t) = \beta_1 |\Psi_2(x, t)|^2 \Psi_2(x, t)$
preserves $|\Psi_2(x, t)|^2 = |\Psi_2(x, t_n)|^2$ and satisfies
$$\Psi_2(x, t)
  = \mathrm{e}^{-\mathrm{i}\,(t - t_n)\,\beta_1\,|\Psi_2(x, t_n)|^2}\,\Psi_2(x, t_n),$$
restoring the elapsed-time factor $(t - t_n)$ omitted in line 583. -/
theorem nls_cubic_step_exact_from {E : Type*} (β₁ tₙ τ : ℝ) (ψ : ℝ × E → ℂ)
    (hsol : ∀ t ∈ Set.Icc tₙ (tₙ + τ), ∀ x : E,
      HasDerivAt (fun s ↦ ψ (s, x))
        (-Complex.I * (β₁ : ℂ) * (Complex.normSq (ψ (t, x)) : ℂ) * ψ (t, x)) t)
    {t : ℝ} (ht : t ∈ Set.Icc tₙ (tₙ + τ)) (x : E) :
    ψ (t, x) =
      Complex.exp (-Complex.I * ((t - tₙ : ℝ) : ℂ) * (β₁ : ℂ) *
        (Complex.normSq (ψ (tₙ, x)) : ℂ)) * ψ (tₙ, x) := by
  let φ : ℝ → ℂ := fun s ↦ ψ (tₙ + s, x)
  have hφ_sol : ∀ s ∈ Set.Icc 0 τ,
      HasDerivAt φ (-Complex.I * (β₁ : ℂ) * (Complex.normSq (φ s) : ℂ) * φ s) s := by
    intro s hs
    have hts : tₙ + s ∈ Set.Icc tₙ (tₙ + τ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcomp := (hsol (tₙ + s) hts x).scomp s ((hasDerivAt_id s).const_add tₙ)
    simpa [φ, Function.comp_def] using hcomp
  have hnorm_deriv : ∀ s ∈ Set.Icc 0 τ, HasDerivAt (fun r ↦ Complex.normSq (φ r)) 0 s := by
    intro s hs
    have hφs := hφ_sol s hs
    have hre := hasDerivAt_re_comp ((hasDerivAt_conj_comp hφs).mul hφs)
    rw [show (fun r ↦ Complex.normSq (φ r)) = fun r ↦ (star (φ r) * φ r).re from
      funext fun r ↦ by rw [star_mul_self_eq_normSq, Complex.ofReal_re]]
    have hzero :
        (star (-Complex.I * (β₁ : ℂ) * (Complex.normSq (φ s) : ℂ) * φ s) * φ s +
          star (φ s) * (-Complex.I * (β₁ : ℂ) * (Complex.normSq (φ s) : ℂ) * φ s)).re = 0 := by
      rw [Complex.add_re,
        re_star_mul_eq (-Complex.I * (β₁ : ℂ) * (Complex.normSq (φ s) : ℂ) * φ s) (φ s)]
      have harg : star (φ s) * (-Complex.I * (β₁ : ℂ) * (Complex.normSq (φ s) : ℂ) * φ s) =
          -Complex.I * (((β₁ * Complex.normSq (φ s) * Complex.normSq (φ s) : ℝ) : ℂ)) := by
        rw [Complex.ofReal_mul, Complex.ofReal_mul, ← star_mul_self_eq_normSq]; ring
      rw [harg, re_neg_I_mul_ofReal, add_zero]
    rwa [hzero] at hre
  have hτ_rel : t - tₙ ∈ Set.Icc 0 τ := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
  let f₀ : ℂ := (β₁ : ℂ) * (Complex.normSq (ψ (tₙ, x)) : ℂ)
  let g : ℝ → ℂ := fun s ↦ φ s * Complex.exp (Complex.I * (s : ℂ) * f₀)
  have hg_deriv : ∀ s ∈ Set.Icc 0 τ, HasDerivAt g 0 s := by
    intro s hs
    have hinv_s : Complex.normSq (φ s) = Complex.normSq (ψ (tₙ, x)) := by
      simpa [φ] using is_const_on_Icc_of_hasDerivAt_zero hnorm_deriv hs
    have hφs : HasDerivAt φ (-Complex.I * f₀ * φ s) s := by
      simpa [f₀, hinv_s, mul_assoc] using hφ_sol s hs
    have hexp_arg : HasDerivAt (fun r : ℝ ↦ Complex.I * (r : ℂ) * f₀) (Complex.I * f₀) s := by
      convert ((hasDerivAt_ofReal_id s).const_mul Complex.I).mul_const f₀ using 1; ring
    convert hφs.mul hexp_arg.cexp using 1; ring
  have hgt : g (t - tₙ) = ψ (tₙ, x) := by
    simpa [g, φ] using is_const_on_Icc_of_hasDerivAt_zero hg_deriv hτ_rel
  have hφt : φ (t - tₙ) = ψ (t, x) := by simp [φ, add_sub_cancel]
  calc
    ψ (t, x) = φ (t - tₙ) * (Complex.exp (Complex.I * ((t - tₙ : ℝ) : ℂ) * f₀) *
        Complex.exp (-Complex.I * ((t - tₙ : ℝ) : ℂ) * f₀)) := by
      rw [← hφt, ← Complex.exp_add, show Complex.I * ((t - tₙ : ℝ) : ℂ) * f₀ +
        -Complex.I * ((t - tₙ : ℝ) : ℂ) * f₀ = 0 by ring, Complex.exp_zero, mul_one]
    _ = g (t - tₙ) * Complex.exp (-Complex.I * ((t - tₙ : ℝ) : ℂ) * f₀) := by
      simp only [g]; ring
    _ = Complex.exp (-Complex.I * ((t - tₙ : ℝ) : ℂ) * (β₁ : ℂ) *
        (Complex.normSq (ψ (tₙ, x)) : ℂ)) * ψ (tₙ, x) := by
      rw [hgt, mul_comm]; simp only [f₀, mul_assoc]

/-- **Source erratum counterexample (`\eqref{eq:NLS2}`, line 583)**: with $V = 0$,
$\vartheta = 1$, $\beta_1 = 1$, $\Psi_0(x) = 1$, $t_n = 0$, and $\tau = 1$ on $E = \mathbb{R}^1$,
the literal line-583 formula
$\Psi_{\mathrm{paper}}(x, t) = \mathrm{e}^{-\mathrm{i} \beta_1 |\Psi_0(x)|^2} \Psi_0(x)$
evaluates to the time-independent constant $\mathrm{e}^{-\mathrm{i}}$, which fails both the
ODE $\mathrm{i}\,\partial_t \Psi_2 = \beta_1 |\Psi_2(\cdot, t_n)|^2 \Psi_2$ (left-hand side $0$
versus right-hand side $\mathrm{e}^{-\mathrm{i}}$ of squared modulus $1$, and $1$ at $\Psi_0$) and
the initial condition at $t = t_n$ ($\mathrm{e}^{-\mathrm{i}} \neq 1$). -/
theorem nls_cubic_step_time_factor_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let β₁ : ℝ := 1
    let tₙ : ℝ := 0
    let τ : ℝ := 1
    let Ψ₀ : E → ℂ := fun _ ↦ 1
    let ΨPaper : ℝ × E → ℂ := fun p ↦
      Complex.exp (-Complex.I * (β₁ : ℂ) * (Complex.normSq (Ψ₀ p.2) : ℂ)) * Ψ₀ p.2
    (∀ t ∈ Set.Icc tₙ (tₙ + τ), ∀ x : E,
      HasDerivAt (fun s ↦ ΨPaper (s, x)) 0 t ∧
        Complex.I * deriv (fun s ↦ ΨPaper (s, x)) t = 0 ∧
        (β₁ : ℂ) * (Complex.normSq (ΨPaper (tₙ, x)) : ℂ) * ΨPaper (t, x) =
          Complex.exp (-Complex.I) ∧
        Complex.normSq ((β₁ : ℂ) * (Complex.normSq (ΨPaper (tₙ, x)) : ℂ) * ΨPaper (t, x)) = 1 ∧
        (β₁ : ℂ) * (Complex.normSq (Ψ₀ x) : ℂ) * Ψ₀ x = 1 ∧
        ¬ HasDerivAt (fun s ↦ ΨPaper (s, x))
          (-Complex.I * (β₁ : ℂ) * (Complex.normSq (ΨPaper (tₙ, x)) : ℂ) * ΨPaper (t, x)) t) ∧
      (∀ x : E, ΨPaper (tₙ, x) = Complex.exp (-Complex.I) ∧ ΨPaper (tₙ, x) ≠ Ψ₀ x) := by
  intro E β₁ tₙ τ Ψ₀ ΨPaper
  have hpaper_eq : ∀ s : ℝ, ∀ x : E, ΨPaper (s, x) = Complex.exp (-Complex.I) := fun s x ↦ by
    simp [ΨPaper, β₁, Ψ₀]
  have hnorm_exp : Complex.normSq (Complex.exp (-Complex.I)) = 1 := by
    rw [show (-Complex.I : ℂ) = (((-1 : ℝ) : ℂ) * Complex.I) by simp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_add_mul_I,
      Real.cos_sq_add_sin_sq]
  have hexp_ne_one : Complex.exp (-Complex.I) ≠ 1 := by
    intro h
    have him := congr_arg Complex.im h
    have hexp_im : (Complex.exp (-Complex.I)).im = -Real.sin 1 := by
      rw [show (-Complex.I : ℂ) = (((-1 : ℝ) : ℂ) * Complex.I) by simp,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    rw [hexp_im, Complex.one_im] at him
    have hsin : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    linarith
  refine ⟨?_, ?_⟩
  · intro t _ x
    have hd0 : HasDerivAt (fun s ↦ ΨPaper (s, x)) 0 t := by
      rw [show (fun s : ℝ ↦ ΨPaper (s, x)) = fun _ ↦ Complex.exp (-Complex.I) from
        funext fun s ↦ hpaper_eq s x]
      exact hasDerivAt_const t (Complex.exp (-Complex.I))
    refine ⟨hd0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hd0.deriv, mul_zero]
    · simp [β₁, hpaper_eq, hnorm_exp]
    · simp [β₁, hpaper_eq, hnorm_exp]
    · simp [β₁, Ψ₀]
    · intro hd_rhs
      have h0 := hd0.unique hd_rhs
      have hne : -Complex.I * (β₁ : ℂ) * (Complex.normSq (ΨPaper (tₙ, x)) : ℂ) *
          ΨPaper (t, x) ≠ 0 := by
        simp [β₁, hpaper_eq, hnorm_exp, Complex.I_ne_zero, Complex.exp_ne_zero]
      exact hne h0.symm
  · intro x
    refine ⟨hpaper_eq tₙ x, ?_⟩
    simpa [hpaper_eq tₙ x, Ψ₀] using hexp_ne_one

end InvarianceTheorem

section ConcreteWitness

private lemma normSq_exp_ofReal_add_ofReal_mul_I (a b : ℝ) :
    Complex.normSq (Complex.exp ((a : ℂ) + (b : ℂ) * Complex.I)) = Real.exp (2 * a) := by
  rw [Complex.exp_add, Complex.normSq_mul, ← Complex.ofReal_exp, Complex.normSq_ofReal,
    Complex.exp_mul_I]
  have him : Complex.normSq ((Complex.cos b : ℂ) + (Complex.sin b : ℂ) * Complex.I) = 1 := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.normSq_add_mul_I,
      Real.cos_sq_add_sin_sq]
  rw [him, mul_one, ← sq, ← Real.exp_nat_mul]; ring_nf

/-- **Concrete joint non-vacuity witness**: on $E = \mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`)
with harmonic potential $V(x) = x_0^2$, $\vartheta = 1$, fourth-order Chin weights
$\beta_1 = 2/3$, $\beta_2 = -1/72$, time step $\tau = 1/10$, and initial Gaussian wavepacket
$\psi_0(x) = \exp(-x_0^2/2 + \mathrm{i} x_0)$, the explicit flow
$\psi(t, x) = \exp(-\mathrm{i}\,t\,f(\psi_0)(x))\,\psi_0(x)$ is of class $C^4$, solves the
nonlinear modified-potential subproblem on $[0, \tau]$, satisfies $\psi_0(0) \neq 0$, and has
non-trivial spatial variation $\psi_0(e_0) \neq \psi_0(0)$. -/
theorem gaussian_wavepacket_witness :
    let E := EuclideanSpace ℝ (Fin 1)
    let V : E → ℝ := fun x ↦ (x 0) ^ 2
    let ϑ : ℝ := 1
    let β₁ : ℝ := 2 / 3
    let β₂ : ℝ := -1 / 72
    let τ : ℝ := 1 / 10
    let ψ₀ : E → ℂ := fun x ↦
      Complex.exp (-(((x 0) ^ 2 / 2 : ℝ) : ℂ) + Complex.I * (x 0 : ℂ))
    let ψ : ℝ × E → ℂ := fun p ↦
      Complex.exp (-Complex.I * (p.1 : ℂ) * (modPotF V ϑ β₁ β₂ τ ψ₀ p.2 : ℂ)) * ψ₀ p.2
    ContDiff ℝ 4 V ∧ ContDiff ℝ 4 ψ ∧
      (∀ t ∈ Set.Icc 0 τ, ∀ x : E,
        HasDerivAt (fun s ↦ ψ (s, x))
          (-Complex.I * (modPotF V ϑ β₁ β₂ τ (fun y ↦ ψ (t, y)) x : ℂ) * ψ (t, x)) t) ∧
      ψ₀ 0 ≠ 0 ∧
      ψ₀ (EuclideanSpace.single 0 1) ≠ ψ₀ 0 := by
  intro E V ϑ β₁ β₂ τ ψ₀ ψ
  have hcoord : ContDiff ℝ 6 (fun x : E ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hV6 : ContDiff ℝ 6 V := hcoord.pow 2
  have hV : ContDiff ℝ 4 V := hV6.of_le (by norm_num)
  have hψ₀6 : ContDiff ℝ 6 ψ₀ :=
    ((contDiff_ofReal_comp ((hcoord.pow 2).div_const 2)).neg.add
      (contDiff_const.mul (contDiff_ofReal_comp hcoord))).cexp
  have hψ₀ : ContDiff ℝ 4 ψ₀ := hψ₀6.of_le (by norm_num)
  let f₀ : E → ℝ := modPotF V ϑ β₁ β₂ τ ψ₀
  have hf₀4 : ContDiff ℝ 4 f₀ := contDiff_modPotF (n := 4) hV6 ϑ β₁ β₂ τ hψ₀6
  have hf₀ : ContDiff ℝ 2 f₀ := hf₀4.of_le (by norm_num)
  have hψ : ContDiff ℝ 4 ψ :=
    (((contDiff_const.mul (contDiff_ofReal_comp contDiff_fst)).mul
      (contDiff_ofReal_comp (hf₀4.comp contDiff_snd))).cexp).mul (hψ₀.comp contDiff_snd)
  have hsol_f₀ : ∀ t : ℝ, ∀ x : E,
      HasDerivAt (fun s ↦ ψ (s, x)) (-Complex.I * (f₀ x : ℂ) * ψ (t, x)) t := by
    intro t x
    have harg : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ) * (f₀ x : ℂ))
        (-Complex.I * (f₀ x : ℂ)) t := by
      convert ((hasDerivAt_ofReal_id t).const_mul (-Complex.I)).mul_const (f₀ x : ℂ) using 1; ring
    convert (harg.cexp.mul_const (ψ₀ x)) using 1; simp only [ψ, f₀]; ring
  have hinv_f₀ : ∀ t ∈ Set.Icc 0 τ, ∀ x : E,
      modPotF V ϑ β₁ β₂ τ (fun y ↦ ψ (t, y)) x = f₀ x := by
    intro t ht x
    have hψ3 : ContDiff ℝ 3 ψ := hψ.of_le (by norm_num)
    have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
    have hψ1 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
    have hd_zero : ∀ s ∈ Set.Icc 0 τ,
        HasDerivAt (fun r ↦ modPotF V ϑ β₁ β₂ τ (fun y ↦ ψ (r, y)) x) 0 s := by
      intro s _
      have hu_diff : ∀ r : ℝ, DifferentiableAt ℝ (fun y ↦ ψ (r, y)) x := fun r ↦
        (hψ1 (r, x)).comp x ((differentiableAt_const r).prodMk differentiableAt_id)
      let ws : E → ℂ := fun y ↦ deriv (fun r ↦ ψ (r, y)) s
      have hu0 : HasDerivAt (fun r ↦ ψ (r, x)) (ws x) s := by
        simpa only [ws, (hsol_f₀ s x).deriv] using hsol_f₀ s x
      have hchain := hasDerivAt_modPotF_along V ϑ β₁ β₂ τ (fun r y ↦ ψ (r, y)) ws x s
        hu_diff hu0 (fun e ↦ hasDerivAt_lineDeriv_spaceTime hψ2 s x e)
        (hasDerivAt_laplacian_spaceTime hψ3 s x)
      have hw_eq : ws = fun y ↦ -(Complex.I * (f₀ y : ℂ) * ψ (s, y)) := by
        ext y; simp only [ws, (hsol_f₀ s y).deriv]; ring
      have hψs : ContDiff ℝ 2 (fun y ↦ ψ (s, y)) :=
        hψ2.comp (contDiff_const.prodMk contDiff_id)
      have hgz : gateauxModPotF V ϑ β₁ β₂ τ (fun y ↦ ψ (s, y)) ws x = 0 := by
        rw [hw_eq, gateauxModPotF_neg_dir, gateauxModPotF_I_mul V ϑ β₁ β₂ τ hψs hf₀ x, neg_zero]
      rwa [hgz] at hchain
    have hψ_zero : (fun y ↦ ψ (0, y)) = ψ₀ := by ext y; simp [ψ]
    simpa only [f₀, hψ_zero] using is_const_on_Icc_of_hasDerivAt_zero hd_zero ht
  refine ⟨hV, hψ, fun t ht x ↦ ?_, by simp [ψ₀], fun heq ↦ ?_⟩
  · rw [hinv_f₀ t ht x]; exact hsol_f₀ t x
  · have hnorm := congr_arg Complex.normSq heq
    have h0_val : ψ₀ 0 = 1 := by simp [ψ₀]
    have h1_norm : Complex.normSq (ψ₀ (EuclideanSpace.single 0 1)) = Real.exp (-1) := by
      have hval : ψ₀ (EuclideanSpace.single 0 1) =
          Complex.exp (((-1 / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I) := by
        simp only [ψ₀, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte]
        congr 1; push_cast; ring
      rw [hval, normSq_exp_ofReal_add_ofReal_mul_I]; ring_nf
    rw [h1_norm, h0_val, Complex.normSq_one] at hnorm
    exact (by rw [ne_eq, Real.exp_eq_one_iff]; norm_num : Real.exp (-1) ≠ 1) hnorm

end ConcreteWitness

end Papers.arxiv_2310_08969
