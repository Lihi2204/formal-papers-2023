module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Dattoli, R. Garra, "A note on
   differential equations of logistic type", arXiv:2308.06135 (v1),
   https://arxiv.org/abs/2308.06135. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2308_06135.LaguerreLogistic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Laguerre Diffusion-Reaction PDE, Operator Evolution, and Burgers Linearizations

This module formalizes Section 4 ("Laguerre-type diffusion-reaction equation", lines 284–327) of
G. Dattoli and R. Garra, *A note on differential equations of logistic type* (`arXiv:2308.06135v1`),
under standard Lean axioms.

Starting from the spatial and temporal partial derivative operators $\partial_x$, $\partial_t$,
and ${}_L\widehat{D}_x = \partial_x x \partial_x$, we analyze the linear Laguerre diffusive
equation
$$\frac{\partial F}{\partial t} = {}_L\widehat{D}_x F = \frac{\partial}{\partial x} x
  \frac{\partial F}{\partial x},$$
its polynomial operatorial and separated-variable solutions, the Hopf–Cole reduction
$u = \partial_x F / F$ to the Laguerre-type Burgers reaction-diffusion equation
$$\frac{\partial u}{\partial t} = \frac{\partial}{\partial x} x \frac{\partial u}{\partial x}
  + \frac{\partial u}{\partial x} + \left(1 + x \frac{\partial}{\partial x}\right) u^2,$$
and the logarithmic Burgers linearization $u = \ln F$ for
$$\frac{\partial u}{\partial t} = \frac{\partial}{\partial x} x \frac{\partial u}{\partial x}
  + x \left(\frac{\partial u}{\partial x}\right)^2.$$

## Main declarations

* `Papers.arxiv_2308_06135.partialX`, `Papers.arxiv_2308_06135.partialT`,
  `Papers.arxiv_2308_06135.laguerreSpatialDeriv` — partial differential operators on
  $\mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and Schwarz symmetry
  `partialT_partialX_eq_partialX_partialT`.
* `Papers.arxiv_2308_06135.iteratedLaguerreDeriv`,
  `Papers.arxiv_2308_06135.polyLaguerreDeriv`,
  `Papers.arxiv_2308_06135.laguerreEvolutionPoly`,
  `Papers.arxiv_2308_06135.tricomiEvolutionPoly` — iterated Laguerre derivatives on
  polynomials, the exponential evolution solution `laguerreEvolutionPoly_pde` for the
  first-order-in-time Laguerre diffusive PDE, and the Tricomi evolution solution
  `tricomiEvolutionPoly_laguerreTime_pde` for the Laguerre-time PDE ${}_L\widehat{D}_t F =
  {}_L\widehat{D}_x F$.
* `Papers.arxiv_2308_06135.expLaguerreEigenSol`,
  `Papers.arxiv_2308_06135.tricomiLaguerreEigenSol` — separated eigenfunction solutions
  $c e^{\lambda t} e_0(\lambda x)$ (`expLaguerreEigenSol_pde`) and
  $c e_0(\lambda t) e_0(\lambda x)$ (`tricomiLaguerreEigenSol_laguerreTime_pde`), together with
  counterexamples `not_tricomiEvolutionPoly_eq_4_1` and `not_tricomiLaguerreEigenSol_eq_4_1`.
* `Papers.arxiv_2308_06135.hopfColeTransform`, `hopfCole_partialT_eq`,
  `partialT_partialX_eq_of_laguerrePDE`, `hopfCole_intermediate_eq`,
  `not_hopfCole_literal_eq_4_6`, `hopfCole_laguerreBurgers_pde`, and
  `expLaguerreEigenSol_hopfCole_solves_laguerreBurgers` — the Hopf–Cole reduction from the
  Laguerre diffusive equation to the Laguerre Burgers reaction-diffusion equation.
* `logBurgers_pde_iff_of_pos`, `exp_solves_laguerrePDE_iff_logBurgers`, and
  `log_expLaguerreEigenSol_solves_logBurgers` — equivalence between the logarithmic Laguerre
  Burgers equation and the linear Laguerre diffusive equation via $u = \ln F$.

## Source correspondence

* Section 4, Eq. `(4.1)` (`\label{ladif}`, line 290): `partialT`, `laguerreSpatialDeriv`,
  `laguerreEvolutionPoly_pde`, `expLaguerreEigenSol_pde`.
* Section 4, Eq. `(4.2)` (lines 292–295): `tricomiEvolutionPoly`, `tricomiEvolutionPoly_zero`,
  `tricomiEvolutionPoly_laguerreTime_pde`, `not_tricomiEvolutionPoly_eq_4_1`,
  `not_tricomiLaguerreEigenSol_eq_4_1`, and repaired evolution `laguerreEvolutionPoly`.
* Section 4, Eq. `(4.3)` (`\label{cole}`, line 298): `hopfColeTransform`.
* Section 4, Eq. `(4.4)` (`\label{cole1}`, line 303): `hopfCole_partialT_eq`.
* Section 4, Eq. `(4.5)` (line 307): `partialT_partialX_eq_of_laguerrePDE`.
* Section 4, Eq. `(4.6)` (line 312): `hopfCole_intermediate_eq`, `not_hopfCole_literal_eq_4_6`.
* Section 4, Eq. `(4.7)` (line 316): `hopfCole_laguerreBurgers_pde`,
  `expLaguerreEigenSol_hopfCole_solves_laguerreBurgers`.
* Section 4, Eq. `(4.8)` (lines 324–326): `logBurgers_pde_iff_of_pos`,
  `exp_solves_laguerrePDE_iff_logBurgers`, `log_expLaguerreEigenSol_solves_logBurgers`.

## Formalization Notes

1. In `arXiv:2308.06135v1`, Section 4, Eq. `(4.2)` (line 294), the formal operatorial solution
   for the initial-value problem $\partial_t F = {}_L\widehat{D}_x F$, $F(x, 0) = g(x)$ is
   written with the $0$-th order Tricomi function as $F(x, t) = e_0(t\,{}_L\widehat{D}_x) g(x)$.
   Because ${}_L\widehat{D}_t (t^k / (k!)^2) = t^{k-1} / ((k-1)!)^2$ for $k \ge 1$, the Tricomi
   evolution $e_0(t\,{}_L\widehat{D}_x) g(x)$ solves the Laguerre-time equation
   ${}_L\widehat{D}_t F = {}_L\widehat{D}_x F$ (`tricomiEvolutionPoly_laguerreTime_pde`,
   `tricomiLaguerreEigenSol_laguerreTime_pde`), whereas the first-order-in-time Eq. `(4.1)` is
   solved by the exponential evolution $\exp(t\,{}_L\widehat{D}_x) g(x) = \sum_{k \ge 0}
   \frac{t^k}{k!} {}_L\widehat{D}_x^k g(x)$ (`laguerreEvolutionPoly_pde`,
   `expLaguerreEigenSol_pde`). Counterexamples `not_tricomiEvolutionPoly_eq_4_1` (with $g(x) = x^2$
   at $(0, 1)$) and `not_tricomiLaguerreEigenSol_eq_4_1` (with $e_0(t) e_0(x)$ at $(0, 1)$)
   demonstrate that Eq. `(4.2)` fails Eq. `(4.1)`.
2. In `arXiv:2308.06135v1`, Section 4, Eq. `(4.6)` (line 312), the outer $\partial_x$ erroneously
   encloses both terms inside the parenthesis (alongside a stray subscript on $u_L$), reading
   $\partial_t u = \frac{1}{F} \partial_x(\partial_x(x u F) - u\,\partial_x x \partial_x F)$
   instead of $\partial_t u = \frac{1}{F}(\partial_x(\partial_x(x u F)) -
   u\,\partial_x(x \partial_x F))$. `hopfCole_intermediate_eq` proves the repaired identity, while
   `not_hopfCole_literal_eq_4_6` refutes the literal outer-$\partial_x$ grouping on the smooth
   positive solution $F(x, t) = e^t e_0(x)$ at $(0, 0)$. The subsequent Burgers equation `(4.7)`
   (`hopfCole_laguerreBurgers_pde`) matches the repaired derivation and holds as written.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Nat Topology ContDiff

namespace Papers.arxiv_2308_06135

/-! ### Partial differential operators and Schwarz symmetry -/

/-- Spatial partial derivative $\partial_x F(x, t) = \frac{\partial}{\partial y}\big|_{y=x} F(y, t)$
for a function $F : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
noncomputable def partialX (F : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ F y t) x

/-- Unfolds `partialX` to `deriv (fun y ↦ F y t) x`. -/
theorem partialX_def (F : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX F x t = deriv (fun y ↦ F y t) x :=
  rfl

@[simp, grind =]
theorem partialX_apply (F : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX F x t = deriv (fun y ↦ F y t) x :=
  rfl

/-- Temporal partial derivative
$\partial_t F(x, t) = \frac{\partial}{\partial s}\big|_{s=t} F(x, s)$ for a function
$F : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
noncomputable def partialT (F : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ F x s) t

/-- Unfolds `partialT` to `deriv (fun s ↦ F x s) t`. -/
theorem partialT_def (F : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT F x t = deriv (fun s ↦ F x s) t :=
  rfl

@[simp, grind =]
theorem partialT_apply (F : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT F x t = deriv (fun s ↦ F x s) t :=
  rfl

/-- Spatial Laguerre differential operator
${}_L\widehat{D}_x F(x, t) = \frac{\partial}{\partial x}\left(x \frac{\partial F}{\partial x}
  (x, t)\right)$. -/
noncomputable def laguerreSpatialDeriv (F : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  laguerreDeriv (fun y ↦ F y t) x

/-- Unfolds `laguerreSpatialDeriv` to `laguerreDeriv (fun y ↦ F y t) x`. -/
theorem laguerreSpatialDeriv_def (F : ℝ → ℝ → ℝ) (x t : ℝ) :
    laguerreSpatialDeriv F x t = laguerreDeriv (fun y ↦ F y t) x :=
  rfl

@[simp, grind =]
theorem laguerreSpatialDeriv_apply (F : ℝ → ℝ → ℝ) (x t : ℝ) :
    laguerreSpatialDeriv F x t = laguerreDeriv (fun y ↦ F y t) x :=
  rfl

private lemma partialX_eq_fderiv_of_differentiableAt {F : ℝ → ℝ → ℝ} {y s : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (y, s)) :
    partialX F y s = fderiv ℝ (Function.uncurry F) (y, s) (1, 0) := by
  have hline : HasDerivAt (fun y' : ℝ ↦ (y', s)) (1, 0) y :=
    (hasDerivAt_id y).prodMk (hasDerivAt_const y s)
  have hd := hF.hasFDerivAt.comp_hasDerivAt y hline
  exact hd.deriv

private lemma partialT_eq_fderiv_of_differentiableAt {F : ℝ → ℝ → ℝ} {y s : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (y, s)) :
    partialT F y s = fderiv ℝ (Function.uncurry F) (y, s) (0, 1) := by
  have hline : HasDerivAt (fun s' : ℝ ↦ (y, s')) (0, 1) s :=
    (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
  have hd := hF.hasFDerivAt.comp_hasDerivAt s hline
  exact hd.deriv

/-- If `Function.uncurry F` is $C^{n+1}$ at $(x, t)$, then `Function.uncurry (partialX F)` is
$C^n$ at $(x, t)$. -/
theorem contDiffAt_uncurry_partialX {F : ℝ → ℝ → ℝ} {x t : ℝ} {n : ℕ}
    (hF : ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞) (Function.uncurry F) (x, t)) :
    ContDiffAt ℝ (n : ℕ∞) (Function.uncurry (partialX F)) (x, t) := by
  have hF_ev : ∀ᶠ p in 𝓝 (x, t), ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞) (Function.uncurry F) p :=
    hF.eventually (by simp)
  have heq : Function.uncurry (partialX F) =ᶠ[𝓝 (x, t)]
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry F) p (1, 0) := by
    filter_upwards [hF_ev] with p hp
    exact partialX_eq_fderiv_of_differentiableAt (hp.differentiableAt (by simp))
  have hfderiv : ContDiffAt ℝ (n : ℕ∞) (fderiv ℝ (Function.uncurry F)) (x, t) :=
    hF.fderiv_right (by norm_cast)
  have hlin : ContDiffAt ℝ (n : ℕ∞)
      (fun p : ℝ × ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)))
        (fderiv ℝ (Function.uncurry F) p)) (x, t) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp (x, t) hfderiv
  exact hlin.congr_of_eventuallyEq heq

/-- If `Function.uncurry F` is $C^{n+1}$ at $(x, t)$, then `Function.uncurry (partialT F)` is
$C^n$ at $(x, t)$. -/
theorem contDiffAt_uncurry_partialT {F : ℝ → ℝ → ℝ} {x t : ℝ} {n : ℕ}
    (hF : ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞) (Function.uncurry F) (x, t)) :
    ContDiffAt ℝ (n : ℕ∞) (Function.uncurry (partialT F)) (x, t) := by
  have hF_ev : ∀ᶠ p in 𝓝 (x, t), ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞) (Function.uncurry F) p :=
    hF.eventually (by simp)
  have heq : Function.uncurry (partialT F) =ᶠ[𝓝 (x, t)]
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry F) p (0, 1) := by
    filter_upwards [hF_ev] with p hp
    exact partialT_eq_fderiv_of_differentiableAt (hp.differentiableAt (by simp))
  have hfderiv : ContDiffAt ℝ (n : ℕ∞) (fderiv ℝ (Function.uncurry F)) (x, t) :=
    hF.fderiv_right (by norm_cast)
  have hlin : ContDiffAt ℝ (n : ℕ∞)
      (fun p : ℝ × ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)))
        (fderiv ℝ (Function.uncurry F) p)) (x, t) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp (x, t) hfderiv
  exact hlin.congr_of_eventuallyEq heq

/-- Schwarz's theorem for mixed partial derivatives: if `Function.uncurry F` is $C^2$ at $(x, t)$,
then $\partial_t (\partial_x F)(x, t) = \partial_x (\partial_t F)(x, t)$. -/
theorem partialT_partialX_eq_partialX_partialT {F : ℝ → ℝ → ℝ} {x t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (x, t)) :
    partialT (partialX F) x t = partialX (partialT F) x t := by
  let G := Function.uncurry F
  have hG_ev : ∀ᶠ p in 𝓝 (x, t), ContDiffAt ℝ 2 G p := hF.eventually (by simp)
  have hG'_diff : DifferentiableAt ℝ (fderiv ℝ G) (x, t) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlineT : HasDerivAt (fun s : ℝ ↦ (x, s)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have heqT : (fun s ↦ partialX F x s) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ G (x, s) (1, 0) := by
    have hmem : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 G (x, s) :=
      hlineT.continuousAt.tendsto.eventually hG_ev
    filter_upwards [hmem] with s hs
    exact partialX_eq_fderiv_of_differentiableAt (hs.differentiableAt two_ne_zero)
  have hT_deriv := ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (x, t)
    hG'_diff.hasFDerivAt).comp_hasDerivAt t hlineT
  have hlineX : HasDerivAt (fun y : ℝ ↦ (y, t)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
  have heqX : (fun y ↦ partialT F y t) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ G (y, t) (0, 1) := by
    have hmem : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 G (y, t) :=
      hlineX.continuousAt.tendsto.eventually hG_ev
    filter_upwards [hmem] with y hy
    exact partialT_eq_fderiv_of_differentiableAt (hy.differentiableAt two_ne_zero)
  have hX_deriv := ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (x, t)
    hG'_diff.hasFDerivAt).comp_hasDerivAt x hlineX
  have hsymm := (hF.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hT_eq : deriv (fun s ↦ fderiv ℝ G (x, s) (1, 0)) t =
      fderiv ℝ (fderiv ℝ G) (x, t) (0, 1) (1, 0) := hT_deriv.deriv
  have hX_eq : deriv (fun y ↦ fderiv ℝ G (y, t) (0, 1)) x =
      fderiv ℝ (fderiv ℝ G) (x, t) (1, 0) (0, 1) := hX_deriv.deriv
  rw [partialT_def, heqT.deriv_eq, hT_eq, partialX_def, heqX.deriv_eq, hX_eq, hsymm]

private lemma contDiffAt_slice_fst {H : ℝ → ℝ → ℝ} {x t : ℝ} {n : ℕ∞ω}
    (hH : ContDiffAt ℝ n (Function.uncurry H) (x, t)) :
    ContDiffAt ℝ n (fun y ↦ H y t) x :=
  hH.comp x (contDiffAt_id.prodMk contDiffAt_const)

private lemma contDiffAt_slice_snd {H : ℝ → ℝ → ℝ} {x t : ℝ} {n : ℕ∞ω}
    (hH : ContDiffAt ℝ n (Function.uncurry H) (x, t)) :
    ContDiffAt ℝ n (fun s ↦ H x s) t :=
  hH.comp t (contDiffAt_const.prodMk contDiffAt_id)

/-- Scaling invariance of `laguerreDeriv`: if $g$ is differentiable near $x$ and $g'$ is
differentiable at $x$, then ${}_L\widehat{D}_x (c g)(x) = c\, {}_L\widehat{D}_x g(x)$. -/
theorem laguerreDeriv_const_mul {g : ℝ → ℝ} {c x : ℝ}
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hg' : DifferentiableAt ℝ (deriv g) x) :
    laguerreDeriv (fun y ↦ c * g y) x = c * laguerreDeriv g x := by
  have hev : (fun y ↦ y * deriv (fun z ↦ c * g z) y) =ᶠ[𝓝 x]
      fun y ↦ c * (y * deriv g y) := by
    filter_upwards [hg] with y hy
    rw [deriv_const_mul _ hy]
    ring
  have hd : DifferentiableAt ℝ (fun y ↦ y * deriv g y) x := differentiableAt_id.mul hg'
  rw [laguerreDeriv_def, hev.deriv_eq, deriv_const_mul _ hd, laguerreDeriv_def]

/-- Finite-sum linearity of `laguerreDeriv`: if each $f_i$ ($i \in S$) is differentiable near $x$
and has differentiable derivative at $x$, then
${}_L\widehat{D}_x\left(\sum_{i \in S} f_i\right)(x) = \sum_{i \in S} {}_L\widehat{D}_x f_i(x)$. -/
theorem laguerreDeriv_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) {x : ℝ}
    (hf : ∀ i ∈ S, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f i) y)
    (hf' : ∀ i ∈ S, DifferentiableAt ℝ (deriv (f i)) x) :
    laguerreDeriv (fun y ↦ ∑ i ∈ S, f i y) x = ∑ i ∈ S, laguerreDeriv (f i) x := by
  have hev_nhds : ∀ᶠ y in 𝓝 x, ∀ i ∈ S, DifferentiableAt ℝ (f i) y :=
    (Filter.eventually_all_finset S).mpr hf
  have hev : (fun y ↦ y * deriv (fun z ↦ ∑ i ∈ S, f i z) y) =ᶠ[𝓝 x]
      fun y ↦ ∑ i ∈ S, y * deriv (f i) y := by
    filter_upwards [hev_nhds] with y hy
    rw [deriv_fun_sum hy, Finset.mul_sum]
  have hd : ∀ i ∈ S, DifferentiableAt ℝ (fun y ↦ y * deriv (f i) y) x := fun i hi ↦
    differentiableAt_id.mul (hf' i hi)
  rw [laguerreDeriv_def, hev.deriv_eq, deriv_fun_sum hd]
  simp only [laguerreDeriv_def]

/-! ### Iterated Laguerre derivatives, operator evolution, and eigenfunctions -/

/-- Iterated $k$-fold Laguerre derivative ${}_L\widehat{D}_x^k g$. -/
noncomputable def iteratedLaguerreDeriv : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, g => g
  | k + 1, g => laguerreDeriv (iteratedLaguerreDeriv k g)

@[simp, grind =]
theorem iteratedLaguerreDeriv_zero (g : ℝ → ℝ) :
    iteratedLaguerreDeriv 0 g = g :=
  rfl

@[simp, grind =]
theorem iteratedLaguerreDeriv_succ (k : ℕ) (g : ℝ → ℝ) :
    iteratedLaguerreDeriv (k + 1) g = laguerreDeriv (iteratedLaguerreDeriv k g) :=
  rfl

/-- Algebraic Laguerre differential operator $P \mapsto (X P')'$ on real polynomials. -/
noncomputable def polyLaguerreDeriv (P : Polynomial ℝ) : Polynomial ℝ :=
  (Polynomial.X * P.derivative).derivative

/-- Unfolds `polyLaguerreDeriv` to `(Polynomial.X * P.derivative).derivative`. -/
theorem polyLaguerreDeriv_def (P : Polynomial ℝ) :
    polyLaguerreDeriv P = (Polynomial.X * P.derivative).derivative :=
  rfl

@[simp, grind =]
theorem polyLaguerreDeriv_apply (P : Polynomial ℝ) :
    polyLaguerreDeriv P = (Polynomial.X * P.derivative).derivative :=
  rfl

/-- On polynomial functions, `laguerreDeriv` agrees with evaluation of `polyLaguerreDeriv`. -/
theorem laguerreDeriv_poly_eval (P : Polynomial ℝ) (x : ℝ) :
    laguerreDeriv (fun y ↦ P.eval y) x = (polyLaguerreDeriv P).eval x := by
  have hmul : (fun y ↦ y * deriv (fun z ↦ P.eval z) y) =
      fun y ↦ (Polynomial.X * P.derivative).eval y := by
    ext y
    rw [P.deriv, Polynomial.eval_mul, Polynomial.eval_X]
  rw [laguerreDeriv_def, hmul, Polynomial.deriv, polyLaguerreDeriv_def]

/-- Iterated Laguerre derivatives of a polynomial evaluate the corresponding iterate of
`polyLaguerreDeriv`. -/
theorem iteratedLaguerreDeriv_poly_eval (k : ℕ) (P : Polynomial ℝ) (x : ℝ) :
    iteratedLaguerreDeriv k (fun y ↦ P.eval y) x = (polyLaguerreDeriv^[k] P).eval x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      have hfn : iteratedLaguerreDeriv k (fun y ↦ P.eval y) =
          fun y ↦ (polyLaguerreDeriv^[k] P).eval y :=
        funext ih
      rw [iteratedLaguerreDeriv_succ, hfn, laguerreDeriv_poly_eval, Function.iterate_succ_apply']

/-- Applying `polyLaguerreDeriv` reduces `natDegree` by at least $1$:
`(polyLaguerreDeriv P).natDegree ≤ P.natDegree - 1`. -/
theorem natDegree_polyLaguerreDeriv_le (P : Polynomial ℝ) :
    (polyLaguerreDeriv P).natDegree ≤ P.natDegree - 1 := by
  by_cases h0 : P.natDegree = 0
  · rw [polyLaguerreDeriv_def, Polynomial.derivative_of_natDegree_zero h0]
    simp
  · have hdeg : (Polynomial.X * P.derivative).natDegree ≤ P.natDegree := by
      calc (Polynomial.X * P.derivative).natDegree
          ≤ (Polynomial.X : Polynomial ℝ).natDegree + P.derivative.natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 1 + (P.natDegree - 1) := by
            gcongr
            · exact Polynomial.natDegree_X_le
            · exact Polynomial.natDegree_derivative_le P
        _ = P.natDegree := by omega
    calc (polyLaguerreDeriv P).natDegree
        ≤ (Polynomial.X * P.derivative).natDegree - 1 := Polynomial.natDegree_derivative_le _
      _ ≤ P.natDegree - 1 := Nat.sub_le_sub_right hdeg 1

/-- After $k$ iterations of `polyLaguerreDeriv`, `natDegree` is at most `P.natDegree - k`. -/
theorem natDegree_iterate_polyLaguerreDeriv_le (k : ℕ) (P : Polynomial ℝ) :
    (polyLaguerreDeriv^[k] P).natDegree ≤ P.natDegree - k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', Nat.sub_succ']
      exact (natDegree_polyLaguerreDeriv_le _).trans (Nat.sub_le_sub_right ih 1)

/-- For $k > \deg(P)$, `polyLaguerreDeriv^[k] P = 0`. -/
theorem iterate_polyLaguerreDeriv_eq_zero {P : Polynomial ℝ} {k : ℕ} (hk : P.natDegree < k) :
    polyLaguerreDeriv^[k] P = 0 := by
  have hd : (polyLaguerreDeriv^[P.natDegree] P).natDegree = 0 :=
    Nat.le_zero.mp (by simpa using natDegree_iterate_polyLaguerreDeriv_le P.natDegree P)
  have hsucc : polyLaguerreDeriv^[P.natDegree + 1] P = 0 := by
    rw [Function.iterate_succ_apply', polyLaguerreDeriv_def,
      Polynomial.derivative_of_natDegree_zero hd, mul_zero, Polynomial.derivative_zero]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + (P.natDegree + 1) := ⟨k - (P.natDegree + 1), by omega⟩
  rw [Function.iterate_add_apply, hsucc]
  clear hsucc hd hk
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih, polyLaguerreDeriv_def, Polynomial.derivative_zero,
        mul_zero, Polynomial.derivative_zero]

/-- For $k > \deg(P)$, the $k$-th iterated Laguerre derivative of $P$ vanishes identically. -/
theorem iteratedLaguerreDeriv_poly_eq_zero {P : Polynomial ℝ} {k : ℕ} (hk : P.natDegree < k)
    (x : ℝ) :
    iteratedLaguerreDeriv k (fun y ↦ P.eval y) x = 0 := by
  rw [iteratedLaguerreDeriv_poly_eval, iterate_polyLaguerreDeriv_eq_zero hk, Polynomial.eval_zero]

/-- Exponential evolution operator $\exp(t\, {}_L\widehat{D}_x) P(x) =
\sum_{k=0}^{\deg P} \frac{t^k}{k!} \, {}_L\widehat{D}_x^k P(x)$ acting on a polynomial $P$.
This solves the Laguerre diffusive PDE $\partial_t F = {}_L\widehat{D}_x F$ with initial
condition $F(x, 0) = P(x)$. -/
noncomputable def laguerreEvolutionPoly (P : Polynomial ℝ) (x t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    t ^ k / (k.factorial : ℝ) * iteratedLaguerreDeriv k (fun y ↦ P.eval y) x

/-- Unfolds `laguerreEvolutionPoly`. -/
theorem laguerreEvolutionPoly_def (P : Polynomial ℝ) (x t : ℝ) :
    laguerreEvolutionPoly P x t =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        t ^ k / (k.factorial : ℝ) * iteratedLaguerreDeriv k (fun y ↦ P.eval y) x :=
  rfl

@[simp, grind =]
theorem laguerreEvolutionPoly_apply (P : Polynomial ℝ) (x t : ℝ) :
    laguerreEvolutionPoly P x t =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        t ^ k / (k.factorial : ℝ) * iteratedLaguerreDeriv k (fun y ↦ P.eval y) x :=
  rfl

/-- Tricomi evolution operator $e_0(t\, {}_L\widehat{D}_x) P(x) =
\sum_{k=0}^{\deg P} \frac{t^k}{(k!)^2} \, {}_L\widehat{D}_x^k P(x)$ acting on a polynomial $P$.
-/
noncomputable def tricomiEvolutionPoly (P : Polynomial ℝ) (x t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    t ^ k / ((k.factorial : ℝ) ^ 2) * iteratedLaguerreDeriv k (fun y ↦ P.eval y) x

/-- Unfolds `tricomiEvolutionPoly`. -/
theorem tricomiEvolutionPoly_def (P : Polynomial ℝ) (x t : ℝ) :
    tricomiEvolutionPoly P x t =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        t ^ k / ((k.factorial : ℝ) ^ 2) * iteratedLaguerreDeriv k (fun y ↦ P.eval y) x :=
  rfl

@[simp, grind =]
theorem tricomiEvolutionPoly_apply (P : Polynomial ℝ) (x t : ℝ) :
    tricomiEvolutionPoly P x t =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        t ^ k / ((k.factorial : ℝ) ^ 2) * iteratedLaguerreDeriv k (fun y ↦ P.eval y) x :=
  rfl

private lemma contDiff_poly_eval (P : Polynomial ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n a =>
      have heq : (fun x : ℝ ↦ (Polynomial.monomial n a).eval x) = fun x : ℝ ↦ a * x ^ n :=
        funext fun x ↦ Polynomial.eval_monomial
      rw [heq]
      exact contDiff_const.mul (contDiff_id.pow n)

/-- `Function.uncurry (laguerreEvolutionPoly P)` is smooth ($C^\infty$) on $\mathbb{R}^2$. -/
theorem contDiff_laguerreEvolutionPoly (P : Polynomial ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (laguerreEvolutionPoly P)) := by
  have heq : Function.uncurry (laguerreEvolutionPoly P) = fun p : ℝ × ℝ ↦
      ∑ k ∈ Finset.range (P.natDegree + 1),
        (p.2 ^ k / (k.factorial : ℝ)) * (polyLaguerreDeriv^[k] P).eval p.1 := by
    ext ⟨x, t⟩
    simp [iteratedLaguerreDeriv_poly_eval]
  rw [heq]
  refine ContDiff.sum fun k _ ↦ ?_
  exact ((contDiff_snd.pow k).div_const _).mul ((contDiff_poly_eval _).comp contDiff_fst)

/-- `Function.uncurry (tricomiEvolutionPoly P)` is smooth ($C^\infty$) on $\mathbb{R}^2$. -/
theorem contDiff_tricomiEvolutionPoly (P : Polynomial ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (tricomiEvolutionPoly P)) := by
  have heq : Function.uncurry (tricomiEvolutionPoly P) = fun p : ℝ × ℝ ↦
      ∑ k ∈ Finset.range (P.natDegree + 1),
        (p.2 ^ k / ((k.factorial : ℝ) ^ 2)) * (polyLaguerreDeriv^[k] P).eval p.1 := by
    ext ⟨x, t⟩
    simp [iteratedLaguerreDeriv_poly_eval]
  rw [heq]
  refine ContDiff.sum fun k _ ↦ ?_
  exact ((contDiff_snd.pow k).div_const _).mul ((contDiff_poly_eval _).comp contDiff_fst)

/-- Initial condition for `laguerreEvolutionPoly`: $F(x, 0) = P(x)$. -/
@[grind =]
theorem laguerreEvolutionPoly_zero (P : Polynomial ℝ) (x : ℝ) :
    laguerreEvolutionPoly P x 0 = P.eval x := by
  rw [laguerreEvolutionPoly_def, Finset.sum_range_succ']
  simp

/-- Initial condition for `tricomiEvolutionPoly`: $F(x, 0) = P(x)$. -/
@[grind =]
theorem tricomiEvolutionPoly_zero (P : Polynomial ℝ) (x : ℝ) :
    tricomiEvolutionPoly P x 0 = P.eval x := by
  rw [tricomiEvolutionPoly_def, Finset.sum_range_succ']
  simp

private lemma differentiableAt_const_mul_iterated_poly (c : ℝ) (P : Polynomial ℝ) (k : ℕ)
    (y : ℝ) :
    DifferentiableAt ℝ
      (fun z ↦ c * iteratedLaguerreDeriv k (fun w ↦ P.eval w) z) y := by
  simp_rw [iteratedLaguerreDeriv_poly_eval]
  exact (polyLaguerreDeriv^[k] P).differentiable.differentiableAt.const_mul c

private lemma differentiableAt_deriv_const_mul_iterated_poly (c : ℝ) (P : Polynomial ℝ)
    (k : ℕ) (x : ℝ) :
    DifferentiableAt ℝ
      (deriv fun z ↦ c * iteratedLaguerreDeriv k (fun w ↦ P.eval w) z) x := by
  have hfn : (fun z ↦ c * iteratedLaguerreDeriv k (fun w ↦ P.eval w) z) =
      fun z ↦ (Polynomial.C c * polyLaguerreDeriv^[k] P).eval z := by
    ext z
    rw [iteratedLaguerreDeriv_poly_eval, Polynomial.eval_mul, Polynomial.eval_C]
  rw [hfn]
  have hd : deriv (fun z ↦ (Polynomial.C c * polyLaguerreDeriv^[k] P).eval z) =
      fun z ↦ (Polynomial.C c * polyLaguerreDeriv^[k] P).derivative.eval z :=
    funext fun z ↦ Polynomial.deriv _
  rw [hd]
  exact (Polynomial.C c * polyLaguerreDeriv^[k] P).derivative.differentiable.differentiableAt

private lemma laguerreDeriv_const_mul_iterated_poly (c : ℝ) (P : Polynomial ℝ) (k : ℕ)
    (x : ℝ) :
    laguerreDeriv (fun y ↦ c * iteratedLaguerreDeriv k (fun z ↦ P.eval z) y) x =
      c * iteratedLaguerreDeriv (k + 1) (fun y ↦ P.eval y) x := by
  have hp : DifferentiableAt ℝ (deriv (polyLaguerreDeriv^[k] P).eval) x := by
    have hd : deriv (polyLaguerreDeriv^[k] P).eval =
        (polyLaguerreDeriv^[k] P).derivative.eval :=
      funext fun z ↦ Polynomial.deriv _
    rw [hd]
    exact (polyLaguerreDeriv^[k] P).derivative.differentiable.differentiableAt
  have hdiff_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (polyLaguerreDeriv^[k] P).eval y :=
    Eventually.of_forall (polyLaguerreDeriv^[k] P).differentiable
  simp_rw [iteratedLaguerreDeriv_poly_eval]
  rw [laguerreDeriv_const_mul hdiff_ev hp]
  simp_rw [← iteratedLaguerreDeriv_poly_eval]
  rw [← iteratedLaguerreDeriv_succ]

/-- The exponential evolution `laguerreEvolutionPoly P` solves the linear Laguerre diffusive
equation $\partial_t F(x, t) = {}_L\widehat{D}_x F(x, t)$. -/
theorem laguerreEvolutionPoly_pde (P : Polynomial ℝ) (x t : ℝ) :
    partialT (laguerreEvolutionPoly P) x t =
      laguerreSpatialDeriv (laguerreEvolutionPoly P) x t := by
  have htermT (k : ℕ) :
      HasDerivAt (fun s ↦ s ^ k / (k.factorial : ℝ) *
        iteratedLaguerreDeriv k (fun y ↦ P.eval y) x)
        (((k : ℝ) * t ^ (k - 1) / (k.factorial : ℝ)) *
          iteratedLaguerreDeriv k (fun y ↦ P.eval y) x) t := by
    rcases k with _ | k
    · simpa using hasDerivAt_const t (iteratedLaguerreDeriv 0 (fun y ↦ P.eval y) x)
    · have hp := ((hasDerivAt_pow (k + 1) t).div_const ((k + 1).factorial : ℝ)).mul_const
        (iteratedLaguerreDeriv (k + 1) (fun y ↦ P.eval y) x)
      simpa using hp
  have hsumT := HasDerivAt.fun_sum (u := Finset.range (P.natDegree + 1)) fun k _ ↦ htermT k
  have hT : partialT (laguerreEvolutionPoly P) x t =
      ∑ k ∈ Finset.range P.natDegree,
        t ^ k / (k.factorial : ℝ) * iteratedLaguerreDeriv (k + 1) (fun y ↦ P.eval y) x := by
    rw [partialT_def]
    simp only [laguerreEvolutionPoly_def]
    rw [hsumT.deriv, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
  have hX : laguerreSpatialDeriv (laguerreEvolutionPoly P) x t =
      ∑ k ∈ Finset.range P.natDegree,
        t ^ k / (k.factorial : ℝ) * iteratedLaguerreDeriv (k + 1) (fun y ↦ P.eval y) x := by
    rw [laguerreSpatialDeriv_def]
    simp only [laguerreEvolutionPoly_def]
    rw [laguerreDeriv_finset_sum _ _
        (fun k _ ↦ Eventually.of_forall (differentiableAt_const_mul_iterated_poly _ P k))
        (fun k _ ↦ differentiableAt_deriv_const_mul_iterated_poly _ P k x),
      Finset.sum_range_succ]
    rw [laguerreDeriv_const_mul_iterated_poly,
      iteratedLaguerreDeriv_poly_eq_zero (Nat.lt_succ_self _), mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact laguerreDeriv_const_mul_iterated_poly _ P k x
  rw [hT, hX]

/-- The Tricomi evolution `tricomiEvolutionPoly P` satisfies the Laguerre-time diffusive
equation ${}_L\widehat{D}_t F(x, t) = {}_L\widehat{D}_x F(x, t)$. -/
theorem tricomiEvolutionPoly_laguerreTime_pde (P : Polynomial ℝ) (x t : ℝ) :
    laguerreDeriv (fun s ↦ tricomiEvolutionPoly P x s) t =
      laguerreSpatialDeriv (tricomiEvolutionPoly P) x t := by
  have hlag_pow (k : ℕ) (s : ℝ) :
      laguerreDeriv (fun u ↦ u ^ k / ((k.factorial : ℝ) ^ 2) *
        iteratedLaguerreDeriv k (fun y ↦ P.eval y) x) s =
        if k = 0 then 0 else s ^ (k - 1) / (((k - 1).factorial : ℝ) ^ 2) *
          iteratedLaguerreDeriv k (fun y ↦ P.eval y) x := by
    rcases k with _ | k
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hd1 (u : ℝ) :
          HasDerivAt (fun w : ℝ ↦ w ^ (k + 1) / (((k + 1).factorial : ℝ) ^ 2) *
            iteratedLaguerreDeriv (k + 1) (fun y ↦ P.eval y) x)
            ((((k + 1 : ℕ) : ℝ) * u ^ k / (((k + 1).factorial : ℝ) ^ 2)) *
              iteratedLaguerreDeriv (k + 1) (fun y ↦ P.eval y) x) u :=
        ((hasDerivAt_pow (k + 1) u).div_const _).mul_const _
      have hfn : (fun u ↦ u * deriv (fun w ↦ w ^ (k + 1) / (((k + 1).factorial : ℝ) ^ 2) *
          iteratedLaguerreDeriv (k + 1) (fun y ↦ P.eval y) x) u) =
          fun u ↦ (((k + 1 : ℕ) : ℝ) / (((k + 1).factorial : ℝ) ^ 2) *
            iteratedLaguerreDeriv (k + 1) (fun y ↦ P.eval y) x) * u ^ (k + 1) := by
        ext u
        rw [(hd1 u).deriv]
        ring
      have hd2 : HasDerivAt (fun u ↦ (((k + 1 : ℕ) : ℝ) / (((k + 1).factorial : ℝ) ^ 2) *
          iteratedLaguerreDeriv (k + 1) (fun y ↦ P.eval y) x) * u ^ (k + 1))
          ((((k + 1 : ℕ) : ℝ) / (((k + 1).factorial : ℝ) ^ 2) *
            iteratedLaguerreDeriv (k + 1) (fun y ↦ P.eval y) x) *
            (((k + 1 : ℕ) : ℝ) * s ^ k)) s :=
        (hasDerivAt_pow (k + 1) s).const_mul _
      rw [laguerreDeriv_def, hfn, hd2.deriv, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp
  have hT_diff (k : ℕ) (_ : k ∈ Finset.range (P.natDegree + 1)) :
      ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ (fun w ↦
        w ^ k / ((k.factorial : ℝ) ^ 2) * iteratedLaguerreDeriv k (fun y ↦ P.eval y) x) u :=
    Eventually.of_forall fun u ↦ ((differentiableAt_id.pow k).div_const _).mul_const _
  have hT_diff' (k : ℕ) (_ : k ∈ Finset.range (P.natDegree + 1)) :
      DifferentiableAt ℝ (deriv fun w ↦
        w ^ k / ((k.factorial : ℝ) ^ 2) * iteratedLaguerreDeriv k (fun y ↦ P.eval y) x) t := by
    have hfn : deriv (fun w : ℝ ↦ w ^ k / ((k.factorial : ℝ) ^ 2) *
        iteratedLaguerreDeriv k (fun y ↦ P.eval y) x) =
        fun u ↦ ((k : ℝ) * u ^ (k - 1) / ((k.factorial : ℝ) ^ 2)) *
          iteratedLaguerreDeriv k (fun y ↦ P.eval y) x := by
      ext u
      exact (((hasDerivAt_pow k u).div_const _).mul_const _).deriv
    rw [hfn]
    exact (((differentiableAt_id.pow (k - 1)).const_mul _).div_const _).mul_const _
  have hT : laguerreDeriv (fun s ↦ tricomiEvolutionPoly P x s) t =
      ∑ k ∈ Finset.range P.natDegree,
        t ^ k / ((k.factorial : ℝ) ^ 2) * iteratedLaguerreDeriv (k + 1) (fun y ↦ P.eval y) x := by
    simp only [tricomiEvolutionPoly_def]
    rw [laguerreDeriv_finset_sum _ _ hT_diff hT_diff']
    simp_rw [hlag_pow]
    rw [Finset.sum_range_succ']
    simp
  have hX : laguerreSpatialDeriv (tricomiEvolutionPoly P) x t =
      ∑ k ∈ Finset.range P.natDegree,
        t ^ k / ((k.factorial : ℝ) ^ 2) * iteratedLaguerreDeriv (k + 1) (fun y ↦ P.eval y) x := by
    rw [laguerreSpatialDeriv_def]
    simp only [tricomiEvolutionPoly_def]
    rw [laguerreDeriv_finset_sum _ _
        (fun k _ ↦ Eventually.of_forall (differentiableAt_const_mul_iterated_poly _ P k))
        (fun k _ ↦ differentiableAt_deriv_const_mul_iterated_poly _ P k x),
      Finset.sum_range_succ]
    rw [laguerreDeriv_const_mul_iterated_poly,
      iteratedLaguerreDeriv_poly_eq_zero (Nat.lt_succ_self _), mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact laguerreDeriv_const_mul_iterated_poly _ P k x
  rw [hT, hX]

/-- Separated-variable eigenfunction solution $F(x, t) = c\, e^{\lambda t} e_0(\lambda x)$ to
the Laguerre diffusive equation $\partial_t F = {}_L\widehat{D}_x F$. -/
noncomputable def expLaguerreEigenSol (c lam x t : ℝ) : ℝ :=
  c * Real.exp (lam * t) * tricomiExp0 (lam * x)

/-- Unfolds `expLaguerreEigenSol`. -/
theorem expLaguerreEigenSol_def (c lam x t : ℝ) :
    expLaguerreEigenSol c lam x t = c * Real.exp (lam * t) * tricomiExp0 (lam * x) :=
  rfl

@[simp, grind =]
theorem expLaguerreEigenSol_apply (c lam x t : ℝ) :
    expLaguerreEigenSol c lam x t = c * Real.exp (lam * t) * tricomiExp0 (lam * x) :=
  rfl

/-- Separated-variable Tricomi product $F(x, t) = c\, e_0(\lambda t) e_0(\lambda x)$, which solves
the Laguerre-time equation ${}_L\widehat{D}_t F = {}_L\widehat{D}_x F$. -/
noncomputable def tricomiLaguerreEigenSol (c lam x t : ℝ) : ℝ :=
  c * tricomiExp0 (lam * t) * tricomiExp0 (lam * x)

/-- Unfolds `tricomiLaguerreEigenSol`. -/
theorem tricomiLaguerreEigenSol_def (c lam x t : ℝ) :
    tricomiLaguerreEigenSol c lam x t = c * tricomiExp0 (lam * t) * tricomiExp0 (lam * x) :=
  rfl

@[simp, grind =]
theorem tricomiLaguerreEigenSol_apply (c lam x t : ℝ) :
    tricomiLaguerreEigenSol c lam x t = c * tricomiExp0 (lam * t) * tricomiExp0 (lam * x) :=
  rfl

/-- `Function.uncurry (expLaguerreEigenSol c lam)` is smooth ($C^\infty$) on $\mathbb{R}^2$. -/
theorem contDiff_expLaguerreEigenSol (c lam : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (expLaguerreEigenSol c lam)) := by
  have heq : Function.uncurry (expLaguerreEigenSol c lam) = fun p : ℝ × ℝ ↦
      c * Real.exp (lam * p.2) * tricomiExp0 (lam * p.1) := rfl
  rw [heq]
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ Real.exp (lam * p.2)) :=
    (Real.contDiff_exp.of_le le_top).comp (contDiff_const.mul contDiff_snd)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ tricomiExp0 (lam * p.1)) :=
    contDiff_tricomiExp0.comp (contDiff_const.mul contDiff_fst)
  exact (contDiff_const.mul h1).mul h2

/-- `Function.uncurry (tricomiLaguerreEigenSol c lam)` is smooth ($C^\infty$) on $\mathbb{R}^2$. -/
theorem contDiff_tricomiLaguerreEigenSol (c lam : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (tricomiLaguerreEigenSol c lam)) := by
  have heq : Function.uncurry (tricomiLaguerreEigenSol c lam) = fun p : ℝ × ℝ ↦
      c * tricomiExp0 (lam * p.2) * tricomiExp0 (lam * p.1) := rfl
  rw [heq]
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ tricomiExp0 (lam * p.2)) :=
    contDiff_tricomiExp0.comp (contDiff_const.mul contDiff_snd)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ tricomiExp0 (lam * p.1)) :=
    contDiff_tricomiExp0.comp (contDiff_const.mul contDiff_fst)
  exact (contDiff_const.mul h1).mul h2

/-- For $c > 0$, $\lambda \ge 0$, and $x \ge 0$, `expLaguerreEigenSol c lam x t` is strictly
positive for all $t \in \mathbb{R}$. -/
theorem expLaguerreEigenSol_pos {c lam x : ℝ} (hc : 0 < c) (hlam : 0 ≤ lam) (hx : 0 ≤ x)
    (t : ℝ) :
    0 < expLaguerreEigenSol c lam x t := by
  rw [expLaguerreEigenSol_def]
  have he : 0 < tricomiExp0 (lam * x) := tricomiExp0_pos (mul_nonneg hlam hx)
  have hexp : 0 < Real.exp (lam * t) := Real.exp_pos _
  positivity

/-- The exponential-Tricomi separated function $c\, e^{\lambda t} e_0(\lambda x)$ solves the
Laguerre diffusive equation $\partial_t F = {}_L\widehat{D}_x F$ everywhere on $\mathbb{R}^2$. -/
theorem expLaguerreEigenSol_pde (c lam x t : ℝ) :
    partialT (expLaguerreEigenSol c lam) x t =
      laguerreSpatialDeriv (expLaguerreEigenSol c lam) x t := by
  have ht_deriv : HasDerivAt (fun s ↦ c * Real.exp (lam * s) * tricomiExp0 (lam * x))
      (c * (Real.exp (lam * t) * lam) * tricomiExp0 (lam * x)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (Real.exp (lam * t) * lam) t :=
      (Real.hasDerivAt_exp (lam * t)).comp t (by simpa using (hasDerivAt_id t).const_mul lam)
    exact (h1.const_mul c).mul_const (tricomiExp0 (lam * x))
  have hT : partialT (expLaguerreEigenSol c lam) x t =
      c * Real.exp (lam * t) * (lam * tricomiExp0 (lam * x)) := by
    rw [partialT_def]
    simp only [expLaguerreEigenSol_def]
    rw [ht_deriv.deriv]
    ring
  have hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun w ↦ tricomiExp0 (lam * w)) y :=
    Eventually.of_forall fun y ↦
      (contDiff_tricomiExp0.comp (contDiff_const.mul contDiff_id)).differentiable
        (by simp) y
  have hg' : DifferentiableAt ℝ (deriv fun w ↦ tricomiExp0 (lam * w)) x :=
    ((contDiff_tricomiExp0.comp (contDiff_const.mul contDiff_id)).contDiffAt.derivWithin
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hX : laguerreSpatialDeriv (expLaguerreEigenSol c lam) x t =
      c * Real.exp (lam * t) * (lam * tricomiExp0 (lam * x)) := by
    rw [laguerreSpatialDeriv_def]
    simp only [expLaguerreEigenSol_def]
    rw [laguerreDeriv_const_mul hg hg', laguerreDeriv_tricomiExp0_mul]
  rw [hT, hX]

/-- The Tricomi separated product $c\, e_0(\lambda t) e_0(\lambda x)$ solves the Laguerre-time
equation ${}_L\widehat{D}_t F = {}_L\widehat{D}_x F$ everywhere on $\mathbb{R}^2$. -/
theorem tricomiLaguerreEigenSol_laguerreTime_pde (c lam x t : ℝ) :
    laguerreDeriv (fun s ↦ tricomiLaguerreEigenSol c lam x s) t =
      laguerreSpatialDeriv (tricomiLaguerreEigenSol c lam) x t := by
  have hs_diff : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun u ↦ tricomiExp0 (lam * u)) s :=
    Eventually.of_forall fun s ↦
      (contDiff_tricomiExp0.comp (contDiff_const.mul contDiff_id)).differentiable
        (by simp) s
  have hs_diff' : DifferentiableAt ℝ (deriv fun u ↦ tricomiExp0 (lam * u)) t :=
    ((contDiff_tricomiExp0.comp (contDiff_const.mul contDiff_id)).contDiffAt.derivWithin
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hx_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun w ↦ tricomiExp0 (lam * w)) y :=
    Eventually.of_forall fun y ↦
      (contDiff_tricomiExp0.comp (contDiff_const.mul contDiff_id)).differentiable
        (by simp) y
  have hx_diff' : DifferentiableAt ℝ (deriv fun w ↦ tricomiExp0 (lam * w)) x :=
    ((contDiff_tricomiExp0.comp (contDiff_const.mul contDiff_id)).contDiffAt.derivWithin
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hL : laguerreDeriv (fun s ↦ tricomiLaguerreEigenSol c lam x s) t =
      (c * tricomiExp0 (lam * x)) * (lam * tricomiExp0 (lam * t)) := by
    have hfn : (fun s ↦ tricomiLaguerreEigenSol c lam x s) =
        fun s ↦ (c * tricomiExp0 (lam * x)) * tricomiExp0 (lam * s) := by
      ext s
      rw [tricomiLaguerreEigenSol_def]
      ring
    rw [hfn, laguerreDeriv_const_mul hs_diff hs_diff', laguerreDeriv_tricomiExp0_mul]
  have hR : laguerreSpatialDeriv (tricomiLaguerreEigenSol c lam) x t =
      (c * tricomiExp0 (lam * t)) * (lam * tricomiExp0 (lam * x)) := by
    rw [laguerreSpatialDeriv_def]
    simp only [tricomiLaguerreEigenSol_def]
    rw [laguerreDeriv_const_mul hx_diff hx_diff', laguerreDeriv_tricomiExp0_mul]
  rw [hL, hR]
  ring

private lemma tricomiEvolutionPoly_X_sq (x t : ℝ) :
    tricomiEvolutionPoly (Polynomial.X ^ 2) x t = x ^ 2 + 4 * t * x + t ^ 2 := by
  have hdeg : (Polynomial.X ^ 2 : Polynomial ℝ).natDegree = 2 := by simp
  have hp1 : polyLaguerreDeriv (Polynomial.X ^ 2) = Polynomial.C 4 * Polynomial.X := by
    rw [polyLaguerreDeriv_def, Polynomial.derivative_X_pow]
    have hmul : Polynomial.X * (Polynomial.C ((2 : ℕ) : ℝ) * Polynomial.X ^ (2 - 1)) =
        Polynomial.C 2 * Polynomial.X ^ 2 := by
      norm_num
      ring
    rw [hmul, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    norm_num
    rw [← mul_assoc, ← Polynomial.C_mul]
    norm_num
  have hp2 : polyLaguerreDeriv (Polynomial.C 4 * Polynomial.X) = Polynomial.C 4 := by
    rw [polyLaguerreDeriv_def, Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one]
    have hcomm : Polynomial.X * Polynomial.C (4 : ℝ) = Polynomial.C 4 * Polynomial.X := by ring
    rw [hcomm, Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one]
  have h0 : iteratedLaguerreDeriv 0 (fun y ↦ (Polynomial.X ^ 2 : Polynomial ℝ).eval y) x =
      x ^ 2 := by
    simp
  have h1 : iteratedLaguerreDeriv 1 (fun y ↦ (Polynomial.X ^ 2 : Polynomial ℝ).eval y) x =
      4 * x := by
    rw [iteratedLaguerreDeriv_poly_eval, Function.iterate_one, hp1]
    simp
  have h2 : iteratedLaguerreDeriv 2 (fun y ↦ (Polynomial.X ^ 2 : Polynomial ℝ).eval y) x =
      4 := by
    rw [iteratedLaguerreDeriv_poly_eval, Function.iterate_succ_apply', Function.iterate_one,
      hp1, hp2]
    simp
  rw [tricomiEvolutionPoly_def, hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, h0, h1, h2]
  norm_num [Nat.factorial]
  ring

/-- Concrete polynomial counterexample showing that the Tricomi evolution
$F(x, t) = e_0(t\,{}_L\widehat{D}_x)(x^2) = x^2 + 4tx + t^2$ is smooth ($C^\infty$), satisfies
$F(x, 0) = x^2$ and the Laguerre-time PDE ${}_L\widehat{D}_t F = {}_L\widehat{D}_x F$, yet
does not satisfy the first-order-in-time Laguerre diffusive equation
$\partial_t F = {}_L\widehat{D}_x F$ at $(0, 1)$ (giving $2 \ne 4$). -/
theorem not_tricomiEvolutionPoly_eq_4_1 :
    let F := tricomiEvolutionPoly (Polynomial.X ^ 2)
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) ∧
      (∀ x, F x 0 = x ^ 2) ∧
      (∀ x t, laguerreDeriv (fun s ↦ F x s) t = laguerreSpatialDeriv F x t) ∧
      partialT F 0 1 ≠ laguerreSpatialDeriv F 0 1 := by
  let F := tricomiEvolutionPoly (Polynomial.X ^ 2)
  refine ⟨contDiff_tricomiEvolutionPoly _, fun x ↦ ?_,
    fun x t ↦ tricomiEvolutionPoly_laguerreTime_pde _ x t, ?_⟩
  · rw [tricomiEvolutionPoly_zero]
    simp
  · have hT_fn : (fun s ↦ F 0 s) = fun s ↦ s ^ 2 := by
      ext s
      change tricomiEvolutionPoly (Polynomial.X ^ 2) 0 s = s ^ 2
      rw [tricomiEvolutionPoly_X_sq]
      ring
    have hT : partialT F 0 1 = 2 := by
      rw [partialT_def, hT_fn]
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (1 : ℝ)) 1 := by
        simpa using hasDerivAt_pow 2 (1 : ℝ)
      rw [hd.deriv]
      norm_num
    have hX_fn : (fun y ↦ F y 1) = fun y ↦ y ^ 2 + 4 * y + 1 := by
      ext y
      change tricomiEvolutionPoly (Polynomial.X ^ 2) y 1 = y ^ 2 + 4 * y + 1
      rw [tricomiEvolutionPoly_X_sq]
      ring
    have hX : laguerreSpatialDeriv F 0 1 = 4 := by
      rw [laguerreSpatialDeriv_def, hX_fn, laguerreDeriv_def]
      have h1 : (fun y : ℝ ↦ y * deriv (fun z : ℝ ↦ z ^ 2 + 4 * z + 1) y) =
          fun y ↦ y * (2 * y + 4) := by
        ext y
        have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2 + 4 * z + 1) (2 * y + 4) y := by
          have ha := ((hasDerivAt_pow 2 y).add ((hasDerivAt_id y).const_mul 4)).add_const 1
          simpa using ha
        rw [hd.deriv]
      rw [h1]
      have hd2 : HasDerivAt (fun y : ℝ ↦ y * (2 * y + 4))
          (1 * ((2 : ℝ) * 0 + 4) + 0 * 2) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).fun_mul
          (((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).add_const 4)
      rw [hd2.deriv]
      norm_num
    rw [hT, hX]
    norm_num

/-- Concrete separated-variable counterexample showing that $F(x, t) = e_0(t) e_0(x)$ is smooth
($C^\infty$), strictly positive on $[0, \infty)^2$, and solves ${}_L\widehat{D}_t F =
{}_L\widehat{D}_x F$, yet does not satisfy $\partial_t F = {}_L\widehat{D}_x F$ at $(0, 1)$
(giving $e_1(1) < e_0(1)$). -/
theorem not_tricomiLaguerreEigenSol_eq_4_1 :
    let F := tricomiLaguerreEigenSol 1 1
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) ∧
      (∀ x t, 0 ≤ x → 0 ≤ t → 0 < F x t) ∧
      (∀ x t, laguerreDeriv (fun s ↦ F x s) t = laguerreSpatialDeriv F x t) ∧
      partialT F 0 1 ≠ laguerreSpatialDeriv F 0 1 := by
  let F := tricomiLaguerreEigenSol 1 1
  refine ⟨contDiff_tricomiLaguerreEigenSol 1 1, fun x t hx ht ↦ ?_,
    fun x t ↦ tricomiLaguerreEigenSol_laguerreTime_pde 1 1 x t, ?_⟩
  · rw [tricomiLaguerreEigenSol_def, one_mul]
    exact mul_pos (tricomiExp0_pos (by linarith)) (tricomiExp0_pos (by linarith))
  · have hT : partialT F 0 1 = tricomiExp 1 1 := by
      have hfn : (fun s ↦ F 0 s) = tricomiExp0 := by
        ext s
        change tricomiLaguerreEigenSol 1 1 0 s = tricomiExp0 s
        rw [tricomiLaguerreEigenSol_def, mul_zero, tricomiExp0_zero, mul_one, one_mul, one_mul]
      rw [partialT_def, hfn, deriv_tricomiExp0]
    have hX : laguerreSpatialDeriv F 0 1 = tricomiExp0 1 := by
      have hfn : (fun y ↦ F y 1) = fun y ↦ tricomiExp0 1 * tricomiExp0 (1 * y) := by
        ext y
        change tricomiLaguerreEigenSol 1 1 y 1 = tricomiExp0 1 * tricomiExp0 (1 * y)
        rw [tricomiLaguerreEigenSol_def, one_mul, one_mul]
      have hg : ∀ᶠ y in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun w ↦ tricomiExp0 (1 * w)) y :=
        Eventually.of_forall fun y ↦
          (contDiff_tricomiExp0.comp (contDiff_const.mul contDiff_id)).differentiable
            (by simp) y
      have hg' : DifferentiableAt ℝ (deriv fun w ↦ tricomiExp0 (1 * w)) 0 :=
        ((contDiff_tricomiExp0.comp (contDiff_const.mul contDiff_id)).contDiffAt.derivWithin
          (m := 1) (by norm_num)).differentiableAt one_ne_zero
      rw [laguerreSpatialDeriv_def, hfn, laguerreDeriv_const_mul hg hg',
        laguerreDeriv_tricomiExp0_mul, mul_zero, tricomiExp0_zero, mul_one, mul_one]
    have hlt : tricomiExp 1 1 < tricomiExp0 1 := by
      have hsum1 : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)))
          (tricomiExp 1 1) := by
        convert hasSum_tricomiExp 1 1 using 2 with k
        rw [one_pow]
        congr 2
        have hk : (1 : ℝ) + (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hk, Real.Gamma_nat_eq_factorial]
      have hle (k : ℕ) :
          (1 : ℝ) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) ≤
            (1 : ℝ) ^ k / ((k.factorial : ℝ) ^ 2) := by
        rw [one_pow, sq]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hfac : k.factorial ≤ (k + 1).factorial := Nat.factorial_le (Nat.le_succ k)
        have hfac_r : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast hfac
        gcongr
      have hstrict :
          (1 : ℝ) / (((1 : ℕ).factorial : ℝ) * (((1 + 1 : ℕ).factorial : ℝ))) <
            (1 : ℝ) ^ 1 / (((1 : ℕ).factorial : ℝ) ^ 2) := by
        norm_num [Nat.factorial]
      exact hasSum_lt hle hstrict hsum1 (hasSum_tricomiExp0 1)
    rw [hT, hX]
    exact hlt.ne

/-! ### Hopf–Cole transformation and Laguerre Burgers equation -/

/-- The Hopf–Cole transformation $u(x, t) = \frac{\partial_x F(x, t)}{F(x, t)}$. -/
noncomputable def hopfColeTransform (F : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialX F x t / F x t

/-- Unfolds `hopfColeTransform`. -/
theorem hopfColeTransform_def (F : ℝ → ℝ → ℝ) (x t : ℝ) :
    hopfColeTransform F x t = partialX F x t / F x t :=
  rfl

@[simp, grind =]
theorem hopfColeTransform_apply (F : ℝ → ℝ → ℝ) (x t : ℝ) :
    hopfColeTransform F x t = partialX F x t / F x t :=
  rfl

/-- Differentiating the Hopf–Cole quotient $u = \partial_x F / F$ with respect to $t$ yields
$\partial_t u = \frac{(\partial_t \partial_x F) F - (\partial_x F)(\partial_t F)}{F^2}$. -/
theorem hopfCole_partialT_eq {F : ℝ → ℝ → ℝ} {x t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (x, t)) (hF0 : F x t ≠ 0) :
    partialT (hopfColeTransform F) x t =
      (partialT (partialX F) x t * F x t - partialX F x t * partialT F x t) / (F x t) ^ 2 := by
  have hFx_t : DifferentiableAt ℝ (fun s ↦ F x s) t :=
    (contDiffAt_slice_snd hF).differentiableAt two_ne_zero
  have hpx_t : DifferentiableAt ℝ (fun s ↦ partialX F x s) t := by
    have hpx : ContDiffAt ℝ (1 : ℕ∞) (Function.uncurry (partialX F)) (x, t) :=
      contDiffAt_uncurry_partialX (n := 1) hF
    exact (contDiffAt_slice_snd hpx).differentiableAt one_ne_zero
  rw [partialT_def]
  have hfn : (fun s ↦ hopfColeTransform F x s) = fun s ↦ partialX F x s / F x s := rfl
  rw [hfn, deriv_fun_div hpx_t hFx_t hF0]
  rfl

/-- If `Function.uncurry F` is $C^2$ at $(x, t)$ and satisfies $\partial_t F = {}_L\widehat{D}_x F$
on a neighborhood of $(x, t)$, then
$\partial_t \partial_x F(x, t) = \partial_x ({}_L\widehat{D}_x F)(x, t)$. -/
theorem partialT_partialX_eq_of_laguerrePDE {F : ℝ → ℝ → ℝ} {x t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (x, t))
    (hpde : ∀ᶠ p in 𝓝 (x, t), partialT F p.1 p.2 = laguerreSpatialDeriv F p.1 p.2) :
    partialT (partialX F) x t = deriv (fun y ↦ laguerreSpatialDeriv F y t) x := by
  have hline : Tendsto (fun y : ℝ ↦ (y, t)) (𝓝 x) (𝓝 (x, t)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have heq : (fun y ↦ partialT F y t) =ᶠ[𝓝 x] fun y ↦ laguerreSpatialDeriv F y t :=
    hline.eventually hpde
  rw [partialT_partialX_eq_partialX_partialT hF, partialX_def, heq.deriv_eq]

/-- Intermediate Hopf–Cole identity: under the local $C^2$ Laguerre diffusive PDE and
$F(x, t) \ne 0$, with $u = \partial_x F / F$,
$$\partial_t u(x, t) = \frac{\partial_x\bigl(\partial_x(y \mapsto y u(y, t) F(y, t))\bigr)(x) -
  u(x, t)\,{}_L\widehat{D}_x F(x, t)}{F(x, t)}.$$ -/
theorem hopfCole_intermediate_eq {F : ℝ → ℝ → ℝ} {x t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (x, t)) (hF0 : F x t ≠ 0)
    (hpde : ∀ᶠ p in 𝓝 (x, t), partialT F p.1 p.2 = laguerreSpatialDeriv F p.1 p.2) :
    partialT (hopfColeTransform F) x t =
      (deriv (fun y ↦ deriv (fun z ↦ z * hopfColeTransform F z t * F z t) y) x -
        hopfColeTransform F x t * laguerreSpatialDeriv F x t) / F x t := by
  have hFx_cont : ContinuousAt (fun y ↦ F y t) x :=
    (contDiffAt_slice_fst hF).continuousAt
  have hF_nhds : ∀ᶠ z in 𝓝 x, F z t ≠ 0 := hFx_cont.eventually_ne hF0
  have hev_inner : (fun z ↦ z * hopfColeTransform F z t * F z t) =ᶠ[𝓝 x]
      fun z ↦ z * partialX F z t := by
    filter_upwards [hF_nhds] with z hz
    rw [hopfColeTransform_def, mul_assoc, div_mul_cancel₀ _ hz]
  have hev_outer : (fun y ↦ deriv (fun z ↦ z * hopfColeTransform F z t * F z t) y) =ᶠ[𝓝 x]
      fun y ↦ laguerreSpatialDeriv F y t := by
    filter_upwards [hev_inner.eventuallyEq_nhds] with y hy
    rw [hy.deriv_eq, laguerreSpatialDeriv_def, laguerreDeriv_def]
    rfl
  have hderiv_outer :
      deriv (fun y ↦ deriv (fun z ↦ z * hopfColeTransform F z t * F z t) y) x =
        partialT (partialX F) x t := by
    rw [hev_outer.deriv_eq, ← partialT_partialX_eq_of_laguerrePDE hF hpde]
  have hpt : partialT F x t = laguerreSpatialDeriv F x t := hpde.self_of_nhds
  rw [hderiv_outer, hopfCole_partialT_eq hF hF0, hpt, hopfColeTransform_def]
  field_simp

/-- Concrete counterexample showing that placing the outer $\partial_x$ around the entire difference
$\partial_x(x u F) - u\,{}_L\widehat{D}_x F$ fails on the smooth positive solution
$F(x, t) = e^t e_0(x)$ at $(x, t) = (0, 0)$ (yielding $1 / 2 \ne 0$). -/
theorem not_hopfCole_literal_eq_4_6 :
    let F := expLaguerreEigenSol 1 1
    let u := hopfColeTransform F
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) ∧
      (∀ x t, 0 ≤ x → 0 < F x t) ∧
      (∀ x t, partialT F x t = laguerreSpatialDeriv F x t) ∧
      deriv (fun y ↦ deriv (fun z ↦ z * u z 0 * F z 0) y -
        u y 0 * laguerreSpatialDeriv F y 0) 0 / F 0 0 ≠ partialT u 0 0 := by
  let F := expLaguerreEigenSol 1 1
  let u := hopfColeTransform F
  refine ⟨contDiff_expLaguerreEigenSol 1 1,
    fun x t hx ↦ expLaguerreEigenSol_pos one_pos zero_le_one hx t,
    fun x t ↦ expLaguerreEigenSol_pde 1 1 x t, ?_⟩
  have hF0_eq : ∀ y, F y 0 = tricomiExp0 y := fun y ↦ by
    change expLaguerreEigenSol 1 1 y 0 = tricomiExp0 y
    rw [expLaguerreEigenSol_def, mul_zero, Real.exp_zero, mul_one, one_mul, one_mul]
  have hpx0 : ∀ y, partialX F y 0 = tricomiExp 1 y := fun y ↦ by
    rw [partialX_def]
    have hfn : (fun z ↦ F z 0) = tricomiExp0 := funext hF0_eq
    rw [hfn, deriv_tricomiExp0]
  have hu_zero : ∀ s, u 0 s = 1 := fun s ↦ by
    change partialX F 0 s / F 0 s = 1
    have hfn : (fun y ↦ F y s) = fun y ↦ Real.exp s * tricomiExp0 y := by
      ext y
      change expLaguerreEigenSol 1 1 y s = Real.exp s * tricomiExp0 y
      rw [expLaguerreEigenSol_def, one_mul, one_mul, one_mul]
    have hderiv : partialX F 0 s = Real.exp s * tricomiExp 1 0 := by
      rw [partialX_def, hfn, deriv_const_mul _ (hasDerivAt_tricomiExp0 0).differentiableAt,
        deriv_tricomiExp0]
    have hval : F 0 s = Real.exp s * tricomiExp0 0 := congrFun hfn 0
    have h10 : tricomiExp 1 0 = 1 := by
      rw [tricomiExp_zero_right]
      norm_num
    rw [hderiv, hval, tricomiExp0_zero, h10]
    have hexp : Real.exp s ≠ 0 := Real.exp_ne_zero s
    field_simp
  have hT_u : partialT u 0 0 = 0 := by
    rw [partialT_def]
    have hfn : (fun s ↦ u 0 s) = fun _ ↦ (1 : ℝ) := funext hu_zero
    rw [hfn, deriv_const]
  have hF_nhds : ∀ᶠ y in 𝓝 (0 : ℝ), F y 0 ≠ 0 :=
    (contDiff_tricomiExp0.continuous.congr (fun y ↦ (hF0_eq y).symm)).continuousAt.eventually_ne
      (by rw [hF0_eq, tricomiExp0_zero]; exact one_ne_zero)
  have hinner_eq : (fun y ↦ deriv (fun z ↦ z * u z 0 * F z 0) y -
      u y 0 * laguerreSpatialDeriv F y 0) =ᶠ[𝓝 (0 : ℝ)]
      fun y ↦ tricomiExp0 y - tricomiExp 1 y := by
    filter_upwards [hF_nhds.eventually_nhds, hF_nhds] with y hy_ev hy
    have hz_eq : (fun z ↦ z * u z 0 * F z 0) =ᶠ[𝓝 y] fun z ↦ z * tricomiExp 1 z := by
      filter_upwards [hy_ev] with z hz
      change z * (partialX F z 0 / F z 0) * F z 0 = z * tricomiExp 1 z
      rw [mul_assoc, div_mul_cancel₀ _ hz, hpx0 z]
    have hd1 : HasDerivAt (fun z ↦ z * tricomiExp 1 z)
        (1 * tricomiExp 1 y + y * tricomiExp (1 + 1) y) y :=
      (hasDerivAt_id y).mul (hasDerivAt_tricomiExp 1 y)
    have hcontig := tricomiExp_contiguous 0 y
    simp only [zero_add, tricomiExp_zero_left] at hcontig
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    have hd_lhs : deriv (fun z ↦ z * u z 0 * F z 0) y = tricomiExp0 y := by
      rw [hz_eq.deriv_eq, hd1.deriv, h11]
      linarith
    have hlag : laguerreSpatialDeriv F y 0 = tricomiExp0 y := by
      rw [laguerreSpatialDeriv_def]
      have hfn : (fun z ↦ F z 0) = fun z ↦ tricomiExp0 (1 * z) := by
        ext z
        rw [one_mul, hF0_eq]
      rw [hfn, laguerreDeriv_tricomiExp0_mul, one_mul, one_mul]
    have hu_val : u y 0 * laguerreSpatialDeriv F y 0 = tricomiExp 1 y := by
      change (partialX F y 0 / F y 0) * laguerreSpatialDeriv F y 0 = tricomiExp 1 y
      rw [hpx0 y, hF0_eq y, hlag, div_mul_cancel₀ _ (by rwa [← hF0_eq y])]
    rw [hd_lhs, hu_val]
  have houter_deriv :
      deriv (fun y ↦ deriv (fun z ↦ z * u z 0 * F z 0) y -
        u y 0 * laguerreSpatialDeriv F y 0) 0 =
        tricomiExp 1 0 - tricomiExp 2 0 := by
    have hd_diff : HasDerivAt (fun y ↦ tricomiExp0 y - tricomiExp 1 y)
        (tricomiExp 1 0 - tricomiExp (1 + 1) 0) 0 :=
      (hasDerivAt_tricomiExp0 0).sub (hasDerivAt_tricomiExp 1 0)
    rw [hinner_eq.deriv_eq, hd_diff.deriv]
    norm_num
  have hG1 : tricomiExp 1 0 = 1 := by
    rw [tricomiExp_zero_right]
    norm_num
  have hG2 : tricomiExp 2 0 = 1 / 2 := by
    rw [tricomiExp_zero_right]
    have h21 : (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [h21, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hF00 : F 0 0 = 1 := by
    rw [hF0_eq, tricomiExp0_zero]
  change deriv (fun y ↦ deriv (fun z ↦ z * u z 0 * F z 0) y -
    u y 0 * laguerreSpatialDeriv F y 0) 0 / F 0 0 ≠ partialT u 0 0
  rw [houter_deriv, hG1, hG2, hF00, hT_u]
  norm_num

/-- If `Function.uncurry F` is $C^3$ at $(x, t)$, $F(x, t) \ne 0$, and $F$ solves the Laguerre
diffusive equation $\partial_t F = {}_L\widehat{D}_x F$ on a neighborhood of $(x, t)$, then the
Hopf–Cole transform $u = \partial_x F / F$ satisfies the Laguerre Burgers reaction-diffusion
equation
$$\partial_t u(x, t) = {}_L\widehat{D}_x u(x, t) + \partial_x u(x, t) +
  \bigl(u(x, t)^2 + x\,\partial_x(u^2)(x, t)\bigr).$$ -/
theorem hopfCole_laguerreBurgers_pde {F : ℝ → ℝ → ℝ} {x t : ℝ}
    (hF : ContDiffAt ℝ 3 (Function.uncurry F) (x, t)) (hF0 : F x t ≠ 0)
    (hpde : ∀ᶠ p in 𝓝 (x, t), partialT F p.1 p.2 = laguerreSpatialDeriv F p.1 p.2) :
    partialT (hopfColeTransform F) x t =
      laguerreSpatialDeriv (hopfColeTransform F) x t +
        partialX (hopfColeTransform F) x t +
        ((hopfColeTransform F x t) ^ 2 +
          x * partialX (fun y s ↦ (hopfColeTransform F y s) ^ 2) x t) := by
  let u := hopfColeTransform F
  have hF2 : ContDiffAt ℝ 2 (Function.uncurry F) (x, t) := hF.of_le (by norm_num)
  have hFx_cont : ContinuousAt (fun y ↦ F y t) x :=
    (contDiffAt_slice_fst hF2).continuousAt
  have hF_nhds : ∀ᶠ y in 𝓝 x, F y t ≠ 0 := hFx_cont.eventually_ne hF0
  have hpx2 : ContDiffAt ℝ 2 (Function.uncurry (partialX F)) (x, t) :=
    contDiffAt_uncurry_partialX (n := 2) hF
  have hu2 : ContDiffAt ℝ 2 (Function.uncurry u) (x, t) := by
    have heq : Function.uncurry u =
        fun p : ℝ × ℝ ↦ Function.uncurry (partialX F) p / Function.uncurry F p := rfl
    rw [heq]
    exact hpx2.div hF2 hF0
  have hu_slice : ContDiffAt ℝ 2 (fun y ↦ u y t) x := contDiffAt_slice_fst hu2
  have hF_slice : ContDiffAt ℝ 2 (fun y ↦ F y t) x := contDiffAt_slice_fst hF2
  have hu_diff_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ u z t) y := by
    filter_upwards [hu_slice.eventually (by simp)] with y hy
    exact hy.differentiableAt two_ne_zero
  have hF_diff_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ F z t) y := by
    filter_upwards [hF_slice.eventually (by simp)] with y hy
    exact hy.differentiableAt two_ne_zero
  have hux_diff_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ partialX u z t) y := by
    have hux_cd : ContDiffAt ℝ 1 (fun z ↦ partialX u z t) x := by
      have h1 : (fun z ↦ partialX u z t) = deriv (fun z ↦ u z t) := rfl
      rw [h1]
      exact hu_slice.derivWithin (m := 1) (by norm_num)
    filter_upwards [hux_cd.eventually (by simp)] with y hy
    exact hy.differentiableAt one_ne_zero
  let W : ℝ → ℝ := fun y ↦ u y t + y * partialX u y t + y * (u y t) ^ 2
  have hinner_eq : (fun y ↦ deriv (fun z ↦ z * u z t * F z t) y) =ᶠ[𝓝 x]
      fun y ↦ W y * F y t := by
    filter_upwards [hF_nhds, hu_diff_nhds, hF_diff_nhds] with y hy hu_y hF_y
    have hmul : HasDerivAt (fun z ↦ z * u z t * F z t)
        (((1 * u y t + y * partialX u y t) * F y t) +
          (y * u y t) * partialX F y t) y :=
      ((hasDerivAt_id y).mul hu_y.hasDerivAt).mul hF_y.hasDerivAt
    have hpx : partialX F y t = u y t * F y t := by
      change partialX F y t = (partialX F y t / F y t) * F y t
      rw [div_mul_cancel₀ _ hy]
    rw [hmul.deriv, hpx]
    change (1 * u y t + y * partialX u y t) * F y t + y * u y t * (u y t * F y t) = W y * F y t
    dsimp [W]
    ring
  have hlag_eq : laguerreSpatialDeriv F x t = W x * F x t := by
    have hzuF : (fun z ↦ z * u z t * F z t) =ᶠ[𝓝 x] fun z ↦ z * partialX F z t := by
      filter_upwards [hF_nhds] with z hz
      change z * (partialX F z t / F z t) * F z t = z * partialX F z t
      rw [mul_assoc, div_mul_cancel₀ _ hz]
    rw [laguerreSpatialDeriv_def, laguerreDeriv_def]
    change deriv (fun z ↦ z * partialX F z t) x = W x * F x t
    rw [← hzuF.deriv_eq]
    exact hinner_eq.self_of_nhds
  have hW_deriv : HasDerivAt W
      (partialX u x t + laguerreSpatialDeriv u x t +
        ((u x t) ^ 2 + x * partialX (fun y s ↦ (u y s) ^ 2) x t)) x := by
    have hu_at : HasDerivAt (fun y ↦ u y t) (partialX u x t) x :=
      hu_diff_nhds.self_of_nhds.hasDerivAt
    have hyux_at : HasDerivAt (fun y ↦ y * partialX u y t) (laguerreSpatialDeriv u x t) x := by
      have hd : DifferentiableAt ℝ (fun y ↦ y * partialX u y t) x :=
        differentiableAt_id.mul hux_diff_nhds.self_of_nhds
      exact hd.hasDerivAt
    have hu2_at : HasDerivAt (fun y ↦ (u y t) ^ 2) (partialX (fun y s ↦ (u y s) ^ 2) x t) x :=
      (hu_at.pow 2).differentiableAt.hasDerivAt
    have hyu2_at : HasDerivAt (fun y ↦ y * (u y t) ^ 2)
        (1 * (u x t) ^ 2 + x * partialX (fun y s ↦ (u y s) ^ 2) x t) x :=
      (hasDerivAt_id x).mul hu2_at
    simpa [W, one_mul, add_assoc] using (hu_at.fun_add hyux_at).fun_add hyu2_at
  have hWF_deriv : HasDerivAt (fun y ↦ W y * F y t)
      (W x * partialX F x t +
        (partialX u x t + laguerreSpatialDeriv u x t +
          ((u x t) ^ 2 + x * partialX (fun y s ↦ (u y s) ^ 2) x t)) * F x t) x := by
    have hF_at : HasDerivAt (fun y ↦ F y t) (partialX F x t) x :=
      hF_diff_nhds.self_of_nhds.hasDerivAt
    have hmul := hW_deriv.mul hF_at
    convert hmul using 1
    ring
  have hinterm := hopfCole_intermediate_eq hF2 hF0 hpde
  change partialT u x t =
      (deriv (fun y ↦ deriv (fun z ↦ z * u z t * F z t) y) x -
        u x t * laguerreSpatialDeriv F x t) / F x t at hinterm
  rw [hinterm, hinner_eq.deriv_eq, hWF_deriv.deriv, hlag_eq]
  have hpx_x : partialX F x t = u x t * F x t := by
    change partialX F x t = (partialX F x t / F x t) * F x t
    rw [div_mul_cancel₀ _ hF0]
  rw [hpx_x]
  have hcancel :
      W x * (u x t * F x t) +
          (partialX u x t + laguerreSpatialDeriv u x t +
            ((u x t) ^ 2 + x * partialX (fun y s ↦ (u y s) ^ 2) x t)) * F x t -
        u x t * (W x * F x t) =
      (laguerreSpatialDeriv u x t + partialX u x t +
        ((u x t) ^ 2 + x * partialX (fun y s ↦ (u y s) ^ 2) x t)) * F x t := by
    ring
  rw [hcancel, mul_div_cancel_right₀ _ hF0]

/-- Non-degenerate concrete instantiation of the Hopf–Cole reduction: for $c > 0$, $\lambda > 0$,
$x \ge 0$, and $t \in \mathbb{R}$, $F(x, t) = c e^{\lambda t} e_0(\lambda x)$ is $C^\infty$,
strictly positive, solves $\partial_t F = {}_L\widehat{D}_x F$, and its Hopf–Cole transform
$u = \partial_x F / F$ solves the Laguerre Burgers reaction-diffusion equation unconditionally. -/
theorem expLaguerreEigenSol_hopfCole_solves_laguerreBurgers {c lam x : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (hx : 0 ≤ x) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (expLaguerreEigenSol c lam)) ∧
      0 < expLaguerreEigenSol c lam x t ∧
      partialT (expLaguerreEigenSol c lam) x t =
        laguerreSpatialDeriv (expLaguerreEigenSol c lam) x t ∧
      partialT (hopfColeTransform (expLaguerreEigenSol c lam)) x t =
        laguerreSpatialDeriv (hopfColeTransform (expLaguerreEigenSol c lam)) x t +
          partialX (hopfColeTransform (expLaguerreEigenSol c lam)) x t +
          ((hopfColeTransform (expLaguerreEigenSol c lam) x t) ^ 2 +
            x * partialX (fun y s ↦ (hopfColeTransform (expLaguerreEigenSol c lam) y s) ^ 2)
              x t) := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (expLaguerreEigenSol c lam)) :=
    contDiff_expLaguerreEigenSol c lam
  have hpos : 0 < expLaguerreEigenSol c lam x t :=
    expLaguerreEigenSol_pos hc hlam.le hx t
  have hpde : ∀ y s, partialT (expLaguerreEigenSol c lam) y s =
      laguerreSpatialDeriv (expLaguerreEigenSol c lam) y s :=
    fun y s ↦ expLaguerreEigenSol_pde c lam y s
  refine ⟨hcd, hpos, hpde x t, ?_⟩
  exact hopfCole_laguerreBurgers_pde (hcd.of_le (by norm_num)).contDiffAt hpos.ne'
    (Eventually.of_forall fun p ↦ hpde p.1 p.2)

/-! ### Logarithmic Burgers reduction -/

/-- Logarithmic linearization: if `Function.uncurry F` is $C^2$ at $(x, t)$ and $F(x, t) > 0$,
then $u = \ln F$ solves $\partial_t u = {}_L\widehat{D}_x u + x (\partial_x u)^2$ at $(x, t)$ if
and only if $F$ solves $\partial_t F = {}_L\widehat{D}_x F$ at $(x, t)$. -/
theorem logBurgers_pde_iff_of_pos {F : ℝ → ℝ → ℝ} {x t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (x, t)) (hF_pos : 0 < F x t) :
    partialT (fun y s ↦ Real.log (F y s)) x t =
        laguerreSpatialDeriv (fun y s ↦ Real.log (F y s)) x t +
          x * (partialX (fun y s ↦ Real.log (F y s)) x t) ^ 2 ↔
      partialT F x t = laguerreSpatialDeriv F x t := by
  have hFx : ContDiffAt ℝ 2 (fun y ↦ F y t) x := contDiffAt_slice_fst hF
  have hFt : ContDiffAt ℝ 2 (fun s ↦ F x s) t := contDiffAt_slice_snd hF
  have hFt_diff : DifferentiableAt ℝ (fun s ↦ F x s) t := hFt.differentiableAt two_ne_zero
  have hT_log : partialT (fun y s ↦ Real.log (F y s)) x t = partialT F x t / F x t := by
    rw [partialT_def, partialT_def]
    exact (hFt_diff.hasDerivAt.log hF_pos.ne').deriv
  have hFx_nhds : ∀ᶠ y in 𝓝 x, 0 < F y t := hFx.continuousAt.eventually (Ioi_mem_nhds hF_pos)
  have hFx_diff_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ F z t) y := by
    filter_upwards [hFx.eventually (by simp)] with y hy
    exact hy.differentiableAt two_ne_zero
  have hX_log_nhds : (fun y ↦ y * deriv (fun z ↦ Real.log (F z t)) y) =ᶠ[𝓝 x]
      fun y ↦ (y * deriv (fun z ↦ F z t) y) / F y t := by
    filter_upwards [hFx_nhds, hFx_diff_nhds] with y hy hdy
    rw [(hdy.hasDerivAt.log hy.ne').deriv]
    ring
  have hX_log : partialX (fun y s ↦ Real.log (F y s)) x t = partialX F x t / F x t := by
    rw [partialX_def, partialX_def]
    exact (hFx_diff_nhds.self_of_nhds.hasDerivAt.log hF_pos.ne').deriv
  have hnum_diff : DifferentiableAt ℝ (fun y ↦ y * deriv (fun z ↦ F z t) y) x := by
    have hd1 : ContDiffAt ℝ 1 (deriv (fun z ↦ F z t)) x := hFx.derivWithin (m := 1) (by norm_num)
    exact differentiableAt_id.mul (hd1.differentiableAt one_ne_zero)
  have hden_diff : DifferentiableAt ℝ (fun y ↦ F y t) x := hFx.differentiableAt two_ne_zero
  have hlag_log : laguerreSpatialDeriv (fun y s ↦ Real.log (F y s)) x t =
      laguerreSpatialDeriv F x t / F x t - x * (partialX F x t / F x t) ^ 2 := by
    rw [laguerreSpatialDeriv_def, laguerreDeriv_def, hX_log_nhds.deriv_eq,
      deriv_fun_div hnum_diff hden_diff hF_pos.ne']
    rw [← laguerreDeriv_def, ← laguerreSpatialDeriv_def, ← partialX_def]
    have hFne : F x t ≠ 0 := hF_pos.ne'
    field_simp
  rw [hT_log, hlag_log, hX_log]
  have hFne : F x t ≠ 0 := hF_pos.ne'
  constructor
  · intro h
    have hdiv : partialT F x t / F x t = laguerreSpatialDeriv F x t / F x t := by linarith
    exact (div_left_inj₀ hFne).mp hdiv
  · intro h
    rw [h]
    ring

/-- Converse logarithmic linearization: for any $C^2$ function $u$ at $(x, t)$,
$F(y, s) = \exp(u(y, s))$ solves $\partial_t F = {}_L\widehat{D}_x F$ at $(x, t)$ if and only if
$u$ solves the logarithmic Laguerre Burgers equation
$\partial_t u = {}_L\widehat{D}_x u + x (\partial_x u)^2$ at $(x, t)$. -/
theorem exp_solves_laguerrePDE_iff_logBurgers {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (x, t)) :
    partialT (fun y s ↦ Real.exp (u y s)) x t =
        laguerreSpatialDeriv (fun y s ↦ Real.exp (u y s)) x t ↔
      partialT u x t =
        laguerreSpatialDeriv u x t + x * (partialX u x t) ^ 2 := by
  have hF : ContDiffAt ℝ 2 (Function.uncurry fun y s ↦ Real.exp (u y s)) (x, t) := by
    have heq : Function.uncurry (fun y s ↦ Real.exp (u y s)) =
        fun p : ℝ × ℝ ↦ Real.exp (Function.uncurry u p) := rfl
    rw [heq]
    exact hu.exp
  have hlog : (fun y s ↦ Real.log (Real.exp (u y s))) = u := by
    ext y s
    exact Real.log_exp (u y s)
  have hiff := logBurgers_pde_iff_of_pos hF (Real.exp_pos (u x t))
  rw [hlog] at hiff
  exact hiff.symm

/-- Concrete witness for the logarithmic Laguerre Burgers equation: for $c > 0$, $\lambda > 0$,
$x \ge 0$, and $t \in \mathbb{R}$, $u(x, t) = \ln(c\, e^{\lambda t} e_0(\lambda x))$ solves
$\partial_t u = {}_L\widehat{D}_x u + x (\partial_x u)^2$ unconditionally. -/
theorem log_expLaguerreEigenSol_solves_logBurgers {c lam x : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) (hx : 0 ≤ x) (t : ℝ) :
    partialT (fun y s ↦ Real.log (expLaguerreEigenSol c lam y s)) x t =
      laguerreSpatialDeriv (fun y s ↦ Real.log (expLaguerreEigenSol c lam y s)) x t +
        x * (partialX (fun y s ↦ Real.log (expLaguerreEigenSol c lam y s)) x t) ^ 2 := by
  have hcd : ContDiffAt ℝ 2 (Function.uncurry (expLaguerreEigenSol c lam)) (x, t) :=
    ((contDiff_expLaguerreEigenSol c lam).of_le (by norm_num)).contDiffAt
  have hpos : 0 < expLaguerreEigenSol c lam x t :=
    expLaguerreEigenSol_pos hc hlam.le hx t
  exact (logBurgers_pde_iff_of_pos hcd hpos).mpr (expLaguerreEigenSol_pde c lam x t)

end Papers.arxiv_2308_06135

end
