module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Cherniha, "Comments on the paper
   \"Solutions of Multitime Reaction-Diffusion PDE\"", arXiv:2302.12608,
   https://arxiv.org/abs/2302.12608v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_12608/README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2302_12608.HuxleyReduction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2302_12608.TimeReduction

/-!
# Exact Solutions of the Multitime Huxley / FitzHugh–Nagumo PDE

This module formalizes the exact multitime and 1D solutions of Section 2 (`\label{sec-2}`,
`\label{2-7}`–`\label{2-11}`) of `arXiv:2302.12608`, building on the reductions in
`Papers.arxiv_2302_12608.HuxleyReduction`:

1. **Exact multitime rational and logistic solutions**:
   constructing the multitime solutions parameterized by an arbitrary differentiable function
   $P(\omega_1, \dots, \omega_{m-1})$ via the method of differential constraints, and pulling
   them back through scaling and logarithmic coordinates to the
   original variable-coefficient PDE.
2. **One-dimensional reductions and traveling fronts (`\label{2-9}`–`\label{2-11}`)**:
   specializing and to $m = 1$, establishing the $\tanh$ and
   singular $\coth$ traveling-front representations, and formalizing both the
   sharp $C = \pm \exp(x_0)$ identities and the counterexample to the unscaled shift $x + x_0$.

## Main declarations

* `Papers.arxiv_2302_12608.huxleyRationalProfile`,
  `Papers.arxiv_2302_12608.isReductionODESolOn_huxleyRationalProfile`,
  `Papers.arxiv_2302_12608.huxleyRationalSol`,
  `Papers.arxiv_2302_12608.isCanonicalRDSolOn_huxleyRationalSol`,
  `Papers.arxiv_2302_12608.huxleyRationalSol1D`,
  `Papers.arxiv_2302_12608.isCanonicalRDSolOn_huxleyRationalSol1D`: exact rational profile and
  multitime / 1D solutions.
* `Papers.arxiv_2302_12608.huxleyLogisticProfile`,
  `Papers.arxiv_2302_12608.isReductionODESolOn_huxleyLogisticProfile`,
  `Papers.arxiv_2302_12608.huxleyLogisticSol`,
  `Papers.arxiv_2302_12608.isCanonicalRDSolOn_huxleyLogisticSol`,
  `Papers.arxiv_2302_12608.huxleyLogisticSol1D`,
  `Papers.arxiv_2302_12608.isCanonicalRDSolOn_huxleyLogisticSol1D`,
  `Papers.arxiv_2302_12608.huxleyLogisticSol1D_mem_Ioo`,
  `Papers.arxiv_2302_12608.isCanonicalRDSol_huxleyLogisticSol1D_of_pos`,
  `Papers.arxiv_2302_12608.huxleyLogisticSol1D_eq_tanh`,
  `Papers.arxiv_2302_12608.huxleyLogisticSol1D_eq_coth`,
  `Papers.arxiv_2302_12608.huxleyLogisticSol1D_exp_eq_tanh`,
  `Papers.arxiv_2302_12608.huxleyLogisticSol1D_neg_exp_eq_coth`,
  `Papers.arxiv_2302_12608.huxleyLogisticSol1D_exp_counterexample`,
  `Papers.arxiv_2302_12608.not_forall_huxleyLogisticSol1D_exp_eq_tanh`: exact logistic multitime
  solution and 1D $\tanh$ / $\coth$ traveling fronts.
* `Papers.arxiv_2302_12608.IsCanonicalRDSolOn.huxleyReflectX`,
  `Papers.arxiv_2302_12608.isMultitimeHuxleySolOn_rational_pullback`,
  `Papers.arxiv_2302_12608.isMultitimeHuxleySolOn_logistic_pullback`,
  `Papers.arxiv_2302_12608.nonempty_reductionODESol_huxley_witness`,
  `Papers.arxiv_2302_12608.nonempty_multitimeHuxleySol_witness`: spatial reflection
  invariance (`main.tex`, lines 268–272), exact solutions of the original variable-coefficient
  PDE, and non-degenerate joint-hypothesis witnesses.

## Source correspondence

* Source file: `main.tex`
  (`\label{sec-2}`, `\label{2-7}`–`\label{2-11}`).
* `\label{2-1}`: `isMultitimeHuxleySolOn_rational_pullback`,
  `isMultitimeHuxleySolOn_logistic_pullback`.
* `\label{2-7}`: `huxleyRationalSol`, `isCanonicalRDSolOn_huxleyRationalSol`.
* `\label{2-8}`: `huxleyLogisticSol`, `isCanonicalRDSolOn_huxleyLogisticSol`.
* `\label{2-9}`: `huxleyRationalSol1D`, `isCanonicalRDSolOn_huxleyRationalSol1D`.
* `\label{2-10}`: `huxleyLogisticSol1D`, `isCanonicalRDSolOn_huxleyLogisticSol1D`,
  `huxleyLogisticSol1D_mem_Ioo`, `isCanonicalRDSol_huxleyLogisticSol1D_of_pos`.
* `\label{2-11}`: `huxleyLogisticSol1D_eq_tanh`, `huxleyLogisticSol1D_exp_eq_tanh`,
  `huxleyLogisticSol1D_eq_coth`, `huxleyLogisticSol1D_neg_exp_eq_coth`,
  `huxleyLogisticSol1D_exp_counterexample`, `not_forall_huxleyLogisticSol1D_exp_eq_tanh`.

## Formalization notes

* In Section 2 (`main.tex:293–297`, `arXiv:2302.12608v1`), setting
  $C = \pm e^{x_0}$ in `\label{2-10}` yields
  $C \exp(x/\sqrt{2} - \tau/2) = \pm \exp((x + \sqrt{2}x_0)/\sqrt{2} - \tau/2)$,
  so the spatial shift inside `\label{2-11}` is $x + \sqrt{2}x_0$
  (`huxleyLogisticSol1D_exp_eq_tanh`, `huxleyLogisticSol1D_neg_exp_eq_coth`), while obtaining
  $x + x_0$ requires $C = \pm e^{x_0/\sqrt{2}}$ (`huxleyLogisticSol1D_eq_tanh`,
  `huxleyLogisticSol1D_eq_coth`); `huxleyLogisticSol1D_exp_counterexample` and
  `not_forall_huxleyLogisticSol1D_exp_eq_tanh` refute the literal unscaled $C = e^{x_0}$ formula
  at $x_0 = 1, \tau = 0, x = 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_12608

open Set Filter Topology TauCeti

/-! ### Exact rational and logistic/traveling-front solutions (`\label{2-7}`–`\label{2-11}`) -/

section HuxleyExactSolutions

/-- One-dimensional rational reduced-ODE profile $Y(y) = \sqrt{2} / (y + c)$ solving
$Y'' + \sqrt{2} Y' - Y^3 + Y^2 = 0$ away from $y + c = 0$. -/
def huxleyRationalProfile (c y : ℝ) : ℝ :=
  Real.sqrt 2 / (y + c)

theorem huxleyRationalProfile_def (c y : ℝ) :
    huxleyRationalProfile c y = Real.sqrt 2 / (y + c) := (rfl)

/-- `huxleyRationalProfile c` is a classical solution of the reduced ODE with
$\mu = 1$, $k = -\sqrt{2}$, and $f(u, u') = -u^3 + u^2$ on $\{y \mid y + c \neq 0\}$. -/
theorem isReductionODESolOn_huxleyRationalProfile (c : ℝ) :
    IsReductionODESolOn 2 1 (-Real.sqrt 2) stdHuxleyReaction {y | y + c ≠ 0}
      (huxleyRationalProfile c) := by
  refine isReductionODESolOn_iff.mpr fun y hy ↦ ?_
  have hden_cont : ContDiff ℝ ⊤ (fun z : ℝ ↦ z + c) := contDiff_id.add contDiff_const
  have hcd_inf : ContDiffAt ℝ ⊤ (huxleyRationalProfile c) y :=
    contDiffAt_const.div hden_cont.contDiffAt hy
  have hdiff : DifferentiableAt ℝ (huxleyRationalProfile c) y :=
    hcd_inf.differentiableAt (by decide : (⊤ : WithTop ℕ∞) ≠ 0)
  have hcd : ContDiffAt ℝ 2 (huxleyRationalProfile c) y := hcd_inf.of_le le_top
  have hd1 : ∀ z, z + c ≠ 0 →
      HasDerivAt (huxleyRationalProfile c) (-Real.sqrt 2 / (z + c) ^ 2) z := by
    intro z hz
    have h1 : HasDerivAt (fun w : ℝ ↦ w + c) 1 z := (hasDerivAt_id z).add_const c
    have h2 : HasDerivAt (fun w : ℝ ↦ Real.sqrt 2 * (w + c)⁻¹)
        (-Real.sqrt 2 / (z + c) ^ 2) z := by
      convert (h1.inv hz).const_mul (Real.sqrt 2) using 1
      ring
    have hfn : huxleyRationalProfile c = fun w : ℝ ↦ Real.sqrt 2 * (w + c)⁻¹ := by
      ext w; simp [huxleyRationalProfile_def, div_eq_mul_inv]
    rwa [hfn]
  have hd1_eq : deriv (huxleyRationalProfile c) =ᶠ[𝓝 y]
      fun z ↦ -Real.sqrt 2 / (z + c) ^ 2 := by
    have hopen : IsOpen {z : ℝ | z + c ≠ 0} :=
      isOpen_ne.preimage (continuous_id.add continuous_const)
    filter_upwards [hopen.mem_nhds hy] with z hz using (hd1 z hz).deriv
  have hd2 : HasDerivAt (fun z ↦ -Real.sqrt 2 / (z + c) ^ 2)
      (2 * Real.sqrt 2 / (y + c) ^ 3) y := by
    have h1 : HasDerivAt (fun z : ℝ ↦ (z + c) ^ 2) (2 * (y + c) ^ 1 * 1) y :=
      ((hasDerivAt_id y).add_const c).pow 2
    have h2 : HasDerivAt (fun z : ℝ ↦ ((z + c) ^ 2)⁻¹)
        (-(2 * (y + c)) / ((y + c) ^ 2) ^ 2) y := by
      convert h1.inv (pow_ne_zero 2 hy) using 1
      ring
    have h3 : HasDerivAt (fun z : ℝ ↦ -Real.sqrt 2 * ((z + c) ^ 2)⁻¹)
        (2 * Real.sqrt 2 / (y + c) ^ 3) y := by
      convert h2.const_mul (-Real.sqrt 2) using 1
      have hpow : ((y + c) ^ 2) ^ 2 = (y + c) * (y + c) ^ 3 := by ring
      rw [hpow]
      field_simp [hy]
    have hfn : (fun z : ℝ ↦ -Real.sqrt 2 / (z + c) ^ 2) =
        fun z : ℝ ↦ -Real.sqrt 2 * ((z + c) ^ 2)⁻¹ := by
      ext z; simp [div_eq_mul_inv]
    rwa [hfn]
  have hiter2 : iteratedDeriv 2 (huxleyRationalProfile c) y = 2 * Real.sqrt 2 / (y + c) ^ 3 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_eq.deriv_eq, hd2.deriv]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨hdiff, hcd, ?_⟩
  simp only [stdHuxleyReaction_apply, spatialJet_two_zero]
  rw [hiter2, (hd1 y hy).deriv]
  simp only [huxleyRationalProfile_def, neg_mul, sub_neg_eq_add]
  have hcalc : 1 * (2 * Real.sqrt 2 / (y + c) ^ 3) + Real.sqrt 2 * (-Real.sqrt 2 / (y + c) ^ 2) +
      (-(Real.sqrt 2 / (y + c)) ^ 3 + (Real.sqrt 2 / (y + c)) ^ 2) =
      ((2 - (Real.sqrt 2) ^ 2) * Real.sqrt 2 +
        (-(Real.sqrt 2) ^ 2 + (Real.sqrt 2) ^ 2) * (y + c)) / (y + c) ^ 3 := by
    field_simp [hy]; ring
  rw [hcalc, hsq2]
  ring

/-- Exact multitime rational solution of the normalized multitime Huxley PDE:
$u(\tau, x) = \frac{\sqrt{2}}{x - \sqrt{2}\tau^m + P(\omega_1, \dots, \omega_{m-1})}$. -/
def huxleyRationalSol {m : ℕ} [NeZero m] (P : CoordinateSpace (m - 1) → ℝ)
    (τ : CoordinateSpace m) (x : ℝ) : ℝ :=
  Real.sqrt 2 / (x - Real.sqrt 2 * lastTime τ + P (charCoords τ))

theorem huxleyRationalSol_def {m : ℕ} [NeZero m] (P : CoordinateSpace (m - 1) → ℝ)
    (τ : CoordinateSpace m) (x : ℝ) :
    huxleyRationalSol P τ x = Real.sqrt 2 / (x - Real.sqrt 2 * lastTime τ + P (charCoords τ)) :=
  (rfl)

/-- Exactness theorem for: for any $m \ge 1$ and any function
$P(\omega_1, \dots, \omega_{m-1})$ differentiable on `V`, `huxleyRationalSol P` is a classical
solution of the normalized multitime Huxley PDE on the non-singular domain
$\{(\tau, x) \mid \omega(\tau) \in V \wedge x - \sqrt{2}\tau^m + P(\omega(\tau)) \neq 0\}$. -/
theorem isCanonicalRDSolOn_huxleyRationalSol {m : ℕ} [NeZero m]
    {V : Set (CoordinateSpace (m - 1))} {P : CoordinateSpace (m - 1) → ℝ}
    (hP : ∀ ω ∈ V, DifferentiableAt ℝ P ω) :
    IsCanonicalRDSolOn 2 1 stdHuxleyReaction
      {p | charCoords p.1 ∈ V ∧ p.2 - Real.sqrt 2 * lastTime p.1 + P (charCoords p.1) ≠ 0}
      (huxleyRationalSol P) := by
  let W : Set (CoordinateSpace (m - 1) × ℝ) := {q | q.1 ∈ V ∧ q.2 + P q.1 ≠ 0}
  let ψ : CoordinateSpace (m - 1) → ℝ → ℝ := fun ω y ↦ huxleyRationalProfile (P ω) y
  have hψ_diff : ∀ q ∈ W, DifferentiableAt ℝ (Function.uncurry ψ) q := by
    rintro ⟨ω, y⟩ ⟨hω, hne⟩
    have hnum : DifferentiableAt ℝ (fun _ : CoordinateSpace (m - 1) × ℝ ↦ Real.sqrt 2) (ω, y) :=
      differentiableAt_const (Real.sqrt 2)
    have hden : DifferentiableAt ℝ (fun r : CoordinateSpace (m - 1) × ℝ ↦ r.2 + P r.1) (ω, y) :=
      differentiableAt_snd.add ((hP ω hω).comp (ω, y) differentiableAt_fst)
    have hfn : Function.uncurry ψ =
        fun r : CoordinateSpace (m - 1) × ℝ ↦ Real.sqrt 2 * (r.2 + P r.1)⁻¹ := by
      ext r; simp [ψ, huxleyRationalProfile_def, div_eq_mul_inv, Function.uncurry]
    rw [hfn]
    exact hnum.mul (hden.inv hne)
  have hψ_ode : ∀ ω : CoordinateSpace (m - 1),
      IsReductionODESolOn 2 1 (-Real.sqrt 2) stdHuxleyReaction {y | (ω, y) ∈ W} (ψ ω) :=
    fun ω ↦ (isReductionODESolOn_huxleyRationalProfile (P ω)).mono fun _ hy ↦ hy.2
  have hmain := isCanonicalRDSolOn_methodOfConstraints (m := m) hψ_diff hψ_ode
  have hdom : {p : CoordinateSpace m × ℝ |
        charCoords p.1 ∈ V ∧ p.2 - Real.sqrt 2 * lastTime p.1 + P (charCoords p.1) ≠ 0} =
      {p : CoordinateSpace m × ℝ | (charCoords p.1, p.2 + -Real.sqrt 2 * lastTime p.1) ∈ W} := by
    ext p
    simp only [W, mem_ofPred_eq, sub_eq_add_neg, neg_mul]
  have hfun : (fun τ x ↦ ψ (charCoords τ) (x + -Real.sqrt 2 * lastTime τ)) =
      huxleyRationalSol P := by
    ext τ x
    simp only [ψ, huxleyRationalProfile_def, huxleyRationalSol_def, sub_eq_add_neg, neg_mul]
  rw [← hdom, hfun] at hmain
  exact hmain

/-- One-dimensional ($m = 1$) exact rational solution:
$u(\tau, x) = \frac{\sqrt{2}}{x - \sqrt{2}\tau + x_0}$. -/
def huxleyRationalSol1D (x₀ : ℝ) (τ : CoordinateSpace 1) (x : ℝ) : ℝ :=
  Real.sqrt 2 / (x - Real.sqrt 2 * τ 0 + x₀)

theorem huxleyRationalSol1D_def (x₀ : ℝ) (τ : CoordinateSpace 1) (x : ℝ) :
    huxleyRationalSol1D x₀ τ x = Real.sqrt 2 / (x - Real.sqrt 2 * τ 0 + x₀) := (rfl)

/-- Exactness theorem for: `huxleyRationalSol1D x₀` solves the 1D Huxley equation
away from $x - \sqrt{2}\tau + x_0 = 0$. -/
theorem isCanonicalRDSolOn_huxleyRationalSol1D (x₀ : ℝ) :
    IsCanonicalRDSolOn 2 1 stdHuxleyReaction
      {p : CoordinateSpace 1 × ℝ | p.2 - Real.sqrt 2 * p.1 0 + x₀ ≠ 0}
      (huxleyRationalSol1D x₀) := by
  have hmain := isCanonicalRDSolOn_huxleyRationalSol (m := 1) (V := Set.univ)
    (P := fun _ ↦ x₀) (fun ω _ ↦ differentiableAt_const x₀)
  have hfun : huxleyRationalSol (m := 1) (fun _ ↦ x₀) = huxleyRationalSol1D x₀ := by
    ext τ x
    simp only [huxleyRationalSol_def, huxleyRationalSol1D_def, lastTime_def]
    rfl
  have hdom : {p : CoordinateSpace 1 × ℝ |
        charCoords p.1 ∈ Set.univ ∧ p.2 - Real.sqrt 2 * lastTime p.1 + x₀ ≠ 0} =
      {p : CoordinateSpace 1 × ℝ | p.2 - Real.sqrt 2 * p.1 0 + x₀ ≠ 0} := by
    ext p; simp [lastTime_def]
  rwa [hfun, hdom] at hmain

/-- One-dimensional logistic reduced-ODE profile $Y(y) = 1 / (1 + c e^{y / \sqrt{2}})$ solving
$Y'' + \frac{1}{\sqrt{2}} Y' - Y^3 + Y^2 = 0$ away from $1 + c e^{y / \sqrt{2}} = 0$. -/
def huxleyLogisticProfile (c y : ℝ) : ℝ :=
  1 / (1 + c * Real.exp (y / Real.sqrt 2))

theorem huxleyLogisticProfile_def (c y : ℝ) :
    huxleyLogisticProfile c y = 1 / (1 + c * Real.exp (y / Real.sqrt 2)) := (rfl)

/-- `huxleyLogisticProfile c` is a classical solution of the reduced ODE with
$\mu = 1$, $k = -1/\sqrt{2}$, and $f(u, u') = -u^3 + u^2$ on
$\{y \mid 1 + c e^{y / \sqrt{2}} \neq 0\}$. -/
theorem isReductionODESolOn_huxleyLogisticProfile (c : ℝ) :
    IsReductionODESolOn 2 1 (-(1 / Real.sqrt 2)) stdHuxleyReaction
      {y | 1 + c * Real.exp (y / Real.sqrt 2) ≠ 0} (huxleyLogisticProfile c) := by
  refine isReductionODESolOn_iff.mpr fun y hy ↦ ?_
  set r : ℝ := 1 / Real.sqrt 2
  have hE_cont : ContDiff ℝ ⊤ (fun z : ℝ ↦ c * Real.exp (z / Real.sqrt 2)) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_id.div_const _))
  have hden_cont : ContDiff ℝ ⊤ (fun z : ℝ ↦ 1 + c * Real.exp (z / Real.sqrt 2)) :=
    contDiff_const.add hE_cont
  have hcd_inf : ContDiffAt ℝ ⊤ (huxleyLogisticProfile c) y :=
    contDiffAt_const.div hden_cont.contDiffAt hy
  have hdiff : DifferentiableAt ℝ (huxleyLogisticProfile c) y :=
    hcd_inf.differentiableAt (by decide : (⊤ : WithTop ℕ∞) ≠ 0)
  have hcd : ContDiffAt ℝ 2 (huxleyLogisticProfile c) y := hcd_inf.of_le le_top
  have hE_deriv : ∀ z : ℝ,
      HasDerivAt (fun w ↦ c * Real.exp (w / Real.sqrt 2))
        (r * (c * Real.exp (z / Real.sqrt 2))) z := by
    intro z
    have hlin : HasDerivAt (fun w : ℝ ↦ w / Real.sqrt 2) r z := by
      simpa [r, div_eq_mul_inv] using (hasDerivAt_id z).mul_const (Real.sqrt 2)⁻¹
    have hc := ((Real.hasDerivAt_exp (z / Real.sqrt 2)).comp z hlin).const_mul c
    simpa [mul_comm, mul_left_comm] using hc
  have hd1 : ∀ z, 1 + c * Real.exp (z / Real.sqrt 2) ≠ 0 →
      HasDerivAt (huxleyLogisticProfile c)
        (-r * (c * Real.exp (z / Real.sqrt 2)) /
          (1 + c * Real.exp (z / Real.sqrt 2)) ^ 2) z := by
    intro z hz
    have hden_d : HasDerivAt (fun w ↦ 1 + c * Real.exp (w / Real.sqrt 2))
        (r * (c * Real.exp (z / Real.sqrt 2))) z := (hE_deriv z).const_add 1
    have hinv : HasDerivAt (fun w ↦ (1 + c * Real.exp (w / Real.sqrt 2))⁻¹)
        (-r * (c * Real.exp (z / Real.sqrt 2)) /
          (1 + c * Real.exp (z / Real.sqrt 2)) ^ 2) z := by
      convert hden_d.inv hz using 1
      ring
    have hfn : huxleyLogisticProfile c = fun w : ℝ ↦ (1 + c * Real.exp (w / Real.sqrt 2))⁻¹ := by
      ext w; simp [huxleyLogisticProfile_def, one_div]
    rwa [hfn]
  have hd1_eq : deriv (huxleyLogisticProfile c) =ᶠ[𝓝 y]
      fun z ↦ -r * (c * Real.exp (z / Real.sqrt 2)) /
        (1 + c * Real.exp (z / Real.sqrt 2)) ^ 2 := by
    have hopen : IsOpen {z : ℝ | 1 + c * Real.exp (z / Real.sqrt 2) ≠ 0} :=
      isOpen_ne.preimage (hden_cont.continuous)
    filter_upwards [hopen.mem_nhds hy] with z hz using (hd1 z hz).deriv
  have hd2 : HasDerivAt
      (fun z ↦ -r * (c * Real.exp (z / Real.sqrt 2)) /
        (1 + c * Real.exp (z / Real.sqrt 2)) ^ 2)
      (r ^ 2 * (c * Real.exp (y / Real.sqrt 2)) *
        (c * Real.exp (y / Real.sqrt 2) - 1) /
          (1 + c * Real.exp (y / Real.sqrt 2)) ^ 3) y := by
    set E : ℝ → ℝ := fun z ↦ c * Real.exp (z / Real.sqrt 2)
    set D : ℝ → ℝ := fun z ↦ 1 + E z
    have hnum : HasDerivAt (fun z ↦ -r * E z) (-r * (r * E y)) y :=
      (hE_deriv y).const_mul (-r)
    have hden2 : HasDerivAt (fun z ↦ (D z) ^ 2) (2 * (D y) ^ 1 * (r * E y)) y :=
      ((hE_deriv y).const_add 1).pow 2
    convert hnum.div hden2 (pow_ne_zero 2 hy) using 1
    dsimp only [D, E]
    field_simp [hy]
    ring
  have hiter2 : iteratedDeriv 2 (huxleyLogisticProfile c) y =
      r ^ 2 * (c * Real.exp (y / Real.sqrt 2)) * (c * Real.exp (y / Real.sqrt 2) - 1) /
        (1 + c * Real.exp (y / Real.sqrt 2)) ^ 3 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_eq.deriv_eq, hd2.deriv]
  have hr2 : r ^ 2 = 1 / 2 := by
    dsimp only [r]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨hdiff, hcd, ?_⟩
  simp only [stdHuxleyReaction_apply, spatialJet_two_zero]
  rw [hiter2, (hd1 y hy).deriv]
  simp only [huxleyLogisticProfile_def, neg_mul, sub_neg_eq_add]
  set E₀ : ℝ := c * Real.exp (y / Real.sqrt 2)
  have hcalc : 1 * (r ^ 2 * E₀ * (E₀ - 1) / (1 + E₀) ^ 3) +
      r * (-(r * E₀) / (1 + E₀) ^ 2) +
      (-(1 / (1 + E₀)) ^ 3 + (1 / (1 + E₀)) ^ 2) =
      (1 - 2 * r ^ 2) * E₀ / (1 + E₀) ^ 3 := by
    field_simp [hy]; ring
  rw [hcalc, hr2]
  ring

/-- Exact multitime logistic solution of the normalized multitime Huxley PDE:
$u(\tau, x) = \frac{1}{1 + P(\omega_1, \dots, \omega_{m-1}) \exp(x/\sqrt{2} - \tau^m/2)}$. -/
def huxleyLogisticSol {m : ℕ} [NeZero m] (P : CoordinateSpace (m - 1) → ℝ)
    (τ : CoordinateSpace m) (x : ℝ) : ℝ :=
  1 / (1 + P (charCoords τ) * Real.exp (x / Real.sqrt 2 - lastTime τ / 2))

theorem huxleyLogisticSol_def {m : ℕ} [NeZero m] (P : CoordinateSpace (m - 1) → ℝ)
    (τ : CoordinateSpace m) (x : ℝ) :
    huxleyLogisticSol P τ x =
      1 / (1 + P (charCoords τ) * Real.exp (x / Real.sqrt 2 - lastTime τ / 2)) := (rfl)

private lemma sub_div_two_eq_add_neg_div_sqrt_two (x s : ℝ) :
    x / Real.sqrt 2 - s / 2 = (x + -(1 / Real.sqrt 2) * s) / Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : -(1 / Real.sqrt 2) * s / Real.sqrt 2 = -(s / 2) := by
    calc
      -(1 / Real.sqrt 2) * s / Real.sqrt 2 = -(s / (Real.sqrt 2 ^ 2)) := by ring
      _ = -(s / 2) := by rw [hsq]
  rw [add_div, h1, sub_eq_add_neg]

/-- Exactness theorem for: for any $m \ge 1$ and any function
$P(\omega_1, \dots, \omega_{m-1})$ differentiable on `V`, `huxleyLogisticSol P` is a classical
solution of the normalized multitime Huxley PDE on the non-singular domain
$\{(\tau, x) \mid \omega(\tau) \in V \wedge
1 + P(\omega(\tau)) \exp(x/\sqrt{2} - \tau^m/2) \neq 0\}$.
-/
theorem isCanonicalRDSolOn_huxleyLogisticSol {m : ℕ} [NeZero m]
    {V : Set (CoordinateSpace (m - 1))} {P : CoordinateSpace (m - 1) → ℝ}
    (hP : ∀ ω ∈ V, DifferentiableAt ℝ P ω) :
    IsCanonicalRDSolOn 2 1 stdHuxleyReaction
      {p | charCoords p.1 ∈ V ∧
        1 + P (charCoords p.1) * Real.exp (p.2 / Real.sqrt 2 - lastTime p.1 / 2) ≠ 0}
      (huxleyLogisticSol P) := by
  let W : Set (CoordinateSpace (m - 1) × ℝ) :=
    {q | q.1 ∈ V ∧ 1 + P q.1 * Real.exp (q.2 / Real.sqrt 2) ≠ 0}
  let ψ : CoordinateSpace (m - 1) → ℝ → ℝ := fun ω y ↦ huxleyLogisticProfile (P ω) y
  have hψ_diff : ∀ q ∈ W, DifferentiableAt ℝ (Function.uncurry ψ) q := by
    rintro ⟨ω, y⟩ ⟨hω, hne⟩
    have hexp_d : DifferentiableAt ℝ
        (fun r : CoordinateSpace (m - 1) × ℝ ↦ Real.exp (r.2 / Real.sqrt 2)) (ω, y) := by
      simp only [div_eq_mul_inv]
      exact Real.differentiable_exp.differentiableAt.comp (ω, y)
        (differentiableAt_snd.mul_const (Real.sqrt 2)⁻¹)
    have hnum : DifferentiableAt ℝ (fun _ : CoordinateSpace (m - 1) × ℝ ↦ (1 : ℝ)) (ω, y) :=
      differentiableAt_const (1 : ℝ)
    have hden : DifferentiableAt ℝ
        (fun r : CoordinateSpace (m - 1) × ℝ ↦ 1 + P r.1 * Real.exp (r.2 / Real.sqrt 2)) (ω, y) :=
      hnum.add (((hP ω hω).comp (ω, y) differentiableAt_fst).mul hexp_d)
    have hfn : Function.uncurry ψ =
        fun r : CoordinateSpace (m - 1) × ℝ ↦ (1 + P r.1 * Real.exp (r.2 / Real.sqrt 2))⁻¹ := by
      ext r; simp [ψ, huxleyLogisticProfile_def, one_div, Function.uncurry]
    rw [hfn]
    exact hden.inv hne
  have hψ_ode : ∀ ω : CoordinateSpace (m - 1),
      IsReductionODESolOn 2 1 (-(1 / Real.sqrt 2)) stdHuxleyReaction {y | (ω, y) ∈ W} (ψ ω) :=
    fun ω ↦ (isReductionODESolOn_huxleyLogisticProfile (P ω)).mono fun _ hy ↦ hy.2
  have hmain := isCanonicalRDSolOn_methodOfConstraints (m := m) hψ_diff hψ_ode
  have hdom : {p : CoordinateSpace m × ℝ |
        charCoords p.1 ∈ V ∧
          1 + P (charCoords p.1) * Real.exp (p.2 / Real.sqrt 2 - lastTime p.1 / 2) ≠ 0} =
      {p : CoordinateSpace m × ℝ |
        (charCoords p.1, p.2 + -(1 / Real.sqrt 2) * lastTime p.1) ∈ W} := by
    ext p
    simp only [W, mem_ofPred_eq, sub_div_two_eq_add_neg_div_sqrt_two]
  have hfun : (fun τ x ↦ ψ (charCoords τ) (x + -(1 / Real.sqrt 2) * lastTime τ)) =
      huxleyLogisticSol P := by
    ext τ x
    simp only [ψ, huxleyLogisticProfile_def, huxleyLogisticSol_def,
      sub_div_two_eq_add_neg_div_sqrt_two]
  rw [← hdom, hfun] at hmain
  exact hmain

/-- One-dimensional ($m = 1$) exact logistic solution:
$u(\tau, x) = \frac{1}{1 + C \exp(x/\sqrt{2} - \tau/2)}$. -/
def huxleyLogisticSol1D (C : ℝ) (τ : CoordinateSpace 1) (x : ℝ) : ℝ :=
  1 / (1 + C * Real.exp (x / Real.sqrt 2 - τ 0 / 2))

theorem huxleyLogisticSol1D_def (C : ℝ) (τ : CoordinateSpace 1) (x : ℝ) :
    huxleyLogisticSol1D C τ x = 1 / (1 + C * Real.exp (x / Real.sqrt 2 - τ 0 / 2)) := (rfl)

/-- Exactness theorem for: `huxleyLogisticSol1D C` solves the 1D Huxley equation
away from $1 + C \exp(x/\sqrt{2} - \tau/2) = 0$. -/
theorem isCanonicalRDSolOn_huxleyLogisticSol1D (C : ℝ) :
    IsCanonicalRDSolOn 2 1 stdHuxleyReaction
      {p : CoordinateSpace 1 × ℝ | 1 + C * Real.exp (p.2 / Real.sqrt 2 - p.1 0 / 2) ≠ 0}
      (huxleyLogisticSol1D C) := by
  have hmain := isCanonicalRDSolOn_huxleyLogisticSol (m := 1) (V := Set.univ)
    (P := fun _ ↦ C) (fun ω _ ↦ differentiableAt_const C)
  have hfun : huxleyLogisticSol (m := 1) (fun _ ↦ C) = huxleyLogisticSol1D C := by
    ext τ x
    simp only [huxleyLogisticSol_def, huxleyLogisticSol1D_def, lastTime_def]
    rfl
  have hdom : {p : CoordinateSpace 1 × ℝ |
        charCoords p.1 ∈ Set.univ ∧
          1 + C * Real.exp (p.2 / Real.sqrt 2 - lastTime p.1 / 2) ≠ 0} =
      {p : CoordinateSpace 1 × ℝ | 1 + C * Real.exp (p.2 / Real.sqrt 2 - p.1 0 / 2) ≠ 0} := by
    ext p; simp [lastTime_def]
  rwa [hfun, hdom] at hmain

/-- For $C > 0$, the 1D logistic traveling front takes values strictly in
$(0, 1)$ everywhere on spacetime (bounded and positive, `main.tex` lines 200–201 & 293). -/
theorem huxleyLogisticSol1D_mem_Ioo {C : ℝ} (hC : 0 < C) (τ : CoordinateSpace 1) (x : ℝ) :
    huxleyLogisticSol1D C τ x ∈ Ioo (0 : ℝ) 1 := by
  have hpos : 0 < C * Real.exp (x / Real.sqrt 2 - τ 0 / 2) :=
    mul_pos hC (Real.exp_pos _)
  have hden_gt : 1 < 1 + C * Real.exp (x / Real.sqrt 2 - τ 0 / 2) := by linarith
  have hden_pos : 0 < 1 + C * Real.exp (x / Real.sqrt 2 - τ 0 / 2) := by linarith
  rw [huxleyLogisticSol1D_def]
  exact ⟨div_pos zero_lt_one hden_pos, (div_lt_one hden_pos).mpr hden_gt⟩

/-- Global classical solution theorem for when $C > 0$: `huxleyLogisticSol1D C`
is a global classical solution of the 1D Huxley equation on all of `CoordinateSpace 1 × ℝ`. -/
theorem isCanonicalRDSol_huxleyLogisticSol1D_of_pos {C : ℝ} (hC : 0 < C) :
    IsCanonicalRDSol 2 1 stdHuxleyReaction (huxleyLogisticSol1D C) := by
  have hdom : {p : CoordinateSpace 1 × ℝ |
        1 + C * Real.exp (p.2 / Real.sqrt 2 - p.1 0 / 2) ≠ 0} = Set.univ := by
    ext p
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    have hpos : 0 < C * Real.exp (p.2 / Real.sqrt 2 - p.1 0 / 2) :=
      mul_pos hC (Real.exp_pos _)
    linarith
  simpa only [hdom, isCanonicalRDSolOn_univ_iff] using isCanonicalRDSolOn_huxleyLogisticSol1D C

private lemma neg_sqrt_two_div_four_add_quarter_eq (y s : ℝ) :
    (-Real.sqrt 2 / 4) * y + (1 / 4) * s = -((y / Real.sqrt 2 - s / 2) / 2) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  calc
    (-Real.sqrt 2 / 4) * y + (1 / 4) * s
        = -((y * Real.sqrt 2 - s) / 2) / 2 := by ring
    _ = -((y / Real.sqrt 2 - s / 2) / 2) := by
        field_simp [hne]
        calc
          -(Real.sqrt 2 * (y * Real.sqrt 2 - s)) = -(y * Real.sqrt 2 ^ 2 - Real.sqrt 2 * s) := by
            ring
          _ = -(y * 2 - Real.sqrt 2 * s) := by rw [hsq]

/-- Traveling-front representation (`\label{2-11}`, case $C = \exp(x_0/\sqrt{2}) > 0$):
$\frac{1}{1 + \exp((x + x_0)/\sqrt{2} - \tau/2)} =
\frac{1}{2}\bigl(1 + \tanh\bigl(\frac{-\sqrt{2}}{4}(x + x_0) + \frac{1}{4}\tau\bigr)\bigr)$. -/
theorem huxleyLogisticSol1D_eq_tanh (x₀ : ℝ) (τ : CoordinateSpace 1) (x : ℝ) :
    huxleyLogisticSol1D (Real.exp (x₀ / Real.sqrt 2)) τ x =
      (1 / 2) * (1 + Real.tanh ((-Real.sqrt 2 / 4) * (x + x₀) + (1 / 4) * τ 0)) := by
  set z : ℝ := (x + x₀) / Real.sqrt 2 - τ 0 / 2
  have hz_eq : x₀ / Real.sqrt 2 + (x / Real.sqrt 2 - τ 0 / 2) = z := by dsimp only [z]; ring
  have harg : (-Real.sqrt 2 / 4) * (x + x₀) + (1 / 4) * τ 0 = -(z / 2) :=
    neg_sqrt_two_div_four_add_quarter_eq (x + x₀) (τ 0)
  rw [huxleyLogisticSol1D_def, ← Real.exp_add, hz_eq, harg, Real.tanh_neg,
    Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp_half : Real.exp (z / 2) ≠ 0 := Real.exp_ne_zero _
  have hsum_pos : Real.exp (z / 2) + Real.exp (-(z / 2)) ≠ 0 := by positivity
  have h1z : 1 + Real.exp z ≠ 0 := by positivity
  have hexp_z : Real.exp z = Real.exp (z / 2) * Real.exp (z / 2) := by
    rw [← Real.exp_add, add_halves]
  have hexp_neg : Real.exp (-(z / 2)) = (Real.exp (z / 2))⁻¹ := Real.exp_neg (z / 2)
  rw [hexp_z, hexp_neg] at *
  field_simp [hexp_half, hsum_pos, h1z]
  ring

/-- Singular $\coth$ traveling-wave representation (`\label{2-11}`, case
$C = -\exp(x_0/\sqrt{2}) < 0$): away from $(x + x_0)/\sqrt{2} - \tau/2 = 0$,
$\frac{1}{1 - \exp((x + x_0)/\sqrt{2} - \tau/2)} =
\frac{1}{2}\bigl(1 + \coth\bigl(\frac{-\sqrt{2}}{4}(x + x_0) + \frac{1}{4}\tau\bigr)\bigr)$. -/
theorem huxleyLogisticSol1D_eq_coth (x₀ : ℝ) {τ : CoordinateSpace 1} {x : ℝ}
    (hz : (x + x₀) / Real.sqrt 2 - τ 0 / 2 ≠ 0) :
    huxleyLogisticSol1D (-Real.exp (x₀ / Real.sqrt 2)) τ x =
      (1 / 2) * (1 + (Real.tanh ((-Real.sqrt 2 / 4) * (x + x₀) + (1 / 4) * τ 0))⁻¹) := by
  set z : ℝ := (x + x₀) / Real.sqrt 2 - τ 0 / 2
  have hz_eq : x₀ / Real.sqrt 2 + (x / Real.sqrt 2 - τ 0 / 2) = z := by dsimp only [z]; ring
  have harg : (-Real.sqrt 2 / 4) * (x + x₀) + (1 / 4) * τ 0 = -(z / 2) :=
    neg_sqrt_two_div_four_add_quarter_eq (x + x₀) (τ 0)
  rw [huxleyLogisticSol1D_def, harg, neg_mul, ← Real.exp_add, hz_eq, Real.tanh_neg, inv_neg,
    Real.tanh_eq_sinh_div_cosh, inv_div, Real.sinh_eq, Real.cosh_eq]
  have h1z : 1 - Real.exp z ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hz (Real.exp_injective (h.symm.trans Real.exp_zero.symm)))
  set E : ℝ := Real.exp (z / 2)
  have hE_ne : E ≠ 0 := Real.exp_ne_zero _
  have hexp_z : Real.exp z = E ^ 2 := by
    dsimp only [E]; rw [sq, ← Real.exp_add, add_halves]
  have hexp_neg : Real.exp (-(z / 2)) = E⁻¹ := Real.exp_neg (z / 2)
  have hE2_ne : 1 - E ^ 2 ≠ 0 := by rwa [hexp_z] at h1z
  have hE2_ne' : 1 + -E ^ 2 ≠ 0 := by rwa [← sub_eq_add_neg]
  have hdiff_ne : E - E⁻¹ ≠ 0 := by
    intro h
    have hEinv : E = E⁻¹ := sub_eq_zero.mp h
    have hE2 : E ^ 2 = 1 := by
      calc
        E ^ 2 = E * E := sq E
        _ = E * E⁻¹ := congrArg (E * ·) hEinv
        _ = 1 := mul_inv_cancel₀ hE_ne
    exact hE2_ne (by rw [hE2, sub_self])
  rw [hexp_z, hexp_neg]
  field_simp [hE_ne, hdiff_ne, hE2_ne, hE2_ne']
  have hrew : E ^ 2 - 1 = -(1 + -E ^ 2) := by ring
  rw [hrew]
  field_simp [hE2_ne']
  ring

/-- Sharp traveling-front identity under the literal substitution $C = \exp(x_0)$:
$\frac{1}{1 + \exp(x_0)\exp(x/\sqrt{2} - \tau/2)} =
\frac{1}{2}\bigl(1 + \tanh\bigl(\frac{-\sqrt{2}}{4}(x + \sqrt{2}x_0) +
\frac{1}{4}\tau\bigr)\bigr)$. -/
theorem huxleyLogisticSol1D_exp_eq_tanh (x₀ : ℝ) (τ : CoordinateSpace 1) (x : ℝ) :
    huxleyLogisticSol1D (Real.exp x₀) τ x =
      (1 / 2) *
        (1 + Real.tanh ((-Real.sqrt 2 / 4) * (x + Real.sqrt 2 * x₀) + (1 / 4) * τ 0)) := by
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have harg : (Real.sqrt 2 * x₀) / Real.sqrt 2 = x₀ := mul_div_cancel_left₀ x₀ hne
  simpa only [harg] using huxleyLogisticSol1D_eq_tanh (Real.sqrt 2 * x₀) τ x

/-- Sharp singular $\coth$ traveling-wave identity under the literal
substitution $C = -\exp(x_0) < 0$: away from $(x + \sqrt{2}x_0)/\sqrt{2} - \tau/2 = 0$,
$\frac{1}{1 - \exp(x_0)\exp(x/\sqrt{2} - \tau/2)} =
\frac{1}{2}\bigl(1 + \coth\bigl(\frac{-\sqrt{2}}{4}(x + \sqrt{2}x_0) +
\frac{1}{4}\tau\bigr)\bigr)$. -/
theorem huxleyLogisticSol1D_neg_exp_eq_coth (x₀ : ℝ) {τ : CoordinateSpace 1} {x : ℝ}
    (hz : (x + Real.sqrt 2 * x₀) / Real.sqrt 2 - τ 0 / 2 ≠ 0) :
    huxleyLogisticSol1D (-Real.exp x₀) τ x =
      (1 / 2) *
        (1 + (Real.tanh ((-Real.sqrt 2 / 4) * (x + Real.sqrt 2 * x₀) + (1 / 4) * τ 0))⁻¹) := by
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have harg : (Real.sqrt 2 * x₀) / Real.sqrt 2 = x₀ := mul_div_cancel_left₀ x₀ hne
  simpa only [harg] using huxleyLogisticSol1D_eq_coth (Real.sqrt 2 * x₀) hz

/-- Counterexample refuting the literal unscaled constant choice $C = \exp(x_0)$ in
with spatial shift $x + x_0$ at $x_0 = 1$, $\tau = 0$, $x = 0$:
$\frac{1}{1 + e} \neq \frac{1}{2}\bigl(1 + \tanh(-\sqrt{2}/4)\bigr)$. -/
theorem huxleyLogisticSol1D_exp_counterexample :
    huxleyLogisticSol1D (Real.exp 1) 0 0 ≠
      (1 / 2) *
        (1 + Real.tanh ((-Real.sqrt 2 / 4) * (0 + 1) + (1 / 4) * (0 : CoordinateSpace 1) 0)) := by
  rw [← huxleyLogisticSol1D_eq_tanh 1 0 0]
  simp only [huxleyLogisticSol1D_def, PiLp.zero_apply, zero_div, zero_sub, neg_zero, Real.exp_zero,
    mul_one]
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hlt : 1 / Real.sqrt 2 < 1 := (div_lt_one (zero_lt_one.trans hsqrt_gt)).mpr hsqrt_gt
  have hexp_lt : Real.exp (1 / Real.sqrt 2) < Real.exp 1 := Real.exp_lt_exp.mpr hlt
  have hden1 : 1 + Real.exp 1 ≠ 0 := by positivity
  have hden2 : 1 + Real.exp (1 / Real.sqrt 2) ≠ 0 := by positivity
  intro h
  rw [div_eq_div_iff hden1 hden2] at h
  linarith

/-- Universal refutation of the literal unscaled $C = \exp(x_0)$ identity with
spatial shift $x + x_0$. -/
theorem not_forall_huxleyLogisticSol1D_exp_eq_tanh :
    ¬ ∀ (x₀ : ℝ) (τ : CoordinateSpace 1) (x : ℝ),
        huxleyLogisticSol1D (Real.exp x₀) τ x =
          (1 / 2) * (1 + Real.tanh ((-Real.sqrt 2 / 4) * (x + x₀) + (1 / 4) * τ 0)) :=
  fun h ↦ huxleyLogisticSol1D_exp_counterexample (h 1 0 0)

/-- Pullback of the multitime rational solution through scaling and logarithmic time coordinates
to the original variable-coefficient multitime PDE:
$\sum_{i=1}^m t^i \partial_{t^i} u = \mu \partial_x^2 u - a u^3 + b u^2$. -/
theorem isMultitimeHuxleySolOn_rational_pullback {m : ℕ} [NeZero m] {μ a b : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hb : b ≠ 0)
    {V : Set (CoordinateSpace (m - 1))} {P : CoordinateSpace (m - 1) → ℝ}
    (hP : ∀ ω ∈ V, DifferentiableAt ℝ P ω) :
    IsMultitimeRDSolOn 2 (fun i t' ↦ t' i) μ (huxleyReaction a b)
      {p | (∀ i : Fin m, 0 < p.1 i) ∧
        charCoords ((b ^ 2 / a) • logTimeMap m p.1) ∈ V ∧
        (|b| / Real.sqrt (μ * a)) * p.2 -
          Real.sqrt 2 * lastTime ((b ^ 2 / a) • logTimeMap m p.1) +
          P (charCoords ((b ^ 2 / a) • logTimeMap m p.1)) ≠ 0}
      (fun t x ↦ huxleyScaleSol μ a b (huxleyRationalSol P) (logTimeMap m t) x) := by
  have h1 := isCanonicalRDSolOn_huxleyRationalSol (m := m) hP
  have h2 := (isCanonicalRDSolOn_huxleyScaleSol_iff (m := m) hμ ha hb).mpr h1
  exact isMultitimeHuxleySolOn_logTimeMap_iff.mpr h2

/-- Pullback of the multitime logistic solution through scaling and logarithmic time coordinates
to the original variable-coefficient multitime PDE:
$\sum_{i=1}^m t^i \partial_{t^i} u = \mu \partial_x^2 u - a u^3 + b u^2$. -/
theorem isMultitimeHuxleySolOn_logistic_pullback {m : ℕ} [NeZero m] {μ a b : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hb : b ≠ 0)
    {V : Set (CoordinateSpace (m - 1))} {P : CoordinateSpace (m - 1) → ℝ}
    (hP : ∀ ω ∈ V, DifferentiableAt ℝ P ω) :
    IsMultitimeRDSolOn 2 (fun i t' ↦ t' i) μ (huxleyReaction a b)
      {p | (∀ i : Fin m, 0 < p.1 i) ∧
        charCoords ((b ^ 2 / a) • logTimeMap m p.1) ∈ V ∧
        1 + P (charCoords ((b ^ 2 / a) • logTimeMap m p.1)) *
          Real.exp (((|b| / Real.sqrt (μ * a)) * p.2) / Real.sqrt 2 -
            lastTime ((b ^ 2 / a) • logTimeMap m p.1) / 2) ≠ 0}
      (fun t x ↦ huxleyScaleSol μ a b (huxleyLogisticSol P) (logTimeMap m t) x) := by
  have h1 := isCanonicalRDSolOn_huxleyLogisticSol (m := m) hP
  have h2 := (isCanonicalRDSolOn_huxleyScaleSol_iff (m := m) hμ ha hb).mpr h1
  exact isMultitimeHuxleySolOn_logTimeMap_iff.mpr h2

/-- Spatial reflection invariance (`\label{sec-2}`, `main.tex` lines 268–272): if $u(\tau, x)$
solves the normalized multitime Huxley PDE, then so does $u(\tau, -x)$. -/
theorem IsCanonicalRDSolOn.huxleyReflectX {m : ℕ} {Ω : Set (CoordinateSpace m × ℝ)}
    {u : CoordinateSpace m → ℝ → ℝ} (hu : IsCanonicalRDSolOn 2 1 stdHuxleyReaction Ω u) :
    IsCanonicalRDSolOn 2 1 stdHuxleyReaction {p | (p.1, -p.2) ∈ Ω} (fun τ x ↦ u τ (-x)) := by
  have h := hu.huxleySymmetry 0 (ε := -1) (by norm_num) 0
  have hfn : huxleySymmetryTransform (0 : CoordinateSpace m) (-1) 0 u = fun τ x ↦ u τ (-x) := by
    ext τ x
    simp [huxleySymmetryTransform_def]
  have hdom : {p : CoordinateSpace m × ℝ | (p.1 + 0, -1 * p.2 + 0) ∈ Ω} =
      {p : CoordinateSpace m × ℝ | (p.1, -p.2) ∈ Ω} := by
    ext p
    simp
  rwa [hfn, hdom] at h

/-- Unconditional non-degenerate witness for the 1D Huxley reduced-ODE profiles
`huxleyRationalProfile 1` and `huxleyLogisticProfile 1`, demonstrating that both profiles solve
their respective reduced ODEs and are spatially non-constant. -/
theorem nonempty_reductionODESol_huxley_witness :
    (IsReductionODESolOn 2 1 (-Real.sqrt 2) stdHuxleyReaction {y | y + 1 ≠ 0}
        (huxleyRationalProfile 1) ∧
      huxleyRationalProfile 1 0 ≠ huxleyRationalProfile 1 1) ∧
    (IsReductionODESolOn 2 1 (-(1 / Real.sqrt 2)) stdHuxleyReaction Set.univ
        (huxleyLogisticProfile 1) ∧
      huxleyLogisticProfile 1 0 ≠ huxleyLogisticProfile 1 1) := by
  refine ⟨⟨isReductionODESolOn_huxleyRationalProfile 1, ?_⟩, ?_, ?_⟩
  · simp only [huxleyRationalProfile_def, zero_add, div_one, one_add_one_eq_two]
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    linarith
  · have hdom : {y : ℝ | 1 + 1 * Real.exp (y / Real.sqrt 2) ≠ 0} = Set.univ := by
      ext y
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      positivity
    simpa only [hdom] using isReductionODESolOn_huxleyLogisticProfile 1
  · simp only [huxleyLogisticProfile_def, zero_div, Real.exp_zero, one_mul]
    have hpos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)
    have hexp_lt : (1 : ℝ) < Real.exp (1 / Real.sqrt 2) := Real.one_lt_exp_iff.mpr hpos
    have hden1 : (1 : ℝ) + 1 ≠ 0 := by norm_num
    have hden2 : 1 + Real.exp (1 / Real.sqrt 2) ≠ 0 := by positivity
    intro h
    rw [div_eq_div_iff hden1 hden2] at h
    linarith

/-- Unconditional non-degenerate joint-hypothesis witness for the variable-coefficient multitime
Huxley PDE with $m = 2$, $\mu = 1$, $a = 1$, $b = 1$ on the positive time
orthant, instantiated via the logistic pullback with
$P(\omega_1) = \omega_1^2 + 1 > 0$. -/
theorem nonempty_multitimeHuxleySol_witness :
    ∃ u : CoordinateSpace 2 → ℝ → ℝ,
      IsMultitimeRDSolOn 2 (fun i t' ↦ t' i) 1 (huxleyReaction 1 1)
        {p : CoordinateSpace 2 × ℝ | 0 < p.1 0 ∧ 0 < p.1 1} u ∧
      u (WithLp.toLp 2 ![1, 1]) 0 ≠ u (WithLp.toLp 2 ![1, 1]) 1 := by
  let P : CoordinateSpace 1 → ℝ := fun ω ↦ (ω 0) ^ 2 + 1
  have hP : ∀ ω ∈ (Set.univ : Set (CoordinateSpace 1)), DifferentiableAt ℝ P ω := by
    intro ω _
    let proj0 : CoordinateSpace 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
    exact (proj0.differentiableAt.pow 2).add_const 1
  have hsol := isMultitimeHuxleySolOn_logistic_pullback (m := 2) (μ := 1) (a := 1) (b := 1)
    zero_lt_one zero_lt_one one_ne_zero hP
  refine ⟨fun t x ↦ huxleyScaleSol 1 1 1 (huxleyLogisticSol P) (logTimeMap 2 t) x,
    hsol.mono ?_, ?_⟩
  · rintro ⟨t, x⟩ ⟨ht0, ht1⟩
    refine ⟨fun i ↦ ?_, mem_univ _, ?_⟩
    · fin_cases i
      · exact ht0
      · exact ht1
    · have hP_pos : 0 < P (charCoords ((1 ^ 2 / 1) • logTimeMap 2 t)) := by
        dsimp only [P]
        positivity
      positivity
  · set t₀ : CoordinateSpace 2 := WithLp.toLp 2 ![1, 1]
    have hlog : logTimeMap 2 t₀ = 0 := by
      ext i
      fin_cases i <;> simp [t₀, logTimeMap_apply]
    have hlast : lastTime (0 : CoordinateSpace 2) = 0 := by
      simp [lastTime_def]
    have hchar : charCoords (0 : CoordinateSpace 2) = 0 := by
      ext i
      simp [charCoords_apply, lastTime_def]
    simp only [hlog, huxleyScaleSol_def, huxleyLogisticSol_def, one_div, inv_one, one_pow,
      smul_zero, hchar, P, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, abs_one, mul_one, Real.sqrt_one, one_mul, hlast, zero_div, sub_zero,
      Real.exp_zero]
    have hpos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
    have hexp_lt : (1 : ℝ) < Real.exp (Real.sqrt 2)⁻¹ := Real.one_lt_exp_iff.mpr hpos
    intro h
    have heq := inv_inj.mp h
    linarith

end HuxleyExactSolutions

end Papers.arxiv_2302_12608
