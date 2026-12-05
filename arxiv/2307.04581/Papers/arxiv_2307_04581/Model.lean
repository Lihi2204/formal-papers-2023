module

public import PaperLib.NumericalAnalysis.Approximation.ModifiedBernstein.Basic

/-!
# Modified Galerkin Formulation for Coupled Reaction-Diffusion Systems

Formalizes the modified Bernstein trial approximations, PDE residual functionals, and weak
integration-by-parts reductions for the one-dimensional coupled nonlinear reaction-diffusion
system studied by Hazrat Ali, Nilormy Gupta Trisha, and Md. Shafiqul Islam in
*Galerkin-Bernstein Approximations of the System of Time Dependent Nonlinear Parabolic PDEs*
(`arXiv:2307.04581`).

## Main declarations

- `Papers.arxiv_2307_04581.trialApprox`, `Papers.arxiv_2307_04581.trialApprox_def`,
  `Papers.arxiv_2307_04581.trialApprox_left`, `Papers.arxiv_2307_04581.trialApprox_right`:
  modified Bernstein trial expansions satisfying constant Dirichlet boundary conditions at $a$ and
  $b$.
- `Papers.arxiv_2307_04581.hasDerivAt_x_trialApprox`,
  `Papers.arxiv_2307_04581.deriv_x_trialApprox`,
  `Papers.arxiv_2307_04581.hasDerivAt_xx_trialApprox`,
  `Papers.arxiv_2307_04581.deriv_xx_trialApprox`,
  `Papers.arxiv_2307_04581.hasDerivAt_t_trialApprox`,
  `Papers.arxiv_2307_04581.deriv_t_trialApprox`,
  `Papers.arxiv_2307_04581.continuousOn_x_trialApprox`,
  `Papers.arxiv_2307_04581.continuousOn_deriv_x_trialApprox`,
  `Papers.arxiv_2307_04581.continuousOn_deriv_xx_trialApprox`,
  `Papers.arxiv_2307_04581.continuousOn_deriv_t_trialApprox`: spatial and temporal derivatives
  and continuity properties of `trialApprox`.
- `Papers.arxiv_2307_04581.residualOne`, `Papers.arxiv_2307_04581.residualOne_def`,
  `Papers.arxiv_2307_04581.residualTwo`, `Papers.arxiv_2307_04581.residualTwo_def`: pointwise
  PDE residual functionals for the coupled reaction-diffusion system.
- `Papers.arxiv_2307_04581.integral_residualOne_mul_eq_weakForm`,
  `Papers.arxiv_2307_04581.integral_residualOne_mul_modifiedBernstein_eq`,
  `Papers.arxiv_2307_04581.integral_residualTwo_mul_eq_weakForm`,
  `Papers.arxiv_2307_04581.integral_residualTwo_mul_modifiedBernstein_eq`,
  `Papers.arxiv_2307_04581.integral_residualOne_trialApprox_eq`,
  `Papers.arxiv_2307_04581.integral_residualTwo_trialApprox_eq`: integration-by-parts weak
  residual identities, specialization to modified Bernstein test functions with vanishing boundary
  terms, and expanded Galerkin semi-discrete forms for `trialApprox`.

## Source correspondence

From `main.tex` (Section 2, lines 77-164 and 200-215):
- `eq:3.1`, `eq:3.2`, `eq:3.3`: coupled reaction-diffusion PDE system and boundary/initial value
  setting on an interval $[a, b]$.
- `eq:3.4`: `Papers.arxiv_2307_04581.trialApprox`, boundary values `trialApprox_left` and
  `trialApprox_right`, and spatial/temporal derivatives.
- `eq:3.5`: `Papers.arxiv_2307_04581.residualOne` and `Papers.arxiv_2307_04581.residualTwo`.
- `12`, `eq:31.5`, `eq:31.6`, `eq:3.12`: weighted residual integration by parts and expanded
  Galerkin weak forms `integral_residualOne_mul_eq_weakForm`,
  `integral_residualOne_mul_modifiedBernstein_eq`, `integral_residualTwo_mul_eq_weakForm`,
  `integral_residualTwo_mul_modifiedBernstein_eq`, `integral_residualOne_trialApprox_eq`, and
  `integral_residualTwo_trialApprox_eq`.

## Formalization Notes

Minor typographical slips in `main.tex` (Section 2) are normalized
without altering mathematical content:
- Line 78 introduces the spatial domain as $[-L, L]$, while lines 125-128 define the modified
  Bernstein basis on a general interval $[L, U]$; we formalize all declarations over general
  endpoints $[a, b]$.
- Line 154 (`eq:31.6`) omits the minus sign in the lower limit `\int_{_L}^{L}`, and line 205
  writes the first sum in the `eq:3.12` expansion starting at $j = 1$ instead of $j = 0$ (unlike
  the remaining sums in lines 206-212).
- Lines 154-174 and 207-217 retain the boundary brackets and partial derivatives of the constant
  boundary values $\theta_0$ and $\gamma_0$, all of which vanish identically because
  $\partial_t \theta_0 = \partial_x \theta_0 = 0$, $\partial_t \gamma_0 = \partial_x \gamma_0 = 0$,
  and $B_i(a) = B_i(b) = 0$.
-/

@[expose] public section

namespace Papers.arxiv_2307_04581

open PaperLib.NumericalAnalysis

section TrialApprox

/-- Modified Bernstein trial approximation
$\widetilde{M}(x, t) = \theta_0 + \sum_{j=0}^{m} c_j(t) B_{j, m}(x)$ on $[a, b]$ with boundary
value $\theta_0$. -/
noncomputable def trialApprox (θ₀ a b : ℝ) (m : ℕ) (c : Fin (m + 1) → ℝ → ℝ) (x t : ℝ) : ℝ :=
  θ₀ + ∑ j : Fin (m + 1), c j t * modifiedBernstein a b m j x

/-- Definitional unfolding of `Papers.arxiv_2307_04581.trialApprox`. -/
lemma trialApprox_def (θ₀ a b : ℝ) (m : ℕ) (c : Fin (m + 1) → ℝ → ℝ) (x t : ℝ) :
    trialApprox θ₀ a b m c x t =
      θ₀ + ∑ j : Fin (m + 1), c j t * modifiedBernstein a b m j x :=
  rfl

/-- Left-endpoint boundary value `trialApprox θ₀ a b m c a t = θ₀`. -/
@[simp, grind =]
theorem trialApprox_left (θ₀ a b : ℝ) (m : ℕ) (c : Fin (m + 1) → ℝ → ℝ) (t : ℝ) :
    trialApprox θ₀ a b m c a t = θ₀ := by
  simp [trialApprox_def]

/-- Right-endpoint boundary value `trialApprox θ₀ a b m c b t = θ₀`. -/
@[simp, grind =]
theorem trialApprox_right (θ₀ a b : ℝ) (m : ℕ) (c : Fin (m + 1) → ℝ → ℝ) (t : ℝ) :
    trialApprox θ₀ a b m c b t = θ₀ := by
  simp [trialApprox_def]

private lemma hasDerivAt_modifiedBernstein_deriv (a b : ℝ) (m j : ℕ) (x : ℝ) :
    HasDerivAt (modifiedBernstein a b m j) (deriv (modifiedBernstein a b m j) x) x := by
  rw [deriv_modifiedBernstein_eq_eval_derivative]
  exact hasDerivAt_modifiedBernstein a b m j x

private lemma hasDerivAt_deriv_modifiedBernstein_deriv (a b : ℝ) (m j : ℕ) (x : ℝ) :
    HasDerivAt (deriv (modifiedBernstein a b m j))
      (deriv (deriv (modifiedBernstein a b m j)) x) x := by
  have hd := hasDerivAt_deriv_modifiedBernstein a b m j x
  rwa [hd.deriv]

private lemma continuous_deriv_deriv_modifiedBernstein (a b : ℝ) (m j : ℕ) :
    Continuous (deriv (deriv (modifiedBernstein a b m j))) := by
  have heq : deriv (deriv (modifiedBernstein a b m j)) =
      fun x ↦ (modifiedBernsteinPoly a b m j).derivative.derivative.eval x := by
    ext x
    exact (hasDerivAt_deriv_modifiedBernstein a b m j x).deriv
  rw [heq]
  exact (modifiedBernsteinPoly a b m j).derivative.derivative.continuous

/-- Spatial first-derivative `HasDerivAt` formula for `trialApprox`. -/
theorem hasDerivAt_x_trialApprox (θ₀ a b : ℝ) (m : ℕ) (c : Fin (m + 1) → ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (fun y ↦ trialApprox θ₀ a b m c y t)
      (∑ j : Fin (m + 1), c j t * deriv (modifiedBernstein a b m j) x) x := by
  have hsum : HasDerivAt (fun y ↦ ∑ j : Fin (m + 1), c j t * modifiedBernstein a b m j y)
      (∑ j : Fin (m + 1), c j t * deriv (modifiedBernstein a b m j) x) x :=
    HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_modifiedBernstein_deriv a b m j x).const_mul (c j t)
  simpa [trialApprox_def] using hsum.const_add θ₀

/-- Exact spatial first derivative of `trialApprox`. -/
theorem deriv_x_trialApprox (θ₀ a b : ℝ) (m : ℕ) (c : Fin (m + 1) → ℝ → ℝ) (x t : ℝ) :
    deriv (fun y ↦ trialApprox θ₀ a b m c y t) x =
      ∑ j : Fin (m + 1), c j t * deriv (modifiedBernstein a b m j) x :=
  (hasDerivAt_x_trialApprox θ₀ a b m c x t).deriv

/-- Spatial second-derivative `HasDerivAt` formula for `trialApprox`. -/
theorem hasDerivAt_xx_trialApprox (θ₀ a b : ℝ) (m : ℕ) (c : Fin (m + 1) → ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (deriv (fun y ↦ trialApprox θ₀ a b m c y t))
      (∑ j : Fin (m + 1), c j t * deriv (deriv (modifiedBernstein a b m j)) x) x := by
  have hfn : deriv (fun y ↦ trialApprox θ₀ a b m c y t) =
      fun y ↦ ∑ j : Fin (m + 1), c j t * deriv (modifiedBernstein a b m j) y := by
    ext y
    exact deriv_x_trialApprox θ₀ a b m c y t
  rw [hfn]
  exact HasDerivAt.fun_sum fun j _ ↦
    (hasDerivAt_deriv_modifiedBernstein_deriv a b m j x).const_mul (c j t)

/-- Exact spatial second derivative of `trialApprox`. -/
theorem deriv_xx_trialApprox (θ₀ a b : ℝ) (m : ℕ) (c : Fin (m + 1) → ℝ → ℝ) (x t : ℝ) :
    deriv (deriv (fun y ↦ trialApprox θ₀ a b m c y t)) x =
      ∑ j : Fin (m + 1), c j t * deriv (deriv (modifiedBernstein a b m j)) x :=
  (hasDerivAt_xx_trialApprox θ₀ a b m c x t).deriv

/-- Temporal derivative `HasDerivAt` formula for `trialApprox` when the coefficient functions have
derivatives `c' j` at `t` (using that the boundary constant `θ₀` has zero time derivative). -/
theorem hasDerivAt_t_trialApprox {θ₀ a b : ℝ} {m : ℕ} {c : Fin (m + 1) → ℝ → ℝ}
    {c' : Fin (m + 1) → ℝ} {x t : ℝ} (hc : ∀ j, HasDerivAt (c j) (c' j) t) :
    HasDerivAt (fun s ↦ trialApprox θ₀ a b m c x s)
      (∑ j : Fin (m + 1), c' j * modifiedBernstein a b m j x) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ j : Fin (m + 1), c j s * modifiedBernstein a b m j x)
      (∑ j : Fin (m + 1), c' j * modifiedBernstein a b m j x) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hc j).mul_const (modifiedBernstein a b m j x)
  simpa [trialApprox_def] using hsum.const_add θ₀

/-- Exact temporal derivative of `trialApprox` when all coefficients `c j` are differentiable at
`t`. -/
theorem deriv_t_trialApprox {θ₀ a b : ℝ} {m : ℕ} {c : Fin (m + 1) → ℝ → ℝ} {x t : ℝ}
    (hc : ∀ j, DifferentiableAt ℝ (c j) t) :
    deriv (fun s ↦ trialApprox θ₀ a b m c x s) t =
      ∑ j : Fin (m + 1), deriv (c j) t * modifiedBernstein a b m j x :=
  (hasDerivAt_t_trialApprox fun j ↦ (hc j).hasDerivAt).deriv

/-- Spatial continuity of `trialApprox` on any set `s`. -/
theorem continuousOn_x_trialApprox (θ₀ a b : ℝ) (m : ℕ) (c : Fin (m + 1) → ℝ → ℝ) (t : ℝ)
    (s : Set ℝ) : ContinuousOn (fun x ↦ trialApprox θ₀ a b m c x t) s := by
  simp_rw [trialApprox_def]
  refine continuousOn_const.add (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_)
  exact continuousOn_const.mul (continuousOn_modifiedBernstein a b m j s)

/-- Spatial continuity of the first spatial derivative of `trialApprox` on any set `s`. -/
theorem continuousOn_deriv_x_trialApprox (θ₀ a b : ℝ) (m : ℕ) (c : Fin (m + 1) → ℝ → ℝ)
    (t : ℝ) (s : Set ℝ) :
    ContinuousOn (fun x ↦ deriv (fun y ↦ trialApprox θ₀ a b m c y t) x) s := by
  simp_rw [deriv_x_trialApprox]
  refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
  exact continuousOn_const.mul (continuousOn_deriv_modifiedBernstein a b m j s)

/-- Spatial continuity of the second spatial derivative of `trialApprox` on any set `s`. -/
theorem continuousOn_deriv_xx_trialApprox (θ₀ a b : ℝ) (m : ℕ) (c : Fin (m + 1) → ℝ → ℝ)
    (t : ℝ) (s : Set ℝ) :
    ContinuousOn (fun x ↦ deriv (deriv (fun y ↦ trialApprox θ₀ a b m c y t)) x) s := by
  simp_rw [deriv_xx_trialApprox]
  refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
  exact continuousOn_const.mul (continuous_deriv_deriv_modifiedBernstein a b m j).continuousOn

/-- Spatial continuity of the temporal derivative of `trialApprox` on any set `s` when all
coefficients `c j` are differentiable at `t`. -/
theorem continuousOn_deriv_t_trialApprox {θ₀ a b : ℝ} {m : ℕ} {c : Fin (m + 1) → ℝ → ℝ} {t : ℝ}
    (hc : ∀ j, DifferentiableAt ℝ (c j) t) (s : Set ℝ) :
    ContinuousOn (fun x ↦ deriv (fun s' ↦ trialApprox θ₀ a b m c x s') t) s := by
  have heq : (fun x ↦ deriv (fun s' ↦ trialApprox θ₀ a b m c x s') t) =
      fun x ↦ ∑ j : Fin (m + 1), deriv (c j) t * modifiedBernstein a b m j x := by
    ext x
    exact deriv_t_trialApprox hc
  rw [heq]
  refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
  exact continuousOn_const.mul (continuousOn_modifiedBernstein a b m j s)

end TrialApprox

section Residuals

/-- First PDE residual
$R_1(x, t) = \partial_t M - \varepsilon_1 \partial_{xx} M + f(M, N) - p(1 - M)$. -/
noncomputable def residualOne (ε₁ p : ℝ) (f : ℝ → ℝ → ℝ) (M N : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ M x s) t - ε₁ * deriv (deriv (fun y ↦ M y t)) x + f (M x t) (N x t) -
    p * (1 - M x t)

/-- Definitional unfolding of `Papers.arxiv_2307_04581.residualOne`. -/
lemma residualOne_def (ε₁ p : ℝ) (f : ℝ → ℝ → ℝ) (M N : ℝ → ℝ → ℝ) (x t : ℝ) :
    residualOne ε₁ p f M N x t =
      deriv (fun s ↦ M x s) t - ε₁ * deriv (deriv (fun y ↦ M y t)) x + f (M x t) (N x t) -
        p * (1 - M x t) :=
  rfl

/-- Second PDE residual
$R_2(x, t) = \partial_t N - \varepsilon_2 \partial_{xx} N - f(M, N) + (p + q)N$. -/
noncomputable def residualTwo (ε₂ p q : ℝ) (f : ℝ → ℝ → ℝ) (M N : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ N x s) t - ε₂ * deriv (deriv (fun y ↦ N y t)) x - f (M x t) (N x t) +
    (p + q) * N x t

/-- Definitional unfolding of `Papers.arxiv_2307_04581.residualTwo`. -/
lemma residualTwo_def (ε₂ p q : ℝ) (f : ℝ → ℝ → ℝ) (M N : ℝ → ℝ → ℝ) (x t : ℝ) :
    residualTwo ε₂ p q f M N x t =
      deriv (fun s ↦ N x s) t - ε₂ * deriv (deriv (fun y ↦ N y t)) x - f (M x t) (N x t) +
        (p + q) * N x t :=
  rfl

end Residuals

section WeakForm

private lemma integral_mul_deriv_deriv_eq {a b ε : ℝ} {u v v' : ℝ → ℝ} (hab : a ≤ b)
    (hdu : ∀ x ∈ Set.Icc a b, HasDerivAt (deriv u) (deriv (deriv u) x) x)
    (hddu : ContinuousOn (fun x ↦ deriv (deriv u) x) (Set.Icc a b))
    (hv : ∀ x ∈ Set.Icc a b, HasDerivAt v (v' x) x)
    (hv' : ContinuousOn v' (Set.Icc a b)) :
    ∫ x in a..b, ε * deriv (deriv u) x * v x =
      ε * (deriv u b * v b - deriv u a * v a) - ∫ x in a..b, ε * deriv u x * v' x := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx ↦ hdu x (huIcc ▸ hx))
    (fun x hx ↦ hv x (huIcc ▸ hx))
    (hddu.intervalIntegrable_of_Icc hab)
    (hv'.intervalIntegrable_of_Icc hab)
  have h1 : ∫ x in a..b, deriv (deriv u) x * v x =
      deriv u b * v b - deriv u a * v a - ∫ x in a..b, deriv u x * v' x := by
    linarith [hibp]
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul, h1]
  ring

private lemma integral_const_mul_sum_mul {m : ℕ} (a b k : ℝ) (w : Fin (m + 1) → ℝ)
    {φ : Fin (m + 1) → ℝ → ℝ} {ψ : ℝ → ℝ}
    (hφ : ∀ j, Continuous (φ j)) (hψ : Continuous ψ) :
    ∫ x in a..b, k * (∑ j : Fin (m + 1), w j * φ j x) * ψ x =
      ∑ j : Fin (m + 1), w j * ∫ x in a..b, k * φ j x * ψ x := by
  have hcongr : (fun x ↦ k * (∑ j : Fin (m + 1), w j * φ j x) * ψ x) =
      fun x ↦ ∑ j : Fin (m + 1), w j * (k * φ j x * ψ x) := by
    ext x
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hcongr, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact intervalIntegral.integral_const_mul (w j) _
  · intro j _
    exact (continuous_const.mul ((continuous_const.mul (hφ j)).mul hψ)).intervalIntegrable a b

/-- Weak integration-by-parts identity for `residualOne` tested against a $C^1$ function `v` on
$[a, b]$. -/
theorem integral_residualOne_mul_eq_weakForm {a b ε₁ p : ℝ} {f : ℝ → ℝ → ℝ}
    {M N : ℝ → ℝ → ℝ} {v v' : ℝ → ℝ} {t : ℝ} (hab : a ≤ b)
    (hMx : ∀ x ∈ Set.Icc a b, HasDerivAt (fun y ↦ M y t) (deriv (fun y ↦ M y t) x) x)
    (hMxx : ∀ x ∈ Set.Icc a b,
      HasDerivAt (deriv (fun y ↦ M y t)) (deriv (deriv (fun y ↦ M y t)) x) x)
    (hMt : ContinuousOn (fun x ↦ deriv (fun s ↦ M x s) t) (Set.Icc a b))
    (hMxx_cont : ContinuousOn (fun x ↦ deriv (deriv (fun y ↦ M y t)) x) (Set.Icc a b))
    (hf : ContinuousOn (fun x ↦ f (M x t) (N x t)) (Set.Icc a b))
    (hv : ∀ x ∈ Set.Icc a b, HasDerivAt v (v' x) x)
    (hv' : ContinuousOn v' (Set.Icc a b)) :
    ∫ x in a..b, residualOne ε₁ p f M N x t * v x =
      (∫ x in a..b, deriv (fun s ↦ M x s) t * v x) +
      (∫ x in a..b, ε₁ * deriv (fun y ↦ M y t) x * v' x) +
      (∫ x in a..b, f (M x t) (N x t) * v x) -
      (∫ x in a..b, p * (1 - M x t) * v x) -
      ε₁ * (deriv (fun y ↦ M y t) b * v b - deriv (fun y ↦ M y t) a * v a) := by
  have hv_cont : ContinuousOn v (Set.Icc a b) :=
    fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt
  have hM_cont : ContinuousOn (fun x ↦ M x t) (Set.Icc a b) :=
    fun x hx ↦ (hMx x hx).continuousAt.continuousWithinAt
  have h1 : IntervalIntegrable (fun x ↦ deriv (fun s ↦ M x s) t * v x) MeasureTheory.volume a b :=
    (hMt.mul hv_cont).intervalIntegrable_of_Icc hab
  have h2 : IntervalIntegrable
      (fun x ↦ ε₁ * deriv (deriv (fun y ↦ M y t)) x * v x) MeasureTheory.volume a b :=
    ((continuousOn_const.mul hMxx_cont).mul hv_cont).intervalIntegrable_of_Icc hab
  have h3 : IntervalIntegrable (fun x ↦ f (M x t) (N x t) * v x) MeasureTheory.volume a b :=
    (hf.mul hv_cont).intervalIntegrable_of_Icc hab
  have h4 : IntervalIntegrable (fun x ↦ p * (1 - M x t) * v x) MeasureTheory.volume a b :=
    ((continuousOn_const.mul (continuousOn_const.sub hM_cont)).mul
      hv_cont).intervalIntegrable_of_Icc hab
  have hexp : (fun x ↦ residualOne ε₁ p f M N x t * v x) = fun x ↦
      deriv (fun s ↦ M x s) t * v x - ε₁ * deriv (deriv (fun y ↦ M y t)) x * v x +
        f (M x t) (N x t) * v x - p * (1 - M x t) * v x := by
    ext x
    rw [residualOne_def]
    ring
  rw [hexp, intervalIntegral.integral_sub ((h1.sub h2).add h3) h4,
    intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    integral_mul_deriv_deriv_eq hab hMxx hMxx_cont hv hv']
  ring

/-- Weak integration-by-parts identity for `residualOne` tested against the modified Bernstein
basis function `modifiedBernstein a b m i`, where the boundary term vanishes. -/
theorem integral_residualOne_mul_modifiedBernstein_eq {a b ε₁ p : ℝ} {f : ℝ → ℝ → ℝ}
    {M N : ℝ → ℝ → ℝ} (m i : ℕ) {t : ℝ} (hab : a ≤ b)
    (hMx : ∀ x ∈ Set.Icc a b, HasDerivAt (fun y ↦ M y t) (deriv (fun y ↦ M y t) x) x)
    (hMxx : ∀ x ∈ Set.Icc a b,
      HasDerivAt (deriv (fun y ↦ M y t)) (deriv (deriv (fun y ↦ M y t)) x) x)
    (hMt : ContinuousOn (fun x ↦ deriv (fun s ↦ M x s) t) (Set.Icc a b))
    (hMxx_cont : ContinuousOn (fun x ↦ deriv (deriv (fun y ↦ M y t)) x) (Set.Icc a b))
    (hf : ContinuousOn (fun x ↦ f (M x t) (N x t)) (Set.Icc a b)) :
    ∫ x in a..b, residualOne ε₁ p f M N x t * modifiedBernstein a b m i x =
      (∫ x in a..b, deriv (fun s ↦ M x s) t * modifiedBernstein a b m i x) +
      (∫ x in a..b, ε₁ * deriv (fun y ↦ M y t) x * deriv (modifiedBernstein a b m i) x) +
      (∫ x in a..b, f (M x t) (N x t) * modifiedBernstein a b m i x) -
      (∫ x in a..b, p * (1 - M x t) * modifiedBernstein a b m i x) := by
  rw [integral_residualOne_mul_eq_weakForm hab hMx hMxx hMt hMxx_cont hf
    (fun x _ ↦ hasDerivAt_modifiedBernstein_deriv a b m i x)
    (continuousOn_deriv_modifiedBernstein a b m i (Set.Icc a b))]
  simp

/-- Weak integration-by-parts identity for `residualTwo` tested against a $C^1$ function `v` on
$[a, b]$. -/
theorem integral_residualTwo_mul_eq_weakForm {a b ε₂ p q : ℝ} {f : ℝ → ℝ → ℝ}
    {M N : ℝ → ℝ → ℝ} {v v' : ℝ → ℝ} {t : ℝ} (hab : a ≤ b)
    (hNx : ∀ x ∈ Set.Icc a b, HasDerivAt (fun y ↦ N y t) (deriv (fun y ↦ N y t) x) x)
    (hNxx : ∀ x ∈ Set.Icc a b,
      HasDerivAt (deriv (fun y ↦ N y t)) (deriv (deriv (fun y ↦ N y t)) x) x)
    (hNt : ContinuousOn (fun x ↦ deriv (fun s ↦ N x s) t) (Set.Icc a b))
    (hNxx_cont : ContinuousOn (fun x ↦ deriv (deriv (fun y ↦ N y t)) x) (Set.Icc a b))
    (hf : ContinuousOn (fun x ↦ f (M x t) (N x t)) (Set.Icc a b))
    (hv : ∀ x ∈ Set.Icc a b, HasDerivAt v (v' x) x)
    (hv' : ContinuousOn v' (Set.Icc a b)) :
    ∫ x in a..b, residualTwo ε₂ p q f M N x t * v x =
      (∫ x in a..b, deriv (fun s ↦ N x s) t * v x) +
      (∫ x in a..b, ε₂ * deriv (fun y ↦ N y t) x * v' x) -
      (∫ x in a..b, f (M x t) (N x t) * v x) +
      (∫ x in a..b, (p + q) * N x t * v x) -
      ε₂ * (deriv (fun y ↦ N y t) b * v b - deriv (fun y ↦ N y t) a * v a) := by
  have hv_cont : ContinuousOn v (Set.Icc a b) :=
    fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt
  have hN_cont : ContinuousOn (fun x ↦ N x t) (Set.Icc a b) :=
    fun x hx ↦ (hNx x hx).continuousAt.continuousWithinAt
  have h1 : IntervalIntegrable (fun x ↦ deriv (fun s ↦ N x s) t * v x) MeasureTheory.volume a b :=
    (hNt.mul hv_cont).intervalIntegrable_of_Icc hab
  have h2 : IntervalIntegrable
      (fun x ↦ ε₂ * deriv (deriv (fun y ↦ N y t)) x * v x) MeasureTheory.volume a b :=
    ((continuousOn_const.mul hNxx_cont).mul hv_cont).intervalIntegrable_of_Icc hab
  have h3 : IntervalIntegrable (fun x ↦ f (M x t) (N x t) * v x) MeasureTheory.volume a b :=
    (hf.mul hv_cont).intervalIntegrable_of_Icc hab
  have h4 : IntervalIntegrable (fun x ↦ (p + q) * N x t * v x) MeasureTheory.volume a b :=
    ((continuousOn_const.mul hN_cont).mul hv_cont).intervalIntegrable_of_Icc hab
  have hexp : (fun x ↦ residualTwo ε₂ p q f M N x t * v x) = fun x ↦
      deriv (fun s ↦ N x s) t * v x - ε₂ * deriv (deriv (fun y ↦ N y t)) x * v x -
        f (M x t) (N x t) * v x + (p + q) * N x t * v x := by
    ext x
    rw [residualTwo_def]
    ring
  rw [hexp, intervalIntegral.integral_add ((h1.sub h2).sub h3) h4,
    intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    integral_mul_deriv_deriv_eq hab hNxx hNxx_cont hv hv']
  ring

/-- Weak integration-by-parts identity for `residualTwo` tested against the modified Bernstein
basis function `modifiedBernstein a b m i`, where the boundary term vanishes. -/
theorem integral_residualTwo_mul_modifiedBernstein_eq {a b ε₂ p q : ℝ} {f : ℝ → ℝ → ℝ}
    {M N : ℝ → ℝ → ℝ} (m i : ℕ) {t : ℝ} (hab : a ≤ b)
    (hNx : ∀ x ∈ Set.Icc a b, HasDerivAt (fun y ↦ N y t) (deriv (fun y ↦ N y t) x) x)
    (hNxx : ∀ x ∈ Set.Icc a b,
      HasDerivAt (deriv (fun y ↦ N y t)) (deriv (deriv (fun y ↦ N y t)) x) x)
    (hNt : ContinuousOn (fun x ↦ deriv (fun s ↦ N x s) t) (Set.Icc a b))
    (hNxx_cont : ContinuousOn (fun x ↦ deriv (deriv (fun y ↦ N y t)) x) (Set.Icc a b))
    (hf : ContinuousOn (fun x ↦ f (M x t) (N x t)) (Set.Icc a b)) :
    ∫ x in a..b, residualTwo ε₂ p q f M N x t * modifiedBernstein a b m i x =
      (∫ x in a..b, deriv (fun s ↦ N x s) t * modifiedBernstein a b m i x) +
      (∫ x in a..b, ε₂ * deriv (fun y ↦ N y t) x * deriv (modifiedBernstein a b m i) x) -
      (∫ x in a..b, f (M x t) (N x t) * modifiedBernstein a b m i x) +
      (∫ x in a..b, (p + q) * N x t * modifiedBernstein a b m i x) := by
  rw [integral_residualTwo_mul_eq_weakForm hab hNx hNxx hNt hNxx_cont hf
    (fun x _ ↦ hasDerivAt_modifiedBernstein_deriv a b m i x)
    (continuousOn_deriv_modifiedBernstein a b m i (Set.Icc a b))]
  simp

/-- Expanded Galerkin weak form of `residualOne` for the modified Bernstein trial functions
`trialApprox θ₀ a b m c` and `trialApprox γ₀ a b m d`. -/
theorem integral_residualOne_trialApprox_eq {θ₀ γ₀ a b ε₁ p : ℝ} {f : ℝ → ℝ → ℝ} {m : ℕ}
    (i : ℕ) {c d : Fin (m + 1) → ℝ → ℝ} {t : ℝ} (hab : a ≤ b)
    (hc : ∀ j, DifferentiableAt ℝ (c j) t)
    (hf : ContinuousOn (fun x ↦
      f (trialApprox θ₀ a b m c x t) (trialApprox γ₀ a b m d x t)) (Set.Icc a b)) :
    ∫ x in a..b,
        residualOne ε₁ p f (trialApprox θ₀ a b m c) (trialApprox γ₀ a b m d) x t *
          modifiedBernstein a b m i x =
      (∑ j : Fin (m + 1),
        deriv (c j) t *
          ∫ x in a..b, modifiedBernstein a b m j x * modifiedBernstein a b m i x) +
      (∑ j : Fin (m + 1),
        c j t *
          ∫ x in a..b,
            ε₁ * deriv (modifiedBernstein a b m j) x * deriv (modifiedBernstein a b m i) x) +
      (∫ x in a..b,
        f (trialApprox θ₀ a b m c x t) (trialApprox γ₀ a b m d x t) *
          modifiedBernstein a b m i x) -
      (∫ x in a..b, p * modifiedBernstein a b m i x) +
      (∫ x in a..b, p * θ₀ * modifiedBernstein a b m i x) +
      (∑ j : Fin (m + 1),
        c j t *
          ∫ x in a..b, p * modifiedBernstein a b m j x * modifiedBernstein a b m i x) := by
  rw [integral_residualOne_mul_modifiedBernstein_eq m i hab
    (fun x _ ↦ (hasDerivAt_x_trialApprox θ₀ a b m c x t).congr_deriv
      (deriv_x_trialApprox θ₀ a b m c x t).symm)
    (fun x _ ↦ (hasDerivAt_xx_trialApprox θ₀ a b m c x t).congr_deriv
      (deriv_xx_trialApprox θ₀ a b m c x t).symm)
    (continuousOn_deriv_t_trialApprox hc (Set.Icc a b))
    (continuousOn_deriv_xx_trialApprox θ₀ a b m c t (Set.Icc a b))
    hf]
  have ht_int :
      ∫ x in a..b, deriv (fun s ↦ trialApprox θ₀ a b m c x s) t * modifiedBernstein a b m i x =
        ∑ j : Fin (m + 1),
          deriv (c j) t *
            ∫ x in a..b, modifiedBernstein a b m j x * modifiedBernstein a b m i x := by
    have hcongr :
        (fun x ↦ deriv (fun s ↦ trialApprox θ₀ a b m c x s) t * modifiedBernstein a b m i x) =
          fun x ↦ 1 * (∑ j : Fin (m + 1), deriv (c j) t * modifiedBernstein a b m j x) *
            modifiedBernstein a b m i x := by
      ext x
      rw [deriv_t_trialApprox hc, one_mul]
    rw [hcongr, integral_const_mul_sum_mul a b 1 (fun j ↦ deriv (c j) t)
      (fun j ↦ continuous_modifiedBernstein a b m j) (continuous_modifiedBernstein a b m i)]
    simp only [one_mul]
  have hx_int :
      ∫ x in a..b,
          ε₁ * deriv (fun y ↦ trialApprox θ₀ a b m c y t) x * deriv (modifiedBernstein a b m i) x =
        ∑ j : Fin (m + 1),
          c j t *
            ∫ x in a..b,
              ε₁ * deriv (modifiedBernstein a b m j) x * deriv (modifiedBernstein a b m i) x := by
    simp_rw [deriv_x_trialApprox]
    exact integral_const_mul_sum_mul a b ε₁ (fun j ↦ c j t)
      (fun j ↦ continuous_deriv_modifiedBernstein a b m j)
      (continuous_deriv_modifiedBernstein a b m i)
  have hr_int :
      ∫ x in a..b, p * (1 - trialApprox θ₀ a b m c x t) * modifiedBernstein a b m i x =
        (∫ x in a..b, p * modifiedBernstein a b m i x) -
        (∫ x in a..b, p * θ₀ * modifiedBernstein a b m i x) -
        ∑ j : Fin (m + 1),
          c j t * ∫ x in a..b, p * modifiedBernstein a b m j x * modifiedBernstein a b m i x := by
    have hcongr :
        (fun x ↦ p * (1 - trialApprox θ₀ a b m c x t) * modifiedBernstein a b m i x) =
          fun x ↦ p * modifiedBernstein a b m i x - p * θ₀ * modifiedBernstein a b m i x -
            p * (∑ j : Fin (m + 1), c j t * modifiedBernstein a b m j x) *
              modifiedBernstein a b m i x := by
      ext x
      rw [trialApprox_def]
      ring
    have hBi : Continuous (modifiedBernstein a b m i) := continuous_modifiedBernstein a b m i
    have hI1 : IntervalIntegrable (fun x ↦ p * modifiedBernstein a b m i x)
        MeasureTheory.volume a b :=
      (continuous_const.mul hBi).intervalIntegrable a b
    have hI2 : IntervalIntegrable (fun x ↦ p * θ₀ * modifiedBernstein a b m i x)
        MeasureTheory.volume a b :=
      (continuous_const.mul hBi).intervalIntegrable a b
    have hsum_c : Continuous (fun x ↦ ∑ j : Fin (m + 1), c j t * modifiedBernstein a b m j x) :=
      continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (continuous_modifiedBernstein a b m j)
    have hI3 : IntervalIntegrable
        (fun x ↦ p * (∑ j : Fin (m + 1), c j t * modifiedBernstein a b m j x) *
          modifiedBernstein a b m i x)
        MeasureTheory.volume a b :=
      ((continuous_const.mul hsum_c).mul hBi).intervalIntegrable a b
    rw [hcongr, intervalIntegral.integral_sub (hI1.sub hI2) hI3,
      intervalIntegral.integral_sub hI1 hI2,
      integral_const_mul_sum_mul a b p (fun j ↦ c j t)
        (fun j ↦ continuous_modifiedBernstein a b m j) hBi]
  rw [ht_int, hx_int, hr_int]
  ring

/-- Expanded Galerkin weak form of `residualTwo` for the modified Bernstein trial functions
`trialApprox θ₀ a b m c` and `trialApprox γ₀ a b m d`. -/
theorem integral_residualTwo_trialApprox_eq {θ₀ γ₀ a b ε₂ p q : ℝ} {f : ℝ → ℝ → ℝ} {m : ℕ}
    (i : ℕ) {c d : Fin (m + 1) → ℝ → ℝ} {t : ℝ} (hab : a ≤ b)
    (hd : ∀ j, DifferentiableAt ℝ (d j) t)
    (hf : ContinuousOn (fun x ↦
      f (trialApprox θ₀ a b m c x t) (trialApprox γ₀ a b m d x t)) (Set.Icc a b)) :
    ∫ x in a..b,
        residualTwo ε₂ p q f (trialApprox θ₀ a b m c) (trialApprox γ₀ a b m d) x t *
          modifiedBernstein a b m i x =
      (∑ j : Fin (m + 1),
        deriv (d j) t *
          ∫ x in a..b, modifiedBernstein a b m j x * modifiedBernstein a b m i x) +
      (∑ j : Fin (m + 1),
        d j t *
          ∫ x in a..b,
            ε₂ * deriv (modifiedBernstein a b m j) x * deriv (modifiedBernstein a b m i) x) -
      (∫ x in a..b,
        f (trialApprox θ₀ a b m c x t) (trialApprox γ₀ a b m d x t) *
          modifiedBernstein a b m i x) +
      (∫ x in a..b, (p + q) * γ₀ * modifiedBernstein a b m i x) +
      (∑ j : Fin (m + 1),
        d j t *
          ∫ x in a..b, (p + q) * modifiedBernstein a b m j x * modifiedBernstein a b m i x) := by
  rw [integral_residualTwo_mul_modifiedBernstein_eq m i hab
    (fun x _ ↦ (hasDerivAt_x_trialApprox γ₀ a b m d x t).congr_deriv
      (deriv_x_trialApprox γ₀ a b m d x t).symm)
    (fun x _ ↦ (hasDerivAt_xx_trialApprox γ₀ a b m d x t).congr_deriv
      (deriv_xx_trialApprox γ₀ a b m d x t).symm)
    (continuousOn_deriv_t_trialApprox hd (Set.Icc a b))
    (continuousOn_deriv_xx_trialApprox γ₀ a b m d t (Set.Icc a b))
    hf]
  have ht_int :
      ∫ x in a..b, deriv (fun s ↦ trialApprox γ₀ a b m d x s) t * modifiedBernstein a b m i x =
        ∑ j : Fin (m + 1),
          deriv (d j) t *
            ∫ x in a..b, modifiedBernstein a b m j x * modifiedBernstein a b m i x := by
    have hcongr :
        (fun x ↦ deriv (fun s ↦ trialApprox γ₀ a b m d x s) t * modifiedBernstein a b m i x) =
          fun x ↦ 1 * (∑ j : Fin (m + 1), deriv (d j) t * modifiedBernstein a b m j x) *
            modifiedBernstein a b m i x := by
      ext x
      rw [deriv_t_trialApprox hd, one_mul]
    rw [hcongr, integral_const_mul_sum_mul a b 1 (fun j ↦ deriv (d j) t)
      (fun j ↦ continuous_modifiedBernstein a b m j) (continuous_modifiedBernstein a b m i)]
    simp only [one_mul]
  have hx_int :
      ∫ x in a..b,
          ε₂ * deriv (fun y ↦ trialApprox γ₀ a b m d y t) x * deriv (modifiedBernstein a b m i) x =
        ∑ j : Fin (m + 1),
          d j t *
            ∫ x in a..b,
              ε₂ * deriv (modifiedBernstein a b m j) x * deriv (modifiedBernstein a b m i) x := by
    simp_rw [deriv_x_trialApprox]
    exact integral_const_mul_sum_mul a b ε₂ (fun j ↦ d j t)
      (fun j ↦ continuous_deriv_modifiedBernstein a b m j)
      (continuous_deriv_modifiedBernstein a b m i)
  have hr_int :
      ∫ x in a..b, (p + q) * trialApprox γ₀ a b m d x t * modifiedBernstein a b m i x =
        (∫ x in a..b, (p + q) * γ₀ * modifiedBernstein a b m i x) +
        ∑ j : Fin (m + 1),
          d j t *
            ∫ x in a..b, (p + q) * modifiedBernstein a b m j x * modifiedBernstein a b m i x := by
    have hcongr :
        (fun x ↦ (p + q) * trialApprox γ₀ a b m d x t * modifiedBernstein a b m i x) =
          fun x ↦ (p + q) * γ₀ * modifiedBernstein a b m i x +
            (p + q) * (∑ j : Fin (m + 1), d j t * modifiedBernstein a b m j x) *
              modifiedBernstein a b m i x := by
      ext x
      rw [trialApprox_def]
      ring
    have hBi : Continuous (modifiedBernstein a b m i) := continuous_modifiedBernstein a b m i
    have hI1 : IntervalIntegrable (fun x ↦ (p + q) * γ₀ * modifiedBernstein a b m i x)
        MeasureTheory.volume a b :=
      (continuous_const.mul hBi).intervalIntegrable a b
    have hsum_d : Continuous (fun x ↦ ∑ j : Fin (m + 1), d j t * modifiedBernstein a b m j x) :=
      continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (continuous_modifiedBernstein a b m j)
    have hI2 : IntervalIntegrable
        (fun x ↦ (p + q) * (∑ j : Fin (m + 1), d j t * modifiedBernstein a b m j x) *
          modifiedBernstein a b m i x)
        MeasureTheory.volume a b :=
      ((continuous_const.mul hsum_d).mul hBi).intervalIntegrable a b
    rw [hcongr, intervalIntegral.integral_add hI1 hI2,
      integral_const_mul_sum_mul a b (p + q) (fun j ↦ d j t)
        (fun j ↦ continuous_modifiedBernstein a b m j) hBi]
  rw [ht_int, hx_int, hr_int]
  ring

end WeakForm

end Papers.arxiv_2307_04581
