module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Leonardo Cianfanelli,
   Giacomo Como, Fabio Fagnani, "On the dynamic behavior of the network SIR epidemic model",
   arXiv:2309.14583v2, https://arxiv.org/abs/2309.14583v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14583.ScalarModel
public import Papers.arxiv_2309_14583.SingleNodeDynamics

/-!
# Sufficient Conditions and Two-Node Example for Multimodal Infection Curves

This module formalizes Section 4.2 (`\label{sec:sufficient}`) and Section 2's two-subpopulation
multimodal benchmark (`\label{example:mutimodal}`) of Martina Alutto, Leonardo Cianfanelli,
Giacomo Como, and Fabio Fagnani, *On the dynamic behavior of the network SIR epidemic model*
(`arXiv:2309.14583v2`, `TCNS-Revision6.tex`).

For equal-susceptibility rank-one matrices $A = \beta \mathbf{1} b^T$ ($\beta > 0$,
$\mathbf{1}^T b = 1$), the weighted aggregates $(\bar{x}, \bar{y})$ satisfy the scalar SIR system
$(\dot{\bar{x}}, \dot{\bar{y}}) = (-\beta \bar{x} \bar{y}, (\beta \bar{x} - \gamma) \bar{y})$ and
$x_i(t) / x_i(0) = \bar{x}(t) / \bar{x}(0)$. Using $g_i(\varepsilon)$ and its minimal root
$\bar{\varepsilon}_i \in (0, 1)$, we prove three-phase bimodality of $y_i(t)$, parameter
non-emptiness under $b_i < \min\{\gamma / \beta, 1 - \gamma / \beta\}$ with a heterogeneous
three-node witness, an upper bound on stationary peaks, and the homogeneous two-node benchmark
including its simulation parameter $\varepsilon = 3 / 20$ (`0.15`).

## Main declarations

* `Papers.arxiv_2309_14583.sirEffectiveSusceptible_const_left`,
  `Papers.arxiv_2309_14583.isGlobalForwardODESol_scalarSIRField_sirWeighted`,
  `Papers.arxiv_2309_14583.susceptible_eq_init_mul_exp_neg_integral_sirWeightedInfected`,
  `Papers.arxiv_2309_14583.susceptible_mul_sirWeightedSusceptible_init_eq`,
  `Papers.arxiv_2309_14583.susceptible_div_init_eq_sirWeightedSusceptible_div_init`: autonomous
  scalar SIR reduction for $A = \beta \mathbf{1} b^T$ and exact susceptible ratio laws.
* `Papers.arxiv_2309_14583.sirSpecialAuxFn`, `Papers.arxiv_2309_14583.sirSpecialThreshold`,
  `Papers.arxiv_2309_14583.sirSpecialAuxFn_zero`,
  `Papers.arxiv_2309_14583.sirSpecialAuxFn_zero_pos`,
  `Papers.arxiv_2309_14583.sirSpecialAuxFn_one`,
  `Papers.arxiv_2309_14583.sirSpecialAuxFn_denom_pos`,
  `Papers.arxiv_2309_14583.sirSpecialAuxFn_log_arg_pos`,
  `Papers.arxiv_2309_14583.continuousOn_sirSpecialAuxFn`,
  `Papers.arxiv_2309_14583.sirSpecialZeroSet_properties`,
  `Papers.arxiv_2309_14583.sirSpecialThreshold_pos`,
  `Papers.arxiv_2309_14583.sirSpecialThreshold_lt_one`,
  `Papers.arxiv_2309_14583.sirSpecialAuxFn_sirSpecialThreshold`,
  `Papers.arxiv_2309_14583.sirSpecialAuxFn_pos_of_mem_Ico`: auxiliary excess-growth function
  $g_i(\varepsilon)$, minimal root $\bar{\varepsilon}_i \in (0, 1)$, and positivity on
  $[0, \bar{\varepsilon}_i)$.
* `Papers.arxiv_2309_14583.sirSpecial_infected_bimodal_of_auxFn_pos`,
  `Papers.arxiv_2309_14583.sirSpecial_infected_bimodal`: sufficient
  conditions for three-phase bimodality of $y_i(t)$ under $A = \beta \mathbf{1} b^T$.
* `Papers.arxiv_2309_14583.prop_special_nonempty_of_weight_lt`,
  `Papers.arxiv_2309_14583.exists_concrete_fin3_bimodal_witness`,
  `Papers.arxiv_2309_14583.infected_stationary_peak_le`,
  `Papers.arxiv_2309_14583.sirSpecial_infected_bimodal_peak_le`,
  `Papers.arxiv_2309_14583.exists_counterexample_remark_peak_bound_omitted_beta`: parameter-space
  inhabitation under $b_i < \min\{\gamma / \beta, 1 - \gamma / \beta\}$, concrete heterogeneous
  `Fin 3` bimodal witness, exact stationary peak upper bounds, and a `Fin 3` counterexample
  refuting the $\beta$-omitted formula.
* `Papers.arxiv_2309_14583.example_multimodal_cond_three_twentieths`,
  `Papers.arxiv_2309_14583.exists_eps_example_multimodal`,
  `Papers.arxiv_2309_14583.example_multimodal_deriv_zero_neg`,
  `Papers.arxiv_2309_14583.isGlobalForwardODESol_scalarSIRField_example_sum`,
  `Papers.arxiv_2309_14583.example_multimodal_bimodal`,
  `Papers.arxiv_2309_14583.example_multimodal_three_twentieths_bimodal`: complete
  formalization of the homogeneous `Fin 2` multimodal example and its $\varepsilon = 3 / 20$
  instance.

## Source correspondence

Corresponds to `arXiv:2309.14583v2` (`TCNS-Revision6.tex`, Section 2 `\label{example:mutimodal}`
and Section 4.2 `\label{sec:sufficient}`):
* `\label{a_spec}`, `\label{SIR-single-special}`, `\label{SIR-specialcase}`:
  `Papers.arxiv_2309_14583.sirEffectiveSusceptible_const_left`,
  `Papers.arxiv_2309_14583.hasDerivWithinAt_const_vecMulVec_susceptible`,
  `Papers.arxiv_2309_14583.hasDerivWithinAt_const_vecMulVec_infected`,
  `Papers.arxiv_2309_14583.isGlobalForwardODESol_scalarSIRField_sirWeighted`,
  `Papers.arxiv_2309_14583.susceptible_eq_init_mul_exp_neg_integral_sirWeightedInfected`,
  `Papers.arxiv_2309_14583.susceptible_mul_sirWeightedSusceptible_init_eq`,
  `Papers.arxiv_2309_14583.susceptible_div_init_eq_sirWeightedSusceptible_div_init`.
* `\label{g(eps)}`, `\label{oveps2}`: `Papers.arxiv_2309_14583.sirSpecialAuxFn`,
  `Papers.arxiv_2309_14583.sirSpecialThreshold`,
  `Papers.arxiv_2309_14583.sirSpecialAuxFn_zero`,
  `Papers.arxiv_2309_14583.sirSpecialAuxFn_zero_pos`,
  `Papers.arxiv_2309_14583.sirSpecialAuxFn_one`,
  `Papers.arxiv_2309_14583.sirSpecialAuxFn_denom_pos`,
  `Papers.arxiv_2309_14583.sirSpecialAuxFn_log_arg_pos`,
  `Papers.arxiv_2309_14583.continuousOn_sirSpecialAuxFn`,
  `Papers.arxiv_2309_14583.sirSpecialZeroSet_properties`,
  `Papers.arxiv_2309_14583.sirSpecialThreshold_pos`,
  `Papers.arxiv_2309_14583.sirSpecialThreshold_lt_one`,
  `Papers.arxiv_2309_14583.sirSpecialAuxFn_sirSpecialThreshold`,
  `Papers.arxiv_2309_14583.sirSpecialAuxFn_pos_of_mem_Ico`.
* `\label{prop:special}`, `\label{no_recovered}`, `\label{1st_assump}`, `\label{2nd_assump}`,
  `\label{3nd_assump}`: `Papers.arxiv_2309_14583.sirSpecial_infected_bimodal_of_auxFn_pos`,
  `Papers.arxiv_2309_14583.sirSpecial_infected_bimodal`.
* `\label{eq:b1}` and the concluding stationary-peak remark of `\label{sec:sufficient}`:
  `Papers.arxiv_2309_14583.prop_special_nonempty_of_weight_lt`,
  `Papers.arxiv_2309_14583.exists_concrete_fin3_bimodal_witness`,
  `Papers.arxiv_2309_14583.infected_stationary_peak_le`,
  `Papers.arxiv_2309_14583.sirSpecial_infected_bimodal_peak_le`,
  `Papers.arxiv_2309_14583.exists_counterexample_remark_peak_bound_omitted_beta`.
* `\label{example:mutimodal}`, `\label{eq:conditions}`, `\label{oveps}`, `\label{doty1<0}`,
  `\label{SIR-aggregate}`: `Papers.arxiv_2309_14583.example_multimodal_cond_three_twentieths`,
  `Papers.arxiv_2309_14583.exists_eps_example_multimodal`,
  `Papers.arxiv_2309_14583.example_multimodal_deriv_zero_neg`,
  `Papers.arxiv_2309_14583.isGlobalForwardODESol_scalarSIRField_example_sum`,
  `Papers.arxiv_2309_14583.example_multimodal_bimodal`,
  `Papers.arxiv_2309_14583.example_multimodal_three_twentieths_bimodal`.

## Formalization notes

* Stationary-peak remark at the end of `\label{sec:sufficient}` (`arXiv:2309.14583v2`, Section 4.2):
  the displayed bound prints $y_i(\hat{t}_i) \le x_i(0)(\beta / \gamma - 1 + \log(\gamma /
  \bar{x}(0)))$, omitting the factor $\beta$ in the denominator inside the logarithm when
  substituting $\bar{x}(\hat{t}) = \gamma / \beta$. For small $\beta$ and $\gamma$ with fixed ratio
  $\beta / \gamma > 1$, the printed right-hand side becomes strictly negative while
  $y_i(\hat{t}_i) > 0$ (`exists_counterexample_remark_peak_bound_omitted_beta`).
  The exact $\beta$-general upper bound $y_i(\hat{t}_i) \le x_i(0)(\beta / \gamma - 1 +
  \log(\gamma / (\beta
  \bar{x}(0))))$ is proved in `Papers.arxiv_2309_14583.infected_stationary_peak_le` and
  `Papers.arxiv_2309_14583.sirSpecial_infected_bimodal_peak_le`.
-/

@[expose] public section

open Filter Matrix ODE Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2309_14583

/-! ### 1. Equal-Susceptibility Rank-One Reduction and Susceptible Ratio Law -/

section EqualSusceptibilityBridge

/-- When all subpopulations share constant susceptibility `β`, the effective susceptible aggregate
equals `β * sirWeightedSusceptible b x`. -/
@[simp]
theorem sirEffectiveSusceptible_const_left {n : ℕ} (β : ℝ) (b x : Fin n → ℝ) :
    sirEffectiveSusceptible (fun _ ↦ β) b x = β * sirWeightedSusceptible b x := by
  rw [sirEffectiveSusceptible_def, sirWeightedSusceptible_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- When `∑ j, b j = 1` and `x + y = 1`, the weighted susceptible and infected aggregates sum to
`1`. -/
theorem sirWeightedSusceptible_add_sirWeightedInfected_of_add_eq_one {n : ℕ}
    {b x y : Fin n → ℝ} (hbsum : ∑ j, b j = 1) (hno_rec : x + y = 1) :
    sirWeightedSusceptible b x + sirWeightedInfected b y = 1 := by
  rw [sirWeightedSusceptible_def, sirWeightedInfected_def, ← Finset.sum_add_distrib]
  have hterm : ∀ j, b j * x j + b j * y j = b j := fun j ↦ by
    have hj : x j + y j = 1 := by simpa using congrFun hno_rec j
    linear_combination b j * hj
  simp_rw [hterm]; exact hbsum

/-- Coordinate derivative of `(z s).1 i` within `Set.Ici 0` for interaction matrix
`Matrix.vecMulVec (fun _ ↦ β) b`. -/
theorem hasDerivWithinAt_const_vecMulVec_susceptible {n : ℕ} {b : Fin n → ℝ} {β γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} {t : ℝ}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec (fun _ ↦ β) b) γ) univ z₀ z)
    (ht : t ∈ Ici 0) (i : Fin n) :
    HasDerivWithinAt (fun s ↦ (z s).1 i)
      (-β * (z t).1 i * sirWeightedInfected b (z t).2) (Ici 0) t :=
  hasDerivWithinAt_vecMulVec_susceptible hz ht i

/-- Coordinate derivative of `(z s).2 i` within `Set.Ici 0` for interaction matrix
`Matrix.vecMulVec (fun _ ↦ β) b`. -/
theorem hasDerivWithinAt_const_vecMulVec_infected {n : ℕ} {b : Fin n → ℝ} {β γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} {t : ℝ}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec (fun _ ↦ β) b) γ) univ z₀ z)
    (ht : t ∈ Ici 0) (i : Fin n) :
    HasDerivWithinAt (fun s ↦ (z s).2 i)
      (β * (z t).1 i * sirWeightedInfected b (z t).2 - γ * (z t).2 i) (Ici 0) t :=
  hasDerivWithinAt_vecMulVec_infected hz ht i

/-- Along any global forward trajectory of `networkSIRField (Matrix.vecMulVec (fun _ ↦ β) b) γ`,
the weighted aggregate pair `(sirWeightedSusceptible b (z t).1, sirWeightedInfected b (z t).2)`
is a global forward solution of `scalarSIRField β γ`. -/
theorem isGlobalForwardODESol_scalarSIRField_sirWeighted {n : ℕ} {b : Fin n → ℝ} {β γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec (fun _ ↦ β) b) γ) univ z₀ z) :
    IsGlobalForwardODESol (scalarSIRField β γ) univ
      (sirWeightedSusceptible b (z 0).1, sirWeightedInfected b (z 0).2)
      (fun t ↦ (sirWeightedSusceptible b (z t).1, sirWeightedInfected b (z t).2)) :=
  isGlobalForwardODESol_scalarSIRField_of_coords
    (x := fun t ↦ sirWeightedSusceptible b (z t).1)
    (y := fun t ↦ sirWeightedInfected b (z t).2)
    (fun _ ht ↦ (hasDerivWithinAt_sirWeightedSusceptible hz ht).congr_deriv
      (by rw [sirEffectiveSusceptible_const_left]; ring))
    (fun _ ht ↦ (hasDerivWithinAt_sirWeightedInfected hz ht).congr_deriv
      (by rw [sirEffectiveSusceptible_const_left]; ring))

/-- Exponential integrating-factor representation
$x_i(t) = x_i(0) \exp(-\beta \int_0^t \bar{y}(s)\, ds)$ for $t \ge 0$ when $A = \beta \mathbf{1}
b^T$. -/
theorem susceptible_eq_init_mul_exp_neg_integral_sirWeightedInfected {n : ℕ} {b : Fin n → ℝ}
    {β γ : ℝ} {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} {t : ℝ}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec (fun _ ↦ β) b) γ) univ z₀ z)
    (ht : 0 ≤ t) (i : Fin n) :
    (z t).1 i = (z 0).1 i * Real.exp (-β * ∫ s in 0..t, sirWeightedInfected b (z s).2) := by
  rw [susceptible_eq_mul_exp hz ht i]; congr 2
  have hfun : (fun s ↦ -(∑ j, Matrix.vecMulVec (fun _ ↦ β) b i j * (z s).2 j)) =
      fun s ↦ -β * sirWeightedInfected b (z s).2 := by
    ext s; rw [sirWeightedInfected_def]
    simp only [Matrix.vecMulVec_apply, Finset.mul_sum, neg_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun, intervalIntegral.integral_const_mul]

/-- Division-free susceptible ratio law $x_i(t) \bar{x}(0) = x_i(0) \bar{x}(t)$ for all $t \ge 0$
along any global forward solution with $A = \beta \mathbf{1} b^T$. -/
theorem susceptible_mul_sirWeightedSusceptible_init_eq {n : ℕ} {b : Fin n → ℝ} {β γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} {t : ℝ}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec (fun _ ↦ β) b) γ) univ z₀ z)
    (ht : 0 ≤ t) (i : Fin n) :
    (z t).1 i * sirWeightedSusceptible b (z 0).1 =
      (z 0).1 i * sirWeightedSusceptible b (z t).1 := by
  let E : ℝ := Real.exp (-β * ∫ s in 0..t, sirWeightedInfected b (z s).2)
  have hxi : ∀ j, (z t).1 j = (z 0).1 j * E :=
    susceptible_eq_init_mul_exp_neg_integral_sirWeightedInfected hz ht
  have hxbar : sirWeightedSusceptible b (z t).1 = sirWeightedSusceptible b (z 0).1 * E := by
    rw [sirWeightedSusceptible_def, sirWeightedSusceptible_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hxi j]; ring
  rw [hxi i, hxbar]; ring

/-- Susceptible ratio identity $x_i(t) / x_i(0) = \bar{x}(t) / \bar{x}(0)$ for $t \ge 0$ when
$x_i(0) > 0$ and $\bar{x}(0) > 0$. -/
theorem susceptible_div_init_eq_sirWeightedSusceptible_div_init {n : ℕ} {b : Fin n → ℝ}
    {β γ : ℝ} {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    {i : Fin n} {t : ℝ}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec (fun _ ↦ β) b) γ) univ z₀ z)
    (hxi0 : 0 < (z 0).1 i) (hxbar0 : 0 < sirWeightedSusceptible b (z 0).1) (ht : 0 ≤ t) :
    (z t).1 i / (z 0).1 i =
      sirWeightedSusceptible b (z t).1 / sirWeightedSusceptible b (z 0).1 := by
  rw [div_eq_div_iff hxi0.ne' hxbar0.ne',
    susceptible_mul_sirWeightedSusceptible_init_eq hz ht i, mul_comm]

end EqualSusceptibilityBridge

/-! ### 2. Auxiliary Excess-Growth Function and Multimodal Threshold -/

section AuxiliaryFunctionAndThreshold

/-- Auxiliary excess-growth function
$$g_i(\varepsilon) = \frac{1 - \varepsilon}{1 - b_i \varepsilon}
  \left(1 - \frac{\gamma}{\beta} +
    \frac{\gamma}{\beta} \log \frac{\gamma}{\beta (1 - b_i \varepsilon)}\right) - \varepsilon$$
for subpopulation `i` under equal-susceptibility rank-one contagion. -/
noncomputable def sirSpecialAuxFn {n : ℕ} (b : Fin n → ℝ) (β γ : ℝ) (i : Fin n) (ε : ℝ) : ℝ :=
  ((1 - ε) / (1 - b i * ε)) *
    (1 - γ / β + (γ / β) * Real.log (γ / (β * (1 - b i * ε)))) - ε

/-- Defining equality for `Papers.arxiv_2309_14583.sirSpecialAuxFn`. -/
theorem sirSpecialAuxFn_def {n : ℕ} (b : Fin n → ℝ) (β γ : ℝ) (i : Fin n) (ε : ℝ) :
    sirSpecialAuxFn b β γ i ε =
      ((1 - ε) / (1 - b i * ε)) *
        (1 - γ / β + (γ / β) * Real.log (γ / (β * (1 - b i * ε)))) - ε := rfl

@[simp, grind =]
theorem sirSpecialAuxFn_apply {n : ℕ} (b : Fin n → ℝ) (β γ : ℝ) (i : Fin n) (ε : ℝ) :
    sirSpecialAuxFn b β γ i ε =
      ((1 - ε) / (1 - b i * ε)) *
        (1 - γ / β + (γ / β) * Real.log (γ / (β * (1 - b i * ε)))) - ε := rfl

/-- Evaluation of `Papers.arxiv_2309_14583.sirSpecialAuxFn` at `ε = 0`:
$g_i(0) = 1 - \gamma / \beta + (\gamma / \beta) \log (\gamma / \beta)$. -/
theorem sirSpecialAuxFn_zero {n : ℕ} (b : Fin n → ℝ) (β γ : ℝ) (i : Fin n) :
    sirSpecialAuxFn b β γ i 0 = 1 - γ / β + (γ / β) * Real.log (γ / β) := by
  rw [sirSpecialAuxFn_apply]; simp

/-- Strict positivity $g_i(0) > 0$ whenever $0 < \gamma < \beta$. -/
theorem sirSpecialAuxFn_zero_pos {n : ℕ} (b : Fin n → ℝ) {β γ : ℝ} (i : Fin n)
    (hγ : 0 < γ) (hβγ : γ < β) : 0 < sirSpecialAuxFn b β γ i 0 := by
  have hβ : 0 < β := hγ.trans hβγ
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hβ hγ) ((one_lt_div hγ).mpr hβγ).ne'
  have hmul := mul_lt_mul_of_pos_left hlog (div_pos hγ hβ)
  have hrhs : (γ / β) * (β / γ - 1) = 1 - γ / β := by field_simp [hβ.ne', hγ.ne']
  have hlog_inv : Real.log (γ / β) = -Real.log (β / γ) := by
    rw [Real.log_div hγ.ne' hβ.ne', Real.log_div hβ.ne' hγ.ne']; ring
  rw [sirSpecialAuxFn_zero, hlog_inv]; linarith

/-- Evaluation of `Papers.arxiv_2309_14583.sirSpecialAuxFn` at `ε = 1` when `b i ≠ 1`:
$g_i(1) = -1$. -/
theorem sirSpecialAuxFn_one {n : ℕ} {b : Fin n → ℝ} (β γ : ℝ) {i : Fin n} (hbi : b i ≠ 1) :
    sirSpecialAuxFn b β γ i 1 = -1 := by
  have hsub : 1 - b i * 1 ≠ 0 := fun h0 ↦ hbi (by linarith)
  have hdiv : (1 - (1 : ℝ)) / (1 - b i * 1) = 0 := (div_eq_iff hsub).mpr (by ring)
  rw [sirSpecialAuxFn_apply, hdiv, zero_mul, zero_sub]

/-- Strict positivity $1 - b_i \varepsilon > 0$ of the denominator in
`Papers.arxiv_2309_14583.sirSpecialAuxFn` across $\varepsilon \in [0, 1]$ whenever
$b_i < 1$. -/
theorem sirSpecialAuxFn_denom_pos {n : ℕ} {b : Fin n → ℝ} {i : Fin n} {ε : ℝ}
    (hbi : b i < 1) (hε : ε ∈ Icc 0 1) : 0 < 1 - b i * ε := by
  rw [show 1 - b i * ε = (1 - ε) + ε * (1 - b i) by ring]
  rcases eq_or_lt_of_le hε.1 with rfl | hε_pos
  · norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hε.2) (mul_pos hε_pos (sub_pos.mpr hbi))

/-- Strict positivity $\gamma / (\beta (1 - b_i \varepsilon)) > 0$ of the logarithm argument in
`Papers.arxiv_2309_14583.sirSpecialAuxFn` across $\varepsilon \in [0, 1]$ whenever
$\beta > 0$, $\gamma > 0$, and $b_i < 1$. -/
theorem sirSpecialAuxFn_log_arg_pos {n : ℕ} {b : Fin n → ℝ} {β γ : ℝ} {i : Fin n} {ε : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hbi : b i < 1) (hε : ε ∈ Icc 0 1) :
    0 < γ / (β * (1 - b i * ε)) :=
  div_pos hγ (mul_pos hβ (sirSpecialAuxFn_denom_pos hbi hε))

/-- Continuity of `Papers.arxiv_2309_14583.sirSpecialAuxFn b β γ i` on `Set.Icc 0 1` whenever
$\beta > 0$,
$\gamma > 0$, and $b_i < 1$. -/
theorem continuousOn_sirSpecialAuxFn {n : ℕ} {b : Fin n → ℝ} {β γ : ℝ} {i : Fin n}
    (hβ : 0 < β) (hγ : 0 < γ) (hbi : b i < 1) :
    ContinuousOn (sirSpecialAuxFn b β γ i) (Icc 0 1) := by
  have hden : ContinuousOn (fun ε : ℝ ↦ 1 - b i * ε) (Icc 0 1) :=
    continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
  have harg : ContinuousOn (fun ε : ℝ ↦ γ / (β * (1 - b i * ε))) (Icc 0 1) :=
    continuousOn_const.div (continuousOn_const.mul hden) fun ε hε ↦
      (mul_pos hβ (sirSpecialAuxFn_denom_pos hbi hε)).ne'
  have hlog : ContinuousOn (fun ε : ℝ ↦ Real.log (γ / (β * (1 - b i * ε)))) (Icc 0 1) :=
    harg.log fun ε hε ↦ (sirSpecialAuxFn_log_arg_pos hβ hγ hbi hε).ne'
  have hfrac : ContinuousOn (fun ε : ℝ ↦ (1 - ε) / (1 - b i * ε)) (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).div hden fun ε hε ↦
      (sirSpecialAuxFn_denom_pos hbi hε).ne'
  exact (hfrac.mul (continuousOn_const.add (continuousOn_const.mul hlog))).sub continuousOn_id

/-- Threshold initial infected fraction
$\bar{\varepsilon}_i = \inf \{\varepsilon \in [0, 1] : g_i(\varepsilon) = 0\}$ for multimodal
infection dynamics in subpopulation `i`. -/
noncomputable def sirSpecialThreshold {n : ℕ} (b : Fin n → ℝ) (β γ : ℝ) (i : Fin n) : ℝ :=
  sInf {ε : ℝ | ε ∈ Icc 0 1 ∧ sirSpecialAuxFn b β γ i ε = 0}

/-- Defining equality for `Papers.arxiv_2309_14583.sirSpecialThreshold`. -/
theorem sirSpecialThreshold_def {n : ℕ} (b : Fin n → ℝ) (β γ : ℝ) (i : Fin n) :
    sirSpecialThreshold b β γ i =
      sInf {ε : ℝ | ε ∈ Icc 0 1 ∧ sirSpecialAuxFn b β γ i ε = 0} := rfl

/-- When $0 < \gamma < \beta$ and $b_i < 1$, the root set
$\{\varepsilon \in [0, 1] : g_i(\varepsilon) = 0\}$ is nonempty, bounded below, and closed. -/
theorem sirSpecialZeroSet_properties {n : ℕ} {b : Fin n → ℝ} {β γ : ℝ} {i : Fin n}
    (hγ : 0 < γ) (hβγ : γ < β) (hbi : b i < 1) :
    let S := {ε : ℝ | ε ∈ Icc 0 1 ∧ sirSpecialAuxFn b β γ i ε = 0}
    S.Nonempty ∧ BddBelow S ∧ IsClosed S := by
  intro S
  have hcont := continuousOn_sirSpecialAuxFn (hγ.trans hβγ) hγ hbi
  obtain ⟨ε₀, hε₀_mem, hε₀_eq⟩ := intermediate_value_Icc' zero_le_one hcont
    ⟨by rw [sirSpecialAuxFn_one β γ hbi.ne]; norm_num, (sirSpecialAuxFn_zero_pos b i hγ hβγ).le⟩
  refine ⟨⟨ε₀, hε₀_mem, hε₀_eq⟩, ⟨0, fun _ hε ↦ hε.1.1⟩, ?_⟩
  have heq : S = Icc 0 1 ∩ (Icc 0 1 ∩ sirSpecialAuxFn b β γ i ⁻¹' {0}) := by ext ε; simp [S]
  exact heq ▸ isClosed_Icc.inter (hcont.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_singleton)

/-- At the threshold $\bar{\varepsilon}_i$, $g_i(\bar{\varepsilon}_i) = 0$ whenever
$0 < \gamma < \beta$ and $b_i < 1$. -/
theorem sirSpecialAuxFn_sirSpecialThreshold {n : ℕ} {b : Fin n → ℝ} {β γ : ℝ} {i : Fin n}
    (hγ : 0 < γ) (hβγ : γ < β) (hbi : b i < 1) :
    sirSpecialAuxFn b β γ i (sirSpecialThreshold b β γ i) = 0 :=
  let ⟨hne, hbnd, hcl⟩ := sirSpecialZeroSet_properties hγ hβγ hbi
  (hcl.csInf_mem hne hbnd).2

/-- Strict positivity $0 < \bar{\varepsilon}_i$ whenever $0 < \gamma < \beta$ and $b_i < 1$. -/
theorem sirSpecialThreshold_pos {n : ℕ} {b : Fin n → ℝ} {β γ : ℝ} {i : Fin n}
    (hγ : 0 < γ) (hβγ : γ < β) (hbi : b i < 1) : 0 < sirSpecialThreshold b β γ i := by
  obtain ⟨hne, hbnd, hcl⟩ := sirSpecialZeroSet_properties hγ hβγ hbi
  refine lt_of_le_of_ne (hcl.csInf_mem hne hbnd).1.1 fun h0 ↦ ?_
  have hg_eq := sirSpecialAuxFn_sirSpecialThreshold hγ hβγ hbi
  rw [← h0] at hg_eq; exact (sirSpecialAuxFn_zero_pos b i hγ hβγ).ne' hg_eq

/-- Strict upper bound $\bar{\varepsilon}_i < 1$ whenever $0 < \gamma < \beta$ and $b_i < 1$. -/
theorem sirSpecialThreshold_lt_one {n : ℕ} {b : Fin n → ℝ} {β γ : ℝ} {i : Fin n}
    (hγ : 0 < γ) (hβγ : γ < β) (hbi : b i < 1) : sirSpecialThreshold b β γ i < 1 := by
  obtain ⟨hne, hbnd, hcl⟩ := sirSpecialZeroSet_properties hγ hβγ hbi
  refine lt_of_le_of_ne (hcl.csInf_mem hne hbnd).1.2 fun h1 ↦ ?_
  have hg_eq := sirSpecialAuxFn_sirSpecialThreshold hγ hβγ hbi
  rw [h1, sirSpecialAuxFn_one β γ hbi.ne] at hg_eq; norm_num at hg_eq

/-- Strict positivity $g_i(\varepsilon) > 0$ for every $\varepsilon \in [0, \bar{\varepsilon}_i)$
whenever $0 < \gamma < \beta$ and $b_i < 1$. -/
theorem sirSpecialAuxFn_pos_of_mem_Ico {n : ℕ} {b : Fin n → ℝ} {β γ : ℝ} {i : Fin n} {ε : ℝ}
    (hγ : 0 < γ) (hβγ : γ < β) (hbi : b i < 1)
    (hε : ε ∈ Ico 0 (sirSpecialThreshold b β γ i)) : 0 < sirSpecialAuxFn b β γ i ε := by
  by_contra hle; push Not at hle
  have hε_le1 : ε ≤ 1 := (hε.2.trans (sirSpecialThreshold_lt_one hγ hβγ hbi)).le
  have hcont := (continuousOn_sirSpecialAuxFn (hγ.trans hβγ) hγ hbi).mono
    (Icc_subset_Icc_right hε_le1)
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hε.1 hcont
    ⟨hle, (sirSpecialAuxFn_zero_pos b i hγ hβγ).le⟩
  have hle_r : sirSpecialThreshold b β γ i ≤ r :=
    csInf_le (sirSpecialZeroSet_properties hγ hβγ hbi).2.1
      ⟨⟨hr_mem.1, hr_mem.2.trans hε_le1⟩, hr_eq⟩
  linarith [hr_mem.2, hε.2]

end AuxiliaryFunctionAndThreshold

/-! ### 3. Sufficient Conditions for Multimodal Single-Node Infection Curves -/

section SufficientConditions

/-- Automatic strict upper bound $b_i < 1$ when $b > 0$, $\sum_j b_j = 1$, $y_i(0) > 0$,
$\beta x_i(0) \bar{y}(0) - \gamma y_i(0) < 0$, and $\gamma < \beta \bar{x}(0)$. -/
private lemma weight_lt_one_of_special_assumptions {n : ℕ} {b : Fin n → ℝ} {β γ : ℝ} {i : Fin n}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)}
    (hb : ∀ j, 0 < b j) (hbsum : ∑ j, b j = 1)
    (hdec0 : β * z₀.1 i * sirWeightedInfected b z₀.2 - γ * z₀.2 i < 0)
    (hsuper : γ < β * sirWeightedSusceptible b z₀.1) (hy0_pos : 0 < z₀.2 i) :
    b i < 1 := by
  have hbi_le : b i ≤ 1 :=
    hbsum ▸ Finset.single_le_sum (fun j _ ↦ (hb j).le) (Finset.mem_univ i)
  refine lt_of_le_of_ne hbi_le fun hbi_eq ↦ ?_
  have hall_eq : ∀ j : Fin n, j = i := fun j ↦ by
    by_contra hji
    have hsum_ge : b i + b j ≤ ∑ k, b k := by
      have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hpair : ∑ k ∈ ({i, j} : Finset (Fin n)), b k = b i + b j :=
        Finset.sum_pair (Ne.symm hji)
      exact hpair ▸ Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ (hb k).le
    linarith [hb j]
  have hxi_eq : ∀ u : Fin n → ℝ, ∑ j, b j * u j = u i := fun u ↦ by
    rw [Finset.sum_eq_single i]
    · rw [hbi_eq, one_mul]
    · exact fun j _ hji ↦ absurd (hall_eq j) hji
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  rw [sirWeightedInfected_def, hxi_eq] at hdec0
  rw [sirWeightedSusceptible_def, hxi_eq] at hsuper
  have hsub_neg : β * z₀.1 i - γ < 0 := neg_of_mul_neg_left (by linarith) hy0_pos.le
  linarith

/-- Strict decrease of $u \mapsto u^{-1} (1 - r + r \log (r / u))$ on $[r, 1]$ for $r > 0$. -/
private lemma strictAntiOn_inv_mul_peakFactor {r : ℝ} (hr0 : 0 < r) :
    StrictAntiOn (fun u : ℝ ↦ (1 / u) * (1 - r + r * Real.log (r / u))) (Icc r 1) := by
  let c : ℝ := 1 - r + r * Real.log r
  let φ : ℝ → ℝ := fun u ↦ u⁻¹ * (c - r * Real.log u)
  have hcongr : EqOn (fun u : ℝ ↦ (1 / u) * (1 - r + r * Real.log (r / u))) φ (Icc r 1) :=
    fun u hu ↦ by dsimp [φ, c]; rw [one_div, Real.log_div hr0.ne' (hr0.trans_le hu.1).ne']; ring
  have hcont : ContinuousOn φ (Icc r 1) := by
    refine (continuousOn_id.inv₀ fun u (hu : u ∈ Icc r 1) ↦ (hr0.trans_le hu.1).ne').mul
      (continuousOn_const.sub (continuousOn_const.mul
        (continuousOn_id.log fun u (hu : u ∈ Icc r 1) ↦ (hr0.trans_le hu.1).ne')))
  have hanti : StrictAntiOn φ (Icc r 1) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc r 1) hcont
      (f' := fun u ↦ -(u ^ 2)⁻¹ * (c - r * Real.log u + r)) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      have hu_pos : 0 < u := hr0.trans hu.1
      have hd_inv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu_pos.ne'
      have hd_inner : HasDerivAt (fun s : ℝ ↦ c - r * Real.log s) (0 - r * u⁻¹) u :=
        (hasDerivAt_const u c).sub ((Real.hasDerivAt_log hu_pos.ne').const_mul r)
      refine (hd_inv.mul hd_inner).congr_deriv (by field_simp [hu_pos.ne']; ring)
        |>.hasDerivWithinAt
    · rw [interior_Icc] at hu
      have hu_pos : 0 < u := hr0.trans hu.1
      have hlog_le := Real.log_le_sub_one_of_pos (div_pos hu_pos hr0)
      have hmul_le : r * Real.log (u / r) ≤ u - r := by
        have h1 : r * (u / r - 1) = u - r := by field_simp [hr0.ne']
        nlinarith [mul_le_mul_of_nonneg_left hlog_le hr0.le]
      have hinner_pos : 0 < c - r * Real.log u + r := by
        have hinner_eq : c - r * Real.log u + r = 1 - r * Real.log (u / r) := by
          dsimp [c]; rw [Real.log_div hu_pos.ne' hr0.ne']; ring
        linarith [hu.2, hr0]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr (sq_pos_of_pos hu_pos)))
        hinner_pos
  exact hanti.congr hcongr.symm

/-- If $y_i$ satisfies the equal-susceptibility rank-one SIR system with $x(0) + y(0) = \mathbf{1}$,
$\beta x_i(0) \bar{y}(0) - \gamma y_i(0) < 0$, $\gamma < \beta \bar{x}(0)$, $y_i(0) > 0$, and
$g_i(y_i(0)) > 0$, then $y_i(t)$ undergoes three-phase bimodal behavior on $[0, \infty)$. -/
theorem sirSpecial_infected_bimodal_of_auxFn_pos {n : ℕ} {b : Fin n → ℝ} {β γ : ℝ} {i : Fin n}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hβ : 0 < β) (hb : ∀ j, 0 < b j) (hbsum : ∑ j, b j = 1) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec (fun _ ↦ β) b) γ) univ (z 0) z)
    (hno_rec : (z 0).1 + (z 0).2 = 1)
    (hdec0 : β * (z 0).1 i * sirWeightedInfected b (z 0).2 - γ * (z 0).2 i < 0)
    (hsuper : γ < β * sirWeightedSusceptible b (z 0).1)
    (hy0_pos : 0 < (z 0).2 i) (hg_pos : 0 < sirSpecialAuxFn b β γ i ((z 0).2 i)) :
    ∃ tCheck tHat : ℝ, 0 < tCheck ∧ tCheck < tHat ∧
      StrictAntiOn (fun s ↦ (z s).2 i) (Icc 0 tCheck) ∧
      StrictMonoOn (fun s ↦ (z s).2 i) (Icc tCheck tHat) ∧
      StrictAntiOn (fun s ↦ (z s).2 i) (Ici tHat) := by
  have hbi : b i < 1 := weight_lt_one_of_special_assumptions hb hbsum hdec0 hsuper hy0_pos
  have hsum_agg : sirWeightedSusceptible b (z 0).1 + sirWeightedInfected b (z 0).2 = 1 :=
    sirWeightedSusceptible_add_sirWeightedInfected_of_add_eq_one hbsum hno_rec
  have hybar0_ge : b i * (z 0).2 i ≤ sirWeightedInfected b (z 0).2 :=
    Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hb j).le (infected_nonneg_of_mem_sirStateSpace hz0 j))
      (Finset.mem_univ i)
  have hybar0_pos : 0 < sirWeightedInfected b (z 0).2 :=
    (mul_pos (hb i) hy0_pos).trans_le hybar0_ge
  have hxbar0_pos : 0 < sirWeightedSusceptible b (z 0).1 :=
    pos_of_mul_pos_right (hγ.trans hsuper) hβ.le
  have hxbar0_le_u1 : sirWeightedSusceptible b (z 0).1 ≤ 1 - b i * (z 0).2 i := by linarith
  have hu1_le_one : 1 - b i * (z 0).2 i ≤ 1 := by linarith [mul_pos (hb i) hy0_pos]
  have hβγ : γ < β := by nlinarith [hxbar0_le_u1, hu1_le_one]
  obtain ⟨tAgg, htAgg_pos, hxAgg, hyAgg, -, -⟩ :=
    scalarSIR_infected_exists_peak_of_gt_of_pos
      (z := fun t ↦ (sirWeightedSusceptible b (z t).1, sirWeightedInfected b (z t).2))
      hβ hγ hxbar0_pos hybar0_pos hsuper (isGlobalForwardODESol_scalarSIRField_sirWeighted hz)
  dsimp only at hxAgg hyAgg
  have hr_div : ∀ u : ℝ, (γ / β) / u = γ / (β * u) := fun u ↦ div_div γ β u
  rw [hsum_agg, hr_div] at hyAgg
  have hratio := susceptible_mul_sirWeightedSusceptible_init_eq hz htAgg_pos.le i
  rw [hxAgg] at hratio
  have hβ_xAgg : β * (z tAgg).1 i = γ * ((z 0).1 i / sirWeightedSusceptible b (z 0).1) := by
    rw [(eq_div_iff hxbar0_pos.ne').mpr hratio]; field_simp [hβ.ne', hxbar0_pos.ne']
  have hy0_ne : (z 0).2 ≠ 0 := fun h0 ↦ hy0_pos.ne' (congrFun h0 i)
  have hd0 : derivWithin (fun s ↦ (z s).2 i) (Ici 0) 0 < 0 :=
    ((hasDerivWithinAt_const_vecMulVec_infected hz self_mem_Ici i).derivWithin
      (uniqueDiffOn_Ici 0 0 self_mem_Ici)).symm ▸ hdec0
  have hnot_anti : ¬ AntitoneOn (fun s ↦ (z s).2 i) (Ici 0) := by
    intro hanti
    have hy_le : (z tAgg).2 i ≤ (z 0).2 i := hanti self_mem_Ici htAgg_pos.le htAgg_pos.le
    have hd_tAgg := hasDerivAt_vecMulVec_infected hz htAgg_pos i
    have hd_nonpos : β * (z tAgg).1 i * sirWeightedInfected b (z tAgg).2 -
        γ * (z tAgg).2 i ≤ 0 := by
      have hslope : Tendsto (slope (fun s ↦ (z s).2 i) tAgg) (𝓝[>] tAgg)
          (𝓝 (β * (z tAgg).1 i * sirWeightedInfected b (z tAgg).2 - γ * (z tAgg).2 i)) :=
        (hasDerivAt_iff_tendsto_slope.mp hd_tAgg).mono_left
          (nhdsWithin_mono tAgg fun _ hs ↦ ne_of_gt hs)
      refine le_of_tendsto hslope ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : tAgg < s)
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hanti htAgg_pos.le (htAgg_pos.trans hs).le hs.le))
        (sub_pos.mpr hs).le
    have hpsi_anti := strictAntiOn_inv_mul_peakFactor (div_pos hγ hβ)
    have hxbar0_mem : sirWeightedSusceptible b (z 0).1 ∈ Icc (γ / β) 1 :=
      ⟨((div_lt_iff₀' hβ).mpr hsuper).le, hxbar0_le_u1.trans hu1_le_one⟩
    have hpsi_le := hpsi_anti.antitoneOn hxbar0_mem
      ⟨hxbar0_mem.1.trans hxbar0_le_u1, hu1_le_one⟩ hxbar0_le_u1
    rw [hr_div, hr_div] at hpsi_le
    have hxi0_eq : (z 0).1 i = 1 - (z 0).2 i := by
      linarith [show (z 0).1 i + (z 0).2 i = 1 by simpa using congrFun hno_rec i]
    have hmul_xi := mul_le_mul_of_nonneg_left hpsi_le
      (susceptible_nonneg_of_mem_sirStateSpace hz0 i)
    rw [show (z 0).1 i * ((1 / (1 - b i * (z 0).2 i)) *
        (1 - γ / β + (γ / β) * Real.log (γ / (β * (1 - b i * (z 0).2 i))))) =
        ((1 - (z 0).2 i) / (1 - b i * (z 0).2 i)) *
          (1 - γ / β + (γ / β) * Real.log (γ / (β * (1 - b i * (z 0).2 i)))) by
          rw [hxi0_eq]; ring,
      show (z 0).1 i * ((1 / sirWeightedSusceptible b (z 0).1) *
        (1 - γ / β + (γ / β) * Real.log (γ / (β * sirWeightedSusceptible b (z 0).1)))) =
        ((z 0).1 i / sirWeightedSusceptible b (z 0).1) *
          (1 - γ / β + (γ / β) * Real.log (γ / (β * sirWeightedSusceptible b (z 0).1))) by ring]
      at hmul_xi
    rw [hβ_xAgg, hyAgg] at hd_nonpos
    have hg_nonpos : γ * sirSpecialAuxFn b β γ i ((z 0).2 i) ≤ 0 := by
      rw [sirSpecialAuxFn_apply]
      nlinarith [mul_le_mul_of_nonneg_left hy_le hγ.le, mul_le_mul_of_nonneg_left hmul_xi hγ.le]
    exact (mul_pos hγ hg_pos).not_ge hg_nonpos
  exact infected_exists_bimodal_of_deriv_neg_of_not_antitoneOn (fun _ ↦ hβ) hb hγ hz0 hy0_ne hz
    hd0 hnot_anti

/-- Sufficient condition for three-phase bimodality of subpopulation `i`'s infected fraction under
equal-susceptibility rank-one contagion $A = \beta \mathbf{1} b^T$ with $\mathbf{1}^T b = 1$: if
$x(0) + y(0) = \mathbf{1}$, $\beta x_i(0) \bar{y}(0) - \gamma y_i(0) < 0$,
$\gamma < \beta \bar{x}(0)$, and $0 < y_i(0) < \bar{\varepsilon}_i$, then there exist
$0 < \check{t}_i < \hat{t}_i$ such that $y_i$ is strictly decreasing on $[0, \check{t}_i]$,
strictly increasing on $[\check{t}_i, \hat{t}_i]$, and strictly decreasing on
$[\hat{t}_i, +\infty)$. -/
theorem sirSpecial_infected_bimodal {n : ℕ} {b : Fin n → ℝ} {β γ : ℝ} {i : Fin n}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hβ : 0 < β) (hb : ∀ j, 0 < b j) (hbsum : ∑ j, b j = 1) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec (fun _ ↦ β) b) γ) univ (z 0) z)
    (hno_rec : (z 0).1 + (z 0).2 = 1)
    (hdec0 : β * (z 0).1 i * sirWeightedInfected b (z 0).2 - γ * (z 0).2 i < 0)
    (hsuper : γ < β * sirWeightedSusceptible b (z 0).1)
    (hy0_pos : 0 < (z 0).2 i) (hy0_lt : (z 0).2 i < sirSpecialThreshold b β γ i) :
    ∃ tCheck tHat : ℝ, 0 < tCheck ∧ tCheck < tHat ∧
      StrictAntiOn (fun s ↦ (z s).2 i) (Icc 0 tCheck) ∧
      StrictMonoOn (fun s ↦ (z s).2 i) (Icc tCheck tHat) ∧
      StrictAntiOn (fun s ↦ (z s).2 i) (Ici tHat) := by
  have hbi : b i < 1 := weight_lt_one_of_special_assumptions hb hbsum hdec0 hsuper hy0_pos
  have hsum_agg := sirWeightedSusceptible_add_sirWeightedInfected_of_add_eq_one hbsum hno_rec
  have hybar0_nn := sirWeightedInfected_nonneg (fun j ↦ (hb j).le)
    (infected_nonneg_of_mem_sirStateSpace hz0)
  have hβγ : γ < β := by nlinarith [show sirWeightedSusceptible b (z 0).1 ≤ 1 by linarith]
  exact sirSpecial_infected_bimodal_of_auxFn_pos hβ hb hbsum hγ hz0 hz hno_rec hdec0 hsuper
    hy0_pos (sirSpecialAuxFn_pos_of_mem_Ico hγ hβγ hbi ⟨hy0_pos.le, hy0_lt⟩)

end SufficientConditions

/-! ### 4. Parameter Non-Emptiness, Heterogeneous Witness, and Stationary Peak Bound -/

section NonVacuityAndPeakBound

private lemma networkSIRSol_bimodal_of_init {n : ℕ} {b : Fin n → ℝ} {β γ : ℝ} {i : Fin n}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)}
    (hβ : 0 < β) (hb : ∀ j, 0 < b j) (hbsum : ∑ j, b j = 1) (hγ : 0 < γ)
    (hz₀ : z₀ ∈ sirStateSpace n) (hno_rec : z₀.1 + z₀.2 = 1)
    (hdec0 : β * z₀.1 i * sirWeightedInfected b z₀.2 - γ * z₀.2 i < 0)
    (hsuper : γ < β * sirWeightedSusceptible b z₀.1)
    (hy0_pos : 0 < z₀.2 i) (hy0_lt : z₀.2 i < sirSpecialThreshold b β γ i) :
    ∃ tCheck tHat : ℝ, 0 < tCheck ∧ tCheck < tHat ∧
      StrictAntiOn (fun s ↦ (networkSIRSol (Matrix.vecMulVec (fun _ ↦ β) b) γ z₀ s).2 i)
        (Icc 0 tCheck) ∧
      StrictMonoOn (fun s ↦ (networkSIRSol (Matrix.vecMulVec (fun _ ↦ β) b) γ z₀ s).2 i)
        (Icc tCheck tHat) ∧
      StrictAntiOn (fun s ↦ (networkSIRSol (Matrix.vecMulVec (fun _ ↦ β) b) γ z₀ s).2 i)
        (Ici tHat) := by
  have hz_sol := isGlobalForwardODESol_networkSIRSol
    (isIrreducible_vecMulVec (fun _ ↦ hβ) hb).nonneg hγ.le hz₀
  have htraj : ∀ w,
      IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec (fun _ ↦ β) b) γ) univ z₀ w →
      ∃ tCheck tHat : ℝ, 0 < tCheck ∧ tCheck < tHat ∧
        StrictAntiOn (fun s ↦ (w s).2 i) (Icc 0 tCheck) ∧
        StrictMonoOn (fun s ↦ (w s).2 i) (Icc tCheck tHat) ∧
        StrictAntiOn (fun s ↦ (w s).2 i) (Ici tHat) := fun w hw ↦
    sirSpecial_infected_bimodal hβ hb hbsum hγ (by rw [hw.apply_zero]; exact hz₀)
      ⟨rfl, hw.2.1, hw.2.2⟩ (by rw [hw.apply_zero]; exact hno_rec)
      (by rw [hw.apply_zero]; exact hdec0) (by rw [hw.apply_zero]; exact hsuper)
      (by rw [hw.apply_zero]; exact hy0_pos) (by rw [hw.apply_zero]; exact hy0_lt)
  exact htraj _ hz_sol

/-- Whenever $b > 0$, $\sum_j b_j = 1$, $0 < \gamma < \beta$, and
$b_i < \min\{\gamma / \beta, 1 - \gamma / \beta\}$, the threshold $\bar{\varepsilon}_i$ is strictly
positive, and for every $\varepsilon \in (0, \bar{\varepsilon}_i)$ the initial state
$(\mathbf{1} - \varepsilon e_i, \varepsilon e_i)$ belongs to `sirStateSpace n` and satisfies all
hypotheses of `sirSpecial_infected_bimodal` so that `networkSIRSol` undergoes
three-phase
bimodality at node `i`. -/
theorem prop_special_nonempty_of_weight_lt {n : ℕ} {b : Fin n → ℝ} {β γ : ℝ} {i : Fin n}
    (hb : ∀ j, 0 < b j) (hbsum : ∑ j, b j = 1) (hγ : 0 < γ) (hβγ : γ < β)
    (hbi : b i < min (γ / β) (1 - γ / β)) :
    0 < sirSpecialThreshold b β γ i ∧
      ∀ ε ∈ Ioo 0 (sirSpecialThreshold b β γ i),
        (1 - Pi.single i ε, Pi.single i ε) ∈ sirStateSpace n ∧
          (1 - Pi.single i ε : Fin n → ℝ) + Pi.single i ε = 1 ∧
          β * (1 - Pi.single i ε : Fin n → ℝ) i * sirWeightedInfected b (Pi.single i ε) -
            γ * (Pi.single i ε : Fin n → ℝ) i < 0 ∧
          γ < β * sirWeightedSusceptible b (1 - Pi.single i ε) ∧
          0 < (Pi.single i ε : Fin n → ℝ) i ∧
          (Pi.single i ε : Fin n → ℝ) i < sirSpecialThreshold b β γ i ∧
          ∃ tCheck tHat : ℝ, 0 < tCheck ∧ tCheck < tHat ∧
            StrictAntiOn (fun s ↦ (networkSIRSol (Matrix.vecMulVec (fun _ ↦ β) b) γ
              (1 - Pi.single i ε, Pi.single i ε) s).2 i) (Icc 0 tCheck) ∧
            StrictMonoOn (fun s ↦ (networkSIRSol (Matrix.vecMulVec (fun _ ↦ β) b) γ
              (1 - Pi.single i ε, Pi.single i ε) s).2 i) (Icc tCheck tHat) ∧
            StrictAntiOn (fun s ↦ (networkSIRSol (Matrix.vecMulVec (fun _ ↦ β) b) γ
              (1 - Pi.single i ε, Pi.single i ε) s).2 i) (Ici tHat) := by
  have hβ : 0 < β := hγ.trans hβγ
  have hbi_lt_gb : b i < γ / β := hbi.trans_le (min_le_left _ _)
  have hbi_lt_sub : b i < 1 - γ / β := hbi.trans_le (min_le_right _ _)
  have hbi_lt_one : b i < 1 := hbi_lt_gb.trans ((div_lt_one hβ).mpr hβγ)
  refine ⟨sirSpecialThreshold_pos hγ hβγ hbi_lt_one, fun ε hε ↦ ?_⟩
  have hε_lt1 : ε < 1 := hε.2.trans (sirSpecialThreshold_lt_one hγ hβγ hbi_lt_one)
  have hno_rec : (1 - Pi.single i ε : Fin n → ℝ) + Pi.single i ε = 1 :=
    sub_add_cancel (1 : Fin n → ℝ) (Pi.single i ε)
  have hz₀_mem : (1 - Pi.single i ε, Pi.single i ε) ∈ sirStateSpace n := by
    refine mem_sirStateSpace_of_nonneg_of_add_le_one (fun j ↦ ?_) (fun j ↦ ?_) (by rw [hno_rec])
    · by_cases hji : j = i <;> [subst hji; skip] <;> simp [*, hε_lt1.le]
    · by_cases hji : j = i <;> [subst hji; skip] <;> simp [*, hε.1.le]
  have hybar0 : sirWeightedInfected b (Pi.single i ε) = b i * ε := by
    rw [sirWeightedInfected_def, Finset.sum_eq_single i]
    · simp
    · exact fun j _ hji ↦ by simp [hji]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  have hxbar0 : sirWeightedSusceptible b (1 - Pi.single i ε) = 1 - b i * ε := by
    linarith [sirWeightedSusceptible_add_sirWeightedInfected_of_add_eq_one hbsum hno_rec]
  have hdec0 : β * (1 - Pi.single i ε : Fin n → ℝ) i * sirWeightedInfected b (Pi.single i ε) -
      γ * (Pi.single i ε : Fin n → ℝ) i < 0 := by
    rw [hybar0]; simp only [Pi.sub_apply, Pi.one_apply, Pi.single_eq_same]
    have hfac : β * (1 - ε) * b i < γ := by
      have h1 : β * (1 - ε) * b i = (1 - ε) * (β * b i) := by ring
      nlinarith [(lt_div_iff₀' hβ).mp hbi_lt_gb, mul_pos hβ (hb i), hε.1]
    rw [show β * (1 - ε) * (b i * ε) - γ * ε = ε * (β * (1 - ε) * b i - γ) by ring]
    exact mul_neg_of_pos_of_neg hε.1 (by linarith)
  have hsuper : γ < β * sirWeightedSusceptible b (1 - Pi.single i ε) := by
    rw [hxbar0]; exact (div_lt_iff₀' hβ).mp (by nlinarith [hb i, hε_lt1, hbi_lt_sub])
  have hz2_pos : 0 < (Pi.single i ε : Fin n → ℝ) i := by simpa using hε.1
  have hz2_lt : (Pi.single i ε : Fin n → ℝ) i < sirSpecialThreshold b β γ i := by simpa using hε.2
  exact ⟨hz₀_mem, hno_rec, hdec0, hsuper, hz2_pos, hz2_lt,
    networkSIRSol_bimodal_of_init hβ hb hbsum hγ hz₀_mem hno_rec hdec0 hsuper hz2_pos hz2_lt⟩

/-- Concrete heterogeneous three-subpopulation witness (`n = 3`, `β = 2`, `γ = 1`,
`b = ![1 / 6, 1 / 3, 1 / 2]`) inhabiting all assumptions and conclusions of
`Papers.arxiv_2309_14583.sirSpecial_infected_bimodal` at subpopulation `0`. -/
theorem exists_concrete_fin3_bimodal_witness :
    let b : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
    (∀ j, 0 < b j) ∧ ∑ j, b j = 1 ∧ b 0 < min ((1 : ℝ) / 2) (1 - 1 / 2) ∧
      0 < sirSpecialThreshold b 2 1 0 ∧
      ∃ z₀ ∈ sirStateSpace 3,
        z₀.1 + z₀.2 = 1 ∧
        2 * z₀.1 0 * sirWeightedInfected b z₀.2 - 1 * z₀.2 0 < 0 ∧
        1 < 2 * sirWeightedSusceptible b z₀.1 ∧
        0 < z₀.2 0 ∧ z₀.2 0 < sirSpecialThreshold b 2 1 0 ∧
        ∃ tCheck tHat : ℝ, 0 < tCheck ∧ tCheck < tHat ∧
          StrictAntiOn (fun s ↦ (networkSIRSol (Matrix.vecMulVec (fun _ ↦ 2) b) 1 z₀ s).2 0)
            (Icc 0 tCheck) ∧
          StrictMonoOn (fun s ↦ (networkSIRSol (Matrix.vecMulVec (fun _ ↦ 2) b) 1 z₀ s).2 0)
            (Icc tCheck tHat) ∧
          StrictAntiOn (fun s ↦ (networkSIRSol (Matrix.vecMulVec (fun _ ↦ 2) b) 1 z₀ s).2 0)
            (Ici tHat) := by
  intro b
  have hb : ∀ j, 0 < b j := fun j ↦ by fin_cases j <;> norm_num [b]
  have hbsum : ∑ j, b j = 1 := by rw [Fin.sum_univ_three]; norm_num [b]
  have hb0 : b 0 < min ((1 : ℝ) / 2) (1 - 1 / 2) := by norm_num [b]
  obtain ⟨hthresh_pos, hfamily⟩ :=
    prop_special_nonempty_of_weight_lt (β := 2) (γ := 1) hb hbsum zero_lt_one one_lt_two hb0
  obtain ⟨ε, hε_mem⟩ : ∃ ε, ε ∈ Ioo 0 (sirSpecialThreshold b 2 1 0) :=
    ⟨sirSpecialThreshold b 2 1 0 / 2, half_pos hthresh_pos, half_lt_self hthresh_pos⟩
  obtain ⟨hz₀_mem, hno_rec, hdec0, hsuper, hz2_pos, hz2_lt, hbi_traj⟩ := hfamily ε hε_mem
  refine ⟨hb, hbsum, hb0, hthresh_pos,
    ((1 - Pi.single 0 ε : Fin 3 → ℝ), (Pi.single 0 ε : Fin 3 → ℝ)),
    hz₀_mem, hno_rec, hdec0, hsuper, hz2_pos, hz2_lt, hbi_traj⟩

/-- Upper bound for any stationary point $\hat{t}_i \ge 0$ of $y_i$ under $A = \beta \mathbf{1}
b^T$ with $\mathbf{1}^T b = 1$ and $x(0) + y(0) = \mathbf{1}$: if $\dot{y}_i(\hat{t}_i) = 0$, then
$$y_i(\hat{t}_i) = \frac{\beta}{\gamma} x_i(\hat{t}_i) \bar{y}(\hat{t}_i) \le
  x_i(0) \left(\frac{\beta}{\gamma} - 1 + \log \frac{\gamma}{\beta \bar{x}(0)}\right)$$
with strictly positive logarithm argument $\gamma / (\beta \bar{x}(0)) > 0$. -/
theorem infected_stationary_peak_le {n : ℕ} {b : Fin n → ℝ} {β γ : ℝ} {i : Fin n}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} {tHat : ℝ}
    (hβ : 0 < β) (hb : ∀ j, 0 < b j) (hbsum : ∑ j, b j = 1) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec (fun _ ↦ β) b) γ) univ (z 0) z)
    (hno_rec : (z 0).1 + (z 0).2 = 1)
    (hsuper : γ < β * sirWeightedSusceptible b (z 0).1)
    (hy0_pos : 0 < (z 0).2 i) (htHat : 0 ≤ tHat)
    (hstat : derivWithin (fun s ↦ (z s).2 i) (Ici 0) tHat = 0) :
    0 < γ / (β * sirWeightedSusceptible b (z 0).1) ∧
      (z tHat).2 i = (β / γ) * (z tHat).1 i * sirWeightedInfected b (z tHat).2 ∧
      (z tHat).2 i ≤
        (z 0).1 i * (β / γ - 1 + Real.log (γ / (β * sirWeightedSusceptible b (z 0).1))) := by
  have hxbar0_pos : 0 < sirWeightedSusceptible b (z 0).1 :=
    pos_of_mul_pos_right (hγ.trans hsuper) hβ.le
  have hd_eq := (hasDerivWithinAt_const_vecMulVec_infected hz htHat i).derivWithin
    (uniqueDiffOn_Ici 0 tHat htHat)
  rw [hstat] at hd_eq
  have hy_eq : (z tHat).2 i = (β / γ) * (z tHat).1 i * sirWeightedInfected b (z tHat).2 :=
    ((eq_div_iff hγ.ne').mpr (by
      linarith : (z tHat).2 i * γ = β * (z tHat).1 i * sirWeightedInfected b (z tHat).2)).trans
      (by ring)
  have hsum_agg := sirWeightedSusceptible_add_sirWeightedInfected_of_add_eq_one hbsum hno_rec
  have hybar0_pos : 0 < sirWeightedInfected b (z 0).2 :=
    (mul_pos (hb i) hy0_pos).trans_le (Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hb j).le (infected_nonneg_of_mem_sirStateSpace hz0 j))
      (Finset.mem_univ i))
  obtain ⟨tAgg, htAgg_pos, _, hyAgg, hy_mono, hy_anti⟩ :=
    scalarSIR_infected_exists_peak_of_gt_of_pos
      (z := fun t ↦ (sirWeightedSusceptible b (z t).1, sirWeightedInfected b (z t).2))
      hβ hγ hxbar0_pos hybar0_pos hsuper (isGlobalForwardODESol_scalarSIRField_sirWeighted hz)
  dsimp only at hyAgg hy_mono hy_anti
  have hybar_le_peak : sirWeightedInfected b (z tHat).2 ≤ sirWeightedInfected b (z tAgg).2 :=
    (le_total tHat tAgg).elim (fun hle ↦ hy_mono.monotoneOn ⟨htHat, hle⟩ ⟨htAgg_pos.le, le_rfl⟩ hle)
      (fun hge ↦ hy_anti.antitoneOn self_mem_Ici hge hge)
  have hmem_tHat := isPositivelyInvariant_sirStateSpace
    (isIrreducible_vecMulVec (fun _ ↦ hβ) hb) hγ z hz hz0 tHat htHat
  have hprod_le : (β / γ) * (z tHat).1 i * sirWeightedInfected b (z tHat).2 ≤
      (β / γ) * (z 0).1 i * sirWeightedInfected b (z tAgg).2 := by
    have h1 := mul_le_mul_of_nonneg_right
      (susceptible_antitoneOn (isIrreducible_vecMulVec (fun _ ↦ hβ) hb) hγ hz0 hz i
        self_mem_Ici htHat htHat)
      (sirWeightedInfected_nonneg (fun j ↦ (hb j).le)
        (infected_nonneg_of_mem_sirStateSpace hmem_tHat))
    have h2 := mul_le_mul_of_nonneg_left hybar_le_peak
      (susceptible_nonneg_of_mem_sirStateSpace hz0 i)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h1.trans h2) (div_pos hβ hγ).le
  have hrhs_eq : (β / γ) * (z 0).1 i * sirWeightedInfected b (z tAgg).2 =
      (z 0).1 i * (β / γ - 1 + Real.log (γ / (β * sirWeightedSusceptible b (z 0).1))) := by
    rw [hyAgg, hsum_agg, div_div]; field_simp [hβ.ne', hγ.ne']
  exact ⟨div_pos hγ (mul_pos hβ hxbar0_pos), hy_eq, hy_eq ▸ hprod_le.trans_eq hrhs_eq⟩

/-- Under the hypotheses of `Papers.arxiv_2309_14583.sirSpecial_infected_bimodal`, the secondary
peak time $\hat{t}_i$ satisfies $\dot{y}_i(\hat{t}_i) = 0$ together with the stationary peak bound
of `Papers.arxiv_2309_14583.infected_stationary_peak_le`. -/
theorem sirSpecial_infected_bimodal_peak_le {n : ℕ} {b : Fin n → ℝ} {β γ : ℝ} {i : Fin n}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hβ : 0 < β) (hb : ∀ j, 0 < b j) (hbsum : ∑ j, b j = 1) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec (fun _ ↦ β) b) γ) univ (z 0) z)
    (hno_rec : (z 0).1 + (z 0).2 = 1)
    (hdec0 : β * (z 0).1 i * sirWeightedInfected b (z 0).2 - γ * (z 0).2 i < 0)
    (hsuper : γ < β * sirWeightedSusceptible b (z 0).1)
    (hy0_pos : 0 < (z 0).2 i) (hy0_lt : (z 0).2 i < sirSpecialThreshold b β γ i) :
    ∃ tCheck tHat : ℝ, 0 < tCheck ∧ tCheck < tHat ∧
      StrictAntiOn (fun s ↦ (z s).2 i) (Icc 0 tCheck) ∧
      StrictMonoOn (fun s ↦ (z s).2 i) (Icc tCheck tHat) ∧
      StrictAntiOn (fun s ↦ (z s).2 i) (Ici tHat) ∧
      derivWithin (fun s ↦ (z s).2 i) (Ici 0) tHat = 0 ∧
      (z tHat).2 i = (β / γ) * (z tHat).1 i * sirWeightedInfected b (z tHat).2 ∧
      (z tHat).2 i ≤
        (z 0).1 i * (β / γ - 1 + Real.log (γ / (β * sirWeightedSusceptible b (z 0).1))) := by
  obtain ⟨tCheck, tHat, htCheck_pos, htHat_gt, h1, h2, h3⟩ :=
    sirSpecial_infected_bimodal hβ hb hbsum hγ hz0 hz hno_rec hdec0 hsuper hy0_pos hy0_lt
  have htHat_pos : 0 < tHat := htCheck_pos.trans htHat_gt
  have hmax : IsLocalMax (fun s ↦ (z s).2 i) tHat := by
    filter_upwards [Ioo_mem_nhds htHat_gt (lt_add_one tHat)] with s hs
    exact (le_total s tHat).elim (fun hle ↦ h2.monotoneOn ⟨hs.1.le, hle⟩ ⟨htHat_gt.le, le_rfl⟩ hle)
      (fun hge ↦ h3.antitoneOn self_mem_Ici hge hge)
  have hstat : derivWithin (fun s ↦ (z s).2 i) (Ici 0) tHat = 0 := by
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds htHat_pos)]; exact hmax.deriv_eq_zero
  obtain ⟨_, hy_eq, hy_le⟩ := infected_stationary_peak_le hβ hb hbsum hγ hz0 hz hno_rec hsuper
    hy0_pos htHat_pos.le hstat
  exact ⟨tCheck, tHat, htCheck_pos, htHat_gt, h1, h2, h3, hstat, hy_eq, hy_le⟩

/-- Concrete `Fin 3` counterexample showing that omitting the factor $\beta$ inside the logarithm in
the stationary-peak bound $x_i(0)(\beta / \gamma - 1 + \log(\gamma / (\beta \bar{x}(0))))$ makes the
expression strictly negative while the bimodal secondary peak $y_0(\hat{t}_0)$ is strictly
positive. -/
theorem exists_counterexample_remark_peak_bound_omitted_beta :
    let b : Fin 3 → ℝ := ![1 / 6, 1 / 3, 1 / 2]
    let β : ℝ := 1 / 4; let γ : ℝ := 1 / 8
    let ε : ℝ := sirSpecialThreshold b β γ 0 / 2
    let z₀ : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (1 - Pi.single 0 ε, Pi.single 0 ε)
    let z := networkSIRSol (Matrix.vecMulVec (fun _ ↦ β) b) γ z₀
    0 < β ∧ (∀ j, 0 < b j) ∧ ∑ j, b j = 1 ∧ 0 < γ ∧
      z₀ ∈ sirStateSpace 3 ∧
      IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec (fun _ ↦ β) b) γ) univ z₀ z ∧
      (z 0).1 + (z 0).2 = 1 ∧
      β * (z 0).1 0 * sirWeightedInfected b (z 0).2 - γ * (z 0).2 0 < 0 ∧
      γ < β * sirWeightedSusceptible b (z 0).1 ∧
      0 < (z 0).2 0 ∧ (z 0).2 0 < sirSpecialThreshold b β γ 0 ∧
      0 < γ / sirWeightedSusceptible b (z 0).1 ∧
      ∃ tCheck tHat : ℝ, 0 < tCheck ∧ tCheck < tHat ∧
        StrictAntiOn (fun s ↦ (z s).2 0) (Icc 0 tCheck) ∧
        StrictMonoOn (fun s ↦ (z s).2 0) (Icc tCheck tHat) ∧
        StrictAntiOn (fun s ↦ (z s).2 0) (Ici tHat) ∧
        derivWithin (fun s ↦ (z s).2 0) (Ici 0) tHat = 0 ∧
        ¬ (z tHat).2 0 ≤
          (z 0).1 0 * (β / γ - 1 + Real.log (γ / sirWeightedSusceptible b (z 0).1)) := by
  intro b β γ ε z₀ z
  have hβ : 0 < β := by norm_num [β]
  have hγ : 0 < γ := by norm_num [γ]
  have hβγ : γ < β := by norm_num [β, γ]
  have hb : ∀ j, 0 < b j := fun j ↦ by fin_cases j <;> norm_num [b]
  have hbsum : ∑ j, b j = 1 := by rw [Fin.sum_univ_three]; norm_num [b]
  have hb0 : b 0 < min (γ / β) (1 - γ / β) := by norm_num [b, β, γ]
  obtain ⟨hthresh_pos, hfamily⟩ := prop_special_nonempty_of_weight_lt hb hbsum hγ hβγ hb0
  have hε_mem : ε ∈ Ioo 0 (sirSpecialThreshold b β γ 0) :=
    ⟨half_pos hthresh_pos, half_lt_self hthresh_pos⟩
  obtain ⟨hz₀_mem, hno_rec, hdec0, hsuper, hz2_pos, hz2_lt, -⟩ := hfamily ε hε_mem
  have hz_sol := isGlobalForwardODESol_networkSIRSol
    (isIrreducible_vecMulVec (fun _ ↦ hβ) hb).nonneg hγ.le hz₀_mem
  have hz0_eq : z 0 = z₀ := hz_sol.apply_zero
  have hz' : IsGlobalForwardODESol (networkSIRField (Matrix.vecMulVec (fun _ ↦ β) b) γ)
      univ (z 0) z := ⟨rfl, hz_sol.2.1, hz_sol.2.2⟩
  obtain ⟨tCheck, tHat, htCheck_pos, htHat_gt, h1, h2, h3, hstat, -, -⟩ :=
    sirSpecial_infected_bimodal_peak_le hβ hb hbsum hγ (by rwa [hz0_eq]) hz'
      (by rwa [hz0_eq]) (by rwa [hz0_eq]) (by rwa [hz0_eq]) (by rwa [hz0_eq]) (by rwa [hz0_eq])
  have hε_lt1 : ε < 1 := hε_mem.2.trans (sirSpecialThreshold_lt_one hγ hβγ (by norm_num [b]))
  have hxbar0 : sirWeightedSusceptible b (z 0).1 = 1 - (1 / 6) * ε := by
    rw [hz0_eq, sirWeightedSusceptible_def, Fin.sum_univ_three]
    simp [z₀, b]; ring
  have hxbar0_pos : 0 < sirWeightedSusceptible b (z 0).1 := by rw [hxbar0]; linarith
  have harg_pos : 0 < γ / sirWeightedSusceptible b (z 0).1 := div_pos hγ hxbar0_pos
  have harg_lt : γ / sirWeightedSusceptible b (z 0).1 < 1 / 4 :=
    (div_lt_iff₀ hxbar0_pos).mpr (by rw [hxbar0]; dsimp [γ]; linarith)
  have hlog2 : Real.log (1 / 2 : ℝ) < 1 / 2 - 1 :=
    Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
  have hlog_lt : Real.log (γ / sirWeightedSusceptible b (z 0).1) < -1 := by
    have hlt4 := Real.log_lt_log harg_pos harg_lt
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hlt4
    push_cast at hlt4; linarith
  have hx0_pos : 0 < (z 0).1 0 := by rw [hz0_eq]; simp [z₀]; linarith
  have hrhs_neg : (z 0).1 0 * (β / γ - 1 + Real.log (γ / sirWeightedSusceptible b (z 0).1)) < 0 :=
    mul_neg_of_pos_of_neg hx0_pos (by dsimp [β, γ]; linarith)
  have hy_tHat_pos : 0 < (z tHat).2 0 :=
    infected_pos_of_init_pos (isIrreducible_vecMulVec (fun _ ↦ hβ) hb).nonneg hγ.le
      (by rwa [hz0_eq]) hz' (by rwa [hz0_eq]) tHat (htCheck_pos.trans htHat_gt).le
  exact ⟨hβ, hb, hbsum, hγ, hz₀_mem, hz_sol, by rwa [hz0_eq], by rwa [hz0_eq], by rwa [hz0_eq],
    by rwa [hz0_eq], by rwa [hz0_eq], harg_pos, tCheck, tHat, htCheck_pos, htHat_gt, h1, h2, h3,
    hstat, not_le.mpr (hrhs_neg.trans hy_tHat_pos)⟩

end NonVacuityAndPeakBound

/-! ### 5. Homogeneous Two-Subpopulation Multimodal Benchmark -/

section HomogeneousTwoNodeExample

private lemma allOnesFin2_eq_vecMulVec_one :
    Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℝ)) =
      Matrix.vecMulVec (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  ext i j; simp [Matrix.vecMulVec_apply]

private lemma allOnesFin2_eq_vecMulVec_two_half :
    Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℝ)) =
      Matrix.vecMulVec (fun _ : Fin 2 ↦ (2 : ℝ)) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  ext i j; simp [Matrix.vecMulVec_apply]

/-- Verification of the two-node multimodal inequality
$\varepsilon < \frac{1 - \varepsilon}{2 - \varepsilon} (1 - \log(2 - \varepsilon))$ at the
simulation parameter $\varepsilon = 3 / 20$ (`0.15`). -/
theorem example_multimodal_cond_three_twentieths :
    (3 / 20 : ℝ) < ((1 - 3 / 20) / (2 - 3 / 20)) * (1 - Real.log (2 - 3 / 20)) := by
  have hsplit : (37 / 20 : ℝ) = (9 / 8 : ℝ) ^ 5 * (1212416 / 1180980) := by norm_num
  have hlog98 : Real.log (9 / 8 : ℝ) ≤ 1 / 8 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
  have hlog_rem : Real.log (1212416 / 1180980 : ℝ) ≤ 31436 / 1180980 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans_eq (by norm_num)
  have hlog37 : Real.log (2 - 3 / 20 : ℝ) ≤ 5 * (1 / 8) + 31436 / 1180980 := by
    rw [show (2 - 3 / 20 : ℝ) = 37 / 20 by norm_num, hsplit,
      Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast
    linarith
  have hpos_coef : (0 : ℝ) < (1 - 3 / 20) / (2 - 3 / 20) := by norm_num
  calc (3 / 20 : ℝ)
      < ((1 - 3 / 20) / (2 - 3 / 20)) * (1 - (5 * (1 / 8) + 31436 / 1180980)) := by norm_num
    _ ≤ ((1 - 3 / 20) / (2 - 3 / 20)) * (1 - Real.log (2 - 3 / 20)) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos_coef.le

/-- Non-emptiness of the open parameter range $\varepsilon \in (0, 1)$ satisfying
$\varepsilon < \frac{1 - \varepsilon}{2 - \varepsilon} (1 - \log(2 - \varepsilon))$. -/
theorem exists_eps_example_multimodal :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ε < ((1 - ε) / (2 - ε)) * (1 - Real.log (2 - ε)) :=
  ⟨3 / 20, by norm_num, example_multimodal_cond_three_twentieths⟩

/-- Along any global forward solution of the two-subpopulation all-ones SIR system with $\gamma = 1$
and initial state $([1 - \varepsilon, 1], [\varepsilon, 0])$ for $\varepsilon > 0$, the initial
infected derivative in subpopulation `0` equals $-\varepsilon^2 < 0$. -/
theorem example_multimodal_deriv_zero_neg {ε : ℝ} {z : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hε_pos : 0 < ε) (hz0 : z 0 = (![1 - ε, 1], ![ε, 0]))
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) 1)
      univ (z 0) z) :
    derivWithin (fun t ↦ (z t).2 0) (Ici 0) 0 = -ε ^ 2 ∧
      derivWithin (fun t ↦ (z t).2 0) (Ici 0) 0 < 0 := by
  have hd : derivWithin (fun t ↦ (z t).2 0) (Ici 0) 0 = -ε ^ 2 := by
    rw [derivWithin_infected hz self_mem_Ici 0, hz0, Fin.sum_univ_two]
    simp only [Matrix.of_apply, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  exact ⟨hd, hd ▸ neg_neg_of_pos (sq_pos_of_pos hε_pos)⟩

/-- Along any global forward solution of the two-subpopulation all-ones SIR system with $\gamma =
1$, the unweighted sums $(x_0(t) + x_1(t),\, y_0(t) + y_1(t))$ satisfy the unit-parameter scalar
SIR ODE $\dot{\bar{x}} = -\bar{x}\bar{y}$, $\dot{\bar{y}} = (\bar{x} - 1)\bar{y}$. -/
theorem isGlobalForwardODESol_scalarSIRField_example_sum {z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    {z : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) 1)
      univ z₀ z) :
    IsGlobalForwardODESol (scalarSIRField 1 1) univ
      ((z 0).1 0 + (z 0).1 1, (z 0).2 0 + (z 0).2 1)
      (fun t ↦ ((z t).1 0 + (z t).1 1, (z t).2 0 + (z t).2 1)) := by
  rw [allOnesFin2_eq_vecMulVec_one] at hz
  have hx : ∀ v : Fin 2 → ℝ, sirWeightedSusceptible (fun _ ↦ (1 : ℝ)) v = v 0 + v 1 := fun v ↦ by
    rw [sirWeightedSusceptible_def, Fin.sum_univ_two, one_mul, one_mul]
  have hy : ∀ v : Fin 2 → ℝ, sirWeightedInfected (fun _ ↦ (1 : ℝ)) v = v 0 + v 1 := fun v ↦ by
    rw [sirWeightedInfected_def, Fin.sum_univ_two, one_mul, one_mul]
  simpa only [hx, hy] using isGlobalForwardODESol_scalarSIRField_sirWeighted hz

/-- Complete multimodal behavior for the homogeneous two-subpopulation all-ones SIR model with
$\gamma = 1$ and initial state $z(0) = ([1 - \varepsilon, 1], [\varepsilon, 0])$ satisfying
$0 < \varepsilon \le 1$ and $\varepsilon < \frac{1 - \varepsilon}{2 - \varepsilon} (1 - \log(2 -
\varepsilon))$: there exists $t \ge 0$ with $\dot{y}_0(t) > 0$, and there exist
$0 < \check{t}_0 < \hat{t}_0$ such that $y_0$ is strictly decreasing on $[0, \check{t}_0]$,
strictly increasing on $[\check{t}_0, \hat{t}_0]$, and strictly decreasing on
$[\hat{t}_0, +\infty)$. -/
theorem example_multimodal_bimodal {ε : ℝ} {z : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hε_cond : ε < ((1 - ε) / (2 - ε)) * (1 - Real.log (2 - ε)))
    (hz0 : z 0 = (![1 - ε, 1], ![ε, 0]))
    (hz : IsGlobalForwardODESol (networkSIRField (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) 1)
      univ (z 0) z) :
    (∃ t ≥ 0, 0 < derivWithin (fun s ↦ (z s).2 0) (Ici 0) t) ∧
      ∃ tCheck tHat : ℝ, 0 < tCheck ∧ tCheck < tHat ∧
        StrictAntiOn (fun s ↦ (z s).2 0) (Icc 0 tCheck) ∧
        StrictMonoOn (fun s ↦ (z s).2 0) (Icc tCheck tHat) ∧
        StrictAntiOn (fun s ↦ (z s).2 0) (Ici tHat) := by
  let b : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hb : ∀ j, 0 < b j := fun _ ↦ by dsimp [b]; norm_num
  have hbsum : ∑ j, b j = 1 := by rw [Fin.sum_univ_two]; dsimp [b]; norm_num
  have hε_lt1 : ε < 1 := lt_of_le_of_ne hε_le (by rintro rfl; norm_num at hε_cond)
  have hz0_mem : z 0 ∈ sirStateSpace 2 := by
    rw [hz0]
    refine mem_sirStateSpace_of_nonneg_of_add_le_one (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_)
    · fin_cases j <;> simp [sub_nonneg.mpr hε_le]
    · fin_cases j <;> simp [hε_pos.le]
    · fin_cases j <;> simp
  have hno_rec : (z 0).1 + (z 0).2 = 1 := by rw [hz0]; ext j; fin_cases j <;> simp
  have hz_spec : IsGlobalForwardODESol
      (networkSIRField (Matrix.vecMulVec (fun _ ↦ 2) b) 1) univ (z 0) z := by
    simpa only [allOnesFin2_eq_vecMulVec_two_half] using hz
  have hybar0 : sirWeightedInfected b (z 0).2 = ε / 2 := by
    rw [hz0, sirWeightedInfected_def, Fin.sum_univ_two]; dsimp [b]; ring
  have hxbar0 : sirWeightedSusceptible b (z 0).1 = (2 - ε) / 2 := by
    rw [hz0, sirWeightedSusceptible_def, Fin.sum_univ_two]; dsimp [b]; ring
  have hdec0 : 2 * (z 0).1 0 * sirWeightedInfected b (z 0).2 - 1 * (z 0).2 0 < 0 := by
    rw [hybar0, hz0]; simp only [Matrix.cons_val_zero]
    rw [show 2 * (1 - ε) * (ε / 2) - 1 * ε = -ε ^ 2 by ring]
    exact neg_neg_of_pos (sq_pos_of_pos hε_pos)
  have hsuper : 1 < 2 * sirWeightedSusceptible b (z 0).1 := by rw [hxbar0]; linarith
  have hy0_pos : 0 < (z 0).2 0 := by rw [hz0]; simpa using hε_pos
  have hg_pos : 0 < sirSpecialAuxFn b 2 1 0 ((z 0).2 0) := by
    rw [show (z 0).2 0 = ε by rw [hz0]; simp, sirSpecialAuxFn_apply]; dsimp [b]
    have h2e_pos : 0 < 2 - ε := by linarith
    have hden_pos : 0 < 1 - 1 / 2 * ε := by linarith
    rw [show (1 : ℝ) / (2 * (1 - 1 / 2 * ε)) = (2 - ε)⁻¹ by
      rw [show (2 : ℝ) * (1 - 1 / 2 * ε) = 2 - ε by ring, one_div], Real.log_inv]
    have halg : (1 - ε) / (1 - 1 / 2 * ε) * (1 - 1 / 2 + 1 / 2 * -Real.log (2 - ε)) - ε =
        ((1 - ε) / (2 - ε)) * (1 - Real.log (2 - ε)) - ε := by
      field_simp [h2e_pos.ne', hden_pos.ne']; ring
    linarith
  obtain ⟨tCheck, tHat, htCheck_pos, htHat_gt, h1, h2, h3⟩ :=
    sirSpecial_infected_bimodal_of_auxFn_pos zero_lt_two hb hbsum zero_lt_one hz0_mem hz_spec
      hno_rec hdec0 hsuper hy0_pos hg_pos
  have hex_pos_deriv : ∃ t ≥ 0, 0 < derivWithin (fun s ↦ (z s).2 0) (Ici 0) t := by
    by_contra hnone; push Not at hnone
    have hanti : AntitoneOn (fun s ↦ (z s).2 0) (Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        ((continuous_apply 0).comp_continuousOn (continuous_snd.comp_continuousOn hz.continuousOn))
        (f' := fun t ↦ derivWithin (fun s ↦ (z s).2 0) (Ici 0) t)
        (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · rw [interior_Ici] at ht
        have hd := hasDerivAt_infected hz ht 0
        rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht), hd.deriv]; exact hd.hasDerivWithinAt
      · rw [interior_Ici] at ht; exact hnone t ht.le
    exact (h2 (left_mem_Icc.mpr htHat_gt.le) (right_mem_Icc.mpr htHat_gt.le) htHat_gt).not_ge
      (hanti htCheck_pos.le (htCheck_pos.trans htHat_gt).le htHat_gt.le)
  exact ⟨hex_pos_deriv, tCheck, tHat, htCheck_pos, htHat_gt, h1, h2, h3⟩

/-- Concrete trajectory witness for the homogeneous two-subpopulation all-ones SIR model at the
simulation parameter $\varepsilon = 3 / 20$ (`0.15`): the canonical global trajectory starting from
$([17 / 20, 1], [3 / 20, 0])$ has initial infected derivative $-9 / 400 < 0$ and undergoes
three-phase bimodal behavior in subpopulation `0`. -/
theorem example_multimodal_three_twentieths_bimodal :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ : Fin 2 ↦ 1
    let z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![17 / 20, 1], ![3 / 20, 0])
    z₀ ∈ sirStateSpace 2 ∧
      IsGlobalForwardODESol (networkSIRField A 1) univ z₀ (networkSIRSol A 1 z₀) ∧
      derivWithin (fun t ↦ (networkSIRSol A 1 z₀ t).2 0) (Ici 0) 0 = -9 / 400 ∧
      (∃ t ≥ 0, 0 < derivWithin (fun s ↦ (networkSIRSol A 1 z₀ s).2 0) (Ici 0) t) ∧
      ∃ tCheck tHat : ℝ, 0 < tCheck ∧ tCheck < tHat ∧
        StrictAntiOn (fun s ↦ (networkSIRSol A 1 z₀ s).2 0) (Icc 0 tCheck) ∧
        StrictMonoOn (fun s ↦ (networkSIRSol A 1 z₀ s).2 0) (Icc tCheck tHat) ∧
        StrictAntiOn (fun s ↦ (networkSIRSol A 1 z₀ s).2 0) (Ici tHat) := by
  intro A z₀
  have hz₀_mem : z₀ ∈ sirStateSpace 2 := by
    refine mem_sirStateSpace_of_nonneg_of_add_le_one (fun j ↦ ?_) (fun j ↦ ?_) (fun j ↦ ?_) <;>
      (fin_cases j <;> norm_num [z₀])
  have hz_sol : IsGlobalForwardODESol (networkSIRField A 1) univ z₀ (networkSIRSol A 1 z₀) :=
    isGlobalForwardODESol_networkSIRSol (fun _ _ ↦ by simp [A]) zero_le_one hz₀_mem
  have htraj : ∀ w, IsGlobalForwardODESol (networkSIRField A 1) univ z₀ w →
      derivWithin (fun t ↦ (w t).2 0) (Ici 0) 0 = -9 / 400 ∧
      (∃ t ≥ 0, 0 < derivWithin (fun s ↦ (w s).2 0) (Ici 0) t) ∧
      ∃ tCheck tHat : ℝ, 0 < tCheck ∧ tCheck < tHat ∧
        StrictAntiOn (fun s ↦ (w s).2 0) (Icc 0 tCheck) ∧
        StrictMonoOn (fun s ↦ (w s).2 0) (Icc tCheck tHat) ∧
        StrictAntiOn (fun s ↦ (w s).2 0) (Ici tHat) := fun w hw ↦ by
    have hw0 : w 0 = (![1 - 3 / 20, 1], ![3 / 20, 0]) := by
      rw [hw.apply_zero]; ext j <;> (fin_cases j <;> norm_num [z₀])
    have hw' : IsGlobalForwardODESol (networkSIRField A 1) univ (w 0) w := ⟨rfl, hw.2.1, hw.2.2⟩
    have ⟨hd0, _⟩ := example_multimodal_deriv_zero_neg (ε := 3 / 20) (by norm_num) hw0 hw'
    have ⟨hex_pos, hbi⟩ := example_multimodal_bimodal (ε := 3 / 20) (by norm_num) (by norm_num)
      example_multimodal_cond_three_twentieths hw0 hw'
    exact ⟨by rw [hd0]; norm_num, hex_pos, hbi⟩
  obtain ⟨hd, hex_pos, hbi⟩ := htraj _ hz_sol
  exact ⟨hz₀_mem, hz_sol, hd, hex_pos, hbi⟩

end HomogeneousTwoNodeExample

end Papers.arxiv_2309_14583

end
