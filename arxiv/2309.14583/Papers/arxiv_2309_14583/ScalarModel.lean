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

public import PaperLib.Analysis.ODE.PlanarEquilibrium

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Classical Scalar SIR Epidemic Model

Complete formalization under standard Lean axioms of the classical scalar SIR epidemic model
$$\dot{x} = -\beta x y, \qquad \dot{y} = (\beta x - \gamma) y$$
on $\mathbb{R} \times \mathbb{R}$, covering global forward well-posedness, positivity and
state-space invariance, the logarithmic motion invariant
$V(x, y) = \beta(x + y) - \gamma \log x$, asymptotic convergence to a disease-free equilibrium,
characterization of the limiting susceptible fraction, and the unimodality dichotomy (monotone
decay versus a single interior epidemic peak) of the infected curve.

All trajectory theorems are proved first on arbitrary positive-susceptible nonnegative-infected
initial states $(x(0), y(0))$ with $x(0) > 0$ and $y(0) \ge 0$ without assuming $x(0) + y(0) \le 1$
(so that aggregate scalar SIR reductions with unnormalized total mass can invoke them directly),
and then specialized to the normalized simplex $0 < x(0) \le 1 - y(0) \le 1$.

## Main declarations

* `Papers.arxiv_2309_14583.scalarSIRField`, `Papers.arxiv_2309_14583.scalarSIRStateSpace`,
  `Papers.arxiv_2309_14583.scalarSIRInvariant`, `Papers.arxiv_2309_14583.scalarSIRSol`:
  scalar SIR vector field, normalized state space, logarithmic motion invariant, and canonical
  global forward trajectory, with complete `_def`, `@[simp, grind =]`, regularity, and coordinate
  derivative APIs (`Papers.arxiv_2309_14583.contDiff_scalarSIRField`,
  `Papers.arxiv_2309_14583.locallyLipschitz_scalarSIRField`,
  `Papers.arxiv_2309_14583.isGlobalForwardODESol_scalarSIRField_iff`,
  `Papers.arxiv_2309_14583.isGlobalForwardODESol_scalarSIRField_of_coords`,
  `Papers.arxiv_2309_14583.existsUnique_globalForwardODESol_scalarSIRField`).
* `Papers.arxiv_2309_14583.scalarSIR_fst_eq_mul_exp_neg_integral`,
  `Papers.arxiv_2309_14583.scalarSIR_snd_eq_mul_exp_integral`,
  `Papers.arxiv_2309_14583.scalarSIR_fst_pos`, `Papers.arxiv_2309_14583.scalarSIR_snd_nonneg`,
  `Papers.arxiv_2309_14583.scalarSIR_snd_pos`,
  `Papers.arxiv_2309_14583.scalarSIR_fst_antitoneOn`,
  `Papers.arxiv_2309_14583.scalarSIR_fst_strictAntiOn`,
  `Papers.arxiv_2309_14583.scalarSIR_sum_antitoneOn`,
  `Papers.arxiv_2309_14583.isPositivelyInvariant_scalarSIRStateSpace`,
  `Papers.arxiv_2309_14583.scalarSIR_exists_tendsto_atTop`: exact integrating-factor formulas,
  positivity guards, monotonicity, state-space invariance, and asymptotic convergence
  $(x(t), y(t)) \to (x^*, 0)$ with $0 < x^* \le x(0)$.
* `Papers.arxiv_2309_14583.scalarSIRInvariant_eq_init`,
  `Papers.arxiv_2309_14583.scalarSIRInvariant_eq_init_of_nonneg`,
  `Papers.arxiv_2309_14583.scalarSIRInvariant_eq_init_of_pos`: conservation of
  $\beta(x(t) + y(t)) - \gamma \log x(t)$.
* `Papers.arxiv_2309_14583.existsUnique_scalarSIR_root_Ioc`,
  `Papers.arxiv_2309_14583.scalarSIR_tendsto_unique_root_in_Ioc`,
  `Papers.arxiv_2309_14583.scalarSIR_tendsto_unique_root_in_Ioc_of_pos`,
  `Papers.arxiv_2309_14583.scalarSIR_tendsto_unique_root_in_Ioc_of_pos_or_le`,
  `Papers.arxiv_2309_14583.scalarSIR_limit_mem_Ioc_iff`,
  `Papers.arxiv_2309_14583.exists_counterexample_scalarSIR_ii_zero_infected`:
  unique root of $\beta x^* - \gamma \log x^* = \beta(x(0) + y(0)) - \gamma \log x(0)$ in
  $(0, \gamma / \beta]$, convergence of $x(t)$ to that root under
  $y(0) > 0 \lor \beta x(0) \le \gamma$, equivalence characterization, and explicit counterexample
  for $y(0) = 0 < \beta x(0) - \gamma$.
* `Papers.arxiv_2309_14583.scalarSIR_infected_strictAntiOn_of_le`,
  `Papers.arxiv_2309_14583.scalarSIR_infected_strictAntiOn_of_le_of_pos`:
  strictly decreasing infected trajectory on $[0, \infty)$ when $y(0) > 0$ and
  $\beta x(0) \le \gamma$.
* `Papers.arxiv_2309_14583.scalarSIR_infected_exists_peak_of_gt`,
  `Papers.arxiv_2309_14583.scalarSIR_infected_exists_peak_of_gt_of_pos`:
  existence of a peak time $\hat{t} > 0$ with $x(\hat{t}) = \gamma / \beta$, explicit peak value
  $y(\hat{t}) = x(0) + y(0) - \gamma / \beta + (\gamma / \beta) \log((\gamma / \beta) / x(0))$,
  strict increase on $[0, \hat{t}]$, and strict decrease on $[\hat{t}, \infty)$ when $y(0) > 0$ and
  $\beta x(0) > \gamma$.

## Source correspondence

* Source paper: Martina Alutto, Leonardo Cianfanelli, Giacomo Como, and Fabio Fagnani,
  *On the dynamic behavior of the network SIR epidemic model*, `arXiv:2309.14583v2`
  (`TCNS-Revision6.tex`, Section 2).
* Equation `\label{scalar-SIR}`: `Papers.arxiv_2309_14583.scalarSIRField`,
  `Papers.arxiv_2309_14583.scalarSIRStateSpace`, `Papers.arxiv_2309_14583.scalarSIRSol`.
* Proposition `\label{prop:scalar-SIR}`(i): `Papers.arxiv_2309_14583.scalarSIRInvariant`,
  `Papers.arxiv_2309_14583.scalarSIRInvariant_eq_init`,
  `Papers.arxiv_2309_14583.scalarSIRInvariant_eq_init_of_nonneg`,
  `Papers.arxiv_2309_14583.scalarSIRInvariant_eq_init_of_pos`.
* Proposition `\label{prop:scalar-SIR}`(ii) and Equation `\label{eq:x*scalar}`:
  `Papers.arxiv_2309_14583.scalarSIR_tendsto_unique_root_in_Ioc`,
  `Papers.arxiv_2309_14583.scalarSIR_tendsto_unique_root_in_Ioc_of_pos`,
  `Papers.arxiv_2309_14583.scalarSIR_tendsto_unique_root_in_Ioc_of_pos_or_le`,
  `Papers.arxiv_2309_14583.existsUnique_scalarSIR_root_Ioc`,
  `Papers.arxiv_2309_14583.scalarSIR_limit_mem_Ioc_iff`,
  `Papers.arxiv_2309_14583.exists_counterexample_scalarSIR_ii_zero_infected`.
* Proposition `\label{prop:scalar-SIR}`(iii):
  `Papers.arxiv_2309_14583.scalarSIR_infected_strictAntiOn_of_le`,
  `Papers.arxiv_2309_14583.scalarSIR_infected_strictAntiOn_of_le_of_pos`.
* Proposition `\label{prop:scalar-SIR}`(iv):
  `Papers.arxiv_2309_14583.scalarSIR_infected_exists_peak_of_gt`,
  `Papers.arxiv_2309_14583.scalarSIR_infected_exists_peak_of_gt_of_pos`.

## Formalization notes

* In `arXiv:2309.14583v2` (`TCNS-Revision6.tex`, Proposition `\label{prop:scalar-SIR}`(ii)), the
  hypothesis $y(0) > 0$ is introduced only before items (iii)–(iv) (`Moreover, if y(0) > 0, then:`),
  leaving item (ii) under the ambient condition $0 < x(0) \le 1 - y(0) \le 1$ (which permits
  $y(0) = 0$). While the algebraic equation `\label{eq:x*scalar}` always admits a unique root in
  $(0, \gamma / \beta]$ (`existsUnique_scalarSIR_root_Ioc`), the trajectory limit
  $x^* = \lim_{t \to +\infty} x(t)$ lies in $(0, \gamma / \beta]$ if and only if
  $y(0) > 0 \lor \beta x(0) \le \gamma$ (`scalarSIR_limit_mem_Ioc_iff`). Indeed, when
  $y(0) = 0$ and $\beta x(0) > \gamma$ (for instance $\beta = 2$, $\gamma = 1$,
  $(x(0), y(0)) = (1, 0)$ in `exists_counterexample_scalarSIR_ii_zero_infected`), the state is
  a stationary equilibrium so $x(t) = x(0)$ for all $t \ge 0$ and
  $x^* = x(0) > \gamma / \beta \notin (0, \gamma / \beta]$. The cited textbook treatment
  (Brauer, Castillo-Chavez, and Feng, *Mathematical Models in Epidemiology*, Chapter 2.4) assumes
  $y(0) > 0$ from the outset. Both the $y(0) > 0$ formulation and the sharp
  $y(0) > 0 \lor \beta x(0) \le \gamma$ formulation are proved in
  `Papers.arxiv_2309_14583.scalarSIR_tendsto_unique_root_in_Ioc_of_pos`,
  `Papers.arxiv_2309_14583.scalarSIR_tendsto_unique_root_in_Ioc_of_pos_or_le`, and
  `Papers.arxiv_2309_14583.scalarSIR_tendsto_unique_root_in_Ioc`.
-/

@[expose] public section

open Filter Function Metric ODE Set
open scoped NNReal Topology

namespace Papers.arxiv_2309_14583

/-! ### 1. Scalar SIR Vector Field, State Space, and Logarithmic Invariant -/

/-- Autonomous planar vector field $(x, y) \mapsto (-\beta x y,\, (\beta x - \gamma) y)$ of the
classical scalar SIR epidemic model with contagion rate $\beta$ and recovery rate $\gamma$. -/
def scalarSIRField (β γ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-β * z.1 * z.2, (β * z.1 - γ) * z.2)

/-- Defining equality for `Papers.arxiv_2309_14583.scalarSIRField`. -/
theorem scalarSIRField_def (β γ : ℝ) (z : ℝ × ℝ) :
    scalarSIRField β γ z = (-β * z.1 * z.2, (β * z.1 - γ) * z.2) := rfl

@[simp, grind =] theorem scalarSIRField_fst (β γ : ℝ) (z : ℝ × ℝ) :
    (scalarSIRField β γ z).1 = -β * z.1 * z.2 := rfl

@[simp, grind =] theorem scalarSIRField_snd (β γ : ℝ) (z : ℝ × ℝ) :
    (scalarSIRField β γ z).2 = (β * z.1 - γ) * z.2 := rfl

@[simp] theorem scalarSIRField_zero_right (β γ x : ℝ) :
    scalarSIRField β γ (x, 0) = 0 := by ext <;> simp

/-- The sum of the two components of `Papers.arxiv_2309_14583.scalarSIRField β γ z` equals
$-\gamma z_2$. -/
theorem scalarSIRField_add_coords (β γ : ℝ) (z : ℝ × ℝ) :
    (scalarSIRField β γ z).1 + (scalarSIRField β γ z).2 = -γ * z.2 := by
  simp only [scalarSIRField_fst, scalarSIRField_snd]; ring

/-- When $\gamma \ne 0$, equilibria of `Papers.arxiv_2309_14583.scalarSIRField β γ` are precisely
the disease-free states with $z_2 = 0$. -/
theorem scalarSIRField_eq_zero_iff {β γ : ℝ} (hγ : γ ≠ 0) {z : ℝ × ℝ} :
    scalarSIRField β γ z = 0 ↔ z.2 = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← Prod.mk.eta (p := z), h]; exact scalarSIRField_zero_right ..⟩
  have hsum : (scalarSIRField β γ z).1 + (scalarSIRField β γ z).2 = 0 := by simp [h]
  rw [scalarSIRField_add_coords, mul_eq_zero, neg_eq_zero] at hsum
  exact hsum.resolve_left hγ

/-- Canonical normalized simplex
$\{(x, y) \in \mathbb{R}^2 \mid 0 \le x,\; 0 \le y,\; x + y \le 1\}$ for the scalar SIR epidemic
model. -/
def scalarSIRStateSpace : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}

/-- Defining equality for `Papers.arxiv_2309_14583.scalarSIRStateSpace`. -/
theorem scalarSIRStateSpace_def :
    scalarSIRStateSpace = {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1} := rfl

@[simp, grind =] theorem mem_scalarSIRStateSpace_iff {z : ℝ × ℝ} :
    z ∈ scalarSIRStateSpace ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1 := Iff.rfl

/-- Membership in `Papers.arxiv_2309_14583.scalarSIRStateSpace` is equivalent to the chain of
inequalities $0 \le z_1 \le 1 - z_2 \le 1$. -/
theorem mem_scalarSIRStateSpace_iff_sub {z : ℝ × ℝ} :
    z ∈ scalarSIRStateSpace ↔ 0 ≤ z.1 ∧ z.1 ≤ 1 - z.2 ∧ 1 - z.2 ≤ 1 := by
  rw [mem_scalarSIRStateSpace_iff]
  constructor <;> intro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

private lemma isCompact_nonneg_sum_le (M : ℝ) :
    IsCompact {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ M} :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    ((isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const)))
    fun _ hz ↦ ⟨⟨hz.1, by linarith [hz.2.1, hz.2.2]⟩, ⟨hz.2.1, by linarith [hz.1, hz.2.2]⟩⟩

/-- The normalized state space `Papers.arxiv_2309_14583.scalarSIRStateSpace` is compact in
$\mathbb{R}^2$. -/
theorem isCompact_scalarSIRStateSpace : IsCompact scalarSIRStateSpace :=
  isCompact_nonneg_sum_le 1

/-- Logarithmic motion invariant $V(x, y) = \beta (x + y) - \gamma \log x$ of the scalar SIR
epidemic model on the open half-plane $x > 0$. -/
noncomputable def scalarSIRInvariant (β γ : ℝ) (z : ℝ × ℝ) : ℝ :=
  β * (z.1 + z.2) - γ * Real.log z.1

/-- Defining equality for `Papers.arxiv_2309_14583.scalarSIRInvariant`. -/
theorem scalarSIRInvariant_def (β γ : ℝ) (z : ℝ × ℝ) :
    scalarSIRInvariant β γ z = β * (z.1 + z.2) - γ * Real.log z.1 := rfl

@[simp, grind =] theorem scalarSIRInvariant_apply (β γ : ℝ) (z : ℝ × ℝ) :
    scalarSIRInvariant β γ z = β * (z.1 + z.2) - γ * Real.log z.1 := rfl

/-! ### 2. Smoothness, Coordinate Derivative Bridges, and Global Well-Posedness -/

/-- `Papers.arxiv_2309_14583.scalarSIRField β γ` is smooth ($C^n$ for every $n$, including
$\infty$). -/
theorem contDiff_scalarSIRField (β γ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (scalarSIRField β γ) :=
  (((contDiff_const.mul contDiff_fst).mul contDiff_snd).prodMk
    (((contDiff_const.mul contDiff_fst).sub contDiff_const).mul contDiff_snd))

/-- `Papers.arxiv_2309_14583.scalarSIRField β γ` is locally Lipschitz on
$\mathbb{R} \times \mathbb{R}$. -/
theorem locallyLipschitz_scalarSIRField (β γ : ℝ) :
    LocallyLipschitz (scalarSIRField β γ) := fun z ↦
  let ⟨K, U, hU, hK⟩ := (contDiff_scalarSIRField β γ (n := 1)).contDiffAt (x := z)
    |>.exists_lipschitzOnWith
  ⟨K, U, hU, hK⟩

/-- `Papers.arxiv_2309_14583.scalarSIRField β γ` is locally Lipschitz on any subset
$\Omega \subseteq \mathbb{R}^2$. -/
theorem locallyLipschitzOn_scalarSIRField (β γ : ℝ) (Ω : Set (ℝ × ℝ)) :
    LocallyLipschitzOn Ω (scalarSIRField β γ) :=
  (locallyLipschitz_scalarSIRField β γ).locallyLipschitzOn

/-- Right-half-line derivative of the susceptible coordinate $t \mapsto (z(t))_1$ along a global
forward solution of `Papers.arxiv_2309_14583.scalarSIRField β γ`. -/
theorem hasDerivWithinAt_fst_of_scalarSIR {β γ : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ z₀ z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ (z s).1) (-β * (z t).1 * (z t).2) (Ici 0) t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hz.hasDerivWithinAt ht)

/-- Two-sided derivative of the susceptible coordinate $t \mapsto (z(t))_1$ for $t > 0$ along a
global forward solution of `Papers.arxiv_2309_14583.scalarSIRField β γ`. -/
theorem hasDerivAt_fst_of_scalarSIR {β γ : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ z₀ z) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ (z s).1) (-β * (z t).1 * (z t).2) t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz.hasDerivAt ht)

/-- Right-half-line derivative of the infected coordinate $t \mapsto (z(t))_2$ along a global
forward solution of `Papers.arxiv_2309_14583.scalarSIRField β γ`. -/
theorem hasDerivWithinAt_snd_of_scalarSIR {β γ : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ z₀ z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ (z s).2) ((β * (z t).1 - γ) * (z t).2) (Ici 0) t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hz.hasDerivWithinAt ht)

/-- Two-sided derivative of the infected coordinate $t \mapsto (z(t))_2$ for $t > 0$ along a global
forward solution of `Papers.arxiv_2309_14583.scalarSIRField β γ`. -/
theorem hasDerivAt_snd_of_scalarSIR {β γ : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ z₀ z) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ (z s).2) ((β * (z t).1 - γ) * (z t).2) t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz.hasDerivAt ht)

/-- Right-half-line derivative of the combined susceptible-plus-infected mass
$t \mapsto (z(t))_1 + (z(t))_2$ along a global forward solution of
`Papers.arxiv_2309_14583.scalarSIRField β γ`. -/
theorem hasDerivWithinAt_sum_of_scalarSIR {β γ : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ z₀ z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ (z s).1 + (z s).2) (-γ * (z t).2) (Ici 0) t :=
  ((hasDerivWithinAt_fst_of_scalarSIR hz ht).add
    (hasDerivWithinAt_snd_of_scalarSIR hz ht)).congr_deriv (by ring)

/-- Two-sided derivative of $t \mapsto (z(t))_1 + (z(t))_2$ for $t > 0$ along a global forward
solution of `Papers.arxiv_2309_14583.scalarSIRField β γ`. -/
theorem hasDerivAt_sum_of_scalarSIR {β γ : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ z₀ z) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ (z s).1 + (z s).2) (-γ * (z t).2) t :=
  ((hasDerivAt_fst_of_scalarSIR hz ht).add
    (hasDerivAt_snd_of_scalarSIR hz ht)).congr_deriv (by ring)

/-- Coordinatewise characterization of global forward solutions of
`Papers.arxiv_2309_14583.scalarSIRField β γ` on `Set.univ`, enabling aggregate scalar SIR
reductions without unfolding `Papers.arxiv_2309_14583.scalarSIRField`. -/
theorem isGlobalForwardODESol_scalarSIRField_iff {β γ : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ} :
    IsGlobalForwardODESol (scalarSIRField β γ) univ z₀ z ↔
      z 0 = z₀ ∧ ∀ t ∈ Ici 0,
        HasDerivWithinAt (fun s ↦ (z s).1) (-β * (z t).1 * (z t).2) (Ici 0) t ∧
        HasDerivWithinAt (fun s ↦ (z s).2) ((β * (z t).1 - γ) * (z t).2) (Ici 0) t := by
  rw [isGlobalForwardODESol_iff]
  refine ⟨fun ⟨h0, _, hd⟩ ↦ ⟨h0, fun t ht ↦ ?_⟩, fun ⟨h0, hd⟩ ↦ ⟨h0, fun _ _ ↦ mem_univ _, ?_⟩⟩
  · have hsol : IsGlobalForwardODESol (scalarSIRField β γ) univ z₀ z :=
      ⟨h0, fun _ _ ↦ mem_univ _, hd⟩
    exact ⟨hasDerivWithinAt_fst_of_scalarSIR hsol ht, hasDerivWithinAt_snd_of_scalarSIR hsol ht⟩
  · intro t ht
    exact (hd t ht).1.prodMk (hd t ht).2

/-- Constructor building
`ODE.IsGlobalForwardODESol (Papers.arxiv_2309_14583.scalarSIRField β γ) Set.univ (x 0, y 0)`
directly from scalar derivative hypotheses on `x` and `y`. -/
theorem isGlobalForwardODESol_scalarSIRField_of_coords {β γ : ℝ} {x y : ℝ → ℝ}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (-β * x t * y t) (Ici 0) t)
    (hy : ∀ t ≥ 0, HasDerivWithinAt y ((β * x t - γ) * y t) (Ici 0) t) :
    IsGlobalForwardODESol (scalarSIRField β γ) univ (x 0, y 0) (fun t ↦ (x t, y t)) :=
  isGlobalForwardODESol_scalarSIRField_iff.mpr ⟨rfl, fun t ht ↦ ⟨hx t ht, hy t ht⟩⟩

private lemma local_fst_eq_mul_exp {β γ T : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : IsLocalForwardODESol (scalarSIRField β γ) univ z₀ T z) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (z t).1 = z₀.1 * Real.exp (∫ u in 0..t, -β * (z u).2) := by
  have hg : ContinuousOn (fun u ↦ -β * (z u).2) (Icc 0 T) :=
    continuousOn_const.mul (continuous_snd.comp_continuousOn hz.continuousOn)
  have hd : ∀ u ∈ Icc 0 T,
      HasDerivWithinAt (fun s ↦ (z s).1) ((-β * (z u).2) • (z u).1) (Icc 0 T) u := fun u hu ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u
      (hz.hasDerivWithinAt hu)).congr_deriv
      (by simp only [ContinuousLinearMap.coe_fst', scalarSIRField_fst, smul_eq_mul]; ring)
  simpa only [hz.apply_zero, smul_eq_mul, mul_comm] using
    TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc hg hd
      ⟨le_rfl, hz.nonneg⟩ ht

private lemma local_snd_eq_mul_exp {β γ T : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : IsLocalForwardODESol (scalarSIRField β γ) univ z₀ T z) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (z t).2 = z₀.2 * Real.exp (∫ u in 0..t, (β * (z u).1 - γ)) := by
  have hg : ContinuousOn (fun u ↦ β * (z u).1 - γ) (Icc 0 T) :=
    (continuousOn_const.mul (continuous_fst.comp_continuousOn hz.continuousOn)).sub
      continuousOn_const
  have hd : ∀ u ∈ Icc 0 T,
      HasDerivWithinAt (fun s ↦ (z s).2) ((β * (z u).1 - γ) • (z u).2) (Icc 0 T) u := fun u hu ↦
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u (hz.hasDerivWithinAt hu)
  simpa only [hz.apply_zero, smul_eq_mul, mul_comm] using
    TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc hg hd
      ⟨le_rfl, hz.nonneg⟩ ht

private lemma local_trap_nonneg_quadrant {β γ T : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hγ : 0 ≤ γ) (hx₀ : 0 ≤ z₀.1) (hy₀ : 0 ≤ z₀.2)
    (hz : IsLocalForwardODESol (scalarSIRField β γ) univ z₀ T z) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ (z t).1 ∧ 0 ≤ (z t).2 ∧ (z t).1 + (z t).2 ≤ z₀.1 + z₀.2 := by
  have hx_nn : ∀ u ∈ Icc 0 T, 0 ≤ (z u).1 := fun u hu ↦ by
    rw [local_fst_eq_mul_exp hz hu]; exact mul_nonneg hx₀ (Real.exp_nonneg _)
  have hy_nn : ∀ u ∈ Icc 0 T, 0 ≤ (z u).2 := fun u hu ↦ by
    rw [local_snd_eq_mul_exp hz hu]; exact mul_nonneg hy₀ (Real.exp_nonneg _)
  have hsum_anti : AntitoneOn (fun s ↦ (z s).1 + (z s).2) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      ((continuous_fst.comp_continuousOn hz.continuousOn).add
        (continuous_snd.comp_continuousOn hz.continuousOn))
      (f' := fun s ↦ -γ * (z s).2) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hz.hasDerivAt hs)
      have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hz.hasDerivAt hs)
      exact ((h1.add h2).congr_deriv (by
        simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          scalarSIRField_fst, scalarSIRField_snd]; ring)).hasDerivWithinAt
    · rw [interior_Icc] at hs; nlinarith [hy_nn s (Ioo_subset_Icc_self hs)]
  have hle := hsum_anti ⟨le_rfl, hz.nonneg⟩ ht ht.1
  dsimp only at hle; rw [hz.apply_zero] at hle
  exact ⟨hx_nn t ht, hy_nn t ht, hle⟩

/-- Global forward existence, trapping, and uniqueness for `scalarSIRField β γ` starting at any
state $z_0$ in the nonnegative quadrant $\{z \in \mathbb{R}^2 \mid 0 \le z_1 \land 0 \le z_2\}$
when $\gamma \ge 0$. -/
theorem existsUnique_globalForwardODESol_scalarSIRField {β γ : ℝ} {z₀ : ℝ × ℝ}
    (hγ : 0 ≤ γ) (hz₀ : z₀ ∈ {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2}) :
    ∃ z : ℝ → ℝ × ℝ, IsGlobalForwardODESol (scalarSIRField β γ) univ z₀ z ∧
      (∀ t ∈ Ici 0, 0 ≤ (z t).1 ∧ 0 ≤ (z t).2 ∧ (z t).1 + (z t).2 ≤ z₀.1 + z₀.2) ∧
      ∀ w : ℝ → ℝ × ℝ, IsGlobalForwardODESol (scalarSIRField β γ) univ z₀ w →
        EqOn w z (Ici 0) :=
  existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
    (locallyLipschitzOn_scalarSIRField β γ univ) (isCompact_nonneg_sum_le (z₀.1 + z₀.2))
    (subset_univ _) ⟨hz₀.1, hz₀.2, le_rfl⟩
    (fun _ _ _ hx _ ht ↦ local_trap_nonneg_quadrant hγ hz₀.1 hz₀.2 hx ht)

/-- Unconditional existence of an initial-state-preserving curve that is a global forward ODE
solution of `Papers.arxiv_2309_14583.scalarSIRField β γ` whenever one exists. -/
theorem exists_globalForwardODESol_or_init_scalarSIRField (β γ : ℝ) (z₀ : ℝ × ℝ) :
    ∃ z : ℝ → ℝ × ℝ, z 0 = z₀ ∧
      ((∃ w, IsGlobalForwardODESol (scalarSIRField β γ) univ z₀ w) →
        IsGlobalForwardODESol (scalarSIRField β γ) univ z₀ z) := by
  by_cases h : ∃ w, IsGlobalForwardODESol (scalarSIRField β γ) univ z₀ w
  · obtain ⟨w, hw⟩ := h; exact ⟨w, hw.apply_zero, fun _ ↦ hw⟩
  · exact ⟨fun _ ↦ z₀, rfl, fun hex ↦ (h hex).elim⟩

/-- Canonical global forward trajectory of `Papers.arxiv_2309_14583.scalarSIRField β γ` starting at
`z₀` (agreeing with the unique global forward solution on $[0, \infty)$ whenever one exists, and
defaulting to a curve with initial value `z₀` otherwise). -/
noncomputable def scalarSIRSol (β γ : ℝ) (z₀ : ℝ × ℝ) : ℝ → ℝ × ℝ :=
  (exists_globalForwardODESol_or_init_scalarSIRField β γ z₀).choose

/-- Defining equality for `Papers.arxiv_2309_14583.scalarSIRSol`. -/
theorem scalarSIRSol_def (β γ : ℝ) (z₀ : ℝ × ℝ) :
    scalarSIRSol β γ z₀ =
      (exists_globalForwardODESol_or_init_scalarSIRField β γ z₀).choose := rfl

@[simp, grind =] theorem scalarSIRSol_zero (β γ : ℝ) (z₀ : ℝ × ℝ) :
    scalarSIRSol β γ z₀ 0 = z₀ :=
  (exists_globalForwardODESol_or_init_scalarSIRField β γ z₀).choose_spec.1

/-- Any global forward solution `z` of `Papers.arxiv_2309_14583.scalarSIRField β γ` starting at
`z₀` agrees with `Papers.arxiv_2309_14583.scalarSIRSol β γ z₀` on $[0, \infty)$. -/
theorem eqOn_scalarSIRSol_of_isGlobalForwardODESol {β γ : ℝ} {z₀ : ℝ × ℝ} {z : ℝ → ℝ × ℝ}
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ z₀ z) :
    EqOn z (scalarSIRSol β γ z₀) (Ici 0) :=
  eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_scalarSIRField β γ univ) hz
    ((exists_globalForwardODESol_or_init_scalarSIRField β γ z₀).choose_spec.2 ⟨z, hz⟩)

/-- For $\gamma \ge 0$ and $z_0$ in the nonnegative quadrant,
`Papers.arxiv_2309_14583.scalarSIRSol β γ z₀` is a global forward ODE solution of
`Papers.arxiv_2309_14583.scalarSIRField β γ`. -/
theorem isGlobalForwardODESol_scalarSIRSol {β γ : ℝ} {z₀ : ℝ × ℝ}
    (hγ : 0 ≤ γ) (hx₀ : 0 ≤ z₀.1) (hy₀ : 0 ≤ z₀.2) :
    IsGlobalForwardODESol (scalarSIRField β γ) univ z₀ (scalarSIRSol β γ z₀) := by
  obtain ⟨z, hz, _, _⟩ := existsUnique_globalForwardODESol_scalarSIRField (β := β) hγ ⟨hx₀, hy₀⟩
  exact (exists_globalForwardODESol_or_init_scalarSIRField β γ z₀).choose_spec.2 ⟨z, hz⟩

/-! ### 3. Exponential Identities, Positivity, Monotonicity, and Asymptotic Convergence -/

/-- Exact integrating-factor representation of the susceptible trajectory:
$(z(t))_1 = (z(0))_1 \exp(-\beta \int_0^t (z(u))_2\,du)$ for all $t \ge 0$. -/
theorem scalarSIR_fst_eq_mul_exp_neg_integral {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) {t : ℝ} (ht : 0 ≤ t) :
    (z t).1 = (z 0).1 * Real.exp (-β * ∫ u in 0..t, (z u).2) := by
  have h := local_fst_eq_mul_exp (hz.restrict_Icc ht) ⟨ht, le_rfl⟩
  rwa [intervalIntegral.integral_const_mul] at h

/-- Exact integrating-factor representation of the infected trajectory:
$(z(t))_2 = (z(0))_2 \exp(\int_0^t (\beta (z(u))_1 - \gamma)\,du)$ for all $t \ge 0$. -/
theorem scalarSIR_snd_eq_mul_exp_integral {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) {t : ℝ} (ht : 0 ≤ t) :
    (z t).2 = (z 0).2 * Real.exp (∫ u in 0..t, (β * (z u).1 - γ)) :=
  local_snd_eq_mul_exp (hz.restrict_Icc ht) ⟨ht, le_rfl⟩

/-- Nonnegativity preservation for the susceptible fraction $(z(t))_1$ on $[0, \infty)$. -/
theorem scalarSIR_fst_nonneg {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hx₀ : 0 ≤ (z 0).1) (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    ∀ t ≥ 0, 0 ≤ (z t).1 := fun t ht ↦ by
  rw [scalarSIR_fst_eq_mul_exp_neg_integral hz ht]; exact mul_nonneg hx₀ (Real.exp_nonneg _)

/-- Strict positivity preservation for the susceptible fraction $(z(t))_1$ on $[0, \infty)$
whenever $(z(0))_1 > 0$. -/
theorem scalarSIR_fst_pos {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hx₀ : 0 < (z 0).1) (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    ∀ t ≥ 0, 0 < (z t).1 := fun t ht ↦ by
  rw [scalarSIR_fst_eq_mul_exp_neg_integral hz ht]; exact mul_pos hx₀ (Real.exp_pos _)

/-- If $(z(0))_1 = 0$, then $(z(t))_1 = 0$ for all $t \ge 0$. -/
theorem scalarSIR_fst_eq_zero {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hx₀ : (z 0).1 = 0) (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    ∀ t ≥ 0, (z t).1 = 0 := fun t ht ↦ by
  rw [scalarSIR_fst_eq_mul_exp_neg_integral hz ht, hx₀, zero_mul]

/-- Nonnegativity preservation for the infected fraction $(z(t))_2$ on $[0, \infty)$. -/
theorem scalarSIR_snd_nonneg {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hy₀ : 0 ≤ (z 0).2) (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    ∀ t ≥ 0, 0 ≤ (z t).2 := fun t ht ↦ by
  rw [scalarSIR_snd_eq_mul_exp_integral hz ht]; exact mul_nonneg hy₀ (Real.exp_nonneg _)

/-- Strict positivity preservation for the infected fraction $(z(t))_2$ on $[0, \infty)$ whenever
$(z(0))_2 > 0$. -/
theorem scalarSIR_snd_pos {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hy₀ : 0 < (z 0).2) (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    ∀ t ≥ 0, 0 < (z t).2 := fun t ht ↦ by
  rw [scalarSIR_snd_eq_mul_exp_integral hz ht]; exact mul_pos hy₀ (Real.exp_pos _)

/-- Any global forward solution with zero initial infected fraction $(z(0))_2 = 0$ remains constant
at $z(0)$ for all $t \ge 0$. -/
theorem scalarSIR_eq_init_of_snd_eq_zero {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hy₀ : (z 0).2 = 0) (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    ∀ t ≥ 0, z t = z 0 := fun t ht ↦ by
  have hc : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) (fun _ ↦ z 0) := by
    refine ⟨rfl, fun _ _ ↦ mem_univ _, fun s _ ↦ ?_⟩
    have hf0 : scalarSIRField β γ (z 0) = 0 := by
      rw [← Prod.mk.eta (p := z 0), hy₀]; exact scalarSIRField_zero_right ..
    rw [hf0]
    exact hasDerivWithinAt_const s (Ici 0) (z 0)
  exact eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_scalarSIRField β γ univ) hz hc ht

/-- For $\beta > 0$, $(z(0))_1 > 0$, and $(z(0))_2 \ge 0$, the susceptible coordinate
$t \mapsto (z(t))_1$ is antitone on $[0, \infty)$. -/
theorem scalarSIR_fst_antitoneOn {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hβ : 0 < β) (hx₀ : 0 < (z 0).1) (hy₀ : 0 ≤ (z 0).2)
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    AntitoneOn (fun t ↦ (z t).1) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (continuous_fst.comp_continuousOn hz.continuousOn)
    (f' := fun t ↦ -β * (z t).1 * (z t).2) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    exact (hasDerivAt_fst_of_scalarSIR hz ht).hasDerivWithinAt
  · rw [interior_Ici] at ht
    have hx_t := (scalarSIR_fst_pos hx₀ hz t ht.le).le
    have hy_t := scalarSIR_snd_nonneg hy₀ hz t ht.le
    have hmul : 0 ≤ β * (z t).1 * (z t).2 := mul_nonneg (mul_nonneg hβ.le hx_t) hy_t
    linarith

/-- For $\beta > 0$, $(z(0))_1 > 0$, and $(z(0))_2 > 0$, the susceptible coordinate
$t \mapsto (z(t))_1$ is strictly decreasing on $[0, \infty)$. -/
theorem scalarSIR_fst_strictAntiOn {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hβ : 0 < β) (hx₀ : 0 < (z 0).1) (hy₀ : 0 < (z 0).2)
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    StrictAntiOn (fun t ↦ (z t).1) (Ici 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
    (continuous_fst.comp_continuousOn hz.continuousOn)
    (f' := fun t ↦ -β * (z t).1 * (z t).2) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    exact (hasDerivAt_fst_of_scalarSIR hz ht).hasDerivWithinAt
  · rw [interior_Ici] at ht
    have hpos : 0 < β * (z t).1 * (z t).2 :=
      mul_pos (mul_pos hβ (scalarSIR_fst_pos hx₀ hz t ht.le)) (scalarSIR_snd_pos hy₀ hz t ht.le)
    linarith

/-- For $\gamma > 0$ and $(z(0))_2 \ge 0$, the combined fraction $t \mapsto (z(t))_1 + (z(t))_2$
is antitone on $[0, \infty)$. -/
theorem scalarSIR_sum_antitoneOn {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hγ : 0 < γ) (hy₀ : 0 ≤ (z 0).2)
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    AntitoneOn (fun t ↦ (z t).1 + (z t).2) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    ((continuous_fst.comp_continuousOn hz.continuousOn).add
      (continuous_snd.comp_continuousOn hz.continuousOn))
    (f' := fun t ↦ -γ * (z t).2) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    exact (hasDerivAt_sum_of_scalarSIR hz ht).hasDerivWithinAt
  · rw [interior_Ici] at ht
    have hy_t := scalarSIR_snd_nonneg hy₀ hz t ht.le
    nlinarith

/-- For $\gamma \ge 0$, `Papers.arxiv_2309_14583.scalarSIRStateSpace` is positively invariant under
`Papers.arxiv_2309_14583.scalarSIRField β γ`. -/
theorem isPositivelyInvariant_scalarSIRStateSpace {β γ : ℝ} (hγ : 0 ≤ γ) :
    IsPositivelyInvariant (scalarSIRField β γ) scalarSIRStateSpace := by
  rw [isPositivelyInvariant_iff]
  intro z hz hz0 t ht
  rw [mem_scalarSIRStateSpace_iff] at hz0 ⊢
  have htrap := local_trap_nonneg_quadrant hγ hz0.1 hz0.2.1 (hz.restrict_Icc ht) ⟨ht, le_rfl⟩
  exact ⟨htrap.1, htrap.2.1, htrap.2.2.trans hz0.2.2⟩

/-- Any global forward trajectory starting with $0 \le (z(0))_1 \le 1 - (z(0))_2 \le 1$ and
$\gamma \ge 0$ remains in `Papers.arxiv_2309_14583.scalarSIRStateSpace` for all $t \ge 0$. -/
theorem mem_scalarSIRStateSpace_of_init {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hγ : 0 ≤ γ) (hx₀ : 0 ≤ (z 0).1) (hxy₀ : (z 0).1 ≤ 1 - (z 0).2) (hy₀_le : 1 - (z 0).2 ≤ 1)
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    ∀ t ≥ 0, z t ∈ scalarSIRStateSpace :=
  isPositivelyInvariant_scalarSIRStateSpace hγ z hz
    (mem_scalarSIRStateSpace_iff_sub.mpr ⟨hx₀, hxy₀, hy₀_le⟩)

/-! ### 4. Conservation of the Logarithmic Invariant and Asymptotic Limits -/

/-- Conservation of `Papers.arxiv_2309_14583.scalarSIRInvariant β γ` along any global forward
trajectory with positive
initial susceptible state $(z(0))_1 > 0$ (no upper bound on $(z(0))_1 + (z(0))_2$ required). -/
theorem scalarSIRInvariant_eq_init_of_pos {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hx₀ : 0 < (z 0).1)
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    ∀ t ≥ 0, scalarSIRInvariant β γ (z t) = scalarSIRInvariant β γ (z 0) := by
  let V : ℝ → ℝ := fun s ↦ scalarSIRInvariant β γ (z s)
  have hV_cont : ContinuousOn V (Ici 0) := by
    refine ((continuousOn_const.mul ((continuous_fst.comp_continuousOn hz.continuousOn).add
      (continuous_snd.comp_continuousOn hz.continuousOn))).sub
      (continuousOn_const.mul ?_))
    exact ContinuousOn.log (continuous_fst.comp_continuousOn hz.continuousOn)
      fun s hs ↦ (scalarSIR_fst_pos hx₀ hz s hs).ne'
  have hV_deriv : ∀ s ∈ interior (Ici (0 : ℝ)), HasDerivWithinAt V 0 (interior (Ici 0)) s := by
    intro s hs
    rw [interior_Ici] at hs
    have hx_pos : 0 < (z s).1 := scalarSIR_fst_pos hx₀ hz s hs.le
    have hsum_d := hasDerivAt_sum_of_scalarSIR hz hs
    have hlog_d : HasDerivAt (fun u ↦ Real.log (z u).1)
        ((-β * (z s).1 * (z s).2) / (z s).1) s :=
      (hasDerivAt_fst_of_scalarSIR hz hs).log hx_pos.ne'
    have hVd : HasDerivAt V 0 s :=
      ((hsum_d.const_mul β).sub (hlog_d.const_mul γ)).congr_deriv
        (by field_simp [hx_pos.ne']; ring)
    rw [interior_Ici]
    exact hVd.hasDerivWithinAt
  have hmono : MonotoneOn V (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hV_cont hV_deriv fun _ _ ↦ le_rfl
  have hanti : AntitoneOn V (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hV_cont hV_deriv fun _ _ ↦ le_rfl
  intro t ht
  exact le_antisymm (hanti self_mem_Ici ht ht) (hmono self_mem_Ici ht ht)

/-- Positivity, mass bound, and conservation of `Papers.arxiv_2309_14583.scalarSIRInvariant β γ`
along any global
forward trajectory with $\gamma > 0$, $(z(0))_1 > 0$, and $(z(0))_2 \ge 0$. -/
theorem scalarSIRInvariant_eq_init_of_nonneg {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hγ : 0 < γ) (hx₀ : 0 < (z 0).1) (hy₀ : 0 ≤ (z 0).2)
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    ∀ t ≥ 0, 0 < (z t).1 ∧ 0 ≤ (z t).2 ∧ (z t).1 + (z t).2 ≤ (z 0).1 + (z 0).2 ∧
      scalarSIRInvariant β γ (z t) = scalarSIRInvariant β γ (z 0) := fun t ht ↦
  ⟨scalarSIR_fst_pos hx₀ hz t ht, scalarSIR_snd_nonneg hy₀ hz t ht,
    scalarSIR_sum_antitoneOn hγ hy₀ hz self_mem_Ici ht ht,
    scalarSIRInvariant_eq_init_of_pos hx₀ hz t ht⟩

/-- Normalized state-space invariance, susceptible monotonicity, and conservation of the
logarithmic invariant $\beta(x + y) - \gamma \log x$ for initial states satisfying
$0 < x(0) \le 1 - y(0) \le 1$. -/
theorem scalarSIRInvariant_eq_init {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hβ : 0 < β) (hγ : 0 < γ)
    (hx₀ : 0 < (z 0).1) (hxy₀ : (z 0).1 ≤ 1 - (z 0).2) (hy₀_le : 1 - (z 0).2 ≤ 1)
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    ∀ t ≥ 0, z t ∈ scalarSIRStateSpace ∧ (z t).1 ≤ (z 0).1 ∧
      scalarSIRInvariant β γ (z t) = scalarSIRInvariant β γ (z 0) := fun t ht ↦
  ⟨mem_scalarSIRStateSpace_of_init hγ.le hx₀.le hxy₀ hy₀_le hz t ht,
    scalarSIR_fst_antitoneOn hβ hx₀ (by linarith) hz self_mem_Ici ht ht,
    scalarSIRInvariant_eq_init_of_pos hx₀ hz t ht⟩

private lemma exists_tendsto_of_antitoneOn_Ici {f : ℝ → ℝ} {c : ℝ}
    (hanti : AntitoneOn f (Ici 0)) (hlow : ∀ t ≥ 0, c ≤ f t) :
    ∃ L : ℝ, c ≤ L ∧ L ≤ f 0 ∧ (∀ t ≥ 0, L ≤ f t) ∧ Tendsto f atTop (𝓝 L) := by
  let g : ℝ → ℝ := fun t ↦ f (max t 0)
  have hg_anti : Antitone g := fun a b hab ↦
    hanti (le_max_right _ _) (le_max_right _ _) (max_le_max_right 0 hab)
  have hbdd : BddBelow (range g) := ⟨c, by rintro _ ⟨t, rfl⟩; exact hlow _ (le_max_right _ _)⟩
  have hlim_g : Tendsto g atTop (𝓝 (⨅ t, g t)) := tendsto_atTop_ciInf hg_anti hbdd
  have hlim_f : Tendsto f atTop (𝓝 (⨅ t, g t)) :=
    hlim_g.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simp [g, max_eq_left ht])
  refine ⟨⨅ t, g t, le_ciInf fun t ↦ hlow _ (le_max_right _ _),
    (ciInf_le hbdd 0).trans_eq (by simp [g]), fun t ht ↦ ?_, hlim_f⟩
  exact (ciInf_le hbdd t).trans_eq (by simp [g, max_eq_left ht])

/-- For $\beta > 0$, $\gamma > 0$, $(z(0))_1 > 0$, and $(z(0))_2 \ge 0$, the susceptible coordinate
converges to a strictly positive limit $x^* \in (0, (z(0))_1]$ and the infected coordinate
converges to $0$ as $t \to +\infty$. -/
theorem scalarSIR_exists_tendsto_atTop {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hx₀ : 0 < (z 0).1) (hy₀ : 0 ≤ (z 0).2)
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    ∃ xStar > 0, xStar ≤ (z 0).1 ∧
      Tendsto (fun t ↦ (z t).1) atTop (𝓝 xStar) ∧
      Tendsto (fun t ↦ (z t).2) atTop (𝓝 0) := by
  let V₀ : ℝ := scalarSIRInvariant β γ (z 0); let c : ℝ := Real.exp (-V₀ / γ)
  have hx_low : ∀ t ≥ 0, c ≤ (z t).1 := fun t ht ↦ by
    have hinv := scalarSIRInvariant_eq_init_of_pos hx₀ hz t ht
    rw [scalarSIRInvariant_apply] at hinv
    have hx_t : 0 < (z t).1 := scalarSIR_fst_pos hx₀ hz t ht
    have hy_t : 0 ≤ (z t).2 := scalarSIR_snd_nonneg hy₀ hz t ht
    have hpos_sum : 0 ≤ β * ((z t).1 + (z t).2) := mul_nonneg hβ.le (by linarith)
    have hlog_ge : -V₀ / γ ≤ Real.log (z t).1 := by rw [div_le_iff₀ hγ]; linarith
    exact (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log hx_t)
  obtain ⟨xStar, hcx, hx_le, _, hx_lim⟩ :=
    exists_tendsto_of_antitoneOn_Ici (scalarSIR_fst_antitoneOn hβ hx₀ hy₀ hz) hx_low
  obtain ⟨sStar, _, _, _, hs_lim⟩ :=
    exists_tendsto_of_antitoneOn_Ici (scalarSIR_sum_antitoneOn hγ hy₀ hz)
      fun t ht ↦ add_nonneg (scalarSIR_fst_pos hx₀ hz t ht).le (scalarSIR_snd_nonneg hy₀ hz t ht)
  let yStar : ℝ := sStar - xStar
  have hy_lim : Tendsto (fun t ↦ (z t).2) atTop (𝓝 yStar) := by
    simpa only [add_sub_cancel_left] using hs_lim.sub hx_lim
  have hyStar_nn : 0 ≤ yStar := ge_of_tendsto hy_lim (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact scalarSIR_snd_nonneg hy₀ hz t ht)
  have hyStar_zero : yStar = 0 := by
    by_contra hne
    have hyStar_pos : 0 < yStar := lt_of_le_of_ne hyStar_nn (Ne.symm hne)
    obtain ⟨T, hT_ge, hT⟩ : ∃ T ≥ (0 : ℝ), ∀ t ≥ T, yStar / 2 ≤ (z t).2 := by
      obtain ⟨T, hT0⟩ := Filter.eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and
        ((tendsto_order.1 hy_lim).1 (yStar / 2) (half_lt_self hyStar_pos)))
      exact ⟨T, (hT0 T le_rfl).1, fun t ht ↦ (hT0 t ht).2.le⟩
    let s : ℝ → ℝ := fun t ↦ (z t).1 + (z t).2
    let t₁ : ℝ := T + (s T + 1) / (γ * (yStar / 2))
    have hγy : 0 < γ * (yStar / 2) := mul_pos hγ (half_pos hyStar_pos)
    have hsT_nn : 0 ≤ s T :=
      add_nonneg (scalarSIR_fst_pos hx₀ hz T hT_ge).le (scalarSIR_snd_nonneg hy₀ hz T hT_ge)
    have ht₁_gt : T < t₁ := lt_add_of_pos_right T (div_pos (by linarith) hγy)
    have hmvt : s t₁ - s T ≤ -(γ * (yStar / 2)) * (t₁ - T) :=
      (convex_Icc T t₁).image_sub_le_mul_sub_of_deriv_le (f := s)
        (((continuous_fst.comp_continuousOn hz.continuousOn).add
          (continuous_snd.comp_continuousOn hz.continuousOn)).mono fun _ hu ↦ hT_ge.trans hu.1)
        (fun u hu ↦ by
          rw [interior_Icc] at hu
          exact (hasDerivAt_sum_of_scalarSIR hz
            (hT_ge.trans_lt hu.1)).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          rw [interior_Icc] at hu
          rw [(hasDerivAt_sum_of_scalarSIR hz (hT_ge.trans_lt hu.1)).deriv]
          nlinarith [hT u hu.1.le])
        T ⟨le_rfl, ht₁_gt.le⟩ t₁ ⟨ht₁_gt.le, le_rfl⟩ ht₁_gt.le
    have hcalc : -(γ * (yStar / 2)) * (t₁ - T) = -(s T + 1) := by
      dsimp [t₁]; field_simp [hγy.ne']; ring
    have hst₁_nn : 0 ≤ s t₁ :=
      add_nonneg (scalarSIR_fst_pos hx₀ hz t₁ (hT_ge.trans ht₁_gt.le)).le
        (scalarSIR_snd_nonneg hy₀ hz t₁ (hT_ge.trans ht₁_gt.le))
    linarith
  rw [hyStar_zero] at hy_lim
  exact ⟨xStar, (Real.exp_pos _).trans_le hcx, hx_le, hx_lim, hy_lim⟩

/-! ### 5. Limiting Susceptible Equation, Root Uniqueness, Sharpness, and Counterexample -/

/-- For $\beta > 0$ and any $\gamma \in \mathbb{R}$, the function
$x \mapsto \beta x - \gamma \log x$ is strictly decreasing on $(0, \gamma / \beta]$. -/
theorem strictAntiOn_scalarSIRLog_Ioc {β γ : ℝ} (hβ : 0 < β) :
    StrictAntiOn (fun x ↦ β * x - γ * Real.log x) (Ioc 0 (γ / β)) := by
  have hcont : ContinuousOn (fun x ↦ β * x - γ * Real.log x) (Ioc 0 (γ / β)) :=
    (continuousOn_const.mul continuousOn_id).sub
      (continuousOn_const.mul (ContinuousOn.log continuousOn_id fun x hx ↦ hx.1.ne'))
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioc 0 (γ / β)) hcont
    (f' := fun x ↦ β - γ * x⁻¹) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Ioc] at hx
    exact (((hasDerivAt_id x).const_mul β).sub
      ((Real.hasDerivAt_log hx.1.ne').const_mul γ)).congr_deriv (by ring) |>.hasDerivWithinAt
  · rw [interior_Ioc] at hx
    have hlt : β * x < γ := (lt_div_iff₀' hβ).mp hx.2
    have hsub : (β * x - γ) / x < 0 := div_neg_of_neg_of_pos (by linarith) hx.1
    have heq : β - γ * x⁻¹ = (β * x - γ) / x := by field_simp [hx.1.ne']
    linarith

/-- For $\beta > 0$ and $\gamma > 0$, the function $x \mapsto \beta x - \gamma \log x$ is strictly
increasing on $[\gamma / \beta, \infty)$. -/
theorem strictMonoOn_scalarSIRLog_Ici {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    StrictMonoOn (fun x ↦ β * x - γ * Real.log x) (Ici (γ / β)) := by
  have hratio_pos : 0 < γ / β := div_pos hγ hβ
  have hcont : ContinuousOn (fun x ↦ β * x - γ * Real.log x) (Ici (γ / β)) :=
    (continuousOn_const.mul continuousOn_id).sub
      (continuousOn_const.mul (ContinuousOn.log continuousOn_id
        fun x hx ↦ (hratio_pos.trans_le hx).ne'))
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (γ / β)) hcont
    (f' := fun x ↦ β - γ * x⁻¹) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · rw [interior_Ici] at hx
    have hx_pos : 0 < x := hratio_pos.trans hx
    exact (((hasDerivAt_id x).const_mul β).sub
      ((Real.hasDerivAt_log hx_pos.ne').const_mul γ)).congr_deriv (by ring) |>.hasDerivWithinAt
  · rw [interior_Ici] at hx
    have hx_pos : 0 < x := hratio_pos.trans hx
    have hgt : γ < β * x := (div_lt_iff₀' hβ).mp hx
    have hpos : 0 < (β * x - γ) / x := div_pos (by linarith) hx_pos
    have heq : β - γ * x⁻¹ = (β * x - γ) / x := by field_simp [hx_pos.ne']
    linarith

private lemma scalarSIRLog_min_le {β γ x : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hx : 0 < x) :
    β * (γ / β) - γ * Real.log (γ / β) ≤ β * x - γ * Real.log x := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hβ hx) hγ)
  rw [Real.log_div (mul_pos hβ hx).ne' hγ.ne', Real.log_mul hβ.ne' hx.ne'] at hlog
  have hmul : γ * Real.log β + γ * Real.log x - γ * Real.log γ ≤ γ * (β * x / γ - 1) := by
    linarith [mul_le_mul_of_nonneg_left hlog hγ.le]
  have h1 : β * (γ / β) = γ := mul_div_cancel₀ γ hβ.ne'
  have h2 : γ * (β * x / γ - 1) = β * x - γ := by field_simp [hγ.ne']
  have h3 : γ * Real.log (γ / β) = γ * Real.log γ - γ * Real.log β := by
    rw [Real.log_div hγ.ne' hβ.ne']; ring
  linarith

/-- For every $\beta > 0$, $\gamma > 0$, $x_0 > 0$, and $y_0 \ge 0$, the algebraic equation
$\beta x^* - \gamma \log x^* = \beta (x_0 + y_0) - \gamma \log x_0$ admits a unique solution
$x^*$ in $(0, \gamma / \beta]$. -/
theorem existsUnique_scalarSIR_root_Ioc {β γ x₀ y₀ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hx₀ : 0 < x₀) (hy₀ : 0 ≤ y₀) :
    ∃! xStar : ℝ, xStar ∈ Ioc 0 (γ / β) ∧
      β * xStar - γ * Real.log xStar = β * (x₀ + y₀) - γ * Real.log x₀ := by
  let V₀ : ℝ := β * (x₀ + y₀) - γ * Real.log x₀; let f : ℝ → ℝ := fun x ↦ β * x - γ * Real.log x
  have hratio : 0 < γ / β := div_pos hγ hβ
  have hf_right : f (γ / β) ≤ V₀ := by dsimp [f, V₀]; nlinarith [scalarSIRLog_min_le hβ hγ hx₀]
  let a : ℝ := min (γ / β) (Real.exp (-V₀ / γ))
  have ha_pos : 0 < a := lt_min hratio (Real.exp_pos _)
  have hdiv : γ * (-V₀ / γ) = -V₀ := mul_div_cancel₀ (-V₀) hγ.ne'
  have hf_left : V₀ ≤ f a := by
    rcases le_total (γ / β) (Real.exp (-V₀ / γ)) with hle | hle
    · have hlog : Real.log (γ / β) ≤ -V₀ / γ := by
        simpa [Real.log_exp] using Real.log_le_log hratio hle
      rw [show a = γ / β from min_eq_left hle]; dsimp [f]
      nlinarith [mul_le_mul_of_nonneg_left hlog hγ.le, mul_pos hβ hratio]
    · rw [show a = Real.exp (-V₀ / γ) from min_eq_right hle]; dsimp [f]; rw [Real.log_exp]
      nlinarith [mul_pos hβ (Real.exp_pos (-V₀ / γ))]
  have hcont : ContinuousOn f (Icc a (γ / β)) := (continuousOn_const.mul continuousOn_id).sub
    (continuousOn_const.mul
      (ContinuousOn.log continuousOn_id fun _ hx ↦ (ha_pos.trans_le hx.1).ne'))
  obtain ⟨xStar, hx_mem, hx_eq⟩ :=
    intermediate_value_Icc' (min_le_left _ _) hcont ⟨hf_right, hf_left⟩
  have hx_ioc : xStar ∈ Ioc 0 (γ / β) := ⟨ha_pos.trans_le hx_mem.1, hx_mem.2⟩
  exact ⟨xStar, ⟨hx_ioc, hx_eq⟩, fun x' ⟨hx'_ioc, hx'_eq⟩ ↦
    (strictAntiOn_scalarSIRLog_Ioc hβ).injOn hx'_ioc hx_ioc (hx'_eq.trans hx_eq.symm)⟩

/-- Under $\beta > 0$, $\gamma > 0$, $(z(0))_1 > 0$, $(z(0))_2 \ge 0$, and the sharp condition
$(z(0))_2 > 0 \lor \beta (z(0))_1 \le \gamma$, the susceptible trajectory $(z(t))_1$ converges as
$t \to +\infty$ to the unique root $x^* \in (0, \gamma / \beta]$ of
$\beta x^* - \gamma \log x^* = \beta ((z(0))_1 + (z(0))_2) - \gamma \log (z(0))_1$. -/
theorem scalarSIR_tendsto_unique_root_in_Ioc_of_pos_or_le {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hβ : 0 < β) (hγ : 0 < γ)
    (hx₀ : 0 < (z 0).1) (hy₀ : 0 ≤ (z 0).2)
    (hinit : 0 < (z 0).2 ∨ β * (z 0).1 ≤ γ)
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    ∃ xStar ∈ Ioc 0 (γ / β),
      β * xStar - γ * Real.log xStar = β * ((z 0).1 + (z 0).2) - γ * Real.log (z 0).1 ∧
      Tendsto (fun t ↦ (z t).1) atTop (𝓝 xStar) ∧
      ∀ x' ∈ Ioc 0 (γ / β),
        β * x' - γ * Real.log x' = β * ((z 0).1 + (z 0).2) - γ * Real.log (z 0).1 →
        x' = xStar := by
  obtain ⟨xStar, hxStar_pos, hxStar_le_init, hx_lim, hy_lim⟩ :=
    scalarSIR_exists_tendsto_atTop hβ hγ hx₀ hy₀ hz
  have hinv_lim : Tendsto (fun t ↦ scalarSIRInvariant β γ (z t)) atTop
      (𝓝 (β * (xStar + 0) - γ * Real.log xStar)) :=
    ((hx_lim.add hy_lim).const_mul β).sub ((hx_lim.log hxStar_pos.ne').const_mul γ)
  have hinv_const : Tendsto (fun t ↦ scalarSIRInvariant β γ (z t)) atTop
      (𝓝 (scalarSIRInvariant β γ (z 0))) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (scalarSIRInvariant_eq_init_of_pos hx₀ hz t ht).symm)
  have heq : β * xStar - γ * Real.log xStar =
      β * ((z 0).1 + (z 0).2) - γ * Real.log (z 0).1 := by
    simpa only [add_zero, scalarSIRInvariant_apply] using tendsto_nhds_unique hinv_lim hinv_const
  have hxStar_ub : xStar ≤ γ / β := by
    rcases hinit with hy_pos | hle
    · by_contra hgt; push Not at hgt
      have hanti := scalarSIR_fst_antitoneOn hβ hx₀ hy₀ hz
      have hx_ge : ∀ t ≥ 0, xStar ≤ (z t).1 := fun t₀ ht₀ ↦ le_of_tendsto hx_lim (by
        filter_upwards [eventually_ge_atTop (max t₀ 0)] with t ht
        exact hanti ht₀ (le_trans (le_max_right _ _) ht) (le_trans (le_max_left _ _) ht))
      have hy_mono : MonotoneOn (fun t ↦ (z t).2) (Ici 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (continuous_snd.comp_continuousOn hz.continuousOn)
          (f' := fun t ↦ (β * (z t).1 - γ) * (z t).2) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · rw [interior_Ici] at ht; exact (hasDerivAt_snd_of_scalarSIR hz ht).hasDerivWithinAt
        · rw [interior_Ici] at ht
          have hxt : γ < β * (z t).1 :=
            ((div_lt_iff₀' hβ).mp hgt).trans_le (mul_le_mul_of_nonneg_left (hx_ge t ht.le) hβ.le)
          exact mul_nonneg (by linarith) (scalarSIR_snd_nonneg hy₀ hz t ht.le)
      have hy0_le_zero : (z 0).2 ≤ 0 := ge_of_tendsto hy_lim (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hy_mono self_mem_Ici ht ht)
      linarith
    · exact hxStar_le_init.trans ((le_div_iff₀' hβ).mpr hle)
  have hxStar_mem : xStar ∈ Ioc 0 (γ / β) := ⟨hxStar_pos, hxStar_ub⟩
  exact ⟨xStar, hxStar_mem, heq, hx_lim, fun x' hx'_mem hx'_eq ↦
    (strictAntiOn_scalarSIRLog_Ioc hβ).injOn hx'_mem hxStar_mem (hx'_eq.trans heq.symm)⟩

/-- When $\beta > 0$, $\gamma > 0$, $(z(0))_1 > 0$, and $(z(0))_2 > 0$, the susceptible trajectory
$(z(t))_1$ converges as $t \to +\infty$ to the unique root $x^* \in (0, \gamma / \beta]$ of
$\beta x^* - \gamma \log x^* = \beta ((z(0))_1 + (z(0))_2) - \gamma \log (z(0))_1$ (with no upper
bound required on $(z(0))_1 + (z(0))_2$). -/
theorem scalarSIR_tendsto_unique_root_in_Ioc_of_pos {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hx₀ : 0 < (z 0).1) (hy₀ : 0 < (z 0).2)
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    ∃ xStar ∈ Ioc 0 (γ / β),
      β * xStar - γ * Real.log xStar = β * ((z 0).1 + (z 0).2) - γ * Real.log (z 0).1 ∧
      Tendsto (fun t ↦ (z t).1) atTop (𝓝 xStar) ∧
      ∀ x' ∈ Ioc 0 (γ / β),
        β * x' - γ * Real.log x' = β * ((z 0).1 + (z 0).2) - γ * Real.log (z 0).1 → x' = xStar :=
  scalarSIR_tendsto_unique_root_in_Ioc_of_pos_or_le hβ hγ hx₀ hy₀.le (Or.inl hy₀) hz

/-- For initial states in the normalized simplex $0 < (z(0))_1 \le 1 - (z(0))_2 \le 1$ satisfying
$(z(0))_2 > 0 \lor \beta (z(0))_1 \le \gamma$, the trajectory stays in
`Papers.arxiv_2309_14583.scalarSIRStateSpace`
and $(z(t))_1$ converges as $t \to +\infty$ to the unique root $x^* \in (0, \gamma / \beta]$ of
$\beta x^* - \gamma \log x^* = \beta ((z(0))_1 + (z(0))_2) - \gamma \log (z(0))_1$. -/
theorem scalarSIR_tendsto_unique_root_in_Ioc {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hβ : 0 < β) (hγ : 0 < γ)
    (hx₀ : 0 < (z 0).1) (hxy₀ : (z 0).1 ≤ 1 - (z 0).2) (hy₀_le : 1 - (z 0).2 ≤ 1)
    (hinit : 0 < (z 0).2 ∨ β * (z 0).1 ≤ γ)
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    (∀ t ≥ 0, z t ∈ scalarSIRStateSpace) ∧
    ∃ xStar ∈ Ioc 0 (γ / β),
      β * xStar - γ * Real.log xStar = β * ((z 0).1 + (z 0).2) - γ * Real.log (z 0).1 ∧
      Tendsto (fun t ↦ (z t).1) atTop (𝓝 xStar) ∧
      ∀ x' ∈ Ioc 0 (γ / β),
        β * x' - γ * Real.log x' = β * ((z 0).1 + (z 0).2) - γ * Real.log (z 0).1 → x' = xStar :=
  ⟨mem_scalarSIRStateSpace_of_init hγ.le hx₀.le hxy₀ hy₀_le hz,
    scalarSIR_tendsto_unique_root_in_Ioc_of_pos_or_le hβ hγ hx₀ (by linarith) hinit hz⟩

/-- Necessary and sufficient condition for the limiting susceptible state of a trajectory with
$\beta > 0$, $\gamma > 0$, $(z(0))_1 > 0$, and $(z(0))_2 \ge 0$ to lie in $(0, \gamma / \beta]$:
this holds if and only if $(z(0))_2 > 0 \lor \beta (z(0))_1 \le \gamma$. -/
theorem scalarSIR_limit_mem_Ioc_iff {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hx₀ : 0 < (z 0).1) (hy₀ : 0 ≤ (z 0).2)
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    (∃ xStar ∈ Ioc 0 (γ / β), Tendsto (fun t ↦ (z t).1) atTop (𝓝 xStar)) ↔
      (0 < (z 0).2 ∨ β * (z 0).1 ≤ γ) := by
  refine ⟨fun ⟨xStar, hx_mem, hx_lim⟩ ↦ ?_, fun hinit ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    have hy0_eq : (z 0).2 = 0 := le_antisymm hnot.1 hy₀
    have hconst : Tendsto (fun t ↦ (z t).1) atTop (𝓝 (z 0).1) := tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact congrArg Prod.fst (scalarSIR_eq_init_of_snd_eq_zero hy0_eq hz t ht).symm)
    have heq : xStar = (z 0).1 := tendsto_nhds_unique hx_lim hconst
    linarith [(le_div_iff₀' hβ).mp (heq ▸ hx_mem.2), hnot.2]
  · obtain ⟨xStar, hx_mem, _, hx_lim, _⟩ :=
      scalarSIR_tendsto_unique_root_in_Ioc_of_pos_or_le hβ hγ hx₀ hy₀ hinit hz
    exact ⟨xStar, hx_mem, hx_lim⟩

/-- Explicit counterexample when $(z(0))_2 = 0$ and $\beta (z(0))_1 > \gamma$: for $\beta = 2$,
$\gamma = 1$, and $z_0 = (1, 0)$, all inequalities $0 < \beta$, $0 < \gamma$, and
$0 < (z_0)_1 \le 1 - (z_0)_2 \le 1$ hold and a global forward trajectory starting at $z_0$ exists,
yet every global forward trajectory starting at $z_0$ satisfies $z(t) = (1, 0)$ for all $t \ge 0$,
so $(z(t))_1 \to 1 \notin (0, 1 / 2] = (0, \gamma / \beta]$. -/
theorem exists_counterexample_scalarSIR_ii_zero_infected :
    let β : ℝ := 2; let γ : ℝ := 1; let z₀ : ℝ × ℝ := (1, 0)
    0 < β ∧ 0 < γ ∧ 0 < z₀.1 ∧ z₀.1 ≤ 1 - z₀.2 ∧ 1 - z₀.2 ≤ 1 ∧
      (∃ z : ℝ → ℝ × ℝ, IsGlobalForwardODESol (scalarSIRField β γ) univ z₀ z) ∧
      (1 : ℝ) ∉ Ioc 0 (γ / β) ∧
      ∀ z : ℝ → ℝ × ℝ, IsGlobalForwardODESol (scalarSIRField β γ) univ z₀ z →
        (∀ t ≥ 0, z t = (1, 0)) ∧ Tendsto (fun t ↦ (z t).1) atTop (𝓝 1) ∧
        ¬ ∃ xStar ∈ Ioc 0 (γ / β), Tendsto (fun t ↦ (z t).1) atTop (𝓝 xStar) := by
  intro β γ z₀
  have hc : IsGlobalForwardODESol (scalarSIRField β γ) univ z₀ (fun _ ↦ z₀) :=
    ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ by
      rw [show scalarSIRField β γ z₀ = 0 from scalarSIRField_zero_right 2 1 1]
      exact hasDerivWithinAt_const t (Ici 0) z₀⟩
  have hnot_mem : (1 : ℝ) ∉ Ioc 0 (γ / β) := by
    dsimp [β, γ]; rw [mem_Ioc]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨fun _ ↦ z₀, hc⟩,
    hnot_mem, fun z hz ↦ ?_⟩
  have heq : ∀ t ≥ 0, z t = (1, 0) := fun t ht ↦
    eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_scalarSIRField β γ univ) hz hc ht
  have hlim : Tendsto (fun t ↦ (z t).1) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact congrArg Prod.fst (heq t ht).symm)
  refine ⟨heq, hlim, ?_⟩
  rintro ⟨xStar, hx_mem, hx_lim⟩
  exact hnot_mem (tendsto_nhds_unique hlim hx_lim ▸ hx_mem)

/-! ### 6. Unimodality Dichotomy of the Infected Trajectory (Subcritical Decay vs Single Peak) -/

/-- When $\beta > 0$, $(z(0))_1 > 0$, $(z(0))_2 > 0$, and $\beta (z(0))_1 \le \gamma$, the infected
trajectory $t \mapsto (z(t))_2$ is strictly decreasing on $[0, \infty)$ (with no upper bound
required on $(z(0))_1 + (z(0))_2$). -/
theorem scalarSIR_infected_strictAntiOn_of_le_of_pos {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hβ : 0 < β) (hx₀ : 0 < (z 0).1) (hy₀ : 0 < (z 0).2) (hle : β * (z 0).1 ≤ γ)
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    StrictAntiOn (fun t ↦ (z t).2) (Ici 0) := by
  have hx_santi := scalarSIR_fst_strictAntiOn hβ hx₀ hy₀ hz
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
    (continuous_snd.comp_continuousOn hz.continuousOn)
    (f' := fun t ↦ (β * (z t).1 - γ) * (z t).2) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    exact (hasDerivAt_snd_of_scalarSIR hz ht).hasDerivWithinAt
  · rw [interior_Ici] at ht
    have hxt : (z t).1 < (z 0).1 := hx_santi self_mem_Ici ht.le ht
    have hbx : β * (z t).1 < γ := (mul_lt_mul_of_pos_left hxt hβ).trans_le hle
    exact mul_neg_of_neg_of_pos (by linarith) (scalarSIR_snd_pos hy₀ hz t ht.le)

/-- For initial states in the normalized simplex with $0 < (z(0))_1 \le 1 - (z(0))_2$,
$(z(0))_2 > 0$, and $\beta (z(0))_1 \le \gamma$, the trajectory stays in
`Papers.arxiv_2309_14583.scalarSIRStateSpace`
and $t \mapsto (z(t))_2$ is strictly decreasing on $[0, \infty)$. -/
theorem scalarSIR_infected_strictAntiOn_of_le {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hβ : 0 < β) (hx₀ : 0 < (z 0).1) (hxy₀ : (z 0).1 ≤ 1 - (z 0).2)
    (hy₀ : 0 < (z 0).2) (hle : β * (z 0).1 ≤ γ)
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    (∀ t ≥ 0, z t ∈ scalarSIRStateSpace) ∧ StrictAntiOn (fun t ↦ (z t).2) (Ici 0) := by
  have hγ : 0 < γ := (mul_pos hβ hx₀).trans_le hle
  exact ⟨mem_scalarSIRStateSpace_of_init hγ.le hx₀.le hxy₀ (by linarith) hz,
    scalarSIR_infected_strictAntiOn_of_le_of_pos hβ hx₀ hy₀ hle hz⟩

/-- When $\beta > 0$, $\gamma > 0$, $(z(0))_1 > 0$, $(z(0))_2 > 0$, and $\gamma < \beta (z(0))_1$
(with no upper bound required on $(z(0))_1 + (z(0))_2$), there exists a peak time $\hat{t} > 0$ at
which $(z(\hat{t}))_1 = \gamma / \beta$ and
$$(z(\hat{t}))_2 = (z(0))_1 + (z(0))_2 - \frac{\gamma}{\beta} +
  \frac{\gamma}{\beta} \log\frac{\gamma / \beta}{(z(0))_1},$$
such that $t \mapsto (z(t))_2$ is strictly increasing on $[0, \hat{t}]$ and strictly decreasing on
$[\hat{t}, \infty)$. -/
theorem scalarSIR_infected_exists_peak_of_gt_of_pos {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hβ : 0 < β) (hγ : 0 < γ)
    (hx₀ : 0 < (z 0).1) (hy₀ : 0 < (z 0).2) (hgt : γ < β * (z 0).1)
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    ∃ tHat > 0,
      (z tHat).1 = γ / β ∧
      (z tHat).2 = (z 0).1 + (z 0).2 - γ / β + (γ / β) * Real.log ((γ / β) / (z 0).1) ∧
      StrictMonoOn (fun t ↦ (z t).2) (Icc 0 tHat) ∧
      StrictAntiOn (fun t ↦ (z t).2) (Ici tHat) := by
  obtain ⟨xStar, hxStar_mem, heq, hx_lim, _⟩ :=
    scalarSIR_tendsto_unique_root_in_Ioc_of_pos hβ hγ hx₀ hy₀ hz
  have hxStar_lt : xStar < γ / β := lt_of_le_of_ne hxStar_mem.2 fun h_eq ↦ by
    have hmin := scalarSIRLog_min_le hβ hγ hx₀
    rw [h_eq] at heq; nlinarith [mul_pos hβ hy₀]
  have hgb_lt_init : γ / β < (z 0).1 := (div_lt_iff₀' hβ).mpr hgt
  obtain ⟨T, hT_pos, hT_lt⟩ : ∃ T > (0 : ℝ), (z T).1 < γ / β := by
    obtain ⟨T, hT⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      ((tendsto_order.1 hx_lim).2 (γ / β) hxStar_lt)).exists
    exact ⟨T, hT.1, hT.2⟩
  obtain ⟨tHat, htHat_mem, htHat_eq⟩ := intermediate_value_Icc' hT_pos.le
    ((continuous_fst.comp_continuousOn hz.continuousOn).mono Icc_subset_Ici_self)
    ⟨hT_lt.le, hgb_lt_init.le⟩
  change (z tHat).1 = γ / β at htHat_eq
  have htHat_pos : 0 < tHat := lt_of_le_of_ne htHat_mem.1 fun h0 ↦ by
    rw [← h0] at htHat_eq; linarith
  have hyHat_eq :
      (z tHat).2 = (z 0).1 + (z 0).2 - γ / β + (γ / β) * Real.log ((γ / β) / (z 0).1) := by
    have hinv := scalarSIRInvariant_eq_init_of_pos hx₀ hz tHat htHat_mem.1
    rw [scalarSIRInvariant_apply, scalarSIRInvariant_apply, htHat_eq] at hinv
    rw [Real.log_div (div_pos hγ hβ).ne' hx₀.ne']
    have hβ_ne : β ≠ 0 := hβ.ne'
    have hinv_div := congrArg (· / β) hinv
    have hlhs : (β * (γ / β + (z tHat).2) - γ * Real.log (γ / β)) / β =
        γ / β + (z tHat).2 - (γ / β) * Real.log (γ / β) := by field_simp [hβ_ne]
    have hrhs : (β * ((z 0).1 + (z 0).2) - γ * Real.log (z 0).1) / β =
        (z 0).1 + (z 0).2 - (γ / β) * Real.log (z 0).1 := by field_simp [hβ_ne]
    linarith
  have hx_santi := scalarSIR_fst_strictAntiOn hβ hx₀ hy₀ hz
  have hy_smono : StrictMonoOn (fun t ↦ (z t).2) (Icc 0 tHat) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 tHat)
      ((continuous_snd.comp_continuousOn hz.continuousOn).mono Icc_subset_Ici_self)
      (f' := fun t ↦ (β * (z t).1 - γ) * (z t).2) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Icc] at ht; exact (hasDerivAt_snd_of_scalarSIR hz ht.1).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have hxt : γ / β < (z t).1 := htHat_eq ▸ hx_santi ht.1.le htHat_mem.1 ht.2
      exact mul_pos (by linarith [(div_lt_iff₀' hβ).mp hxt]) (scalarSIR_snd_pos hy₀ hz t ht.1.le)
  have hy_santi : StrictAntiOn (fun t ↦ (z t).2) (Ici tHat) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici tHat)
      ((continuous_snd.comp_continuousOn hz.continuousOn).mono (Ici_subset_Ici.mpr htHat_mem.1))
      (f' := fun t ↦ (β * (z t).1 - γ) * (z t).2) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      exact (hasDerivAt_snd_of_scalarSIR hz (htHat_pos.trans ht)).hasDerivWithinAt
    · rw [interior_Ici] at ht
      have hxt : (z t).1 < γ / β := htHat_eq ▸ hx_santi htHat_mem.1 (htHat_pos.trans ht).le ht
      exact mul_neg_of_neg_of_pos (by linarith [(lt_div_iff₀' hβ).mp hxt])
        (scalarSIR_snd_pos hy₀ hz t (htHat_pos.trans ht).le)
  exact ⟨tHat, htHat_pos, htHat_eq, hyHat_eq, hy_smono, hy_santi⟩

/-- For initial states in the normalized simplex with $0 < (z(0))_1 \le 1 - (z(0))_2$,
$(z(0))_2 > 0$, and $\gamma < \beta (z(0))_1$, the trajectory stays in
`Papers.arxiv_2309_14583.scalarSIRStateSpace`
and admits a peak time $\hat{t} > 0$ at which $(z(\hat{t}))_1 = \gamma / \beta$ and
$$(z(\hat{t}))_2 = (z(0))_1 + (z(0))_2 - \frac{\gamma}{\beta} +
  \frac{\gamma}{\beta} \log\frac{\gamma / \beta}{(z(0))_1},$$
with $t \mapsto (z(t))_2$ strictly increasing on $[0, \hat{t}]$ and strictly decreasing on
$[\hat{t}, \infty)$. -/
theorem scalarSIR_infected_exists_peak_of_gt {β γ : ℝ} {z : ℝ → ℝ × ℝ}
    (hβ : 0 < β) (hγ : 0 < γ)
    (hx₀ : 0 < (z 0).1) (hxy₀ : (z 0).1 ≤ 1 - (z 0).2)
    (hy₀ : 0 < (z 0).2) (hgt : γ < β * (z 0).1)
    (hz : IsGlobalForwardODESol (scalarSIRField β γ) univ (z 0) z) :
    (∀ t ≥ 0, z t ∈ scalarSIRStateSpace) ∧
    ∃ tHat > 0,
      (z tHat).1 = γ / β ∧
      (z tHat).2 = (z 0).1 + (z 0).2 - γ / β + (γ / β) * Real.log ((γ / β) / (z 0).1) ∧
      StrictMonoOn (fun t ↦ (z t).2) (Icc 0 tHat) ∧
      StrictAntiOn (fun t ↦ (z t).2) (Ici tHat) :=
  ⟨mem_scalarSIRStateSpace_of_init hγ.le hx₀.le hxy₀ (by linarith) hz,
    scalarSIR_infected_exists_peak_of_gt_of_pos hβ hγ hx₀ hy₀ hgt hz⟩

end Papers.arxiv_2309_14583

end
