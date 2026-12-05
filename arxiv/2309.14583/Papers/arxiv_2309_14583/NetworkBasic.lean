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

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import PaperLib.LinearAlgebra.Matrix.SmallGain
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Network SIR Epidemic Model: Well-Posedness, Positivity, Equilibria, Instability, and Convergence

This module formalizes Section 2 of Martina Alutto, Leonardo Cianfanelli, Giacomo Como, and Fabio
Fagnani, *On the dynamic behavior of the network SIR epidemic model* (`arXiv:2309.14583v2`,
`TCNS-Revision6.tex`), establishing the vector field, feasible state space, disease-free equilibrium
continuum, global forward well-posedness, positivity propagation, supercritical spectral
instability, and asymptotic convergence of trajectories.

## Main declarations

* `Papers.arxiv_2309_14583.networkSIRField`, `Papers.arxiv_2309_14583.sirRecovered`,
  `Papers.arxiv_2309_14583.sirStateSpace`, `Papers.arxiv_2309_14583.sirEquilibriumSet`:
  autonomous network SIR vector field, recovered compartment map, compact convex state space
  $\mathcal{S}$, and disease-free equilibrium set $\mathcal{S}^*$.
* `Papers.arxiv_2309_14583.contDiff_networkSIRField`,
  `Papers.arxiv_2309_14583.locallyLipschitz_networkSIRField`,
  `Papers.arxiv_2309_14583.hasDerivWithinAt_susceptible`,
  `Papers.arxiv_2309_14583.hasDerivWithinAt_infected`,
  `Papers.arxiv_2309_14583.hasDerivAt_susceptible`,
  `Papers.arxiv_2309_14583.hasDerivAt_infected`: smoothness, local Lipschitz regularity,
  and coordinate derivative API along global forward solutions.
* `Papers.arxiv_2309_14583.mem_sirStateSpace_of_isLocalForwardODESol`,
  `Papers.arxiv_2309_14583.existsUnique_networkSIR_globalSol`,
  `Papers.arxiv_2309_14583.networkSIRSol`: compact trapping of $\mathcal{S}$ on local forward
  intervals and canonical global forward trajectory on $[0, \infty)$.
* `Papers.arxiv_2309_14583.isPositivelyInvariant_sirStateSpace`,
  `Papers.arxiv_2309_14583.isForwardInvariantOn_sirStateSpace`,
  `Papers.arxiv_2309_14583.sirStateSpace_equilibrium_eq`,
  `Papers.arxiv_2309_14583.not_isLyapunovStableOn_sirStateSpace_of_perronRoot_gt`,
  `Papers.arxiv_2309_14583.not_isLyapunovStable_of_perronRoot_gt`,
  `Papers.arxiv_2309_14583.susceptible_antitoneOn`,
  `Papers.arxiv_2309_14583.susceptible_pos_iff`,
  `Papers.arxiv_2309_14583.infected_pos_of_init_pos`,
  `Papers.arxiv_2309_14583.infected_ne_zero_of_init_ne_zero`,
  `Papers.arxiv_2309_14583.infected_pos_of_susceptible_pos`,
  `Papers.arxiv_2309_14583.exists_counterexample_prop_basic_v`,
  `Papers.arxiv_2309_14583.exists_tendsto_sir_limit`: complete basic properties of the network
  SIR dynamics.

## Source correspondence

Corresponds to `arXiv:2309.14583v2` (`TCNS-Revision6.tex`, Section 2 `\label{sec:2}`):
* `\label{eq:network-SIR}`, `\label{eq:network-SIR-compact}`:
  `Papers.arxiv_2309_14583.networkSIRField`,
  `Papers.arxiv_2309_14583.networkSIRField_fst_apply`,
  `Papers.arxiv_2309_14583.networkSIRField_snd_apply`,
  `Papers.arxiv_2309_14583.networkSIRField_fst_eq_neg_diagonal_mulVec`,
  `Papers.arxiv_2309_14583.networkSIRField_snd_eq_diagonal_mulVec_sub`,
  `Papers.arxiv_2309_14583.sirRecovered`.
* `\label{lemma:basic}` (i): `Papers.arxiv_2309_14583.isPositivelyInvariant_sirStateSpace`,
  `Papers.arxiv_2309_14583.isForwardInvariantOn_sirStateSpace`.
* `\label{lemma:basic}` (ii): `Papers.arxiv_2309_14583.sirStateSpace_equilibrium_eq`.
* `\label{lemma:basic}` (iii):
  `Papers.arxiv_2309_14583.not_isLyapunovStableOn_sirStateSpace_of_perronRoot_gt`,
  `Papers.arxiv_2309_14583.not_isLyapunovStable_of_perronRoot_gt`.
* `\label{lemma:basic}` (iv): `Papers.arxiv_2309_14583.susceptible_antitoneOn`,
  `Papers.arxiv_2309_14583.susceptible_pos_iff`,
  `Papers.arxiv_2309_14583.susceptible_antitoneOn_and_pos_iff`.
* `\label{lemma:basic}` (v): `Papers.arxiv_2309_14583.infected_pos_of_init_pos`,
  `Papers.arxiv_2309_14583.infected_ne_zero_of_init_ne_zero`,
  `Papers.arxiv_2309_14583.infected_pos_of_susceptible_pos`,
  `Papers.arxiv_2309_14583.exists_counterexample_prop_basic_v`.
* `\label{lemma:basic}` (vi) and `\label{eq:limit-SIR}`:
  `Papers.arxiv_2309_14583.exists_tendsto_sir_limit`.

## Formalization notes

* Statement discrepancy in `\label{lemma:basic}` (v) (`arXiv:2309.14583v2`, lines 242–245):
  for general initial states $(x(0), y(0)) \in \mathcal{S}$ with $y(0) \gneq \mathbf{0}$, if some
  subpopulation $i$ starts with $x_i(0) = 0$ and $y_i(0) = 0$ (entirely recovered), then
  $x_i(t) = 0$ and $y_i(t) = 0$ for all $t \ge 0$, refuting $y(t) > \mathbf{0}$ for $t > 0$
  (`Papers.arxiv_2309_14583.exists_counterexample_prop_basic_v`). Unconditional persistence holds
  for every initially infected node (`Papers.arxiv_2309_14583.infected_pos_of_init_pos`) and hence
  $y(t) \ne \mathbf{0}$ for all $t \ge 0$
  (`Papers.arxiv_2309_14583.infected_ne_zero_of_init_ne_zero`), while strict positivity
  $y(t) > \mathbf{0}$ for all $t > 0$ holds under $x(0) > \mathbf{0}$
  (`Papers.arxiv_2309_14583.infected_pos_of_susceptible_pos`).
-/

@[expose] public section

open Filter Matrix Metric ODE Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2309_14583

/-! ### 1. Vector Field, Recovered Fraction, State Space, and Equilibria -/

section Definitions

/-- Autonomous vector field of the `n`-subpopulation network SIR epidemic model
$\dot{x} = -[x] A y$, $\dot{y} = [x] A y - \gamma y$ on `(Fin n → ℝ) × (Fin n → ℝ)`. -/
def networkSIRField {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (-(Matrix.diagonal z.1 *ᵥ (A *ᵥ z.2)), Matrix.diagonal z.1 *ᵥ (A *ᵥ z.2) - γ • z.2)

/-- Defining equality for `Papers.arxiv_2309_14583.networkSIRField`. -/
theorem networkSIRField_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    networkSIRField A γ z =
      (-(Matrix.diagonal z.1 *ᵥ (A *ᵥ z.2)),
        Matrix.diagonal z.1 *ᵥ (A *ᵥ z.2) - γ • z.2) := rfl

/-- Compact matrix-vector expression for the susceptible drift
`-(Matrix.diagonal z.1 *ᵥ (A *ᵥ z.2))`. -/
theorem networkSIRField_fst_eq_neg_diagonal_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    (networkSIRField A γ z).1 = -(Matrix.diagonal z.1 *ᵥ (A *ᵥ z.2)) := rfl

/-- Compact matrix-vector expression for the infected drift
`Matrix.diagonal z.1 *ᵥ (A *ᵥ z.2) - γ • z.2`. -/
theorem networkSIRField_snd_eq_diagonal_mulVec_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    (networkSIRField A γ z).2 = Matrix.diagonal z.1 *ᵥ (A *ᵥ z.2) - γ • z.2 := rfl

/-- Associative compact form `-((Matrix.diagonal z.1 * A) *ᵥ z.2)` of the susceptible drift. -/
theorem networkSIRField_fst_eq_neg_mul_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    (networkSIRField A γ z).1 = -((Matrix.diagonal z.1 * A) *ᵥ z.2) := by
  rw [networkSIRField_fst_eq_neg_diagonal_mulVec, Matrix.mulVec_mulVec]

/-- Associative compact form `((Matrix.diagonal z.1 * A) *ᵥ z.2) - γ • z.2` of the infected drift.
-/
theorem networkSIRField_snd_eq_mul_mulVec_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    (networkSIRField A γ z).2 = (Matrix.diagonal z.1 * A) *ᵥ z.2 - γ • z.2 := by
  rw [networkSIRField_snd_eq_diagonal_mulVec_sub, Matrix.mulVec_mulVec]

/-- Coordinate evaluation of the susceptible drift
`(networkSIRField A γ z).1 i = -z.1 i * ∑ j, A i j * z.2 j`. -/
@[simp, grind =]
theorem networkSIRField_fst_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    (networkSIRField A γ z).1 i = -z.1 i * ∑ j, A i j * z.2 j := by
  simp only [networkSIRField_def, Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul]

/-- Coordinate evaluation of the infected drift
`(networkSIRField A γ z).2 i = z.1 i * ∑ j, A i j * z.2 j - γ * z.2 i`. -/
@[simp, grind =]
theorem networkSIRField_snd_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    (networkSIRField A γ z).2 i = z.1 i * ∑ j, A i j * z.2 j - γ * z.2 i := by
  simp only [networkSIRField_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

/-- Coordinatewise sum of susceptible and infected drifts `(networkSIRField A γ z).1 i +
(networkSIRField A γ z).2 i = -γ * z.2 i`. -/
theorem networkSIRField_fst_add_snd_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    (networkSIRField A γ z).1 i + (networkSIRField A γ z).2 i = -γ * z.2 i := by
  rw [networkSIRField_fst_apply, networkSIRField_snd_apply]
  ring

@[simp]
theorem networkSIRField_zero_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (x : Fin n → ℝ) : networkSIRField A γ (x, 0) = 0 := by
  ext i <;> simp

/-- Recovered fraction vector $z = \mathbf{1} - x - y$ determined by the susceptible and infected
fractions $(x, y)$. -/
def sirRecovered {n : ℕ} (z : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℝ :=
  1 - z.1 - z.2

/-- Defining equality for `Papers.arxiv_2309_14583.sirRecovered`. -/
theorem sirRecovered_def {n : ℕ} (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    sirRecovered z = 1 - z.1 - z.2 := rfl

@[simp, grind =]
theorem sirRecovered_apply {n : ℕ} (z : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) :
    sirRecovered z i = 1 - z.1 i - z.2 i := rfl

/-- Conservation of total subpopulation fractions `z.1 + z.2 + sirRecovered z = 1`. -/
theorem add_sirRecovered {n : ℕ} (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    z.1 + z.2 + sirRecovered z = 1 := by
  ext i
  simp [sirRecovered_apply]

/-- Feasible network SIR state space
$\mathcal{S} = \{(x, y) \in [0, 1]^{2n} : x + y \le \mathbf{1}\}$. -/
def sirStateSpace (n : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {z | (∀ i, z.1 i ∈ Icc 0 1) ∧ (∀ i, z.2 i ∈ Icc 0 1) ∧ z.1 + z.2 ≤ 1}

/-- Defining equality for `Papers.arxiv_2309_14583.sirStateSpace`. -/
theorem sirStateSpace_def (n : ℕ) :
    sirStateSpace n =
      {z | (∀ i, z.1 i ∈ Icc 0 1) ∧ (∀ i, z.2 i ∈ Icc 0 1) ∧ z.1 + z.2 ≤ 1} := rfl

@[simp, grind =]
theorem mem_sirStateSpace_iff {n : ℕ} {z : (Fin n → ℝ) × (Fin n → ℝ)} :
    z ∈ sirStateSpace n ↔
      (∀ i, z.1 i ∈ Icc 0 1) ∧ (∀ i, z.2 i ∈ Icc 0 1) ∧ z.1 + z.2 ≤ 1 := Iff.rfl

/-- Susceptible fractions of states in `sirStateSpace n` are entrywise nonnegative. -/
theorem susceptible_nonneg_of_mem_sirStateSpace {n : ℕ} {z : (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : z ∈ sirStateSpace n) (i : Fin n) : 0 ≤ z.1 i :=
  (hz.1 i).1

/-- Infected fractions of states in `sirStateSpace n` are entrywise nonnegative. -/
theorem infected_nonneg_of_mem_sirStateSpace {n : ℕ} {z : (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : z ∈ sirStateSpace n) (i : Fin n) : 0 ≤ z.2 i :=
  (hz.2.1 i).1

/-- Susceptible fractions of states in `sirStateSpace n` are at most `1`. -/
theorem susceptible_le_one_of_mem_sirStateSpace {n : ℕ} {z : (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : z ∈ sirStateSpace n) (i : Fin n) : z.1 i ≤ 1 :=
  (hz.1 i).2

/-- Infected fractions of states in `sirStateSpace n` are at most `1`. -/
theorem infected_le_one_of_mem_sirStateSpace {n : ℕ} {z : (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : z ∈ sirStateSpace n) (i : Fin n) : z.2 i ≤ 1 :=
  (hz.2.1 i).2

/-- The sum of susceptible and infected fractions in each subpopulation is at most `1` on
`sirStateSpace n`. -/
theorem add_le_one_of_mem_sirStateSpace {n : ℕ} {z : (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : z ∈ sirStateSpace n) (i : Fin n) : z.1 i + z.2 i ≤ 1 :=
  hz.2.2 i

/-- Every recovered fraction `sirRecovered z i` lies in `[0, 1]` whenever `z ∈ sirStateSpace n`. -/
theorem sirRecovered_mem_Icc_of_mem_sirStateSpace {n : ℕ} {z : (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : z ∈ sirStateSpace n) (i : Fin n) : sirRecovered z i ∈ Icc 0 1 := by
  rw [sirRecovered_apply]
  exact ⟨by linarith [add_le_one_of_mem_sirStateSpace hz i],
    by linarith [susceptible_nonneg_of_mem_sirStateSpace hz i,
      infected_nonneg_of_mem_sirStateSpace hz i]⟩

/-- Entrywise nonnegativity together with `x + y ≤ 1` suffices for `(x, y) ∈ sirStateSpace n`. -/
theorem mem_sirStateSpace_of_nonneg_of_add_le_one {n : ℕ} {x y : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hsum : x + y ≤ 1) :
    (x, y) ∈ sirStateSpace n := by
  refine ⟨fun i ↦ ⟨hx i, ?_⟩, fun i ↦ ⟨hy i, ?_⟩, hsum⟩
  · have hi : x i + y i ≤ 1 := hsum i
    linarith [hy i]
  · have hi : x i + y i ≤ 1 := hsum i
    linarith [hx i]

/-- The zero state `(0, 0)` belongs to `sirStateSpace n`. -/
theorem zero_mem_sirStateSpace (n : ℕ) : (0 : (Fin n → ℝ) × (Fin n → ℝ)) ∈ sirStateSpace n :=
  mem_sirStateSpace_of_nonneg_of_add_le_one (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ by norm_num)

/-- Every state in `sirStateSpace n` has `L^∞` product norm at most `1`. -/
theorem norm_le_one_of_mem_sirStateSpace {n : ℕ} {z : (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : z ∈ sirStateSpace n) : ‖z‖ ≤ 1 := by
  rw [Prod.norm_def]
  refine max_le (pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i ↦ ?_)
    (pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i ↦ ?_)
  · rw [Real.norm_of_nonneg (susceptible_nonneg_of_mem_sirStateSpace hz i)]
    exact susceptible_le_one_of_mem_sirStateSpace hz i
  · rw [Real.norm_of_nonneg (infected_nonneg_of_mem_sirStateSpace hz i)]
    exact infected_le_one_of_mem_sirStateSpace hz i

/-- The feasible state space `sirStateSpace n` is closed. -/
theorem isClosed_sirStateSpace (n : ℕ) : IsClosed (sirStateSpace n) := by
  have heq : sirStateSpace n =
      (⋂ i : Fin n, (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.1 i) ⁻¹' Icc 0 1) ∩
      (⋂ i : Fin n, (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.2 i) ⁻¹' Icc 0 1) ∩
      (⋂ i : Fin n, (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.1 i + z.2 i) ⁻¹' Iic 1) := by
    ext z
    simp only [mem_sirStateSpace_iff, Pi.le_def, Pi.add_apply, Pi.one_apply, mem_inter_iff,
      mem_iInter, mem_preimage, mem_Iic]
    tauto
  rw [heq]
  refine ((isClosed_iInter fun i ↦ isClosed_Icc.preimage (by fun_prop)).inter
    (isClosed_iInter fun i ↦ isClosed_Icc.preimage (by fun_prop))).inter
    (isClosed_iInter fun i ↦ isClosed_Iic.preimage (by fun_prop))

/-- The feasible state space `sirStateSpace n` is compact. -/
theorem isCompact_sirStateSpace (n : ℕ) : IsCompact (sirStateSpace n) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_sirStateSpace n)
    (isBounded_iff_forall_norm_le.mpr ⟨1, fun _ hz ↦ norm_le_one_of_mem_sirStateSpace hz⟩)

/-- The feasible state space `sirStateSpace n` is convex. -/
theorem convex_sirStateSpace (n : ℕ) : Convex ℝ (sirStateSpace n) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  refine mem_sirStateSpace_of_nonneg_of_add_le_one
    (fun i ↦ add_nonneg (mul_nonneg ha (susceptible_nonneg_of_mem_sirStateSpace hz₁ i))
      (mul_nonneg hb (susceptible_nonneg_of_mem_sirStateSpace hz₂ i)))
    (fun i ↦ add_nonneg (mul_nonneg ha (infected_nonneg_of_mem_sirStateSpace hz₁ i))
      (mul_nonneg hb (infected_nonneg_of_mem_sirStateSpace hz₂ i))) fun i ↦ ?_
  change (a * z₁.1 i + b * z₂.1 i) + (a * z₁.2 i + b * z₂.2 i) ≤ 1
  have h1 := add_le_one_of_mem_sirStateSpace hz₁ i
  have h2 := add_le_one_of_mem_sirStateSpace hz₂ i
  calc (a * z₁.1 i + b * z₂.1 i) + (a * z₁.2 i + b * z₂.2 i)
      = a * (z₁.1 i + z₁.2 i) + b * (z₂.1 i + z₂.2 i) := by ring
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left h1 ha)
          (mul_le_mul_of_nonneg_left h2 hb)
    _ = 1 := by linarith

/-- Set of disease-free equilibria in the feasible state space,
$\mathcal{S}^* = \{(x^*, \mathbf{0}) : x^* \in [0, 1]^n\}$. -/
def sirEquilibriumSet (n : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {z | (∀ i, z.1 i ∈ Icc 0 1) ∧ z.2 = 0}

/-- Defining equality for `Papers.arxiv_2309_14583.sirEquilibriumSet`. -/
theorem sirEquilibriumSet_def (n : ℕ) :
    sirEquilibriumSet n = {z | (∀ i, z.1 i ∈ Icc 0 1) ∧ z.2 = 0} := rfl

@[simp, grind =]
theorem mem_sirEquilibriumSet_iff {n : ℕ} {z : (Fin n → ℝ) × (Fin n → ℝ)} :
    z ∈ sirEquilibriumSet n ↔ (∀ i, z.1 i ∈ Icc 0 1) ∧ z.2 = 0 := Iff.rfl

/-- Every point of `sirEquilibriumSet n` belongs to `sirStateSpace n`. -/
theorem sirEquilibriumSet_subset_sirStateSpace (n : ℕ) :
    sirEquilibriumSet n ⊆ sirStateSpace n := by
  rintro ⟨x, y⟩ ⟨hx, rfl⟩
  exact ⟨hx, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun i ↦ by simpa using (hx i).2⟩

/-- The disease-free equilibrium set `sirEquilibriumSet n` is closed. -/
theorem isClosed_sirEquilibriumSet (n : ℕ) : IsClosed (sirEquilibriumSet n) := by
  have heq : sirEquilibriumSet n =
      (⋂ i : Fin n, (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.1 i) ⁻¹' Icc 0 1) ∩
      ((fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ z.2) ⁻¹' {0}) := by
    ext z
    simp [mem_sirEquilibriumSet_iff]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_Icc.preimage (by fun_prop)).inter
    (isClosed_singleton.preimage continuous_snd)

/-- The disease-free equilibrium set `sirEquilibriumSet n` is compact. -/
theorem isCompact_sirEquilibriumSet (n : ℕ) : IsCompact (sirEquilibriumSet n) :=
  (isCompact_sirStateSpace n).of_isClosed_subset (isClosed_sirEquilibriumSet n)
    (sirEquilibriumSet_subset_sirStateSpace n)

end Definitions

/-! ### 2. Smoothness, Coordinate Derivatives, Compact Trapping, and Global Well-Posedness -/

section WellPosedness

/-- The network SIR vector field is smooth (`C^∞`). -/
theorem contDiff_networkSIRField {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    ContDiff ℝ ⊤ (networkSIRField A γ) := by
  refine ContDiff.prodMk (contDiff_pi.mpr fun i ↦ ?_) (contDiff_pi.mpr fun i ↦ ?_)
  · change ContDiff ℝ ⊤ (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ (networkSIRField A γ z).1 i)
    simp_rw [networkSIRField_fst_apply]
    fun_prop
  · change ContDiff ℝ ⊤ (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ (networkSIRField A γ z).2 i)
    simp_rw [networkSIRField_snd_apply]
    fun_prop

/-- The network SIR vector field is locally Lipschitz on `(Fin n → ℝ) × (Fin n → ℝ)`. -/
theorem locallyLipschitz_networkSIRField {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    LocallyLipschitz (networkSIRField A γ) :=
  ((contDiff_networkSIRField A γ).of_le le_top).locallyLipschitz

/-- The network SIR vector field is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_univ_networkSIRField {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) :
    LocallyLipschitzOn univ (networkSIRField A γ) :=
  (locallyLipschitz_networkSIRField A γ).locallyLipschitzOn

private def proj_susceptible_clm {n : ℕ} (i : Fin n) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))

private def proj_infected_clm {n : ℕ} (i : Fin n) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))

private lemma continuousOn_susceptible_coord {n : ℕ} {S : Set ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (hz : ContinuousOn z S) (i : Fin n) :
    ContinuousOn (fun s ↦ (z s).1 i) S :=
  ((continuous_apply i).comp continuous_fst).comp_continuousOn hz

private lemma continuousOn_infected_coord {n : ℕ} {S : Set ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (hz : ContinuousOn z S) (i : Fin n) :
    ContinuousOn (fun s ↦ (z s).2 i) S :=
  ((continuous_apply i).comp continuous_snd).comp_continuousOn hz

private lemma hasDerivWithinAt_susceptible_local {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ T : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsLocalForwardODESol (networkSIRField A γ) univ z₀ T z)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin n) :
    HasDerivWithinAt (fun s ↦ (z s).1 i) (-(z t).1 i * ∑ j, A i j * (z t).2 j) (Icc 0 T) t := by
  have hd := (proj_susceptible_clm i).hasFDerivAt.comp_hasDerivWithinAt t (hz.hasDerivWithinAt ht)
  change HasDerivWithinAt (fun s ↦ (z s).1 i) ((networkSIRField A γ (z t)).1 i) (Icc 0 T) t at hd
  rwa [networkSIRField_fst_apply] at hd

private lemma hasDerivAt_infected_local {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ T : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsLocalForwardODESol (networkSIRField A γ) univ z₀ T z)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (i : Fin n) :
    HasDerivAt (fun s ↦ (z s).2 i)
      ((z t).1 i * ∑ j, A i j * (z t).2 j - γ * (z t).2 i) t := by
  have hd := (proj_infected_clm i).hasFDerivAt.comp_hasDerivAt t (hz.hasDerivAt ht)
  change HasDerivAt (fun s ↦ (z s).2 i) ((networkSIRField A γ (z t)).2 i) t at hd
  rwa [networkSIRField_snd_apply] at hd

/-- Coordinate derivative of the susceptible fraction `(z s).1 i` within `Set.Ici 0` along any
global forward solution of `networkSIRField A γ`. -/
theorem hasDerivWithinAt_susceptible {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ z₀ z)
    {t : ℝ} (ht : t ∈ Ici 0) (i : Fin n) :
    HasDerivWithinAt (fun s ↦ (z s).1 i) (-(z t).1 i * ∑ j, A i j * (z t).2 j) (Ici 0) t := by
  have hd := (proj_susceptible_clm i).hasFDerivAt.comp_hasDerivWithinAt t (hz.hasDerivWithinAt ht)
  change HasDerivWithinAt (fun s ↦ (z s).1 i) ((networkSIRField A γ (z t)).1 i) (Ici 0) t at hd
  rwa [networkSIRField_fst_apply] at hd

/-- Coordinate `derivWithin` formula for `(z s).1 i` on `Set.Ici 0` along any global forward
solution. -/
theorem derivWithin_susceptible {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ z₀ z)
    {t : ℝ} (ht : t ∈ Ici 0) (i : Fin n) :
    derivWithin (fun s ↦ (z s).1 i) (Ici 0) t = -(z t).1 i * ∑ j, A i j * (z t).2 j :=
  (hasDerivWithinAt_susceptible hz ht i).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Interior coordinate derivative of `(z s).1 i` at `t > 0` along any global forward solution. -/
theorem hasDerivAt_susceptible {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ z₀ z)
    {t : ℝ} (ht : 0 < t) (i : Fin n) :
    HasDerivAt (fun s ↦ (z s).1 i) (-(z t).1 i * ∑ j, A i j * (z t).2 j) t :=
  (hasDerivWithinAt_susceptible hz ht.le i).hasDerivAt (Ici_mem_nhds ht)

/-- Interior `deriv` formula for `(z s).1 i` at `t > 0` along any global forward solution. -/
theorem deriv_susceptible {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ z₀ z)
    {t : ℝ} (ht : 0 < t) (i : Fin n) :
    deriv (fun s ↦ (z s).1 i) t = -(z t).1 i * ∑ j, A i j * (z t).2 j :=
  (hasDerivAt_susceptible hz ht i).deriv

/-- Coordinate derivative of the infected fraction `(z s).2 i` within `Set.Ici 0` along any global
forward solution of `networkSIRField A γ`. -/
theorem hasDerivWithinAt_infected {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ z₀ z)
    {t : ℝ} (ht : t ∈ Ici 0) (i : Fin n) :
    HasDerivWithinAt (fun s ↦ (z s).2 i)
      ((z t).1 i * ∑ j, A i j * (z t).2 j - γ * (z t).2 i) (Ici 0) t := by
  have hd := (proj_infected_clm i).hasFDerivAt.comp_hasDerivWithinAt t (hz.hasDerivWithinAt ht)
  change HasDerivWithinAt (fun s ↦ (z s).2 i) ((networkSIRField A γ (z t)).2 i) (Ici 0) t at hd
  rwa [networkSIRField_snd_apply] at hd

/-- Coordinate `derivWithin` formula for `(z s).2 i` on `Set.Ici 0` along any global forward
solution. -/
theorem derivWithin_infected {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ z₀ z)
    {t : ℝ} (ht : t ∈ Ici 0) (i : Fin n) :
    derivWithin (fun s ↦ (z s).2 i) (Ici 0) t =
      (z t).1 i * ∑ j, A i j * (z t).2 j - γ * (z t).2 i :=
  (hasDerivWithinAt_infected hz ht i).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Interior coordinate derivative of `(z s).2 i` at `t > 0` along any global forward solution. -/
theorem hasDerivAt_infected {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ z₀ z)
    {t : ℝ} (ht : 0 < t) (i : Fin n) :
    HasDerivAt (fun s ↦ (z s).2 i)
      ((z t).1 i * ∑ j, A i j * (z t).2 j - γ * (z t).2 i) t :=
  (hasDerivWithinAt_infected hz ht.le i).hasDerivAt (Ici_mem_nhds ht)

/-- Interior `deriv` formula for `(z s).2 i` at `t > 0` along any global forward solution. -/
theorem deriv_infected {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ z₀ z)
    {t : ℝ} (ht : 0 < t) (i : Fin n) :
    deriv (fun s ↦ (z s).2 i) t = (z t).1 i * ∑ j, A i j * (z t).2 j - γ * (z t).2 i :=
  (hasDerivAt_infected hz ht i).deriv

/-- Coordinate derivative of `(z s).1 i + (z s).2 i` within `Set.Ici 0` along any global forward
solution. -/
theorem hasDerivWithinAt_susceptible_add_infected {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ z₀ z)
    {t : ℝ} (ht : t ∈ Ici 0) (i : Fin n) :
    HasDerivWithinAt (fun s ↦ (z s).1 i + (z s).2 i) (-γ * (z t).2 i) (Ici 0) t :=
  ((hasDerivWithinAt_susceptible hz ht i).add (hasDerivWithinAt_infected hz ht i)).congr_deriv
    (by ring)

/-- Interior derivative of `(z s).1 i + (z s).2 i` at `t > 0` along any global forward solution. -/
theorem hasDerivAt_susceptible_add_infected {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ z₀ z)
    {t : ℝ} (ht : 0 < t) (i : Fin n) :
    HasDerivAt (fun s ↦ (z s).1 i + (z s).2 i) (-γ * (z t).2 i) t :=
  (hasDerivWithinAt_susceptible_add_infected hz ht.le i).hasDerivAt (Ici_mem_nhds ht)

/-- Coordinate derivative of the recovered fraction `sirRecovered (z s) i` within `Set.Ici 0`. -/
theorem hasDerivWithinAt_sirRecovered {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ z₀ z)
    {t : ℝ} (ht : t ∈ Ici 0) (i : Fin n) :
    HasDerivWithinAt (fun s ↦ sirRecovered (z s) i) (γ * (z t).2 i) (Ici 0) t := by
  have hd := (hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 : ℝ)).sub
    (hasDerivWithinAt_susceptible_add_infected hz ht i)
  refine (hd.congr (fun s _ ↦ ?_) ?_).congr_deriv (by ring)
  · simp [sirRecovered_apply, sub_sub]
  · simp [sirRecovered_apply, sub_sub]

/-- Interior derivative of `sirRecovered (z s) i` at `t > 0`. -/
theorem hasDerivAt_sirRecovered {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ z₀ z)
    {t : ℝ} (ht : 0 < t) (i : Fin n) :
    HasDerivAt (fun s ↦ sirRecovered (z s) i) (γ * (z t).2 i) t :=
  (hasDerivWithinAt_sirRecovered hz ht.le i).hasDerivAt (Ici_mem_nhds ht)

/-- Exact integrating-factor representation of the susceptible trajectory `(z t).1 i` on `[0, T]`
along a local forward solution. -/
private theorem susceptible_eq_mul_exp_local {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ T : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsLocalForwardODESol (networkSIRField A γ) univ z₀ T z)
    {t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin n) :
    (z t).1 i = (z 0).1 i * Real.exp (∫ s in 0..t, -(∑ j, A i j * (z s).2 j)) := by
  have hg : ContinuousOn (fun s ↦ -(∑ j, A i j * (z s).2 j)) (Icc 0 T) :=
    (show Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ -(∑ j, A i j * p.2 j) by
      fun_prop).comp_continuousOn hz.continuousOn
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc hg
    (P := fun s ↦ (z s).1 i)
    (fun s hs ↦ (hasDerivWithinAt_susceptible_local hz hs i).congr_deriv
      (by simp only [smul_eq_mul]; ring))
    ⟨le_rfl, hz.nonneg⟩ ht
  simpa only [smul_eq_mul, mul_comm] using hsol

/-- Exact integrating-factor representation of the susceptible trajectory `(z t).1 i` on `[0, ∞)`
along any global forward solution. -/
theorem susceptible_eq_mul_exp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ z₀ z)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    (z t).1 i = (z 0).1 i * Real.exp (∫ s in 0..t, -(∑ j, A i j * (z s).2 j)) :=
  susceptible_eq_mul_exp_local (hz.restrict_Icc ht) ⟨ht, le_rfl⟩ i

/-- Along any global forward solution, `(z 0).1 i = 0` iff `(z t).1 i = 0` for all `t ≥ 0`. -/
theorem susceptible_eq_zero_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ (z 0) z) (i : Fin n) :
    (z 0).1 i = 0 ↔ ∀ t ≥ 0, (z t).1 i = 0 := by
  constructor
  · intro h0 t ht
    rw [susceptible_eq_mul_exp hz ht i, h0, zero_mul]
  · exact fun h ↦ h 0 le_rfl

/-- Derivative of `r ↦ (min r 0) ^ 2` on `ℝ`. -/
private theorem hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Iio_mem_nhds hr] with s hs
      simp [min_eq_left hs.le]
    rw [min_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq hev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hle : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [min_eq_left h0]
      · rw [min_eq_right h0, abs_zero]
        exact abs_nonneg h
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
        ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
            (mul_le_mul hle hle (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have hev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      simp [min_eq_right hs.le]
    rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev

/-- Every local forward solution of `networkSIRField A γ` starting in `sirStateSpace n` with
entrywise nonnegative `A` and `0 ≤ γ` remains in `sirStateSpace n` throughout `[0, T]`. -/
theorem mem_sirStateSpace_of_isLocalForwardODESol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {γ T : ℝ} {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hA : ∀ i j, 0 ≤ A i j) (hγ : 0 ≤ γ) (hz₀ : z₀ ∈ sirStateSpace n)
    (hz : IsLocalForwardODESol (networkSIRField A γ) univ z₀ T z) :
    ∀ t ∈ Icc 0 T, z t ∈ sirStateSpace n := by
  have hx_nonneg : ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ (z t).1 i := fun t ht i ↦ by
    rw [susceptible_eq_mul_exp_local hz ht i, hz.apply_zero]
    exact mul_nonneg (susceptible_nonneg_of_mem_sirStateSpace hz₀ i) (Real.exp_pos _).le
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hz.continuousOn
  let M : ℝ := max B 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hx_le_M : ∀ t ∈ Icc 0 T, ∀ i, (z t).1 i ≤ M := fun t ht i ↦ by
    have h1 : |(z t).1 i| ≤ ‖(z t).1‖ := norm_le_pi_norm (z t).1 i
    have h2 : ‖(z t).1‖ ≤ ‖z t‖ := le_max_left _ _
    have h3 : ‖z t‖ ≤ M := (hB t ht).trans (le_max_left _ _)
    exact (le_abs_self _).trans (h1.trans (h2.trans h3))
  let C : ℝ := Finset.univ.sum fun i : Fin n ↦ Finset.univ.sum fun j : Fin n ↦ A i j
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA i j
  let E₂ : ℝ → ℝ := fun t ↦ ∑ i : Fin n, (min ((z t).2 i) 0) ^ 2
  have hE₂_cont : ContinuousOn E₂ (Icc 0 T) :=
    (show Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i : Fin n, (min (p.2 i) 0) ^ 2 by
      fun_prop).comp_continuousOn hz.continuousOn
  have hE₂_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt E₂
      (2 * ∑ i, min ((z t).2 i) 0 *
        ((z t).1 i * ∑ j, A i j * (z t).2 j - γ * (z t).2 i)) t := fun t ht ↦ by
    have hs : HasDerivAt E₂
        (∑ i, 2 * min ((z t).2 i) 0 *
          ((z t).1 i * ∑ j, A i j * (z t).2 j - γ * (z t).2 i)) t :=
      HasDerivAt.fun_sum fun i _ ↦ by
        change HasDerivAt ((fun r : ℝ ↦ (min r 0) ^ 2) ∘ fun s ↦ (z s).2 i) _ t
        exact (hasDerivAt_sq_min_zero ((z t).2 i)).comp t (hasDerivAt_infected_local hz ht i)
    simpa only [Finset.mul_sum, mul_assoc] using hs
  have hE₂_zero : E₂ 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [hz.apply_zero, min_eq_right (infected_nonneg_of_mem_sirStateSpace hz₀ i),
      zero_pow two_ne_zero]
  have hE₂_ineq : ∀ t ∈ Ioo 0 T, deriv E₂ t ≤ (2 * M * C) * E₂ t := fun t ht ↦ by
    rw [(hE₂_deriv t ht).deriv]
    have htIcc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    let v : Fin n → ℝ := fun i ↦ min ((z t).2 i) 0
    have hv_nonpos : ∀ i, v i ≤ 0 := fun _ ↦ min_le_right _ _
    have hv_mul_self : ∀ i, v i * (z t).2 i = v i ^ 2 := fun i ↦ by
      dsimp [v]
      rcases le_total ((z t).2 i) 0 with hle | hge
      · rw [min_eq_left hle, sq]
      · rw [min_eq_right hge, zero_mul, zero_pow two_ne_zero]
    have hsplit : ∀ j, (z t).2 j = max ((z t).2 j) 0 + v j := fun j ↦ by
      dsimp [v]
      rcases le_total ((z t).2 j) 0 with hle | hge
      · rw [max_eq_right hle, min_eq_left hle, zero_add]
      · rw [max_eq_left hge, min_eq_right hge, add_zero]
    have hterm_le : ∀ i, v i * ((z t).1 i * ∑ j, A i j * (z t).2 j - γ * (z t).2 i) ≤
        M * ∑ j, A i j * (v i * v j) := fun i ↦ by
      have hgam : 0 ≤ γ * v i ^ 2 := mul_nonneg hγ (sq_nonneg _)
      have hpos_part : v i * ((z t).1 i * ∑ j, A i j * max ((z t).2 j) 0) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (hv_nonpos i)
          (mul_nonneg (hx_nonneg t htIcc i)
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (le_max_right _ _)))
      have hexp : v i * ((z t).1 i * ∑ j, A i j * (z t).2 j - γ * (z t).2 i) =
          v i * ((z t).1 i * ∑ j, A i j * max ((z t).2 j) 0) +
          (z t).1 i * (∑ j, A i j * (v i * v j)) - γ * (v i * (z t).2 i) := by
        have hsum_split : ∑ j, A i j * (z t).2 j =
            (∑ j, A i j * max ((z t).2 j) 0) + ∑ j, A i j * v j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          conv_lhs => rw [hsplit j, mul_add]
        have hmul_v : v i * ∑ j, A i j * v j = ∑ j, A i j * (v i * v j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_split, mul_add, ← hmul_v]
        ring
      have hvv_nonneg : 0 ≤ ∑ j, A i j * (v i * v j) :=
        Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hA i j) (mul_nonneg_of_nonpos_of_nonpos (hv_nonpos i) (hv_nonpos j))
      have hxM : (z t).1 i * ∑ j, A i j * (v i * v j) ≤ M * ∑ j, A i j * (v i * v j) :=
        mul_le_mul_of_nonneg_right (hx_le_M t htIcc i) hvv_nonneg
      rw [hexp, hv_mul_self i]
      linarith
    have hquad : 2 * ∑ i, M * ∑ j, A i j * (v i * v j) ≤ (2 * M * C) * E₂ t := by
      have hv_le_E₂ : ∀ k, v k ^ 2 ≤ E₂ t := fun k ↦
        Finset.single_le_sum (fun l _ ↦ sq_nonneg (v l)) (Finset.mem_univ k)
      have h2vv : ∀ i j, 2 * (v i * v j) ≤ 2 * E₂ t := fun i j ↦ by
        have hsq : 0 ≤ (v i - v j) ^ 2 := sq_nonneg _
        nlinarith [hv_le_E₂ i, hv_le_E₂ j]
      calc 2 * ∑ i, M * ∑ j, A i j * (v i * v j)
          = M * ∑ i, ∑ j, A i j * (2 * (v i * v j)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ M * ∑ i, ∑ j, A i j * (2 * E₂ t) := mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (h2vv i j) (hA i j)) hM0
        _ = (2 * M * C) * E₂ t := by
              dsimp [C]
              simp only [← Finset.sum_mul]
              ring
    have hsum_le : 2 * ∑ i, v i * ((z t).1 i * ∑ j, A i j * (z t).2 j - γ * (z t).2 i) ≤
        2 * ∑ i, M * ∑ j, A i j * (v i * v j) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_le i) zero_le_two
    exact hsum_le.trans hquad
  have hE₂_eq0 := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE₂_cont
    (fun t ht ↦ (hE₂_deriv t ht).differentiableAt) hE₂_zero
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hE₂_ineq
  have hy_nonneg : ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ (z t).2 i := fun t ht i ↦ by
    have hsq0 : (min ((z t).2 i) 0) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp (hE₂_eq0 ht) i
        (Finset.mem_univ i)
    exact min_eq_right_iff.mp (sq_eq_zero_iff.mp hsq0)
  intro t ht
  refine mem_sirStateSpace_of_nonneg_of_add_le_one (hx_nonneg t ht) (hy_nonneg t ht) fun i ↦ ?_
  have hanti : AntitoneOn (fun s ↦ (z s).1 i + (z s).2 i) (Icc 0 T) := by
    have hcont : ContinuousOn (fun s ↦ (z s).1 i + (z s).2 i) (Icc 0 T) :=
      (continuousOn_susceptible_coord hz.continuousOn i).add
        (continuousOn_infected_coord hz.continuousOn i)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hcont
      (f' := fun s ↦ -γ * (z s).2 i) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      have hd1 := (proj_susceptible_clm i).hasFDerivAt.comp_hasDerivAt s (hz.hasDerivAt hs)
      have hd2 := hasDerivAt_infected_local hz hs i
      have hd : HasDerivAt (fun r ↦ (z r).1 i + (z r).2 i) (-γ * (z s).2 i) s := by
        refine (hd1.add hd2).congr_deriv ?_
        simp only [proj_susceptible_clm, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply,
          networkSIRField_fst_apply]
        ring
      exact hd.hasDerivWithinAt
    · rw [interior_Icc] at hs
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ)
        (hy_nonneg s (Ioo_subset_Icc_self hs) i)
  calc (z t).1 i + (z t).2 i
      ≤ (z 0).1 i + (z 0).2 i := hanti ⟨le_rfl, hz.nonneg⟩ ht ht.1
    _ ≤ 1 := by
        rw [hz.apply_zero]
        exact add_le_one_of_mem_sirStateSpace hz₀ i

/-- **Global existence and uniqueness on `[0, ∞)`**: for every nonnegative interaction matrix `A`,
recovery rate `0 ≤ γ`, and initial state `z₀ ∈ sirStateSpace n`, there exists a unique global
forward solution on `[0, ∞)`, and it stays in `sirStateSpace n` for all `t ≥ 0`. -/
theorem existsUnique_networkSIR_globalSol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} (hA : ∀ i j, 0 ≤ A i j) (hγ : 0 ≤ γ)
    (hz₀ : z₀ ∈ sirStateSpace n) :
    ∃ z : ℝ → (Fin n → ℝ) × (Fin n → ℝ),
      IsGlobalForwardODESol (networkSIRField A γ) univ z₀ z ∧
      (∀ t ∈ Ici 0, z t ∈ sirStateSpace n) ∧
      ∀ w : ℝ → (Fin n → ℝ) × (Fin n → ℝ),
        IsGlobalForwardODESol (networkSIRField A γ) univ z₀ w → EqOn w z (Ici 0) :=
  existsUnique_globalForwardODESol_of_compact_trap isOpen_univ
    (locallyLipschitzOn_univ_networkSIRField A γ) (isCompact_sirStateSpace n)
    (subset_univ _) hz₀
    (fun _ _ _ hx ↦ mem_sirStateSpace_of_isLocalForwardODESol hA hγ hz₀ hx)

/-- Canonical global forward trajectory of `networkSIRField A γ` starting from `z₀` when a global
forward solution exists (and constant `z₀` otherwise). -/
noncomputable def networkSIRSol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (z₀ : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ → (Fin n → ℝ) × (Fin n → ℝ) := by
  classical
  exact if h : ∃ z, IsGlobalForwardODESol (networkSIRField A γ) univ z₀ z then
    Classical.choose h else fun _ ↦ z₀

/-- Defining equality for `Papers.arxiv_2309_14583.networkSIRSol`. -/
theorem networkSIRSol_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (z₀ : (Fin n → ℝ) × (Fin n → ℝ)) :
    networkSIRSol A γ z₀ = by
      classical
      exact if h : ∃ z, IsGlobalForwardODESol (networkSIRField A γ) univ z₀ z then
        Classical.choose h else fun _ ↦ z₀ := rfl

@[simp]
theorem networkSIRSol_apply_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (z₀ : (Fin n → ℝ) × (Fin n → ℝ)) :
    networkSIRSol A γ z₀ 0 = z₀ := by
  classical
  rw [networkSIRSol_def]
  split_ifs with h
  · exact (Classical.choose_spec h).apply_zero
  · rfl

/-- For entrywise nonnegative `A`, `0 ≤ γ`, and `z₀ ∈ sirStateSpace n`, `networkSIRSol A γ z₀` is a
global forward ODE solution on `Set.univ`. -/
theorem isGlobalForwardODESol_networkSIRSol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} (hA : ∀ i j, 0 ≤ A i j) (hγ : 0 ≤ γ)
    (hz₀ : z₀ ∈ sirStateSpace n) :
    IsGlobalForwardODESol (networkSIRField A γ) univ z₀ (networkSIRSol A γ z₀) := by
  classical
  obtain ⟨z, hz, -, -⟩ := existsUnique_networkSIR_globalSol hA hγ hz₀
  have hex : ∃ w, IsGlobalForwardODESol (networkSIRField A γ) univ z₀ w := ⟨z, hz⟩
  rw [networkSIRSol_def, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- For entrywise nonnegative `A`, `0 ≤ γ`, and `z₀ ∈ sirStateSpace n`, `networkSIRSol A γ z₀ t`
remains in `sirStateSpace n` for all `t ≥ 0`. -/
theorem networkSIRSol_mem_sirStateSpace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} (hA : ∀ i j, 0 ≤ A i j) (hγ : 0 ≤ γ)
    (hz₀ : z₀ ∈ sirStateSpace n) {t : ℝ} (ht : 0 ≤ t) :
    networkSIRSol A γ z₀ t ∈ sirStateSpace n :=
  mem_sirStateSpace_of_isLocalForwardODESol hA hγ hz₀
    ((isGlobalForwardODESol_networkSIRSol hA hγ hz₀).restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Uniqueness on `[0, ∞)`: any global forward solution starting at `z₀ ∈ sirStateSpace n` agrees
on `Set.Ici 0` with `networkSIRSol A γ z₀`. -/
theorem eqOn_Ici_networkSIRSol {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z₀ : (Fin n → ℝ) × (Fin n → ℝ)} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hA : ∀ i j, 0 ≤ A i j) (hγ : 0 ≤ γ) (hz₀ : z₀ ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ z₀ z) :
    EqOn z (networkSIRSol A γ z₀) (Ici 0) :=
  eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_univ_networkSIRField A γ) hz
    (isGlobalForwardODESol_networkSIRSol hA hγ hz₀)

end WellPosedness

/-! ### 3. Qualitative Properties of the Network SIR Model -/

section QualitativeProperties

/-- Positive invariance of `sirStateSpace n` for any nonnegative interaction matrix `A` and
recovery rate `0 ≤ γ`. -/
theorem isPositivelyInvariant_sirStateSpace_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {γ : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hγ : 0 ≤ γ) :
    IsPositivelyInvariant (networkSIRField A γ) (sirStateSpace n) :=
  fun _ hz hz0 t ht ↦
    mem_sirStateSpace_of_isLocalForwardODESol hA hγ hz0 (hz.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Domain-relative forward invariance of `sirStateSpace n` on `Set.univ` for nonnegative `A` and
`0 ≤ γ`. -/
theorem isForwardInvariantOn_sirStateSpace_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {γ : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hγ : 0 ≤ γ) :
    IsForwardInvariantOn (networkSIRField A γ) univ (sirStateSpace n) :=
  fun _ hz₀ _ hz t ht ↦
    mem_sirStateSpace_of_isLocalForwardODESol hA hγ hz₀ (hz.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Positive invariance of the feasible state space $\mathcal{S}$ when `A` is irreducible and
`0 < γ`. -/
theorem isPositivelyInvariant_sirStateSpace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    (hA : A.IsIrreducible) (hγ : 0 < γ) :
    IsPositivelyInvariant (networkSIRField A γ) (sirStateSpace n) :=
  isPositivelyInvariant_sirStateSpace_of_nonneg hA.nonneg hγ.le

/-- Forward invariance of the feasible state space $\mathcal{S}$ on `Set.univ` when `A` is
irreducible and `0 < γ`. -/
theorem isForwardInvariantOn_sirStateSpace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    (hA : A.IsIrreducible) (hγ : 0 < γ) :
    IsForwardInvariantOn (networkSIRField A γ) univ (sirStateSpace n) :=
  isForwardInvariantOn_sirStateSpace_of_nonneg hA.nonneg hγ.le

/-- The set of equilibrium points of `networkSIRField A γ` in `sirStateSpace n` for `0 < γ` equals
the disease-free set `sirEquilibriumSet n`. -/
theorem sirStateSpace_equilibrium_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {γ : ℝ}
    (hγ : 0 < γ) :
    {z ∈ sirStateSpace n | networkSIRField A γ z = 0} = sirEquilibriumSet n := by
  ext ⟨x, y⟩
  simp only [Set.mem_ofPred_eq, mem_sirEquilibriumSet_iff]
  constructor
  · rintro ⟨hz, hzero⟩
    refine ⟨hz.1, ?_⟩
    ext i
    have h1 : (networkSIRField A γ (x, y)).1 i = 0 := by rw [hzero]; rfl
    have h2 : (networkSIRField A γ (x, y)).2 i = 0 := by rw [hzero]; rfl
    have hsum := networkSIRField_fst_add_snd_apply A γ (x, y) i
    rw [h1, h2, add_zero] at hsum
    have hy0 : γ * y i = 0 := by linarith
    exact (mul_eq_zero.mp hy0).resolve_left hγ.ne'
  · rintro ⟨hx, rfl⟩
    exact ⟨sirEquilibriumSet_subset_sirStateSpace n ⟨hx, rfl⟩, networkSIRField_zero_right A γ x⟩

private lemma exists_sirStateSpace_perturbation {n : ℕ} {xStar : Fin n → ℝ}
    (hxStar : (xStar, 0) ∈ sirEquilibriumSet n) (j₀ : Fin n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z₀ ∈ sirStateSpace n, dist z₀ (xStar, 0) < δ ∧ 0 < z₀.2 j₀ := by
  classical
  have hx_nonneg : ∀ i, 0 ≤ xStar i := fun i ↦ (hxStar.1 i).1
  have hx_le_one : ∀ i, xStar i ≤ 1 := fun i ↦ (hxStar.1 i).2
  let η : ℝ := min (δ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hη_lt_δ : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  let x₀ : Fin n → ℝ := fun i ↦
    if i = j₀ then (if xStar j₀ ≤ 1 / 2 then xStar j₀ else xStar j₀ - η) else xStar i
  let y₀ : Fin n → ℝ := Pi.single j₀ η
  refine ⟨(x₀, y₀), ?_, ?_, by simp [y₀, hη_pos]⟩
  · refine mem_sirStateSpace_of_nonneg_of_add_le_one (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
    · dsimp [x₀]
      split_ifs with hij hle
      · subst hij; exact hx_nonneg i
      · subst hij; linarith
      · exact hx_nonneg i
    · dsimp [y₀]
      by_cases hij : i = j₀
      · subst hij; simp [hη_pos.le]
      · simp [hij]
    · change x₀ i + y₀ i ≤ 1
      dsimp [x₀, y₀]
      by_cases hij : i = j₀
      · subst hij
        simp only [↓reduceIte, Pi.single_eq_same]
        split_ifs with hle
        · linarith
        · linarith [hx_le_one i]
      · simp [hij, hx_le_one i]
  · rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_eq_norm, pi_norm_lt_iff hδ]
      intro i
      dsimp [x₀]
      split_ifs with hij hle
      · subst hij; simp [hδ]
      · subst hij
        rw [show xStar i - η - xStar i = -η by ring, abs_neg, abs_of_pos hη_pos]
        exact hη_lt_δ
      · simp [hδ]
    · rw [dist_eq_norm, sub_zero, pi_norm_lt_iff hδ]
      intro i
      dsimp [y₀]
      by_cases hij : i = j₀
      · subst hij; simpa [abs_of_pos hη_pos] using hη_lt_δ
      · simp [hij, hδ]

private lemma false_of_weighted_susceptible_lb {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {γ r : ℝ} {xStar w : Fin n → ℝ} {z₀ : (Fin n → ℝ) × (Fin n → ℝ)}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hA : ∀ i j, 0 ≤ A i j) (hr_pos : 0 < r) (hγr : γ < r) (hw0 : ∀ i, 0 ≤ w i)
    (hleft : ∀ j, ∑ i, w i * xStar i * A i j = r * w j)
    (hz_univ : IsGlobalForwardODESol (networkSIRField A γ) univ z₀ z)
    (hz_mem : ∀ t ≥ 0, z t ∈ sirStateSpace n)
    (hwx_lb : ∀ t ≥ 0, ∀ i, ((r + γ) / (2 * r)) * (w i * xStar i) ≤ w i * (z t).1 i)
    (hL0_pos : 0 < ∑ i, w i * (z 0).2 i) : False := by
  let L : ℝ → ℝ := fun t ↦ ∑ i, w i * (z t).2 i
  let L' : ℝ → ℝ := fun t ↦
    ∑ i, w i * ((z t).1 i * ∑ j, A i j * (z t).2 j - γ * (z t).2 i)
  have hL_cont : ContinuousOn (fun t ↦ -L t) (Ici 0) :=
    (show Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ -(∑ i, w i * p.2 i) by
      fun_prop).comp_continuousOn hz_univ.continuousOn
  have hL_deriv : ∀ s ∈ Ici 0, HasDerivWithinAt (fun t ↦ -L t) (-L' s) (Ici s) s := fun s hs ↦ by
    have hsum : HasDerivWithinAt L (L' s) (Ici 0) s :=
      HasDerivWithinAt.fun_sum fun i _ ↦ (hasDerivWithinAt_infected hz_univ hs i).const_mul (w i)
    exact (hsum.mono (Ici_subset_Ici.mpr hs)).neg
  let μ : ℝ := (r - γ) / 2
  have hμ_pos : 0 < μ := by dsimp [μ]; linarith
  have hL_ineq : ∀ s ∈ Ici 0, -L' s ≤ -(-μ) * (-L s) := fun s hs ↦ by
    have hy_s : ∀ j, 0 ≤ (z s).2 j :=
      infected_nonneg_of_mem_sirStateSpace (hz_mem s hs)
    have hcol : ∀ j, ((r + γ) / 2) * w j ≤ ∑ i, w i * (z s).1 i * A i j := fun j ↦ by
      calc ((r + γ) / 2) * w j
          = ((r + γ) / (2 * r)) * (r * w j) := by field_simp [hr_pos.ne']
        _ = ((r + γ) / (2 * r)) * ∑ i, w i * xStar i * A i j := by rw [hleft j]
        _ = ∑ i, (((r + γ) / (2 * r)) * (w i * xStar i)) * A i j := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i, (w i * (z s).1 i) * A i j := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (hwx_lb s hs i) (hA i j)
    have hL'_eq : L' s = (∑ j, (∑ i, w i * (z s).1 i * A i j) * (z s).2 j) - γ * L s := by
      dsimp [L', L]
      have h1 : ∑ i, w i * ((z s).1 i * ∑ j, A i j * (z s).2 j - γ * (z s).2 i) =
          (∑ i, ∑ j, w i * (z s).1 i * A i j * (z s).2 j) - ∑ i, γ * (w i * (z s).2 i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ by ring
        · ring
      rw [h1, Finset.sum_comm, ← Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    have hsum_lb : ((r + γ) / 2) * L s ≤ ∑ j, (∑ i, w i * (z s).1 i * A i j) * (z s).2 j := by
      dsimp [L]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      calc ((r + γ) / 2) * (w j * (z s).2 j)
          = (((r + γ) / 2) * w j) * (z s).2 j := by ring
        _ ≤ (∑ i, w i * (z s).1 i * A i j) * (z s).2 j :=
            mul_le_mul_of_nonneg_right (hcol j) (hy_s j)
    have hL'_lb : μ * L s ≤ L' s := by
      rw [hL'_eq]; dsimp [μ]; linarith
    linarith
  have hL0_pos' : 0 < L 0 := hL0_pos
  have hW_nonneg : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ ↦ hw0 i
  let T : ℝ := ((∑ i, w i) / L 0 + 1) / μ
  have hT_nonneg : 0 ≤ T := by positivity
  have hgron := le_mul_exp_of_hasDerivWithinAt_le_neg_mul hL_cont hL_deriv hL_ineq hT_nonneg
  rw [sub_zero, neg_neg] at hgron
  have hLT_ge : L 0 * Real.exp (μ * T) ≤ L T := by linarith
  have hLT_le : L T ≤ ∑ i, w i :=
    Finset.sum_le_sum fun i _ ↦ by
      simpa using mul_le_mul_of_nonneg_left
        (infected_le_one_of_mem_sirStateSpace (hz_mem T hT_nonneg) i) (hw0 i)
  have hexp_ge : L 0 + ∑ i, w i ≤ L 0 * Real.exp (μ * T) := by
    have hlin : μ * T + 1 ≤ Real.exp (μ * T) := Real.add_one_le_exp (μ * T)
    have hmul : L 0 * (μ * T + 1) = L 0 + (∑ i, w i) + L 0 := by
      dsimp [T]
      field_simp [hμ_pos.ne', hL0_pos'.ne']
      ring
    nlinarith [mul_le_mul_of_nonneg_left hlin hL0_pos'.le]
  linarith

/-- **Supercritical Lyapunov instability in $\mathcal{S}$**: if `(xStar, 0) ∈ sirEquilibriumSet n`
satisfies `γ < Matrix.perronRoot (Matrix.diagonal xStar * A)` with `0 < γ` and irreducible `A`,
then `(xStar, 0)` is not Lyapunov stable relative to `sirStateSpace n`. -/
theorem not_isLyapunovStableOn_sirStateSpace_of_perronRoot_gt {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ} {xStar : Fin n → ℝ}
    (hA : A.IsIrreducible) (hγ : 0 < γ) (hxStar : (xStar, 0) ∈ sirEquilibriumSet n)
    (hroot : γ < Matrix.perronRoot (Matrix.diagonal xStar * A)) :
    ¬ IsLyapunovStableOn (networkSIRField A γ) (sirStateSpace n) (xStar, 0) := by
  classical
  intro hstab
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal xStar * A
  have hx_nonneg : ∀ i, 0 ≤ xStar i := fun i ↦ (hxStar.1 i).1
  have hMT_nonneg : ∀ i j, 0 ≤ Mᵀ i j := fun i j ↦ by
    change 0 ≤ (Matrix.diagonal xStar * A) j i
    rw [Matrix.diagonal_mul]
    exact mul_nonneg (hx_nonneg j) (hA.nonneg j i)
  obtain ⟨r, hr0, hspec, w, hw0, hw_ne, hMw⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg hMT_nonneg
  have hr_eq : Matrix.perronRoot M = r := by
    rw [← Matrix.perronRoot_transpose, Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  have hγr : γ < r := hr_eq ▸ hroot
  have hr_pos : 0 < r := hγ.trans hγr
  have hleft : ∀ j, ∑ i, w i * xStar i * A i j = r * w j := fun j ↦ by
    have hj := congrFun hMw j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.diagonal_mul,
      Pi.smul_apply, smul_eq_mul] at hj
    rw [← hj]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨j₀, hj₀_ne⟩ : ∃ j₀, w j₀ ≠ 0 := Function.ne_iff.mp hw_ne
  have hw_j₀ : 0 < w j₀ := lt_of_le_of_ne (hw0 j₀) hj₀_ne.symm
  let Ipos : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < w i ∧ 0 < xStar i
  have hIpos_ne : Ipos.Nonempty := by
    have hpos_sum : 0 < ∑ i, w i * xStar i * A i j₀ := by
      rw [hleft j₀]
      exact mul_pos hr_pos hw_j₀
    obtain ⟨i₀, _, hi₀⟩ := (Finset.sum_pos_iff_of_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (hw0 i) (hx_nonneg i)) (hA.nonneg i j₀)).mp hpos_sum
    have hwx_pos : 0 < w i₀ * xStar i₀ :=
      pos_of_mul_pos_left hi₀ (hA.nonneg i₀ j₀)
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀,
      pos_of_mul_pos_left hwx_pos (hx_nonneg i₀),
      pos_of_mul_pos_right hwx_pos (hw0 i₀)⟩⟩
  let m : ℝ := Ipos.inf' hIpos_ne xStar
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hIpos_ne).mpr fun i hi ↦
    (Finset.mem_filter.mp hi).2.2
  let ε₀ : ℝ := min (1 / 2) ((r - γ) / (2 * r) * m)
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) (mul_pos (div_pos (by linarith) (by positivity)) hm_pos)
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab ε₀ hε₀
  obtain ⟨z₀, hz₀_mem, hz₀_dist, hy₀_pos⟩ := exists_sirStateSpace_perturbation hxStar j₀ hδ
  let z := networkSIRSol A γ z₀
  have hz_univ : IsGlobalForwardODESol (networkSIRField A γ) univ z₀ z :=
    isGlobalForwardODESol_networkSIRSol hA.nonneg hγ.le hz₀_mem
  have hz_mem : ∀ t ≥ 0, z t ∈ sirStateSpace n := fun t ht ↦
    networkSIRSol_mem_sirStateSpace hA.nonneg hγ.le hz₀_mem ht
  have hz_S : IsGlobalForwardODESol (networkSIRField A γ) (sirStateSpace n) z₀ z :=
    ⟨hz_univ.apply_zero, fun t ht ↦ hz_mem t ht, hz_univ.2.2⟩
  have hstay : ∀ t ≥ 0, dist (z t) (xStar, 0) < ε₀ := hδ_stab z₀ hz₀_mem hz₀_dist z hz_S
  have hwx_lb : ∀ t ≥ 0, ∀ i, ((r + γ) / (2 * r)) * (w i * xStar i) ≤ w i * (z t).1 i := by
    intro t ht i
    by_cases hi : i ∈ Ipos
    · have hwi : 0 < w i := (Finset.mem_filter.mp hi).2.1
      have hm_le : m ≤ xStar i := Finset.inf'_le xStar hi
      have hdist_i : |(z t).1 i - xStar i| < ε₀ := by
        have hd1 : dist (z t).1 xStar ≤ dist (z t) (xStar, 0) := le_max_left _ _
        have hd2 : |(z t).1 i - xStar i| ≤ dist (z t).1 xStar := by
          rw [dist_eq_norm]
          exact norm_le_pi_norm ((z t).1 - xStar) i
        exact (hd2.trans hd1).trans_lt (hstay t ht)
      have hε_le : ε₀ ≤ (r - γ) / (2 * r) * xStar i :=
        (min_le_right _ _).trans
          (mul_le_mul_of_nonneg_left hm_le (div_nonneg (by linarith) (by positivity)))
      have hx_lb : ((r + γ) / (2 * r)) * xStar i ≤ (z t).1 i := by
        have hl := (abs_lt.mp hdist_i).1
        have halg : xStar i - (r - γ) / (2 * r) * xStar i = ((r + γ) / (2 * r)) * xStar i := by
          field_simp [hr_pos.ne']
          ring
        linarith
      calc ((r + γ) / (2 * r)) * (w i * xStar i)
          = w i * (((r + γ) / (2 * r)) * xStar i) := by ring
        _ ≤ w i * (z t).1 i := mul_le_mul_of_nonneg_left hx_lb hwi.le
    · have hwx0 : w i * xStar i = 0 := by
        simp only [Ipos, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hi
        rcases hi with hw_le | hx_le
        · rw [le_antisymm hw_le (hw0 i), zero_mul]
        · rw [le_antisymm hx_le (hx_nonneg i), mul_zero]
      rw [hwx0, mul_zero]
      exact mul_nonneg (hw0 i) (susceptible_nonneg_of_mem_sirStateSpace (hz_mem t ht) i)
  have hL0_pos : 0 < ∑ i, w i * (z 0).2 i := by
    rw [hz_univ.apply_zero]
    exact Finset.sum_pos'
      (fun i _ ↦ mul_nonneg (hw0 i) (infected_nonneg_of_mem_sirStateSpace hz₀_mem i))
      ⟨j₀, Finset.mem_univ j₀, mul_pos hw_j₀ hy₀_pos⟩
  exact false_of_weighted_susceptible_lb hA.nonneg hr_pos hγr hw0 hleft hz_univ hz_mem
    hwx_lb hL0_pos

/-- **Supercritical Lyapunov instability on the ambient space**: under the same hypotheses as
`Papers.arxiv_2309_14583.not_isLyapunovStableOn_sirStateSpace_of_perronRoot_gt`, `(xStar, 0)` is
not Lyapunov stable
for `networkSIRField A γ`. -/
theorem not_isLyapunovStable_of_perronRoot_gt {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ} {xStar : Fin n → ℝ}
    (hA : A.IsIrreducible) (hγ : 0 < γ) (hxStar : (xStar, 0) ∈ sirEquilibriumSet n)
    (hroot : γ < Matrix.perronRoot (Matrix.diagonal xStar * A)) :
    ¬ IsLyapunovStable (networkSIRField A γ) (xStar, 0) := by
  intro hstab
  refine not_isLyapunovStableOn_sirStateSpace_of_perronRoot_gt hA hγ hxStar hroot ?_
  intro ε hε
  obtain ⟨δ, hδ, hglobal⟩ := hstab.norm_lt_of_global hε
  refine ⟨δ, hδ, fun z₀ _ hdist z hz t ht ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hz_univ : IsGlobalForwardODESol (networkSIRField A γ) univ (z 0) z :=
    hz.apply_zero.symm ▸ hz.mono_domain (subset_univ _)
  exact hglobal z hz_univ (hz.apply_zero ▸ hdist) t ht

/-- Monotonicity of each susceptible fraction `(z t).1 i` on `[0, ∞)` for entrywise nonnegative
`A` and `0 ≤ γ`. -/
theorem susceptible_antitoneOn_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (hA : ∀ i j, 0 ≤ A i j) (hγ : 0 ≤ γ)
    (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ (z 0) z) (i : Fin n) :
    AntitoneOn (fun t ↦ (z t).1 i) (Ici 0) := by
  have hcont : ContinuousOn (fun t ↦ (z t).1 i) (Ici 0) :=
    continuousOn_susceptible_coord hz.continuousOn i
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
    (f' := fun t ↦ -(z t).1 i * ∑ j, A i j * (z t).2 j) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    exact (hasDerivAt_susceptible hz ht i).hasDerivWithinAt
  · rw [interior_Ici] at ht
    have hmem := isPositivelyInvariant_sirStateSpace_of_nonneg hA hγ z hz hz0 t ht.le
    have hprod : 0 ≤ (z t).1 i * ∑ j, A i j * (z t).2 j :=
      mul_nonneg (susceptible_nonneg_of_mem_sirStateSpace hmem i)
        (Finset.sum_nonneg fun j _ ↦
          mul_nonneg (hA i j) (infected_nonneg_of_mem_sirStateSpace hmem j))
    linarith

/-- For irreducible `A`, `0 < γ`, and `z 0 ∈ sirStateSpace n`, each susceptible fraction
`t ↦ (z t).1 i` is nonincreasing on `[0, ∞)`. -/
theorem susceptible_antitoneOn {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (hA : A.IsIrreducible) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ (z 0) z) (i : Fin n) :
    AntitoneOn (fun t ↦ (z t).1 i) (Ici 0) :=
  susceptible_antitoneOn_of_nonneg hA.nonneg hγ.le hz0 hz i

/-- Strict positivity equivalence for susceptible fractions: `0 < (z 0).1 i` iff
`0 < (z t).1 i` for every `t ≥ 0`. -/
theorem susceptible_pos_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ (z 0) z) (i : Fin n) :
    0 < (z 0).1 i ↔ ∀ t ≥ 0, 0 < (z t).1 i := by
  constructor
  · intro h0 t ht
    rw [susceptible_eq_mul_exp hz ht i]
    exact mul_pos h0 (Real.exp_pos _)
  · exact fun h ↦ h 0 le_rfl

/-- Combined monotonicity and strict positivity equivalence for each susceptible fraction
`t ↦ (z t).1 i` on `[0, ∞)`. -/
theorem susceptible_antitoneOn_and_pos_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (hA : A.IsIrreducible) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ (z 0) z) (i : Fin n) :
    AntitoneOn (fun t ↦ (z t).1 i) (Ici 0) ∧ (0 < (z 0).1 i ↔ ∀ t ≥ 0, 0 < (z t).1 i) :=
  ⟨susceptible_antitoneOn hA hγ hz0 hz i, susceptible_pos_iff hz i⟩

/-- Exponential lower bound `(z 0).2 j * exp (-γ * t) ≤ (z t).2 j` along any global forward
solution in `sirStateSpace n`. -/
theorem infected_ge_mul_exp_neg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (hA : ∀ i j, 0 ≤ A i j) (hγ : 0 ≤ γ)
    (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ (z 0) z) (j : Fin n)
    {t : ℝ} (ht : 0 ≤ t) :
    (z 0).2 j * Real.exp (-γ * t) ≤ (z t).2 j := by
  have hy_cont : ContinuousOn (fun s ↦ (z s).2 j) (Icc 0 t) :=
    (continuousOn_infected_coord hz.continuousOn j).mono Icc_subset_Ici_self
  have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht hy_cont
    (q := fun _ ↦ γ) continuousOn_const (intervalIntegrable_const)
    (fun s hs ↦ hasDerivAt_infected hz hs.1 j) (fun s hs ↦ ?_)
  · simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, neg_mul, mul_comm t γ]
      using hcomp
  · have hmem := isPositivelyInvariant_sirStateSpace_of_nonneg hA hγ z hz hz0 s hs.1.le
    have hnn : 0 ≤ (z s).1 j * ∑ k, A j k * (z s).2 k :=
      mul_nonneg (susceptible_nonneg_of_mem_sirStateSpace hmem j)
        (Finset.sum_nonneg fun k _ ↦
          mul_nonneg (hA j k) (infected_nonneg_of_mem_sirStateSpace hmem k))
    linarith

/-- **Unconditional persistence of infection in initially infected nodes**: if `0 < (z 0).2 j`,
then `0 < (z t).2 j` for all `t ≥ 0`. -/
theorem infected_pos_of_init_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (hA : ∀ i j, 0 ≤ A i j) (hγ : 0 ≤ γ)
    (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ (z 0) z) {j : Fin n}
    (hj : 0 < (z 0).2 j) :
    ∀ t ≥ 0, 0 < (z t).2 j := fun _ ht ↦
  lt_of_lt_of_le (mul_pos hj (Real.exp_pos _)) (infected_ge_mul_exp_neg hA hγ hz0 hz j ht)

/-- **Unconditional nonvanishing of the infected vector**: if `(z 0).2 ≠ 0` and
`z 0 ∈ sirStateSpace n`, then `(z t).2 ≠ 0` for all `t ≥ 0`. -/
theorem infected_ne_zero_of_init_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (hA : ∀ i j, 0 ≤ A i j) (hγ : 0 ≤ γ)
    (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ (z 0) z)
    (hy0 : (z 0).2 ≠ 0) :
    ∀ t ≥ 0, (z t).2 ≠ 0 := by
  obtain ⟨j, hj_ne⟩ := Function.ne_iff.mp hy0
  have hj_pos : 0 < (z 0).2 j :=
    lt_of_le_of_ne (infected_nonneg_of_mem_sirStateSpace hz0 j) hj_ne.symm
  intro t ht hzero
  have hpos := infected_pos_of_init_pos hA hγ hz0 hz hj_pos t ht
  rw [hzero, Pi.zero_apply] at hpos
  exact lt_irrefl 0 hpos

private lemma infected_pos_step_of_edge {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (hA : ∀ i j, 0 ≤ A i j) (hγ : 0 ≤ γ)
    (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ (z 0) z)
    {u v : Fin n} (hAuv : 0 < A u v) (hxu0 : 0 < (z 0).1 u)
    (hyv : ∀ t > 0, 0 < (z t).2 v) :
    ∀ t > 0, 0 < (z t).2 u := by
  intro t ht
  have hmem_all : ∀ s ≥ 0, z s ∈ sirStateSpace n :=
    isPositivelyInvariant_sirStateSpace_of_nonneg hA hγ z hz hz0
  by_contra hnot
  have hyu_t : (z t).2 u = 0 :=
    le_antisymm (not_lt.mp hnot) (infected_nonneg_of_mem_sirStateSpace (hmem_all t ht.le) u)
  have hyu_zero_on : ∀ s ∈ Icc 0 t, (z s).2 u = 0 := fun s hs ↦ by
    have hnn := infected_nonneg_of_mem_sirStateSpace (hmem_all s hs.1) u
    by_contra hs_ne
    have hs_pos : 0 < (z s).2 u := lt_of_le_of_ne hnn (Ne.symm hs_ne)
    let zShift : ℝ → (Fin n → ℝ) × (Fin n → ℝ) := fun r ↦ z (r + s)
    have hshift0 : zShift 0 = z s := by simp [zShift]
    have hshift : IsGlobalForwardODESol (networkSIRField A γ) univ (zShift 0) zShift :=
      hshift0.symm ▸ hz.shift hs.1
    have hpos_end := infected_pos_of_init_pos (z := zShift) hA hγ
      (hshift0 ▸ hmem_all s hs.1) hshift (hshift0.symm ▸ hs_pos) (t - s) (sub_nonneg.mpr hs.2)
    simp only [zShift, sub_add_cancel] at hpos_end
    exact hpos_end.ne' hyu_t
  let mid : ℝ := t / 2
  have hmid_pos : 0 < mid := half_pos ht
  have hmid_mem : mid ∈ Ioo 0 t := ⟨hmid_pos, half_lt_self ht⟩
  have hev : (fun s ↦ (z s).2 u) =ᶠ[𝓝 mid] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [Ioo_mem_nhds hmid_mem.1 hmid_mem.2] with s hs
    exact hyu_zero_on s (Ioo_subset_Icc_self hs)
  have hd0 : HasDerivAt (fun s ↦ (z s).2 u) 0 mid :=
    (hasDerivAt_const mid (0 : ℝ)).congr_of_eventuallyEq hev
  have hd_eq : (z mid).1 u * ∑ j, A u j * (z mid).2 j - γ * (z mid).2 u = 0 :=
    (hasDerivAt_infected hz hmid_pos u).unique hd0
  rw [hyu_zero_on mid (Ioo_subset_Icc_self hmid_mem), mul_zero, sub_zero] at hd_eq
  have hxu_mid : 0 < (z mid).1 u := (susceptible_pos_iff hz u).mp hxu0 mid hmid_pos.le
  have hsum_pos : 0 < ∑ j, A u j * (z mid).2 j :=
    Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (hA u j)
        (infected_nonneg_of_mem_sirStateSpace (hmem_all mid hmid_pos.le) j))
      ⟨v, Finset.mem_univ v, mul_pos hAuv (hyv mid hmid_pos)⟩
  exact (mul_pos hxu_mid hsum_pos).ne' hd_eq

/-- **Strict positivity of all infected fractions for `t > 0`**: when `A` is irreducible,
`0 < γ`, `z 0 ∈ sirStateSpace n`, every subpopulation initially has strictly positive susceptible
fraction (`∀ i, 0 < (z 0).1 i`), and `(z 0).2 ≠ 0`, every coordinate `(z t).2 i` is strictly
positive for all `t > 0`. -/
theorem infected_pos_of_susceptible_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {γ : ℝ} {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hA : A.IsIrreducible) (hγ : 0 < γ) (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ (z 0) z)
    (hx0 : ∀ i, 0 < (z 0).1 i) (hy0 : (z 0).2 ≠ 0) :
    ∀ t > 0, ∀ i, 0 < (z t).2 i := by
  obtain ⟨j₀, hj₀_ne⟩ := Function.ne_iff.mp hy0
  have hj₀_pos : 0 < (z 0).2 j₀ :=
    lt_of_le_of_ne (infected_nonneg_of_mem_sirStateSpace hz0 j₀) hj₀_ne.symm
  have hbase : ∀ t > 0, 0 < (z t).2 j₀ := fun t ht ↦
    infected_pos_of_init_pos hA.nonneg hγ.le hz0 hz hj₀_pos t ht.le
  have hpath : ∀ {k : Fin n} (p : @Quiver.Path (Fin n) Aᵀ.toQuiver j₀ k),
      ∀ t > 0, 0 < (z t).2 k := by
    intro k p
    induction p with
    | nil => exact hbase
    | @cons b c q e ih =>
      have hAcb : 0 < A c b := e.down
      exact infected_pos_step_of_edge hA.nonneg hγ.le hz0 hz hAcb (hx0 c) ih
  intro t ht i
  let _ : Quiver (Fin n) := Aᵀ.toQuiver
  obtain ⟨p, _⟩ := hA.transpose.connected j₀ i
  exact hpath p t ht

/-- **Counterexample to strict infection positivity without `∀ i, 0 < (z 0).1 i`**: on `Fin 2`
with irreducible all-ones interaction matrix `A`, recovery rate `γ = 1`, and initial state
`z₀ = (![0, 1 / 2], ![0, 1 / 2]) ∈ sirStateSpace 2` satisfying `z₀.2 ≠ 0`, every global forward
solution has `(z t).1 0 = 0` and `(z t).2 0 = 0` for all `t ≥ 0` (so `¬ ∀ t > 0, ∀ i,
0 < (z t).2 i` along `networkSIRSol A 1 z₀`). -/
theorem exists_counterexample_prop_basic_v :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℝ))
    let z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![0, 1 / 2], ![0, 1 / 2])
    A.IsIrreducible ∧ (0 : ℝ) < 1 ∧ z₀ ∈ sirStateSpace 2 ∧ z₀.2 ≠ 0 ∧
      (∀ z, IsGlobalForwardODESol (networkSIRField A 1) univ z₀ z →
        ∀ t ≥ 0, (z t).1 0 = 0 ∧ (z t).2 0 = 0) ∧
      ¬ ∀ t > 0, ∀ i : Fin 2, 0 < (networkSIRSol A 1 z₀ t).2 i := by
  intro A z₀
  have hA_irr : A.IsIrreducible := by
    refine ⟨fun _ _ ↦ by simp [A], fun i j ↦ ?_⟩
    let _ : Quiver (Fin 2) := A.toQuiver
    exact ⟨Quiver.Hom.toPath (PLift.up (by simp [A] : 0 < A i j)), by simp⟩
  have hz₀_mem : z₀ ∈ sirStateSpace 2 := by
    refine mem_sirStateSpace_of_nonneg_of_add_le_one (fun i ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
    · fin_cases i <;> norm_num [z₀]
    · fin_cases i <;> norm_num [z₀]
    · fin_cases i <;> norm_num [z₀]
  have hz₀_ne : z₀.2 ≠ 0 := by
    intro h
    have h1 : z₀.2 1 = 0 := congrFun h 1
    norm_num [z₀] at h1
  have hzero_traj : ∀ z, IsGlobalForwardODESol (networkSIRField A 1) univ z₀ z →
      ∀ t ≥ 0, (z t).1 0 = 0 ∧ (z t).2 0 = 0 := by
    intro z hz t ht
    have hz' : IsGlobalForwardODESol (networkSIRField A 1) univ (z 0) z :=
      hz.apply_zero.symm ▸ hz
    have hx0_init : (z 0).1 0 = 0 := by rw [hz.apply_zero]; rfl
    have hx0_all : ∀ s ≥ 0, (z s).1 0 = 0 := (susceptible_eq_zero_iff hz' 0).mp hx0_init
    have hy0_deriv : ∀ s ≥ 0, HasDerivWithinAt (fun r ↦ (z r).2 0) ((-1) * (z s).2 0)
        (Ici 0) s := fun s hs ↦ by
      refine (hasDerivWithinAt_infected hz' hs 0).congr_deriv ?_
      rw [hx0_all s hs]
      ring
    have hy0_eq := eq_mul_exp_of_hasDerivWithinAt_mul hy0_deriv t ht
    have hy0_init : (z 0).2 0 = 0 := by rw [hz.apply_zero]; rfl
    rw [hy0_init, zero_mul] at hy0_eq
    exact ⟨hx0_all t ht, hy0_eq⟩
  refine ⟨hA_irr, zero_lt_one, hz₀_mem, hz₀_ne, hzero_traj, fun hall ↦ ?_⟩
  have hsol := isGlobalForwardODESol_networkSIRSol hA_irr.nonneg zero_le_one hz₀_mem
  have hy0 := (hzero_traj _ hsol 1 zero_le_one).2
  exact (hall 1 zero_lt_one 0).ne' hy0

/-- Asymptotic convergence of susceptible and infected trajectories as `t → +∞` for any
entrywise nonnegative `A` and `0 < γ`. -/
theorem exists_tendsto_sir_limit_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (hA : ∀ i j, 0 ≤ A i j) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ (z 0) z) :
    ∃ xStar : Fin n → ℝ, (∀ i, 0 ≤ xStar i) ∧ xStar ≤ (z 0).1 ∧
      Tendsto (fun t ↦ (z t).1) atTop (𝓝 xStar) ∧
      Tendsto (fun t ↦ (z t).2) atTop (𝓝 0) := by
  have hmem : ∀ t ≥ 0, z t ∈ sirStateSpace n :=
    isPositivelyInvariant_sirStateSpace_of_nonneg hA hγ.le z hz hz0
  -- Extend an `AntitoneOn (Ici 0)` bounded-below function to a global `Antitone` function via
  -- `max t 0` to apply `tendsto_atTop_ciInf`.
  have hanti_lim : ∀ {g : ℝ → ℝ}, AntitoneOn g (Ici 0) → (∀ t ≥ 0, 0 ≤ g t) →
      ∃ c : ℝ, 0 ≤ c ∧ c ≤ g 0 ∧ Tendsto g atTop (𝓝 c) := by
    intro g hg_anti hg_nn
    let gExt : ℝ → ℝ := fun t ↦ g (max t 0)
    have hgExt_anti : Antitone gExt := fun a b hab ↦
      hg_anti (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
    have hgExt_bdd : BddBelow (range gExt) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨t, rfl⟩
      exact hg_nn (max t 0) (le_max_right t 0)
    have hlim_ext : Tendsto gExt atTop (𝓝 (⨅ t, gExt t)) :=
      tendsto_atTop_ciInf hgExt_anti hgExt_bdd
    have hlim : Tendsto g atTop (𝓝 (⨅ t, gExt t)) :=
      hlim_ext.congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        dsimp [gExt]
        rw [max_eq_left ht])
    have hc_nn : 0 ≤ ⨅ t, gExt t := le_ciInf fun t ↦ hg_nn (max t 0) (le_max_right t 0)
    have hc_le : ⨅ t, gExt t ≤ g 0 :=
      (ciInf_le hgExt_bdd (0 : ℝ)).trans_eq (by simp [gExt])
    exact ⟨⨅ t, gExt t, hc_nn, hc_le, hlim⟩
  have hx_lim_coord : ∀ i : Fin n, ∃ c : ℝ, 0 ≤ c ∧ c ≤ (z 0).1 i ∧
      Tendsto (fun t ↦ (z t).1 i) atTop (𝓝 c) := fun i ↦
    hanti_lim (susceptible_antitoneOn_of_nonneg hA hγ.le hz0 hz i)
      (fun t ht ↦ susceptible_nonneg_of_mem_sirStateSpace (hmem t ht) i)
  choose xStar hxStar_nn hxStar_le hxStar_tendsto using hx_lim_coord
  have hu_anti : ∀ i : Fin n, AntitoneOn (fun t ↦ (z t).1 i + (z t).2 i) (Ici 0) := fun i ↦ by
    have hcont : ContinuousOn (fun t ↦ (z t).1 i + (z t).2 i) (Ici 0) :=
      (continuousOn_susceptible_coord hz.continuousOn i).add
        (continuousOn_infected_coord hz.continuousOn i)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
      (f' := fun t ↦ -γ * (z t).2 i) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      exact (hasDerivAt_susceptible_add_infected hz ht i).hasDerivWithinAt
    · rw [interior_Ici] at ht
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le)
        (infected_nonneg_of_mem_sirStateSpace (hmem t ht.le) i)
  have hy_tendsto_zero : ∀ i : Fin n, Tendsto (fun t ↦ (z t).2 i) atTop (𝓝 0) := fun i ↦ by
    obtain ⟨uStar, _, _, hu_lim⟩ := hanti_lim (hu_anti i) fun t ht ↦
      add_nonneg (susceptible_nonneg_of_mem_sirStateSpace (hmem t ht) i)
        (infected_nonneg_of_mem_sirStateSpace (hmem t ht) i)
    let yStar : ℝ := uStar - xStar i
    have hy_lim : Tendsto (fun t ↦ (z t).2 i) atTop (𝓝 yStar) := by
      simpa only [add_sub_cancel_left] using hu_lim.sub (hxStar_tendsto i)
    have hyStar_nn : 0 ≤ yStar := ge_of_tendsto hy_lim
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact infected_nonneg_of_mem_sirStateSpace (hmem t ht) i)
    have hyStar_zero : yStar = 0 := by
      by_contra hne
      have hyStar_pos : 0 < yStar := lt_of_le_of_ne hyStar_nn (Ne.symm hne)
      have hev := hy_lim.eventually (Ioi_mem_nhds (half_lt_self hyStar_pos))
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
      let T : ℝ := max T₀ 0
      have hT_nn : 0 ≤ T := le_max_right _ _
      have hy_ge : ∀ t ≥ T, yStar / 2 ≤ (z t).2 i := fun t ht ↦
        (hT₀ t ((le_max_left T₀ 0).trans ht)).le
      let c : ℝ := γ * (yStar / 2)
      have hc_pos : 0 < c := mul_pos hγ (half_pos hyStar_pos)
      have hshift_anti : AntitoneOn (fun t ↦ (z t).1 i + (z t).2 i + c * t) (Ici T) := by
        have hcont : ContinuousOn (fun t ↦ (z t).1 i + (z t).2 i + c * t) (Ici T) :=
          (((continuousOn_susceptible_coord hz.continuousOn i).add
            (continuousOn_infected_coord hz.continuousOn i)).mono
              (Ici_subset_Ici.mpr hT_nn)).add (continuousOn_const.mul continuousOn_id)
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T) hcont
          (f' := fun t ↦ -γ * (z t).2 i + c) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · rw [interior_Ici] at ht
          have ht_pos : 0 < t := hT_nn.trans_lt ht
          have hd := (hasDerivAt_susceptible_add_infected hz ht_pos i).add
            (by simpa using (hasDerivAt_id t).const_mul c :
              HasDerivAt (fun s ↦ c * s) c t)
          exact hd.hasDerivWithinAt
        · rw [interior_Ici] at ht
          have hge := hy_ge t ht.le
          dsimp [c]
          nlinarith
      let T₁ : ℝ := T + ((z T).1 i + (z T).2 i + 1) / c
      have hT_le_T₁ : T ≤ T₁ := by
        have huT_nn : 0 ≤ (z T).1 i + (z T).2 i :=
          add_nonneg (susceptible_nonneg_of_mem_sirStateSpace (hmem T hT_nn) i)
            (infected_nonneg_of_mem_sirStateSpace (hmem T hT_nn) i)
        dsimp [T₁]
        linarith [div_pos (by linarith : 0 < (z T).1 i + (z T).2 i + 1) hc_pos]
      have hcmp := hshift_anti self_mem_Ici hT_le_T₁ hT_le_T₁
      have hT₁_nn : 0 ≤ T₁ := hT_nn.trans hT_le_T₁
      have huT₁_nn : 0 ≤ (z T₁).1 i + (z T₁).2 i :=
        add_nonneg (susceptible_nonneg_of_mem_sirStateSpace (hmem T₁ hT₁_nn) i)
          (infected_nonneg_of_mem_sirStateSpace (hmem T₁ hT₁_nn) i)
      have hmul : c * (T₁ - T) = (z T).1 i + (z T).2 i + 1 := by
        dsimp [T₁]
        field_simp [hc_pos.ne']
        ring
      linarith
    rwa [hyStar_zero] at hy_lim
  exact ⟨xStar, hxStar_nn, hxStar_le, tendsto_pi_nhds.mpr hxStar_tendsto,
    tendsto_pi_nhds.mpr hy_tendsto_zero⟩

/-- **Asymptotic convergence of network SIR trajectories**: for irreducible `A`, `0 < γ`, and
`z 0 ∈ sirStateSpace n`, `(z t).1` converges as `t → +∞` to an equilibrium susceptible profile
`0 ≤ xStar ≤ (z 0).1` while `(z t).2` converges to `0`. -/
theorem exists_tendsto_sir_limit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    {z : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} (hA : A.IsIrreducible) (hγ : 0 < γ)
    (hz0 : z 0 ∈ sirStateSpace n)
    (hz : IsGlobalForwardODESol (networkSIRField A γ) univ (z 0) z) :
    ∃ xStar : Fin n → ℝ, (∀ i, 0 ≤ xStar i) ∧ xStar ≤ (z 0).1 ∧
      Tendsto (fun t ↦ (z t).1) atTop (𝓝 xStar) ∧
      Tendsto (fun t ↦ (z t).2) atTop (𝓝 0) :=
  exists_tendsto_sir_limit_of_nonneg hA.nonneg hγ hz0 hz

end QualitativeProperties

end Papers.arxiv_2309_14583

end
