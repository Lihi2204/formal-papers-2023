module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jezdimir Milosevic, Mathieu Dahan, Saurabh
   Amin, Henrik Sandberg, "Strategic Monitoring of Networked Systems with Heterogeneous Security
   Levels", arXiv:2304.04131, https://arxiv.org/abs/2304.04131v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04131.StructuralBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Covering Set MIP and Coordination Reconstruction

This module formalizes the generalized covering set mixed-integer program $(\mathcal{C})$, its
equivalence with the relaxed network monitoring problem $(\overline{\mathcal{M}})$, the
coordination strategy reconstruction via Dziubiński–Roy marginal decomposition, and the
cardinality-constrained node-basis extension under standard Lean axioms for
Milosevic–Dahan–Amin–Sandberg (`arXiv:2304.04131v1`).

## Main declarations

- `Papers.arxiv_2304_04131.coveringBigM`, `IsCoveringMIPFeasible`, `IsCoveringMIPOptimal`,
  `coveringMIPValue`, `exists_isCoveringMIPOptimal`, `relaxedValue_eq_coveringMIPValue`.
- `Papers.arxiv_2304_04131.isMaxOn_relaxedObj_of_isCoveringMIPOptimal`,
  `isMaxOn_relaxedObj_and_sum_eq_iff_exists_isCoveringMIPOptimal`, `IsCoveringMIPLeFeasible`,
  `IsCoveringMIPLeOptimal`, `coveringMIPLeValue`, `coveringMIPLeValue_eq_relaxedValue`,
  `isMaxOn_relaxedObj_iff_exists_isCoveringMIPLeOptimal`.
- `Papers.arxiv_2304_04131.exists_strategy_of_isCoveringMIPOptimal`,
  `IsCardCoveringMIPFeasible`, `IsCardCoveringMIPOptimal`, `cardCoveringMIPValue`,
  `cardCoveringMIPValue_eq_sSup_relaxedObj`, `exists_strategy_of_isCardCoveringMIPOptimal`.

## Source correspondence

- `TCNS_Manuscript.tex` Section 3.3 (`\label{sec:Approach}`, `\eqref{eq:M}`, `\eqref{term1}`,
  `\eqref{term2}`, `\eqref{resource_constraint}`, lines 551–624, 1625–1633).
- `TCNS_Manuscript.tex` Section 5.3 (line 1417): cardinality-constrained covering MIP.

## Formalization Notes

In `arXiv:2304.04131v1`, Proposition 1 (`\label{prop:LB}`, lines 604–607) states that
$\sigma^{1^*} \in \Delta^1$ is optimal for $(\overline{\mathcal{M}})$ (`\eqref{eq:Q}`) if and only
if there exists an optimal $(y^*, z^*, \rho^*)$ of $(\mathcal{C})$ (`\eqref{eq:M}`) with
$\rho^*_x = \mathbb{P}_{X \sim \sigma^{1^*}}(x \in X)$ for all $x \in \mathcal{X}$. Because
$\mathcal{A} = \{X \subseteq \mathcal{X} \mid |X| \le r\}$ contains subsets of size $< r$, an
optimal $\sigma^{1^*}$ of $(\overline{\mathcal{M}})$ with node basis $|C| \le r$ can assign
positive weight to $|X| < r$ and satisfy $\sum_x \mathbb{P}_{X \sim \sigma^{1^*}}(x \in X) < r$,
violating $\sum_x \rho_x = r$ (`\eqref{resource_constraint}`) in $(\mathcal{C})$. Both
$z^*_{(\overline{\mathcal{M}})} = z^*_{(\mathcal{C})}$ and the `"if"` direction hold
unconditionally; requiring $\sum_x \mathbb{P}_{X \sim \sigma^{1^*}}(x \in X) = r$ (or relaxing
`\eqref{resource_constraint}` to $\sum_x \rho_x \le r$ in $(\mathcal{C}_{\le})$) restores the
exact `"if and only if"` characterization.
-/

public section

namespace Papers.arxiv_2304_04131

private lemma eq_sSup_of_mem_forall_le {S : Set ℝ} {z : ℝ} (hz : z ∈ S) (hub : ∀ z' ∈ S, z' ≤ z) :
    z = sSup S :=
  le_antisymm (le_csSup ⟨z, hub⟩ hz) (csSup_le ⟨z, hz⟩ hub)

section BigM

variable {𝒰 : Type*}

/-- Big-M constant $M_1 = 1 - \min_{u \in \mathcal{U}} \varphi_u$ for $(\mathcal{C})$, defaulting
to $1$ when $\mathcal{U}$ is empty. -/
noncomputable def coveringBigM (φ : 𝒰 → ℝ) [Fintype 𝒰] : ℝ :=
  if h : (Finset.univ : Finset 𝒰).Nonempty then 1 - Finset.univ.inf' h φ else 1

/-- Definitional expansion of `coveringBigM`. -/
theorem coveringBigM_def (φ : 𝒰 → ℝ) [Fintype 𝒰] : coveringBigM φ =
    if h : (Finset.univ : Finset 𝒰).Nonempty then 1 - Finset.univ.inf' h φ else 1 := by rfl

/-- For nonempty $\mathcal{U}$, `coveringBigM φ` equals $1 - \min_{u \in \mathcal{U}} \varphi_u$. -/
@[simp]
theorem coveringBigM_of_nonempty (φ : 𝒰 → ℝ) [Fintype 𝒰] [Nonempty 𝒰] :
    coveringBigM φ = 1 - Finset.univ.inf' Finset.univ_nonempty φ := by simp [coveringBigM]

/-- For every component $u \in \mathcal{U}$, $1 - \varphi_u \le M_1$. -/
theorem one_sub_le_coveringBigM (φ : 𝒰 → ℝ) [Fintype 𝒰] (u : 𝒰) : 1 - φ u ≤ coveringBigM φ := by
  have _ : Nonempty 𝒰 := ⟨u⟩
  have hle : Finset.univ.inf' Finset.univ_nonempty φ ≤ φ u := Finset.inf'_le φ (Finset.mem_univ u)
  rw [coveringBigM_of_nonempty]; linarith

/-- When all security levels satisfy $\varphi_u \le 1$, `coveringBigM φ` is nonnegative. -/
theorem coveringBigM_nonneg [Fintype 𝒰] {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1) : 0 ≤ coveringBigM φ := by
  by_cases h : (Finset.univ : Finset 𝒰).Nonempty
  · obtain ⟨u, _⟩ := h; exact (sub_nonneg.mpr (hφ1 u)).trans (one_sub_le_coveringBigM φ u)
  · simp [coveringBigM, h]

/-- When $\mathcal{U}$ is nonempty and $\varphi_u < 1$ everywhere, `coveringBigM φ` is positive. -/
theorem coveringBigM_pos [Fintype 𝒰] [Nonempty 𝒰] {φ : 𝒰 → ℝ} (hφlt : ∀ u, φ u < 1) :
    0 < coveringBigM φ := by
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := 𝒰)) φ
  rw [coveringBigM_of_nonempty]; linarith [hu, hφlt u]

private lemma one_le_locCriticality_add_coveringBigM {𝒳 : Type*} [Fintype 𝒰]
    {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1) (x : 𝒳) :
    1 ≤ locCriticality U φ x + coveringBigM φ := by
  by_cases h : (U x).Nonempty
  · obtain ⟨u, _, hu⟩ := exists_mem_locCriticality_eq h; linarith [one_sub_le_coveringBigM φ u]
  · have hloc : locCriticality U φ x = 1 := by rw [locCriticality_def]; simp [h]
    linarith [coveringBigM_nonneg hφ1]

end BigM

section CoveringMIPFormulations

variable {𝒰 𝒳 : Type*} [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳]

/-- Feasibility of $(y, z, \rho)$ for the generalized covering set MIP $(\mathcal{C})$. -/
def IsCoveringMIPFeasible (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (y : 𝒳 → ℝ) (z : ℝ) (ρ : 𝒳 → ℝ) : Prop :=
  (∀ x : 𝒳, z ≤ locCriticality U φ x + (1 - locCriticality U φ x) * ρ x +
    coveringBigM φ * (1 - y x)) ∧
  (∀ u : 𝒰, z ≤ φ u + coveringBigM φ * ∑ x ∈ Finset.univ.filter (fun x ↦ u ∈ U x), y x) ∧
  (∀ x : 𝒳, 0 ≤ ρ x ∧ ρ x ≤ y x) ∧
  ∑ x : 𝒳, ρ x = (r : ℝ) ∧
  ∀ x : 𝒳, y x = 0 ∨ y x = 1

/-- Optimality of $(y, z, \rho)$ for the generalized covering set MIP $(\mathcal{C})$. -/
def IsCoveringMIPOptimal (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (y : 𝒳 → ℝ) (z : ℝ) (ρ : 𝒳 → ℝ) : Prop :=
  IsCoveringMIPFeasible U φ r y z ρ ∧
    ∀ y' : 𝒳 → ℝ, ∀ z' : ℝ, ∀ ρ' : 𝒳 → ℝ, IsCoveringMIPFeasible U φ r y' z' ρ' → z' ≤ z

/-- Optimal objective value $z^*_{(\mathcal{C})}$ of the generalized covering set MIP
$(\mathcal{C})$. -/
noncomputable def coveringMIPValue (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) : ℝ :=
  sSup {z : ℝ | ∃ y ρ, IsCoveringMIPFeasible U φ r y z ρ}

/-- Every optimal solution $(y, z, \rho)$ of $(\mathcal{C})$ attains `coveringMIPValue U φ r`. -/
theorem IsCoveringMIPOptimal.eq_coveringMIPValue {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {y : 𝒳 → ℝ} {z : ℝ} {ρ : 𝒳 → ℝ} (hopt : IsCoveringMIPOptimal U φ r y z ρ) :
    z = coveringMIPValue U φ r :=
  eq_sSup_of_mem_forall_le ⟨y, ρ, hopt.1⟩ (by rintro _ ⟨y', ρ', hf⟩; exact hopt.2 y' _ ρ' hf)

/-- Feasibility of $(y, z, \rho)$ for the inequality-budget covering MIP $(\mathcal{C}_{\le})$,
replacing $\sum_x \rho_x = r$ with $\sum_x \rho_x \le r$. -/
def IsCoveringMIPLeFeasible (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (y : 𝒳 → ℝ) (z : ℝ) (ρ : 𝒳 → ℝ) : Prop :=
  (∀ x : 𝒳, z ≤ locCriticality U φ x + (1 - locCriticality U φ x) * ρ x +
    coveringBigM φ * (1 - y x)) ∧
  (∀ u : 𝒰, z ≤ φ u + coveringBigM φ * ∑ x ∈ Finset.univ.filter (fun x ↦ u ∈ U x), y x) ∧
  (∀ x : 𝒳, 0 ≤ ρ x ∧ ρ x ≤ y x) ∧
  ∑ x : 𝒳, ρ x ≤ (r : ℝ) ∧
  ∀ x : 𝒳, y x = 0 ∨ y x = 1

/-- Optimality of $(y, z, \rho)$ for the inequality-budget covering MIP $(\mathcal{C}_{\le})$. -/
def IsCoveringMIPLeOptimal (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (y : 𝒳 → ℝ) (z : ℝ) (ρ : 𝒳 → ℝ) : Prop :=
  IsCoveringMIPLeFeasible U φ r y z ρ ∧
    ∀ y' : 𝒳 → ℝ, ∀ z' : ℝ, ∀ ρ' : 𝒳 → ℝ, IsCoveringMIPLeFeasible U φ r y' z' ρ' → z' ≤ z

/-- Optimal objective value of the inequality-budget covering MIP $(\mathcal{C}_{\le})$. -/
noncomputable def coveringMIPLeValue (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) : ℝ :=
  sSup {z : ℝ | ∃ y ρ, IsCoveringMIPLeFeasible U φ r y z ρ}

/-- Every optimal solution $(y, z, \rho)$ of $(\mathcal{C}_{\le})$ attains
`coveringMIPLeValue U φ r`. -/
theorem IsCoveringMIPLeOptimal.eq_coveringMIPLeValue {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {y : 𝒳 → ℝ} {z : ℝ} {ρ : 𝒳 → ℝ} (hopt : IsCoveringMIPLeOptimal U φ r y z ρ) :
    z = coveringMIPLeValue U φ r :=
  eq_sSup_of_mem_forall_le ⟨y, ρ, hopt.1⟩ (by rintro _ ⟨y', ρ', hf⟩; exact hopt.2 y' _ ρ' hf)

/-- Every feasible solution of $(\mathcal{C})$ is feasible for $(\mathcal{C}_{\le})$. -/
theorem IsCoveringMIPFeasible.to_le {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {y : 𝒳 → ℝ} {z : ℝ} {ρ : 𝒳 → ℝ} (hfeas : IsCoveringMIPFeasible U φ r y z ρ) :
    IsCoveringMIPLeFeasible U φ r y z ρ :=
  ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1.le, hfeas.2.2.2.2⟩

/-- Feasibility of $(y, z, \rho)$ for the cardinality-constrained covering MIP adding
$\sum_{x \in \mathcal{X}} y_x \le s$ to $(\mathcal{C})$. -/
def IsCardCoveringMIPFeasible (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r s : ℕ)
    (y : 𝒳 → ℝ) (z : ℝ) (ρ : 𝒳 → ℝ) : Prop :=
  IsCoveringMIPFeasible U φ r y z ρ ∧ ∑ x : 𝒳, y x ≤ (s : ℝ)

/-- Optimality of $(y, z, \rho)$ for the cardinality-constrained covering MIP with limit $s$. -/
def IsCardCoveringMIPOptimal (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r s : ℕ)
    (y : 𝒳 → ℝ) (z : ℝ) (ρ : 𝒳 → ℝ) : Prop :=
  IsCardCoveringMIPFeasible U φ r s y z ρ ∧
    ∀ y' : 𝒳 → ℝ, ∀ z' : ℝ, ∀ ρ' : 𝒳 → ℝ, IsCardCoveringMIPFeasible U φ r s y' z' ρ' → z' ≤ z

/-- Optimal objective value of the cardinality-constrained covering MIP with limit $s$. -/
noncomputable def cardCoveringMIPValue (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r s : ℕ) : ℝ :=
  sSup {z : ℝ | ∃ y ρ, IsCardCoveringMIPFeasible U φ r s y z ρ}

/-- Every optimal solution $(y, z, \rho)$ of the cardinality-constrained covering MIP attains
`cardCoveringMIPValue U φ r s`. -/
theorem IsCardCoveringMIPOptimal.eq_cardCoveringMIPValue {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    {r s : ℕ} {y : 𝒳 → ℝ} {z : ℝ} {ρ : 𝒳 → ℝ}
    (hopt : IsCardCoveringMIPOptimal U φ r s y z ρ) :
    z = cardCoveringMIPValue U φ r s :=
  eq_sSup_of_mem_forall_le ⟨y, ρ, hopt.1⟩ (by rintro _ ⟨y', ρ', hf⟩; exact hopt.2 y' _ ρ' hf)

/-- Unfolding equivalence for `IsCoveringMIPFeasible`. -/
lemma isCoveringMIPFeasible_iff {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {y : 𝒳 → ℝ} {z : ℝ} {ρ : 𝒳 → ℝ} :
    IsCoveringMIPFeasible U φ r y z ρ ↔
      (∀ x : 𝒳, z ≤ locCriticality U φ x + (1 - locCriticality U φ x) * ρ x +
        coveringBigM φ * (1 - y x)) ∧
      (∀ u : 𝒰, z ≤ φ u + coveringBigM φ * ∑ x ∈ Finset.univ.filter (fun x ↦ u ∈ U x), y x) ∧
      (∀ x : 𝒳, 0 ≤ ρ x ∧ ρ x ≤ y x) ∧
      ∑ x : 𝒳, ρ x = (r : ℝ) ∧
      ∀ x : 𝒳, y x = 0 ∨ y x = 1 := by rfl

/-- Unfolding equivalence for `IsCoveringMIPOptimal`. -/
lemma isCoveringMIPOptimal_iff {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {y : 𝒳 → ℝ} {z : ℝ} {ρ : 𝒳 → ℝ} :
    IsCoveringMIPOptimal U φ r y z ρ ↔
      IsCoveringMIPFeasible U φ r y z ρ ∧
        ∀ y' : 𝒳 → ℝ, ∀ z' : ℝ, ∀ ρ' : 𝒳 → ℝ, IsCoveringMIPFeasible U φ r y' z' ρ' → z' ≤ z := by
  rfl

/-- Definitional expansion of `coveringMIPValue`. -/
lemma coveringMIPValue_def (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) :
    coveringMIPValue U φ r = sSup {z : ℝ | ∃ y ρ, IsCoveringMIPFeasible U φ r y z ρ} := by rfl

/-- Unfolding equivalence for `IsCoveringMIPLeFeasible`. -/
lemma isCoveringMIPLeFeasible_iff {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {y : 𝒳 → ℝ} {z : ℝ} {ρ : 𝒳 → ℝ} :
    IsCoveringMIPLeFeasible U φ r y z ρ ↔
      (∀ x : 𝒳, z ≤ locCriticality U φ x + (1 - locCriticality U φ x) * ρ x +
        coveringBigM φ * (1 - y x)) ∧
      (∀ u : 𝒰, z ≤ φ u + coveringBigM φ * ∑ x ∈ Finset.univ.filter (fun x ↦ u ∈ U x), y x) ∧
      (∀ x : 𝒳, 0 ≤ ρ x ∧ ρ x ≤ y x) ∧
      ∑ x : 𝒳, ρ x ≤ (r : ℝ) ∧
      ∀ x : 𝒳, y x = 0 ∨ y x = 1 := by rfl

/-- Unfolding equivalence for `IsCoveringMIPLeOptimal`. -/
lemma isCoveringMIPLeOptimal_iff {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {y : 𝒳 → ℝ} {z : ℝ} {ρ : 𝒳 → ℝ} :
    IsCoveringMIPLeOptimal U φ r y z ρ ↔
      IsCoveringMIPLeFeasible U φ r y z ρ ∧
        ∀ y' : 𝒳 → ℝ, ∀ z' : ℝ, ∀ ρ' : 𝒳 → ℝ, IsCoveringMIPLeFeasible U φ r y' z' ρ' → z' ≤ z := by
  rfl

/-- Definitional expansion of `coveringMIPLeValue`. -/
lemma coveringMIPLeValue_def (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) :
    coveringMIPLeValue U φ r = sSup {z : ℝ | ∃ y ρ, IsCoveringMIPLeFeasible U φ r y z ρ} := by rfl

/-- Unfolding equivalence for `IsCardCoveringMIPFeasible`. -/
lemma isCardCoveringMIPFeasible_iff {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r s : ℕ}
    {y : 𝒳 → ℝ} {z : ℝ} {ρ : 𝒳 → ℝ} :
    IsCardCoveringMIPFeasible U φ r s y z ρ ↔
      IsCoveringMIPFeasible U φ r y z ρ ∧ ∑ x : 𝒳, y x ≤ (s : ℝ) := by rfl

/-- Unfolding equivalence for `IsCardCoveringMIPOptimal`. -/
lemma isCardCoveringMIPOptimal_iff {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r s : ℕ}
    {y : 𝒳 → ℝ} {z : ℝ} {ρ : 𝒳 → ℝ} :
    IsCardCoveringMIPOptimal U φ r s y z ρ ↔
      IsCardCoveringMIPFeasible U φ r s y z ρ ∧
        ∀ y' : 𝒳 → ℝ, ∀ z' : ℝ, ∀ ρ' : 𝒳 → ℝ,
          IsCardCoveringMIPFeasible U φ r s y' z' ρ' → z' ≤ z := by rfl

/-- Definitional expansion of `cardCoveringMIPValue`. -/
lemma cardCoveringMIPValue_def (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r s : ℕ) :
    cardCoveringMIPValue U φ r s =
      sSup {z : ℝ | ∃ y ρ, IsCardCoveringMIPFeasible U φ r s y z ρ} := by rfl

end CoveringMIPFormulations

section BridgeLemmas

variable {𝒰 𝒳 : Type*}

private lemma sum_boole_mem [Fintype 𝒳] [DecidableEq 𝒳] (S : Finset 𝒳) :
    ∑ x : 𝒳, (if x ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one]

private lemma binary_bounds_and_sum [Fintype 𝒳] {y : 𝒳 → ℝ} (hy : ∀ x : 𝒳, y x = 0 ∨ y x = 1) :
    (∀ x : 𝒳, 0 ≤ y x ∧ y x ≤ 1) ∧
      ∑ x : 𝒳, y x = ((Finset.univ.filter fun x ↦ y x = 1).card : ℝ) := by
  refine ⟨fun x ↦ by rcases hy x with h0 | h1 <;> [simp [h0]; simp [h1]], ?_⟩
  have heq : ∑ x : 𝒳, y x = ∑ x : 𝒳, (if y x = 1 then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun x _ ↦ by rcases hy x with h0 | h1 <;> [simp [h0]; simp [h1]]
  rw [heq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma exists_stdSimplex_marginalProb_of_sum_le [Fintype 𝒳] [DecidableEq 𝒳] (r : ℕ)
    (ρ : 𝒳 → ℝ) (h0 : ∀ x, 0 ≤ ρ x) (h1 : ∀ x, ρ x ≤ 1) (hsum : ∑ x : 𝒳, ρ x ≤ (r : ℝ)) :
    ∃ σ : Convexity.StdSimplex ℝ (Action 𝒳 r), ∀ x : 𝒳, marginalProb σ x = ρ x := by
  by_cases hr0 : r = 0
  · subst hr0
    have h0' := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ h0 y).mp
      (le_antisymm (by simpa using hsum) (Finset.sum_nonneg fun y _ ↦ h0 y))
    exact ⟨Convexity.StdSimplex.single (R := ℝ) (emptyAction 𝒳 0),
      fun x ↦ by simp [h0' x (Finset.mem_univ x)]⟩
  · have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
    have hsum0 : 0 ≤ ∑ x : 𝒳, ρ x := Finset.sum_nonneg fun x _ ↦ h0 x
    let c : ℝ := ((r : ℝ) - ∑ x : 𝒳, ρ x) / (r : ℝ)
    let ρ' : 𝒳 ⊕ Fin r → ℝ := Sum.elim ρ (fun _ ↦ c)
    have hρ'0 : ∀ z : 𝒳 ⊕ Fin r, 0 ≤ ρ' z := fun z ↦ by
      cases z with | inl x => exact h0 x | inr _ => exact div_nonneg (sub_nonneg.mpr hsum) hrpos.le
    have hρ'1 : ∀ z : 𝒳 ⊕ Fin r, ρ' z ≤ 1 := fun z ↦ by
      cases z with | inl x => exact h1 x | inr _ => exact (div_le_one hrpos).mpr (by linarith)
    have hρ'sum : ∑ z : 𝒳 ⊕ Fin r, ρ' z = (r : ℝ) := by
      rw [Fintype.sum_sum_type]; simp only [ρ', Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [c]; rw [mul_div_cancel₀ _ hrpos.ne']; ring
    obtain ⟨σ', hmarg', _⟩ := Optimization.exists_stdSimplex_finsetMarginal_card_le
      (α := 𝒳 ⊕ Fin r) r ρ' hρ'0 hρ'1 hρ'sum
    let proj : Action (𝒳 ⊕ Fin r) r → Action 𝒳 r := fun Y ↦
      ⟨Finset.univ.filter (fun x ↦ Sum.inl x ∈ Y.1), by
        have himg : (Finset.univ.filter (fun x : 𝒳 ↦ Sum.inl x ∈ Y.1)).image
            (Sum.inl : 𝒳 → 𝒳 ⊕ Fin r) ⊆ Y.1 := fun z hz ↦ by
          rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
        rw [← Finset.card_image_of_injective _ (Sum.inl_injective (β := Fin r))]
        exact (Finset.card_le_card himg).trans Y.2⟩
    refine ⟨σ'.map proj, fun x ↦ ?_⟩
    rw [marginalProb_def, Optimization.finsetMarginal_apply, Convexity.StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> ring)]
    have heq : (σ'.weights.sum fun Y w ↦ if x ∈ (proj Y).1 then w else 0) =
        Optimization.finsetMarginal σ' (Sum.inl x) := by
      rw [Optimization.finsetMarginal_apply]; exact Finsupp.sum_congr fun Y _ ↦ by simp [proj]
    rw [heq, hmarg' (Sum.inl x)]; rfl

variable [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳]

private lemma card_le_of_isCoveringMIPFeasible {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {y : 𝒳 → ℝ} {z : ℝ} {ρ : 𝒳 → ℝ} (hfeas : IsCoveringMIPFeasible U φ r y z ρ) :
    r ≤ Fintype.card 𝒳 := by
  obtain ⟨_, _, hρ, hsum, hy⟩ := hfeas; have hyb := (binary_bounds_and_sum hy).1
  exact Nat.cast_le.mp (hsum.symm.le.trans
    ((Finset.sum_le_sum fun x _ ↦ (hρ x).2.trans (hyb x).2).trans (by simp)))

private lemma le_one_of_isCoveringMIPLeFeasible [Nonempty 𝒰] {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφ1 : ∀ u, φ u ≤ 1) {r : ℕ} {y : 𝒳 → ℝ} {z : ℝ} {ρ : 𝒳 → ℝ}
    (hfeas : IsCoveringMIPLeFeasible U φ r y z ρ) : z ≤ 1 := by
  obtain ⟨hc1, hc2, hρ, _, hy⟩ := hfeas; obtain ⟨u₀⟩ := ‹Nonempty 𝒰›
  by_cases hex : ∃ x : 𝒳, y x = 1 ∧ u₀ ∈ U x
  · rcases hex with ⟨x₀, hyx₀, _⟩; have h1 := hc1 x₀; rw [hyx₀, sub_self, mul_zero, add_zero] at h1
    nlinarith [sub_nonneg.mpr (locCriticality_le_one (U := U) hφ1 x₀), (hρ x₀).2.trans_eq hyx₀]
  · push Not at hex
    have hzero : ∑ x ∈ Finset.univ.filter (fun x ↦ u₀ ∈ U x), y x = 0 :=
      Finset.sum_eq_zero fun x hx ↦
        (hy x).resolve_right fun h1 ↦ hex x h1 (Finset.mem_filter.mp hx).2
    have h2 := hc2 u₀; rw [hzero, mul_zero, add_zero] at h2; exact h2.trans (hφ1 u₀)

private lemma exists_isCoveringMIPFeasible_of_le [Nonempty 𝒰] {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφ1 : ∀ u, φ u ≤ 1) {r : ℕ} (hr : r ≤ Fintype.card 𝒳) {y₀ : 𝒳 → ℝ} {z : ℝ} {ρ₀ : 𝒳 → ℝ}
    (hfeas : IsCoveringMIPLeFeasible U φ r y₀ z ρ₀) :
    ∃ y₁ ρ₁ : 𝒳 → ℝ, IsCoveringMIPFeasible U φ r y₁ z ρ₁ ∧
      ∑ x : 𝒳, y₁ x ≤ max (∑ x : 𝒳, y₀ x) (r : ℝ) := by
  classical
  have hz1 : z ≤ 1 := le_one_of_isCoveringMIPLeFeasible hφ1 hfeas
  obtain ⟨hc1, hc2, hρ₀, hsum₀, hy₀⟩ := hfeas
  obtain ⟨_, hsum_y₀⟩ := binary_bounds_and_sum hy₀
  let C : Finset 𝒳 := Finset.univ.filter fun x ↦ y₀ x = 1
  by_cases hCr : r ≤ C.card
  · have hr_le_sumy : (r : ℝ) ≤ ∑ x : 𝒳, y₀ x := hsum_y₀ ▸ Nat.cast_le.mpr hCr
    by_cases heq : ∑ x : 𝒳, ρ₀ x = ∑ x : 𝒳, y₀ x
    · exact ⟨y₀, ρ₀, ⟨hc1, hc2, hρ₀, by linarith, hy₀⟩, le_max_left _ _⟩
    · have hlt := lt_of_le_of_ne (Finset.sum_le_sum fun x _ ↦ (hρ₀ x).2) heq
      let t : ℝ := ((r : ℝ) - ∑ x : 𝒳, ρ₀ x) / (∑ x : 𝒳, y₀ x - ∑ x : 𝒳, ρ₀ x)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hsum₀) (sub_pos.mpr hlt).le
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
      let ρ₁ : 𝒳 → ℝ := fun x ↦ (1 - t) * ρ₀ x + t * y₀ x
      have hρ₀_le : ∀ x, ρ₀ x ≤ ρ₁ x := fun x ↦ by dsimp [ρ₁]; nlinarith [(hρ₀ x).2]
      have hle_y₀ : ∀ x, ρ₁ x ≤ y₀ x := fun x ↦ by dsimp [ρ₁]; nlinarith [(hρ₀ x).2]
      refine ⟨y₀, ρ₁, ⟨fun x ↦ (hc1 x).trans (by
          nlinarith [sub_nonneg.mpr (locCriticality_le_one (U := U) hφ1 x), hρ₀_le x]),
        hc2, fun x ↦ ⟨(hρ₀ x).1.trans (hρ₀_le x), hle_y₀ x⟩, ?_, hy₀⟩, le_max_left _ _⟩
      have hne : ∑ x : 𝒳, y₀ x - ∑ x : 𝒳, ρ₀ x ≠ 0 := (sub_pos.mpr hlt).ne'
      calc
        ∑ x : 𝒳, ρ₁ x = (1 - t) * (∑ x : 𝒳, ρ₀ x) + t * (∑ x : 𝒳, y₀ x) := by
          simp only [ρ₁, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = ∑ x : 𝒳, ρ₀ x + t * (∑ x : 𝒳, y₀ x - ∑ x : 𝒳, ρ₀ x) := by ring
        _ = (r : ℝ) := by dsimp [t]; rw [div_mul_cancel₀ _ hne]; ring
  · push Not at hCr
    have hcard_sdiff : r - C.card ≤ (Finset.univ \ C).card := by
      have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset 𝒳) C
      rw [Finset.univ_inter, Finset.card_univ] at h1; omega
    obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hcard_sdiff
    have hdisj : Disjoint C D := Finset.disjoint_left.mpr fun x hxC hxD ↦
      (Finset.mem_sdiff.mp (hDsub hxD)).2 hxC
    have hCDcard : (C ∪ D).card = r := by rw [Finset.card_union_of_disjoint hdisj]; omega
    let y₁ : 𝒳 → ℝ := fun x ↦ if x ∈ C ∪ D then 1 else 0
    have hy₀_le_y₁ : ∀ x : 𝒳, y₀ x ≤ y₁ x := fun x ↦ by
      rcases hy₀ x with h0 | h1
      · dsimp [y₁]; split_ifs <;> linarith
      · have hxCD : x ∈ C ∪ D :=
          Finset.mem_union_left D (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩)
        dsimp [y₁]; rw [h1]; simp [hxCD]
    have hsum_y₁ : ∑ x : 𝒳, y₁ x = (r : ℝ) := by dsimp [y₁]; rw [sum_boole_mem (C ∪ D), hCDcard]
    refine ⟨y₁, y₁, ⟨fun x ↦ ?_, fun u ↦ ?_, fun x ↦ by dsimp [y₁]; split_ifs <;> norm_num,
      hsum_y₁, fun x ↦ by dsimp [y₁]; split_ifs <;> simp⟩, hsum_y₁ ▸ le_max_right _ _⟩
    · by_cases hx : x ∈ C ∪ D
      · dsimp [y₁]; simp only [hx, ↓reduceIte, sub_self, mul_zero, add_zero, mul_one]; linarith
      · have hxnotC : x ∉ C := fun hxC ↦ hx (Finset.mem_union_left D hxC)
        have hy₀0 : y₀ x = 0 := (hy₀ x).resolve_right fun h1 ↦
          hxnotC (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩)
        have hρ₀0 : ρ₀ x = 0 := le_antisymm ((hρ₀ x).2.trans_eq hy₀0) (hρ₀ x).1
        have h1 := hc1 x; dsimp [y₁]; simp only [hx, ↓reduceIte]; rw [hy₀0, hρ₀0] at h1; exact h1
    · have hM0 : 0 ≤ coveringBigM φ := coveringBigM_nonneg hφ1
      have hmono := Finset.sum_le_sum (s := Finset.univ.filter fun x ↦ u ∈ U x)
        fun x _ ↦ hy₀_le_y₁ x
      exact (hc2 u).trans (by nlinarith)

variable [DecidableEq 𝒳]

private lemma le_relaxedObj_of_isCoveringMIPLeFeasible [Nonempty 𝒰] {U : 𝒳 → Finset 𝒰}
    {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1) {r : ℕ} {y : 𝒳 → ℝ} {z : ℝ} {ρ : 𝒳 → ℝ}
    (hfeas : IsCoveringMIPLeFeasible U φ r y z ρ)
    {σ : Convexity.StdSimplex ℝ (Action 𝒳 r)} (hmarg : ∀ x : 𝒳, marginalProb σ x = ρ x) :
    z ≤ relaxedObj U φ r σ ∧ nodeBasis σ ⊆ Finset.univ.filter (fun x ↦ y x = 1) := by
  have hz1 : z ≤ 1 := le_one_of_isCoveringMIPLeFeasible hφ1 hfeas
  obtain ⟨hc1, hc2, hρ, _, hy⟩ := hfeas
  have hsub : nodeBasis σ ⊆ Finset.univ.filter (fun x ↦ y x = 1) := fun x hx ↦ by
    rw [mem_nodeBasis_iff_marginalProb_pos, hmarg x] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (hy x).resolve_left (by linarith [(hρ x).2])⟩
  refine ⟨?_, hsub⟩; rw [relaxedObj_eq_min_restrictedObj]
  refine le_min ?_ ((le_unmonitoredMin_iff hz1).mpr fun u hu ↦ ?_)
  · by_cases hB : (nodeBasis σ).Nonempty
    · rw [le_restrictedObj_iff hB]; intro x hx; have h1 := hc1 x
      rw [(Finset.mem_filter.mp (hsub hx)).2, sub_self, mul_zero, add_zero] at h1
      rwa [expectedLocPostSecurity_eq, hmarg x]
    · rw [restrictedObj_def]; simp [hB, hz1]
  · by_cases hex : ∃ x : 𝒳, y x = 1 ∧ u ∈ U x
    · rcases hex with ⟨x₀, hy1, hux₀⟩
      have hx₀not : x₀ ∉ nodeBasis σ := fun hx₀B ↦ hu (mem_monitoredSet_iff.mpr ⟨x₀, hx₀B, hux₀⟩)
      have hρ0 : ρ x₀ = 0 := by rw [← hmarg x₀, marginalProb_eq_zero_of_not_mem_nodeBasis hx₀not]
      have h1 := hc1 x₀; rw [hy1, hρ0, sub_self, mul_zero, mul_zero, add_zero, add_zero] at h1
      exact h1.trans (locCriticality_le hux₀)
    · push Not at hex
      have hzero : ∑ x ∈ Finset.univ.filter (fun x ↦ u ∈ U x), y x = 0 :=
        Finset.sum_eq_zero fun x hx ↦
          (hy x).resolve_right fun h1 ↦ hex x h1 (Finset.mem_filter.mp hx).2
      have h2 := hc2 u; rw [hzero, mul_zero, add_zero] at h2; exact h2

private lemma le_relaxedValue_of_isCoveringMIPLeFeasible [Nonempty 𝒰] {U : 𝒳 → Finset 𝒰}
    {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1) {r : ℕ} {y : 𝒳 → ℝ} {z : ℝ} {ρ : 𝒳 → ℝ}
    (hfeas : IsCoveringMIPLeFeasible U φ r y z ρ) : z ≤ relaxedValue U φ r := by
  have hyb := (binary_bounds_and_sum hfeas.2.2.2.2).1
  obtain ⟨σ, hmarg⟩ := exists_stdSimplex_marginalProb_of_sum_le r ρ
    (fun x ↦ (hfeas.2.2.1 x).1) (fun x ↦ (hfeas.2.2.1 x).2.trans (hyb x).2) hfeas.2.2.2.1
  exact (le_relaxedObj_of_isCoveringMIPLeFeasible hφ1 hfeas hmarg).1.trans
    (relaxedObj_le_relaxedValue U φ r σ)

private lemma isCoveringMIPLeFeasible_of_strategy (U : 𝒳 → Finset 𝒰) {φ : 𝒰 → ℝ}
    (hφ1 : ∀ u, φ u ≤ 1) {r : ℕ} (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    IsCoveringMIPLeFeasible U φ r (fun x ↦ if x ∈ nodeBasis σ then 1 else 0)
      (relaxedObj U φ r σ) (marginalProb σ) ∧
      ∑ x : 𝒳, (if x ∈ nodeBasis σ then (1 : ℝ) else 0) = ((nodeBasis σ).card : ℝ) := by
  refine ⟨⟨fun x ↦ ?_, fun u ↦ ?_, fun x ↦ ?_, sum_marginalProb_le σ,
    fun x ↦ by dsimp only; split_ifs <;> simp⟩, sum_boole_mem (nodeBasis σ)⟩
  · by_cases hx : x ∈ nodeBasis σ
    · simp only [hx, ↓reduceIte, sub_self, mul_zero, add_zero]
      rw [← expectedLocPostSecurity_eq, relaxedObj_eq_min_restrictedObj]
      exact (min_le_left _ _).trans (restrictedObj_le_expectedLocPostSecurity hx σ)
    · simp only [hx, ↓reduceIte, sub_zero, mul_one,
        marginalProb_eq_zero_of_not_mem_nodeBasis hx, mul_zero, add_zero]
      exact (relaxedObj_le_one hφ1 r σ).trans (one_le_locCriticality_add_coveringBigM hφ1 x)
  · by_cases hu : u ∈ monitoredSet U (nodeBasis σ)
    · rcases mem_monitoredSet_iff.mp hu with ⟨x₀, hx₀, hux₀⟩
      have h1le : (1 : ℝ) ≤ ∑ x ∈ Finset.univ.filter (fun x ↦ u ∈ U x),
          (if x ∈ nodeBasis σ then (1 : ℝ) else 0) := by
        have hterm : (1 : ℝ) = if x₀ ∈ nodeBasis σ then (1 : ℝ) else 0 := by simp [hx₀]
        exact hterm.trans_le (Finset.single_le_sum
          (f := fun x ↦ if x ∈ nodeBasis σ then (1 : ℝ) else 0)
          (fun x _ ↦ by split_ifs <;> norm_num) (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hux₀⟩))
      nlinarith [coveringBigM_nonneg hφ1, relaxedObj_le_one (U := U) hφ1 r σ,
        one_sub_le_coveringBigM φ u]
    · have hle : relaxedObj U φ r σ ≤ φ u := relaxedObj_eq_min_restrictedObj U φ r σ ▸
        (min_le_right _ _).trans (unmonitoredMin_le_of_not_mem hu)
      have hnonneg : 0 ≤ coveringBigM φ * ∑ x ∈ Finset.univ.filter (fun x ↦ u ∈ U x),
          (if x ∈ nodeBasis σ then (1 : ℝ) else 0) :=
        mul_nonneg (coveringBigM_nonneg hφ1) (Finset.sum_nonneg fun x _ ↦ by split_ifs <;> norm_num)
      linarith
  · refine ⟨marginalProb_nonneg σ x, ?_⟩
    by_cases hx : x ∈ nodeBasis σ
    · simp only [hx, ↓reduceIte, marginalProb_le_one σ x]
    · simp only [hx, ↓reduceIte, marginalProb_eq_zero_of_not_mem_nodeBasis hx, le_rfl]

private lemma isMaxOn_relaxedObj_iff_eq_relaxedValue {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {σ : Convexity.StdSimplex ℝ (Action 𝒳 r)} :
    IsMaxOn (relaxedObj U φ r) Set.univ σ ↔ relaxedObj U φ r σ = relaxedValue U φ r :=
  ⟨fun hmax ↦ le_antisymm (relaxedObj_le_relaxedValue U φ r σ)
      (relaxedValue_def U φ r ▸
        csSup_le (Set.univ_nonempty.image _) (by rintro _ ⟨τ, hτ, rfl⟩; exact hmax hτ)),
    fun heq τ _ ↦ heq.symm ▸ relaxedObj_le_relaxedValue U φ r τ⟩

end BridgeLemmas

section EquivalenceAndCoordination

variable {𝒰 𝒳 : Type*} [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳] [Nonempty 𝒰]

private lemma exists_coveringOptimal_at_relaxedValue [DecidableEq 𝒳] {U : 𝒳 → Finset 𝒰}
    {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1) {r : ℕ} (hr : r ≤ Fintype.card 𝒳) :
    ∃ y ρ, IsCoveringMIPOptimal U φ r y (relaxedValue U φ r) ρ := by
  obtain ⟨σ, _, hσeq⟩ := exists_isMaxOn_relaxedObj (U := U) hφ1 r
  have hle_feas := hσeq ▸ (isCoveringMIPLeFeasible_of_strategy U hφ1 σ).1
  obtain ⟨y, ρ, hfeas, _⟩ := exists_isCoveringMIPFeasible_of_le hφ1 hr hle_feas
  exact ⟨y, ρ, hfeas, fun _ _ _ hf' ↦ le_relaxedValue_of_isCoveringMIPLeFeasible hφ1 hf'.to_le⟩

private lemma exists_coveringLeOptimal_at_relaxedValue [DecidableEq 𝒳] {U : 𝒳 → Finset 𝒰}
    {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1) (r : ℕ) :
    ∃ y ρ, IsCoveringMIPLeOptimal U φ r y (relaxedValue U φ r) ρ := by
  obtain ⟨σ, _, hσeq⟩ := exists_isMaxOn_relaxedObj (U := U) hφ1 r
  exact ⟨_, _, hσeq ▸ (isCoveringMIPLeFeasible_of_strategy U hφ1 σ).1,
    fun _ _ _ hf' ↦ le_relaxedValue_of_isCoveringMIPLeFeasible hφ1 hf'⟩

/-- Feasibility and attainment of the generalized covering set MIP $(\mathcal{C})$ when
$\mathcal{U}$ is nonempty, $\varphi_u \le 1$, and $r \le |\mathcal{X}|$. -/
theorem exists_isCoveringMIPOptimal {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1)
    {r : ℕ} (hr : r ≤ Fintype.card 𝒳) :
    ∃ y z ρ, IsCoveringMIPOptimal U φ r y z ρ ∧ z = coveringMIPValue U φ r := by
  classical obtain ⟨y, ρ, h⟩ := exists_coveringOptimal_at_relaxedValue (U := U) hφ1 hr
  exact ⟨y, _, ρ, h, h.eq_coveringMIPValue⟩

/-- Attainment of $(\mathcal{C})$ under full network coverage and $r < n^*$. -/
theorem exists_isCoveringMIPOptimal_of_lt_minSetCoverCard {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x) (hφ1 : ∀ u, φ u ≤ 1) {r : ℕ} (hr : r < minSetCoverCard U) :
    ∃ y z ρ, IsCoveringMIPOptimal U φ r y z ρ ∧ z = coveringMIPValue U φ r :=
  exists_isCoveringMIPOptimal hφ1 (hr.le.trans (minSetCoverCard_le_card_univ hUcov))

/-- Feasibility and attainment of the inequality-budget covering MIP $(\mathcal{C}_{\le})$. -/
theorem exists_isCoveringMIPLeOptimal {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1) (r : ℕ) :
    ∃ y z ρ, IsCoveringMIPLeOptimal U φ r y z ρ ∧ z = coveringMIPLeValue U φ r := by
  classical obtain ⟨y, ρ, h⟩ := exists_coveringLeOptimal_at_relaxedValue (U := U) hφ1 r
  exact ⟨y, _, ρ, h, h.eq_coveringMIPLeValue⟩

variable [DecidableEq 𝒳]

/-- Optimal value equality $z^*_{(\overline{\mathcal{M}})} = z^*_{(\mathcal{C})}$ when
$r \le |\mathcal{X}|$. -/
theorem relaxedValue_eq_coveringMIPValue {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1)
    {r : ℕ} (hr : r ≤ Fintype.card 𝒳) : relaxedValue U φ r = coveringMIPValue U φ r := by
  obtain ⟨_, _, h⟩ := exists_coveringOptimal_at_relaxedValue (U := U) hφ1 hr
  exact h.eq_coveringMIPValue

/-- Optimal value equality $z^*_{(\overline{\mathcal{M}})} = z^*_{(\mathcal{C})}$ under full
coverage and $r < n^*$. -/
theorem relaxedValue_eq_coveringMIPValue_of_lt_minSetCoverCard {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x) (hφ1 : ∀ u, φ u ≤ 1) {r : ℕ} (hr : r < minSetCoverCard U) :
    relaxedValue U φ r = coveringMIPValue U φ r :=
  relaxedValue_eq_coveringMIPValue hφ1 (hr.le.trans (minSetCoverCard_le_card_univ hUcov))

/-- Every mixed strategy $\sigma$ whose marginals match an optimal solution $(y, z, \rho)$ of
$(\mathcal{C})$ is an optimal solution of $(\overline{\mathcal{M}})$. -/
theorem isMaxOn_relaxedObj_of_isCoveringMIPOptimal {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφ1 : ∀ u, φ u ≤ 1) {r : ℕ} {y : 𝒳 → ℝ} {z : ℝ} {ρ : 𝒳 → ℝ}
    (hopt : IsCoveringMIPOptimal U φ r y z ρ)
    {σ : Convexity.StdSimplex ℝ (Action 𝒳 r)} (hmarg : ∀ x : 𝒳, marginalProb σ x = ρ x) :
    IsMaxOn (relaxedObj U φ r) Set.univ σ ∧ relaxedObj U φ r σ = relaxedValue U φ r := by
  have hz_eq := hopt.eq_coveringMIPValue.trans
    (relaxedValue_eq_coveringMIPValue hφ1 (card_le_of_isCoveringMIPFeasible hopt.1)).symm
  have heq := le_antisymm (relaxedObj_le_relaxedValue U φ r σ)
    (hz_eq ▸ (le_relaxedObj_of_isCoveringMIPLeFeasible hφ1 hopt.1.to_le hmarg).1)
  exact ⟨isMaxOn_relaxedObj_iff_eq_relaxedValue.mpr heq, heq⟩

/-- Full-budget bidirectional characterization: a mixed strategy $\sigma$ is optimal for
$(\overline{\mathcal{M}})$ and satisfies $\sum_{x \in \mathcal{X}} \mathbb{P}_{X \sim \sigma}
(x \in X) = r$ if and only if its marginals come from an optimal solution of $(\mathcal{C})$. -/
theorem isMaxOn_relaxedObj_and_sum_eq_iff_exists_isCoveringMIPOptimal {U : 𝒳 → Finset 𝒰}
    {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1) {r : ℕ} (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    (IsMaxOn (relaxedObj U φ r) Set.univ σ ∧ ∑ x : 𝒳, marginalProb σ x = (r : ℝ)) ↔
      ∃ y z ρ, IsCoveringMIPOptimal U φ r y z ρ ∧ ∀ x : 𝒳, ρ x = marginalProb σ x := by
  refine ⟨fun ⟨hmax, hsum⟩ ↦ ?_, fun ⟨y, z, ρ, hopt, hρ⟩ ↦ ?_⟩
  · have heq := isMaxOn_relaxedObj_iff_eq_relaxedValue.mp hmax
    have hf₀ := (isCoveringMIPLeFeasible_of_strategy U hφ1 σ).1
    exact ⟨_, _, _, ⟨⟨hf₀.1, hf₀.2.1, hf₀.2.2.1, hsum, hf₀.2.2.2.2⟩, fun _ _ _ hf' ↦
      heq.symm ▸ le_relaxedValue_of_isCoveringMIPLeFeasible hφ1 hf'.to_le⟩, fun _ ↦ rfl⟩
  · have hmarg : ∀ x : 𝒳, marginalProb σ x = ρ x := fun x ↦ (hρ x).symm
    exact ⟨(isMaxOn_relaxedObj_of_isCoveringMIPOptimal hφ1 hopt hmarg).1,
      by simp_rw [hmarg]; exact hopt.1.2.2.2.1⟩

/-- Optimal value equality between the inequality-budget covering MIP $(\mathcal{C}_{\le})$ and
the relaxed monitoring problem $(\overline{\mathcal{M}})$. -/
theorem coveringMIPLeValue_eq_relaxedValue {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφ1 : ∀ u, φ u ≤ 1) (r : ℕ) : coveringMIPLeValue U φ r = relaxedValue U φ r := by
  obtain ⟨_, _, hopt⟩ := exists_coveringLeOptimal_at_relaxedValue (U := U) hφ1 r
  exact hopt.eq_coveringMIPLeValue.symm

/-- Unrestricted equivalence for $(\mathcal{C}_{\le})$: a mixed strategy $\sigma$ is optimal for
$(\overline{\mathcal{M}})$ if and only if its marginals arise from an optimal solution of
$(\mathcal{C}_{\le})$. -/
theorem isMaxOn_relaxedObj_iff_exists_isCoveringMIPLeOptimal {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφ1 : ∀ u, φ u ≤ 1) {r : ℕ} (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    IsMaxOn (relaxedObj U φ r) Set.univ σ ↔
      ∃ y z ρ, IsCoveringMIPLeOptimal U φ r y z ρ ∧ ∀ x : 𝒳, ρ x = marginalProb σ x := by
  refine ⟨fun hmax ↦ ?_, fun ⟨y, z, ρ, hopt, hρ⟩ ↦ ?_⟩
  · have heq := isMaxOn_relaxedObj_iff_eq_relaxedValue.mp hmax
    exact ⟨_, _, _, ⟨(isCoveringMIPLeFeasible_of_strategy U hφ1 σ).1, fun _ _ _ hf' ↦
      heq.symm ▸ le_relaxedValue_of_isCoveringMIPLeFeasible hφ1 hf'⟩, fun _ ↦ rfl⟩
  · have hmarg : ∀ x : 𝒳, marginalProb σ x = ρ x := fun x ↦ (hρ x).symm
    have hz_eq := hopt.eq_coveringMIPLeValue.trans (coveringMIPLeValue_eq_relaxedValue hφ1 r)
    exact isMaxOn_relaxedObj_iff_eq_relaxedValue.mpr (le_antisymm
      (relaxedObj_le_relaxedValue U φ r σ)
      (hz_eq ▸ (le_relaxedObj_of_isCoveringMIPLeFeasible hφ1 hopt.1 hmarg).1))

/-- Coordination reconstruction from any optimal solution $(y, z, \rho)$ of $(\mathcal{C})$:
Dziubiński–Roy marginal decomposition yields an optimal strategy $\sigma^*$ of
$(\overline{\mathcal{M}})$ realizing $\rho$, with support size at most $|\mathrm{supp}(\rho)| + 1$,
node basis $\mathrm{supp}(\rho) \subseteq \{x \mid y_x = 1\}$, and network monitoring objective at
least $z^*_{(\mathcal{C})}$. -/
theorem exists_strategy_of_isCoveringMIPOptimal {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφ1 : ∀ u, φ u ≤ 1) {r : ℕ} {y : 𝒳 → ℝ} {z : ℝ} {ρ : 𝒳 → ℝ}
    (hopt : IsCoveringMIPOptimal U φ r y z ρ) :
    ∃ σ : Convexity.StdSimplex ℝ (Action 𝒳 r),
      (∀ x : 𝒳, marginalProb σ x = ρ x) ∧
      σ.weights.support.card ≤ (Finset.univ.filter fun x ↦ ρ x ≠ 0).card + 1 ∧
      nodeBasis σ = Finset.univ.filter (fun x ↦ ρ x ≠ 0) ∧
      nodeBasis σ ⊆ Finset.univ.filter (fun x ↦ y x = 1) ∧
      IsMaxOn (relaxedObj U φ r) Set.univ σ ∧
      relaxedObj U φ r σ = coveringMIPValue U φ r ∧
      coveringMIPValue U φ r ≤ monitoringObj U φ r σ := by
  have hyb := (binary_bounds_and_sum hopt.1.2.2.2.2).1
  obtain ⟨σ, hmarg, hsupp⟩ := Optimization.exists_stdSimplex_finsetMarginal_card_le r ρ
    (fun x ↦ (hopt.1.2.2.1 x).1) (fun x ↦ (hopt.1.2.2.1 x).2.trans (hyb x).2) hopt.1.2.2.2.1
  have hmarg' : ∀ x : 𝒳, marginalProb σ x = ρ x := hmarg
  have hnb_eq : nodeBasis σ = Finset.univ.filter (fun x ↦ ρ x ≠ 0) := by
    ext x; rw [mem_nodeBasis_iff_marginalProb_pos, hmarg' x, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨Finset.mem_univ x, h.ne'⟩,
      fun ⟨_, hne⟩ ↦ lt_of_le_of_ne (hopt.1.2.2.1 x).1 hne.symm⟩
  obtain ⟨hmax, heq_rel⟩ := isMaxOn_relaxedObj_of_isCoveringMIPOptimal hφ1 hopt hmarg'
  have heq_mip := heq_rel.trans
    (relaxedValue_eq_coveringMIPValue hφ1 (card_le_of_isCoveringMIPFeasible hopt.1))
  exact ⟨σ, hmarg', hsupp, hnb_eq,
    (le_relaxedObj_of_isCoveringMIPLeFeasible hφ1 hopt.1.to_le hmarg').2, hmax, heq_mip,
    heq_mip.symm.le.trans (relaxedObj_le_monitoringObj hφ1 r σ)⟩

end EquivalenceAndCoordination

section CardinalityConstrainedMIP

variable {𝒰 𝒳 : Type*} [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳]

/-- Attainment of the maximum of `relaxedObj U φ r` over mixed strategies whose node basis has
cardinality at most $s$. -/
theorem exists_isMaxOn_relaxedObj_card_le [DecidableEq 𝒳] {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφ1 : ∀ u, φ u ≤ 1) (r s : ℕ) :
    ∃ σ : Convexity.StdSimplex ℝ (Action 𝒳 r), (nodeBasis σ).card ≤ s ∧
      IsMaxOn (relaxedObj U φ r)
        {τ : Convexity.StdSimplex ℝ (Action 𝒳 r) | (nodeBasis τ).card ≤ s} σ ∧
      relaxedObj U φ r σ = sSup (relaxedObj U φ r ''
        {τ : Convexity.StdSimplex ℝ (Action 𝒳 r) | (nodeBasis τ).card ≤ s}) := by
  let ℱ := (Finset.univ : Finset (Finset 𝒳)).filter fun C ↦ C.card ≤ s
  have hℱne : ℱ.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩
  obtain ⟨C, hCℱ, hCmax⟩ := Finset.exists_mem_eq_sup' hℱne
    (fun C ↦ min (restrictedValue U φ r C) (unmonitoredMin U φ C))
  obtain ⟨σ₀, _, hopt₀⟩ := exists_isMaxOn_restrictedObj U φ r C
  let σ' := σ₀.map (restrictAction C)
  have hcard := (Finset.card_le_card (nodeBasis_map_restrictAction_subset C σ₀)).trans
    (Finset.mem_filter.mp hCℱ).2
  have hmax : IsMaxOn (relaxedObj U φ r)
      {τ : Convexity.StdSimplex ℝ (Action 𝒳 r) | (nodeBasis τ).card ≤ s} σ' := fun τ hτ ↦
    (relaxedObj_le_min_restrictedValue U φ r τ).trans <|
      (Finset.le_sup' (fun D ↦ min (restrictedValue U φ r D) (unmonitoredMin U φ D))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩)).trans <|
        hCmax.le.trans (min_restrictedValue_le_relaxedObj_map_restrictAction hφ1 C hopt₀)
  exact ⟨σ', hcard, hmax,
    eq_sSup_of_mem_forall_le ⟨σ', hcard, rfl⟩ (by rintro _ ⟨τ, hτ, rfl⟩; exact hmax hτ)⟩

variable [Nonempty 𝒰]

private lemma exists_cardOptimal_at_sSup [DecidableEq 𝒳] {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφ1 : ∀ u, φ u ≤ 1) {r s : ℕ} (hrs : r ≤ s) (hr : r ≤ Fintype.card 𝒳) :
    ∃ y ρ, IsCardCoveringMIPOptimal U φ r s y (sSup (relaxedObj U φ r ''
      {τ : Convexity.StdSimplex ℝ (Action 𝒳 r) | (nodeBasis τ).card ≤ s})) ρ := by
  obtain ⟨σ, hcard, hmax, hσeq⟩ := exists_isMaxOn_relaxedObj_card_le (U := U) hφ1 r s
  obtain ⟨hle_feas, hsum_y₀⟩ := isCoveringMIPLeFeasible_of_strategy U hφ1 σ
  obtain ⟨y, ρ, hfeas, hy_le⟩ := exists_isCoveringMIPFeasible_of_le hφ1 hr hle_feas
  have hys := hy_le.trans (max_le (hsum_y₀ ▸ Nat.cast_le.mpr hcard) (Nat.cast_le.mpr hrs))
  have hf_card : IsCardCoveringMIPFeasible U φ r s y (sSup (relaxedObj U φ r ''
      {τ : Convexity.StdSimplex ℝ (Action 𝒳 r) | (nodeBasis τ).card ≤ s})) ρ := hσeq ▸ ⟨hfeas, hys⟩
  refine ⟨y, ρ, hf_card, fun _ z' _ ⟨hf₀, hsy'⟩ ↦ ?_⟩
  obtain ⟨hyb, hcard_y⟩ := binary_bounds_and_sum hf₀.2.2.2.2
  obtain ⟨τ, hmarg, _⟩ := Optimization.exists_stdSimplex_finsetMarginal_card_le r _
    (fun x ↦ (hf₀.2.2.1 x).1) (fun x ↦ (hf₀.2.2.1 x).2.trans (hyb x).2) hf₀.2.2.2.1
  obtain ⟨hzle, hnb_sub⟩ := le_relaxedObj_of_isCoveringMIPLeFeasible hφ1 hf₀.to_le hmarg
  exact hzle.trans ((hmax ((Finset.card_le_card hnb_sub).trans
    (Nat.cast_le.mp (hcard_y ▸ hsy')))).trans_eq hσeq)

/-- Feasibility and attainment of the cardinality-constrained covering set MIP when $r \le s$ and
$r \le |\mathcal{X}|$. -/
theorem exists_isCardCoveringMIPOptimal {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1)
    {r s : ℕ} (hrs : r ≤ s) (hr : r ≤ Fintype.card 𝒳) :
    ∃ y z ρ, IsCardCoveringMIPOptimal U φ r s y z ρ ∧ z = cardCoveringMIPValue U φ r s := by
  classical obtain ⟨y, ρ, h⟩ := exists_cardOptimal_at_sSup (U := U) hφ1 hrs hr
  exact ⟨y, _, ρ, h, h.eq_cardCoveringMIPValue⟩

variable [DecidableEq 𝒳]

/-- Adding $\sum_{x \in \mathcal{X}} y_x \le s$ to $(\mathcal{C})$ (for $r \le s$ and
$r \le |\mathcal{X}|$) computes the exact maximum of `relaxedObj U φ r` over mixed strategies
whose node basis has cardinality at most $s$. -/
theorem cardCoveringMIPValue_eq_sSup_relaxedObj {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφ1 : ∀ u, φ u ≤ 1) {r s : ℕ} (hrs : r ≤ s) (hr : r ≤ Fintype.card 𝒳) :
    cardCoveringMIPValue U φ r s = sSup (relaxedObj U φ r ''
      {σ : Convexity.StdSimplex ℝ (Action 𝒳 r) | (nodeBasis σ).card ≤ s}) := by
  obtain ⟨_, _, hopt⟩ := exists_cardOptimal_at_sSup (U := U) hφ1 hrs hr
  exact hopt.eq_cardCoveringMIPValue.symm

/-- Coordination reconstruction for the cardinality-constrained covering MIP: any optimal solution
$(y, z, \rho)$ yields a mixed strategy $\sigma^*$ monitoring at most $s$ locations with support
size at most $|\mathrm{supp}(\rho)| + 1$ that maximizes `relaxedObj U φ r` over
$\{\sigma \mid |\mathcal{X}(\sigma)| \le s\}$ and guarantees network monitoring objective at least
`cardCoveringMIPValue U φ r s`. -/
theorem exists_strategy_of_isCardCoveringMIPOptimal {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφ1 : ∀ u, φ u ≤ 1) {r s : ℕ} {y : 𝒳 → ℝ} {z : ℝ} {ρ : 𝒳 → ℝ}
    (hopt : IsCardCoveringMIPOptimal U φ r s y z ρ) :
    ∃ σ : Convexity.StdSimplex ℝ (Action 𝒳 r),
      (∀ x : 𝒳, marginalProb σ x = ρ x) ∧ (nodeBasis σ).card ≤ s ∧
      σ.weights.support.card ≤ (Finset.univ.filter fun x ↦ ρ x ≠ 0).card + 1 ∧
      IsMaxOn (relaxedObj U φ r)
        {τ : Convexity.StdSimplex ℝ (Action 𝒳 r) | (nodeBasis τ).card ≤ s} σ ∧
      relaxedObj U φ r σ = cardCoveringMIPValue U φ r s ∧
      cardCoveringMIPValue U φ r s ≤ monitoringObj U φ r σ := by
  rcases hopt.1 with ⟨hfeas₀, hsum_y⟩
  obtain ⟨hyb, hcard_y⟩ := binary_bounds_and_sum hfeas₀.2.2.2.2
  have hr : r ≤ Fintype.card 𝒳 := card_le_of_isCoveringMIPFeasible hfeas₀
  have hrs : r ≤ s := Nat.cast_le.mp <|
    hfeas₀.2.2.2.1.symm.le.trans ((Finset.sum_le_sum fun x _ ↦ (hfeas₀.2.2.1 x).2).trans hsum_y)
  obtain ⟨σ, hmarg, hsupp⟩ := Optimization.exists_stdSimplex_finsetMarginal_card_le r ρ
    (fun x ↦ (hfeas₀.2.2.1 x).1) (fun x ↦ (hfeas₀.2.2.1 x).2.trans (hyb x).2) hfeas₀.2.2.2.1
  have hmarg' : ∀ x : 𝒳, marginalProb σ x = ρ x := hmarg
  obtain ⟨hzle, hnb_sub⟩ := le_relaxedObj_of_isCoveringMIPLeFeasible hφ1 hfeas₀.to_le hmarg'
  have hnb := (Finset.card_le_card hnb_sub).trans (Nat.cast_le.mp (hcard_y ▸ hsum_y))
  have hval_eq := cardCoveringMIPValue_eq_sSup_relaxedObj (U := U) hφ1 hrs hr
  obtain ⟨σ₁, _, hmax₁, hσ₁eq⟩ := exists_isMaxOn_relaxedObj_card_le (U := U) hφ1 r s
  have heq_mip : relaxedObj U φ r σ = cardCoveringMIPValue U φ r s := le_antisymm
    (by rw [hval_eq, ← hσ₁eq]; exact hmax₁ hnb) (hopt.eq_cardCoveringMIPValue ▸ hzle)
  refine ⟨σ, hmarg', hnb, hsupp,
    fun τ hτ ↦ (hmax₁ hτ).trans_eq ((hσ₁eq.trans hval_eq.symm).trans heq_mip.symm),
    heq_mip, heq_mip.symm.le.trans (relaxedObj_le_monitoringObj hφ1 r σ)⟩

end CardinalityConstrainedMIP

end Papers.arxiv_2304_04131
