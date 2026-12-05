module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ali Devran Kara and Serdar Yuksel, "Q-Learning for Stochastic Control under General Information
Structures and Non-Markovian Environments", arXiv:2311.00123 (2023),
https://arxiv.org/abs/2311.00123v2. Original paper copyright (c) 2023 Ali Devran Kara and Serdar
Yuksel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Multi-Agent Subjective Q-Learning and Satisficing Dynamics

This module formalizes Section 3.5 of Kara and Yüksel (`arXiv:2311.00123`): stationary and
joint policies, subjective `ε`-best-response, subjective `ε`-equilibrium, two-time-scale
exploration phase boundaries, within-phase `Q`- and `J`-updates, the agent satisfaction test,
the one-phase win-stay/lose-shift policy update kernel, soundness and absorption theorems, and a
concrete two-player coordination game witness exhibiting both a subjective `ε`-equilibrium and
a non-equilibrium profile.

## Main declarations

- `Papers.arxiv_2311_00123.StationaryPolicy`,
  `Papers.arxiv_2311_00123.JointPolicy`,
  `Papers.arxiv_2311_00123.IsSubjectiveEpsBestResponse`,
  `Papers.arxiv_2311_00123.IsSubjectiveEpsEquilibrium`,
  `Papers.arxiv_2311_00123.isSubjectiveEpsEquilibrium_unique_iff`:
  subjective best-response, subjective `ε`-equilibrium, and single-agent reduction.
- `Papers.arxiv_2311_00123.phaseStart`,
  `Papers.arxiv_2311_00123.subjQStep`,
  `Papers.arxiv_2311_00123.subjJStep`,
  `Papers.arxiv_2311_00123.IsAgentSatisfied`,
  `Papers.arxiv_2311_00123.convexMixPure`,
  `Papers.arxiv_2311_00123.subjectivePolicyUpdateKernel`:
  Algorithm 1 phase schedule, within-phase updates, satisfaction test, and policy update kernel.
- `Papers.arxiv_2311_00123.isSubjectiveEpsEquilibrium_of_all_satisfied`,
  `Papers.arxiv_2311_00123.all_satisfied_of_isSubjectiveEpsEquilibrium`,
  `Papers.arxiv_2311_00123.subjectivePolicyUpdateKernel_eq_pure_of_equilibrium`:
  approximate-evaluation soundness and exact-equilibrium absorption theorems.
- `Papers.arxiv_2311_00123.twoPlayerWitness_equilibrium`,
  `Papers.arxiv_2311_00123.twoPlayerWitness_not_equilibrium`: two-player witnesses.

## Source correspondence

- Multi-agent subjective best-response, subjective equilibrium, and Algorithm 1: Section 3.5
  (`\label{algo:main}`, lines 893–1076 of `NonMarkov_arxiv2.tex`).

## Formalization Notes

None.
-/

open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2311_00123

public section

/-! ### Multi-Agent Subjective Best-Response, Equilibrium, and Algorithm 1 -/

section MultiAgent

private lemma fin2_univ_inf'_eq (f : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) := by
  refine le_antisymm ?_ ?_
  · exact le_min (Finset.inf'_le f (Finset.mem_univ 0)) (Finset.inf'_le f (Finset.mem_univ 1))
  · refine Finset.le_inf' Finset.univ_nonempty f fun i _ ↦ ?_
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

private noncomputable def uniformFinsetPMF {α : Type*} (s : Finset α)
    (hs : s.Nonempty) : PMF α := by
  classical
  exact PMF.ofFinset (fun a ↦ if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s
    (by
      rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_ne_zero)
        (ENNReal.natCast_ne_top _))
    (fun _ ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha)

private noncomputable def fin2PMF (p0 p1 : ℝ≥0∞) (h : p0 + p1 = 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun i : Fin 2 ↦ if i = 0 then p0 else p1) <| by
    simpa [Fin.sum_univ_two] using h

@[simp]
private lemma fin2PMF_apply_zero (p0 p1 : ℝ≥0∞) (h : p0 + p1 = 1) : fin2PMF p0 p1 h 0 = p0 := by
  simp [fin2PMF]

@[simp]
private lemma fin2PMF_apply_one (p0 p1 : ℝ≥0∞) (h : p0 + p1 = 1) : fin2PMF p0 p1 h 1 = p1 := by
  simp [fin2PMF]

/-- Stationary randomized policy mapping perceived states `S` to action distributions on `U`. -/
abbrev StationaryPolicy (S U : Type*) : Type _ :=
  S → PMF U

/-- Joint stationary randomized policy assigning each player `i : ι` a stationary policy
`S → PMF U`. -/
abbrev JointPolicy (ι S U : Type*) : Type _ :=
  ∀ _ : ι, StationaryPolicy S U

section SubjectiveEquilibrium

variable {ι S U : Type*} [DecidableEq ι] [Fintype U] [Nonempty U]

/-- A policy `πᵢ` for player `i` is a `(Vstar, Wstar)`-subjective `ε`-best-response to `π` if
`Vstar i (Function.update π i πᵢ) y ≤ min_a Wstar i (Function.update π i πᵢ) y a + ε` for all
`y : S`. -/
def IsSubjectiveEpsBestResponse
    (Vstar : ι → JointPolicy ι S U → S → ℝ)
    (Wstar : ι → JointPolicy ι S U → S → U → ℝ)
    (ε : ℝ) (π : JointPolicy ι S U) (i : ι) (πᵢ : StationaryPolicy S U) : Prop :=
  ∀ y : S, Vstar i (Function.update π i πᵢ) y ≤
    Finset.univ.inf' Finset.univ_nonempty (fun a ↦ Wstar i (Function.update π i πᵢ) y a) + ε

theorem isSubjectiveEpsBestResponse_def
    (Vstar : ι → JointPolicy ι S U → S → ℝ)
    (Wstar : ι → JointPolicy ι S U → S → U → ℝ)
    (ε : ℝ) (π : JointPolicy ι S U) (i : ι) (πᵢ : StationaryPolicy S U) :
    IsSubjectiveEpsBestResponse Vstar Wstar ε π i πᵢ ↔
      ∀ y : S, Vstar i (Function.update π i πᵢ) y ≤
        Finset.univ.inf' Finset.univ_nonempty
          (fun a ↦ Wstar i (Function.update π i πᵢ) y a) + ε :=
  Iff.rfl

@[simp, grind =]
theorem isSubjectiveEpsBestResponse_iff
    (Vstar : ι → JointPolicy ι S U → S → ℝ)
    (Wstar : ι → JointPolicy ι S U → S → U → ℝ)
    (ε : ℝ) (π : JointPolicy ι S U) (i : ι) (πᵢ : StationaryPolicy S U) :
    IsSubjectiveEpsBestResponse Vstar Wstar ε π i πᵢ ↔
      ∀ y : S, Vstar i (Function.update π i πᵢ) y ≤
        Finset.univ.inf' Finset.univ_nonempty
          (fun a ↦ Wstar i (Function.update π i πᵢ) y a) + ε :=
  Iff.rfl

/-- A joint policy `π` is a `(Vstar, Wstar)`-subjective `ε`-equilibrium if every player `i`'s
policy `π i` is a subjective `ε`-best-response to `π`. -/
def IsSubjectiveEpsEquilibrium
    (Vstar : ι → JointPolicy ι S U → S → ℝ)
    (Wstar : ι → JointPolicy ι S U → S → U → ℝ)
    (ε : ℝ) (π : JointPolicy ι S U) : Prop :=
  ∀ i : ι, IsSubjectiveEpsBestResponse Vstar Wstar ε π i (π i)

theorem isSubjectiveEpsEquilibrium_def
    (Vstar : ι → JointPolicy ι S U → S → ℝ)
    (Wstar : ι → JointPolicy ι S U → S → U → ℝ)
    (ε : ℝ) (π : JointPolicy ι S U) :
    IsSubjectiveEpsEquilibrium Vstar Wstar ε π ↔
      ∀ i : ι, IsSubjectiveEpsBestResponse Vstar Wstar ε π i (π i) :=
  Iff.rfl

/-- Unfolding a subjective `ε`-equilibrium directly to pointwise inequalities on `(i, y)`
without `Function.update`. -/
@[simp, grind =]
theorem isSubjectiveEpsEquilibrium_iff_forall
    (Vstar : ι → JointPolicy ι S U → S → ℝ)
    (Wstar : ι → JointPolicy ι S U → S → U → ℝ)
    (ε : ℝ) (π : JointPolicy ι S U) :
    IsSubjectiveEpsEquilibrium Vstar Wstar ε π ↔
      ∀ (i : ι) (y : S),
        Vstar i π y ≤ Finset.univ.inf' Finset.univ_nonempty (fun a ↦ Wstar i π y a) + ε := by
  simp only [IsSubjectiveEpsEquilibrium, IsSubjectiveEpsBestResponse, Function.update_eq_self]

/-- Subjective `ε`-best-response is monotone in the tolerance `ε`. -/
theorem IsSubjectiveEpsBestResponse.mono
    {Vstar : ι → JointPolicy ι S U → S → ℝ}
    {Wstar : ι → JointPolicy ι S U → S → U → ℝ}
    {ε₁ ε₂ : ℝ} {π : JointPolicy ι S U} {i : ι} {πᵢ : StationaryPolicy S U}
    (hε : ε₁ ≤ ε₂) (h : IsSubjectiveEpsBestResponse Vstar Wstar ε₁ π i πᵢ) :
    IsSubjectiveEpsBestResponse Vstar Wstar ε₂ π i πᵢ :=
  fun y ↦ (h y).trans (add_le_add_right hε _)

/-- Subjective `ε`-equilibrium is monotone in the tolerance `ε`. -/
theorem IsSubjectiveEpsEquilibrium.mono
    {Vstar : ι → JointPolicy ι S U → S → ℝ}
    {Wstar : ι → JointPolicy ι S U → S → U → ℝ}
    {ε₁ ε₂ : ℝ} {π : JointPolicy ι S U}
    (hε : ε₁ ≤ ε₂) (h : IsSubjectiveEpsEquilibrium Vstar Wstar ε₁ π) :
    IsSubjectiveEpsEquilibrium Vstar Wstar ε₂ π :=
  fun i ↦ (h i).mono hε

/-- For a single-agent system (`Unique ι`), subjective `ε`-equilibrium reduces to the standard
MDP `ε`-optimality criterion `J(π, y) ≤ min_a Q*(y, a) + ε` for all `y : S`. -/
theorem isSubjectiveEpsEquilibrium_unique_iff
    [Unique ι]
    (J : StationaryPolicy S U → S → ℝ)
    (Qstar : S → U → ℝ)
    (ε : ℝ) (π : JointPolicy ι S U) :
    IsSubjectiveEpsEquilibrium (fun i σ ↦ J (σ i)) (fun _ _ ↦ Qstar) ε π ↔
      ∀ y : S, J (π default) y ≤
        Finset.univ.inf' Finset.univ_nonempty (fun a ↦ Qstar y a) + ε := by
  rw [isSubjectiveEpsEquilibrium_iff_forall]
  constructor
  · intro h y
    exact h default y
  · intro h i y
    rw [Unique.eq_default i]
    exact h y

end SubjectiveEquilibrium

section AlgorithmOne

/-- Phase start times `t_k` for Algorithm 1: `t_0 = 0` and `t_{k+1} = t_k + T_k`. -/
def phaseStart (T : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => phaseStart T k + T k

@[simp, grind =]
theorem phaseStart_zero (T : ℕ → ℕ) : phaseStart T 0 = 0 := by rw [phaseStart]

@[simp, grind =]
theorem phaseStart_succ (T : ℕ → ℕ) (k : ℕ) :
    phaseStart T (k + 1) = phaseStart T k + T k := by rw [phaseStart]

theorem phaseStart_def (T : ℕ → ℕ) (k : ℕ) :
    phaseStart T k = match k with
      | 0 => 0
      | m + 1 => phaseStart T m + T m := by
  cases k
  · exact phaseStart_zero T
  · exact phaseStart_succ T _

/-- `phaseStart T` is monotone in the phase index `k`. -/
theorem phaseStart_mono (T : ℕ → ℕ) : Monotone (phaseStart T) :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _

/-- `phaseStart T` is strictly monotone whenever every phase has positive length `0 < T k`. -/
theorem phaseStart_strictMono {T : ℕ → ℕ} (hT : ∀ k, 0 < T k) :
    StrictMono (phaseStart T) :=
  strictMono_nat_of_lt_succ fun k ↦ Nat.lt_add_of_pos_right (hT k)

/-- Within-phase asynchronous `Q`-value update step in Algorithm 1. Only `(s, u)` is updated,
using step size `1 / n` (where `n` is the visit count `n_t^i`). -/
noncomputable def subjQStep {S U : Type*} [DecidableEq S] [DecidableEq U] [Fintype U]
    [Nonempty U] (β : ℝ) (Q : S → U → ℝ) (s : S) (u : U) (c : ℝ) (sNext : S) (n : ℕ) :
    S → U → ℝ :=
  fun s' u' ↦
    if s' = s ∧ u' = u then
      (1 - (n : ℝ)⁻¹) * Q s u +
        (n : ℝ)⁻¹ * (c + β * Finset.univ.inf' Finset.univ_nonempty (fun a ↦ Q sNext a))
    else Q s' u'

theorem subjQStep_def {S U : Type*} [DecidableEq S] [DecidableEq U] [Fintype U] [Nonempty U]
    (β : ℝ) (Q : S → U → ℝ) (s : S) (u : U) (c : ℝ) (sNext : S) (n : ℕ) (s' : S) (u' : U) :
    subjQStep β Q s u c sNext n s' u' =
      if s' = s ∧ u' = u then
        (1 - (n : ℝ)⁻¹) * Q s u +
          (n : ℝ)⁻¹ * (c + β * Finset.univ.inf' Finset.univ_nonempty (fun a ↦ Q sNext a))
      else Q s' u' := by rw [subjQStep]

@[simp, grind =]
theorem subjQStep_apply_self {S U : Type*} [DecidableEq S] [DecidableEq U] [Fintype U]
    [Nonempty U] (β : ℝ) (Q : S → U → ℝ) (s : S) (u : U) (c : ℝ) (sNext : S) (n : ℕ) :
    subjQStep β Q s u c sNext n s u =
      (1 - (n : ℝ)⁻¹) * Q s u +
        (n : ℝ)⁻¹ * (c + β * Finset.univ.inf' Finset.univ_nonempty (fun a ↦ Q sNext a)) := by
  simp [subjQStep]

@[simp, grind =]
theorem subjQStep_apply_of_ne {S U : Type*} [DecidableEq S] [DecidableEq U] [Fintype U]
    [Nonempty U] (β : ℝ) (Q : S → U → ℝ) (s : S) (u : U) (c : ℝ) (sNext : S) (n : ℕ)
    {s' : S} {u' : U} (h : s' ≠ s ∨ u' ≠ u) :
    subjQStep β Q s u c sNext n s' u' = Q s' u' := by
  simp only [subjQStep, ite_eq_right_iff, and_imp]
  intro hs hu
  rcases h with hne | hne
  · exact absurd hs hne
  · exact absurd hu hne

/-- Within-phase asynchronous `J`-value update step in Algorithm 1. Only `s` is updated, using
step size `1 / m` (where `m` is the state visit count `m_t^i`). -/
noncomputable def subjJStep {S : Type*} [DecidableEq S]
    (β : ℝ) (J : S → ℝ) (s : S) (c : ℝ) (sNext : S) (m : ℕ) : S → ℝ :=
  fun s' ↦
    if s' = s then
      (1 - (m : ℝ)⁻¹) * J s + (m : ℝ)⁻¹ * (c + β * J sNext)
    else J s'

theorem subjJStep_def {S : Type*} [DecidableEq S]
    (β : ℝ) (J : S → ℝ) (s : S) (c : ℝ) (sNext : S) (m : ℕ) (s' : S) :
    subjJStep β J s c sNext m s' =
      if s' = s then
        (1 - (m : ℝ)⁻¹) * J s + (m : ℝ)⁻¹ * (c + β * J sNext)
      else J s' := by rw [subjJStep]

@[simp, grind =]
theorem subjJStep_apply_self {S : Type*} [DecidableEq S]
    (β : ℝ) (J : S → ℝ) (s : S) (c : ℝ) (sNext : S) (m : ℕ) :
    subjJStep β J s c sNext m s =
      (1 - (m : ℝ)⁻¹) * J s + (m : ℝ)⁻¹ * (c + β * J sNext) := by simp [subjJStep]

@[simp, grind =]
theorem subjJStep_apply_of_ne {S : Type*} [DecidableEq S]
    (β : ℝ) (J : S → ℝ) (s : S) (c : ℝ) (sNext : S) (m : ℕ) {s' : S} (h : s' ≠ s) :
    subjJStep β J s c sNext m s' = J s' := by simp [subjJStep, h]

/-- End-of-phase agent satisfaction test in Algorithm 1:
`Jhat y ≤ min_a Qhat y a + ε + d` for every perceived state `y : S`. -/
def IsAgentSatisfied {S U : Type*} [Fintype U] [Nonempty U]
    (Jhat : S → ℝ) (Qhat : S → U → ℝ) (ε d : ℝ) : Prop :=
  ∀ y : S, Jhat y ≤ Finset.univ.inf' Finset.univ_nonempty (fun a ↦ Qhat y a) + ε + d

theorem isAgentSatisfied_def {S U : Type*} [Fintype U] [Nonempty U]
    (Jhat : S → ℝ) (Qhat : S → U → ℝ) (ε d : ℝ) :
    IsAgentSatisfied Jhat Qhat ε d ↔
      ∀ y : S, Jhat y ≤ Finset.univ.inf' Finset.univ_nonempty (fun a ↦ Qhat y a) + ε + d :=
  Iff.rfl

@[simp, grind =]
theorem isAgentSatisfied_iff {S U : Type*} [Fintype U] [Nonempty U]
    (Jhat : S → ℝ) (Qhat : S → U → ℝ) (ε d : ℝ) :
    IsAgentSatisfied Jhat Qhat ε d ↔
      ∀ y : S, Jhat y ≤ Finset.univ.inf' Finset.univ_nonempty (fun a ↦ Qhat y a) + ε + d :=
  Iff.rfl

/-- Convex combination `(1 - e) δ_p + e q` of a Dirac point mass and a `PMF` for
`e ∈ [0, 1]`. -/
noncomputable def convexMixPure {α : Type*} (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (p : α) (q : PMF α) : PMF α :=
  (fin2PMF (ENNReal.ofReal (1 - e)) (ENNReal.ofReal e) <| by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr he1) he0]
    simp).bind fun b ↦ if b = 0 then PMF.pure p else q

@[simp, grind =]
theorem convexMixPure_apply {α : Type*} (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (p : α) (q : PMF α) (x : α) :
    convexMixPure e he0 he1 p q x =
      ENNReal.ofReal (1 - e) * PMF.pure p x + ENNReal.ofReal e * q x := by
  rw [convexMixPure, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
  simp

/-- One-phase win-stay/lose-shift policy update kernel of Algorithm 1 for a single agent:
returns `δ_{π_k}` if satisfied, and `(1 - e) δ_{π_k} + e Unif(grid)` otherwise, on a nonempty
finite quantized policy grid `grid`. -/
noncomputable def subjectivePolicyUpdateKernel {S U : Type*} [Fintype U] [Nonempty U]
    (grid : Finset (StationaryPolicy S U)) (hgrid : grid.Nonempty)
    (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (Jhat : S → ℝ) (Qhat : S → U → ℝ) (ε d : ℝ)
    (πk : StationaryPolicy S U) : PMF (StationaryPolicy S U) := by
  classical
  exact if IsAgentSatisfied Jhat Qhat ε d then
    PMF.pure πk
  else
    convexMixPure e he0 he1 πk (uniformFinsetPMF grid hgrid)

/-- When satisfied, `subjectivePolicyUpdateKernel` stays at `πk` with probability `1`. -/
@[grind =]
theorem subjectivePolicyUpdateKernel_of_satisfied {S U : Type*} [Fintype U] [Nonempty U]
    (grid : Finset (StationaryPolicy S U)) (hgrid : grid.Nonempty)
    (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (Jhat : S → ℝ) (Qhat : S → U → ℝ) (ε d : ℝ)
    (πk : StationaryPolicy S U)
    (hsat : IsAgentSatisfied Jhat Qhat ε d) :
    subjectivePolicyUpdateKernel grid hgrid e he0 he1 Jhat Qhat ε d πk = PMF.pure πk := by
  classical
  rw [subjectivePolicyUpdateKernel, ite_eq_left_iff]
  exact fun h ↦ absurd hsat h

/-- When the agent is not satisfied, `subjectivePolicyUpdateKernel` evaluates to the mixture
`(1 - e) δ_{πk} + e Unif(grid)`. -/
theorem subjectivePolicyUpdateKernel_apply_of_not_satisfied {S U : Type*} [Fintype U]
    [Nonempty U] (grid : Finset (StationaryPolicy S U)) [DecidablePred (· ∈ grid)]
    (hgrid : grid.Nonempty) (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (Jhat : S → ℝ) (Qhat : S → U → ℝ) (ε d : ℝ)
    (πk σ : StationaryPolicy S U)
    (hnsat : ¬ IsAgentSatisfied Jhat Qhat ε d) :
    subjectivePolicyUpdateKernel grid hgrid e he0 he1 Jhat Qhat ε d πk σ =
      ENNReal.ofReal (1 - e) * PMF.pure πk σ +
        ENNReal.ofReal e * (if σ ∈ grid then (grid.card : ℝ≥0∞)⁻¹ else 0) := by
  classical
  have h : subjectivePolicyUpdateKernel grid hgrid e he0 he1 Jhat Qhat ε d πk =
      convexMixPure e he0 he1 πk (uniformFinsetPMF grid hgrid) := by
    rw [subjectivePolicyUpdateKernel, ite_eq_right_iff]
    exact fun hsat ↦ absurd hsat hnsat
  rw [h, convexMixPure_apply]
  congr 2
  by_cases hmem : σ ∈ grid <;> simp [uniformFinsetPMF, hmem]

private lemma finset_inf'_le_inf'_add {α : Type*} [Fintype α] [Nonempty α]
    {f g : α → ℝ} {η : ℝ} (h : ∀ a, f a ≤ g a + η) :
    Finset.univ.inf' Finset.univ_nonempty f ≤
      Finset.univ.inf' Finset.univ_nonempty g + η := by
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  calc
    Finset.univ.inf' Finset.univ_nonempty f ≤ f a₀ :=
      Finset.inf'_le f (Finset.mem_univ a₀)
    _ ≤ g a₀ + η := h a₀
    _ = Finset.univ.inf' Finset.univ_nonempty g + η := by rw [← ha₀]

/-- **Approximate-evaluation soundness**: if every agent is satisfied at joint policy `π` under
empirical estimates `(Jhat, Qhat)` within uniform error `η` of `(Vstar, Wstar)`, then `π` is a
`(Vstar, Wstar)`-subjective `(ε + d + 2 * η)`-equilibrium. -/
theorem isSubjectiveEpsEquilibrium_of_all_satisfied
    {ι S U : Type*} [DecidableEq ι] [Fintype U] [Nonempty U]
    (Vstar : ι → JointPolicy ι S U → S → ℝ)
    (Wstar : ι → JointPolicy ι S U → S → U → ℝ)
    (Jhat : ι → S → ℝ) (Qhat : ι → S → U → ℝ)
    (ε d η : ℝ) (π : JointPolicy ι S U)
    (hsat : ∀ i : ι, IsAgentSatisfied (Jhat i) (Qhat i) ε d)
    (hJ : ∀ (i : ι) (y : S), |Jhat i y - Vstar i π y| ≤ η)
    (hQ : ∀ (i : ι) (y : S) (a : U), |Qhat i y a - Wstar i π y a| ≤ η) :
    IsSubjectiveEpsEquilibrium Vstar Wstar (ε + d + 2 * η) π := by
  rw [isSubjectiveEpsEquilibrium_iff_forall]
  intro i y
  have h1 : Vstar i π y ≤ Jhat i y + η := by
    have := (abs_le.mp (hJ i y)).1
    linarith
  have h2 : Jhat i y ≤
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ Qhat i y a) + ε + d :=
    hsat i y
  have h3 : Finset.univ.inf' Finset.univ_nonempty (fun a ↦ Qhat i y a) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ Wstar i π y a) + η :=
    finset_inf'_le_inf'_add fun a ↦ by
      have := (abs_le.mp (hQ i y a)).2
      linarith
  linarith

/-- **Exact-equilibrium satisfaction**: if `π` is a `(Vstar, Wstar)`-subjective `ε`-equilibrium
and estimation errors satisfy `|Jhat i y - Vstar i π y| + |Qhat i y a - Wstar i π y a| ≤ d`
for all `i, y, a`, then every agent passes the satisfaction test with tolerance `d`. -/
theorem all_satisfied_of_isSubjectiveEpsEquilibrium
    {ι S U : Type*} [DecidableEq ι] [Fintype U] [Nonempty U]
    (Vstar : ι → JointPolicy ι S U → S → ℝ)
    (Wstar : ι → JointPolicy ι S U → S → U → ℝ)
    (Jhat : ι → S → ℝ) (Qhat : ι → S → U → ℝ)
    (ε d : ℝ) (π : JointPolicy ι S U)
    (heq : IsSubjectiveEpsEquilibrium Vstar Wstar ε π)
    (herr : ∀ (i : ι) (y : S) (a : U),
      |Jhat i y - Vstar i π y| + |Qhat i y a - Wstar i π y a| ≤ d) :
    ∀ i : ι, IsAgentSatisfied (Jhat i) (Qhat i) ε d := by
  rw [isSubjectiveEpsEquilibrium_iff_forall] at heq
  intro i y
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a ↦ Qhat i y a)
  have hW_le :
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ Wstar i π y a) ≤ Wstar i π y a₀ :=
    Finset.inf'_le (fun a ↦ Wstar i π y a) (Finset.mem_univ a₀)
  have hV_le : Vstar i π y ≤
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ Wstar i π y a) + ε :=
    heq i y
  have herr₀ := herr i y a₀
  have hJ_le : Jhat i y - Vstar i π y ≤ |Jhat i y - Vstar i π y| := le_abs_self _
  have hQ_le : Wstar i π y a₀ - Qhat i y a₀ ≤ |Qhat i y a₀ - Wstar i π y a₀| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  rw [ha₀]
  linarith

/-- **Exact-equilibrium absorption**: under the hypotheses of
`all_satisfied_of_isSubjectiveEpsEquilibrium`, the one-phase update kernel of every agent puts
probability `1` on keeping the equilibrium policy `π i`. -/
theorem subjectivePolicyUpdateKernel_eq_pure_of_equilibrium
    {ι S U : Type*} [DecidableEq ι] [Fintype U] [Nonempty U]
    (grid : ι → Finset (StationaryPolicy S U)) (hgrid : ∀ i, (grid i).Nonempty)
    (e : ι → ℝ) (he0 : ∀ i, 0 ≤ e i) (he1 : ∀ i, e i ≤ 1)
    (Vstar : ι → JointPolicy ι S U → S → ℝ)
    (Wstar : ι → JointPolicy ι S U → S → U → ℝ)
    (Jhat : ι → S → ℝ) (Qhat : ι → S → U → ℝ)
    (ε d : ℝ) (π : JointPolicy ι S U)
    (heq : IsSubjectiveEpsEquilibrium Vstar Wstar ε π)
    (herr : ∀ (i : ι) (y : S) (a : U),
      |Jhat i y - Vstar i π y| + |Qhat i y a - Wstar i π y a| ≤ d)
    (i : ι) :
    subjectivePolicyUpdateKernel (grid i) (hgrid i) (e i) (he0 i) (he1 i)
        (Jhat i) (Qhat i) ε d (π i) =
      PMF.pure (π i) :=
  subjectivePolicyUpdateKernel_of_satisfied (grid i) (hgrid i) (e i) (he0 i) (he1 i)
    (Jhat i) (Qhat i) ε d (π i)
    (all_satisfied_of_isSubjectiveEpsEquilibrium Vstar Wstar Jhat Qhat ε d π heq herr i)

end AlgorithmOne

section TwoPlayerWitness

/-- Stage cost of a two-player coordination game on `Fin 2` actions: cost `0` when both players
choose the same action and cost `1` when they miscoordinate. -/
def coordGameCost (a0 a1 : Fin 2) : ℝ :=
  if a0 = a1 then 0 else 1

theorem coordGameCost_def (a0 a1 : Fin 2) :
    coordGameCost a0 a1 = if a0 = a1 then 0 else 1 := by rw [coordGameCost]

@[simp, grind =]
theorem coordGameCost_apply (a0 a1 : Fin 2) :
    coordGameCost a0 a1 = if a0 = a1 then 0 else 1 := by rw [coordGameCost]

/-- Expected one-stage cost for player `i : Fin 2` choosing action `a` against the opponent's
policy in the two-player coordination game with singleton perceived state `Unit`. -/
noncomputable def coordWstar (i : Fin 2) (π : JointPolicy (Fin 2) Unit (Fin 2))
    (_ : Unit) (a : Fin 2) : ℝ :=
  ∑ b : Fin 2, (π (if i = 0 then 1 else 0) () b).toReal * coordGameCost a b

theorem coordWstar_def (i : Fin 2) (π : JointPolicy (Fin 2) Unit (Fin 2))
    (y : Unit) (a : Fin 2) :
    coordWstar i π y a =
      ∑ b : Fin 2, (π (if i = 0 then 1 else 0) () b).toReal * coordGameCost a b := by
  rw [coordWstar]

/-- Expected one-stage cost for player `i : Fin 2` following joint policy `π` in the two-player
coordination game. -/
noncomputable def coordVstar (i : Fin 2) (π : JointPolicy (Fin 2) Unit (Fin 2))
    (y : Unit) : ℝ :=
  ∑ a : Fin 2, (π i y a).toReal * coordWstar i π y a

theorem coordVstar_def (i : Fin 2) (π : JointPolicy (Fin 2) Unit (Fin 2)) (y : Unit) :
    coordVstar i π y = ∑ a : Fin 2, (π i y a).toReal * coordWstar i π y a := by
  rw [coordVstar]

/-- Deterministic stationary policy on `Unit → PMF (Fin 2)` always playing action `a`. -/
noncomputable def constFin2Policy (a : Fin 2) : StationaryPolicy Unit (Fin 2) :=
  fun _ ↦ PMF.pure a

theorem constFin2Policy_def (a : Fin 2) :
    constFin2Policy a = fun _ ↦ PMF.pure a := by
  funext y
  rw [constFin2Policy]

@[simp, grind =]
theorem constFin2Policy_apply (a : Fin 2) (y : Unit) :
    constFin2Policy a y = PMF.pure a := by
  rw [constFin2Policy]

/-- Coordinated joint profile where both players deterministically choose action `0`. -/
noncomputable def coordEqProfile : JointPolicy (Fin 2) Unit (Fin 2) :=
  fun _ ↦ constFin2Policy 0

/-- Miscoordinated joint profile where player `0` plays `0` and player `1` plays `1`. -/
noncomputable def coordNonEqProfile : JointPolicy (Fin 2) Unit (Fin 2) :=
  fun i ↦ if i = 0 then constFin2Policy 0 else constFin2Policy 1

/-- In the two-player coordination game, `coordEqProfile` is a subjective `0`-equilibrium
(and hence an `ε`-equilibrium for every `ε ≥ 0`). -/
theorem twoPlayerWitness_equilibrium {ε : ℝ} (hε : 0 ≤ ε) :
    IsSubjectiveEpsEquilibrium coordVstar coordWstar ε coordEqProfile := by
  rw [isSubjectiveEpsEquilibrium_iff_forall]
  intro i y
  have hinf :
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ coordWstar i coordEqProfile y a) = 0 := by
    rw [fin2_univ_inf'_eq]
    fin_cases i <;>
      simp [coordWstar, coordEqProfile, Fin.sum_univ_two, PMF.pure_apply]
  have hv : coordVstar i coordEqProfile y = 0 := by
    fin_cases i <;>
      simp [coordVstar, coordWstar, coordEqProfile, Fin.sum_univ_two, PMF.pure_apply]
  linarith

/-- In the two-player coordination game, `coordNonEqProfile` is not a subjective `ε`-equilibrium
for any `ε < 1`. -/
theorem twoPlayerWitness_not_equilibrium {ε : ℝ} (hε : ε < 1) :
    ¬ IsSubjectiveEpsEquilibrium coordVstar coordWstar ε coordNonEqProfile := by
  rw [isSubjectiveEpsEquilibrium_iff_forall]
  intro h
  have h0 := h 0 ()
  have hinf :
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ coordWstar 0 coordNonEqProfile () a) = 0 := by
    rw [fin2_univ_inf'_eq]
    simp [coordWstar, coordNonEqProfile, Fin.sum_univ_two, PMF.pure_apply]
  have hv : coordVstar 0 coordNonEqProfile () = 1 := by
    simp [coordVstar, coordWstar, coordNonEqProfile, Fin.sum_univ_two, PMF.pure_apply]
  linarith

end TwoPlayerWitness

end MultiAgent

end

end Papers.arxiv_2311_00123
