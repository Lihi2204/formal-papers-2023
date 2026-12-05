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

public import Papers.arxiv_2304_04131.CoveringMIP
public import Papers.arxiv_2304_04131.PackingMIP
public import Papers.arxiv_2304_04131.SpecialCases

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Network Witnesses, Benchmark Evaluations, and Sharpness Counterexample

This module formalizes concrete finite network monitoring instances, exact primal-dual benchmark
evaluations, intended-domain witnesses, and a compiling counterexample to the unrepaired
`"only if"` direction of the covering mixed-integer equivalence under standard Lean axioms for
Milosevic–Dahan–Amin–Sandberg (`arXiv:2304.04131v1`):

- **Overlapping 3-location, 7-component networked system**: `exampleMonitoring`, `exampleSecurity`,
  `examplePlacement`, `examplePlacementAction`, `uniformPairStrategy`, verification of all standing
  assumptions and $n^* = m^* = 3$, post-security and vulnerability evaluations at $X = \{x_2,
  x_3\}$, exact optimal values ($z^*_{(\overline{\mathcal{M}})} = z^*_{(\mathcal{C})} = 11/15 <
  5/6 = z^*_{(\mathcal{M})}$, $z^*_{(\mathcal{P})} = 6$), and `example_joint_instantiation`.
- **Counterexample to the unrepaired `"only if"` direction of $(\overline{\mathcal{M}})
  \leftrightarrow (\mathcal{C})$**: `prop1CounterMonitoring`, `prop1CounterSecurity`,
  `prop1CounterStrategy`, `prop1FullBudgetStrategy`, refutation
  `not_exists_isCoveringMIPOptimal_prop1CounterStrategy` under all standing assumptions jointly,
  and verification of both repairs (`exists_isCoveringMIPLeOptimal_prop1CounterStrategy` and
  `exists_isCoveringMIPOptimal_prop1FullBudgetStrategy`).
- **Special-case witnesses**: `disjointMonitoring` and `disjointSecurity` (heterogeneous pairwise
  disjoint monitoring sets with strictly fractional optimal marginals $(9/11, 7/11, 6/11)$ and zero
  relaxation gap $9/11$), and `homogeneousSecurity` on `exampleMonitoring` (overlapping monitoring
  sets with constant security $1/2$ and exact optimal value $5/6$).

## Main declarations

- `Papers.arxiv_2304_04131.exampleMonitoring`, `exampleSecurity`, `examplePlacement`,
  `examplePlacementAction`, `uniformPairStrategy`, `exampleMonitoring_nonempty`,
  `exampleMonitoring_covers`, `exampleSecurity_bounds`, `isSetPacking_exampleTriple`,
  `maxSetPackingCard_exampleMonitoring`, `minSetCoverCard_exampleMonitoring`,
  `monitoredSet_examplePlacement`, `postSecurity_examplePlacement_monitored`,
  `postSecurity_examplePlacement_unmonitored`, `postSecurity_examplePlacement_min`,
  `monitoringObj_examplePlacement`, `relaxedValue_example`, `coveringMIPValue_example`,
  `monitoringValue_example`, `packingUpperBound_example`, `packingMIPValue_example`,
  `example_joint_instantiation`.
- `Papers.arxiv_2304_04131.prop1CounterMonitoring`, `prop1CounterSecurity`,
  `prop1CounterStrategy`, `prop1FullBudgetStrategy`, `prop1CounterMonitoring_nonempty`,
  `prop1CounterMonitoring_covers`, `prop1CounterSecurity_bounds`,
  `minSetCoverCard_prop1CounterMonitoring`, `relaxedValue_prop1Counter`,
  `coveringMIPValue_prop1Counter`, `isMaxOn_relaxedObj_prop1CounterStrategy`,
  `sum_marginalProb_prop1CounterStrategy`,
  `not_exists_isCoveringMIPOptimal_prop1CounterStrategy`,
  `exists_isCoveringMIPLeOptimal_prop1CounterStrategy`,
  `exists_isCoveringMIPOptimal_prop1FullBudgetStrategy`.
- `Papers.arxiv_2304_04131.disjointMonitoring`, `disjointSecurity`,
  `disjoint_standing_assumptions`, `disjoint_heterogeneous_witness`, `homogeneousSecurity`,
  `not_pairwise_disjoint_exampleMonitoring`, `homogeneous_overlapping_witness`.

## Source correspondence

- `TCNS_Manuscript.tex` Section 2 (`\label{fig:example}`, Example 1, lines 287–353) and joint
  instantiation of Theorem 1, Proposition 1, and Proposition 2.
- `TCNS_Manuscript.tex` Section 3.3 (`\label{prop:LB}`, lines 604–607): sharpness counterexample
  for the equality-budget `"only if"` claim and verification of the full-budget and
  inequality-budget repairs.
- `TCNS_Manuscript.tex` Section 3.4: intended-domain witnesses for pairwise-disjoint and homogeneous
  monitoring instances.

## Formalization Notes

- In `arXiv:2304.04131v1`, Proposition 1 (`\label{prop:LB}`, lines 604–607) states without
  qualification that $\sigma^{1^*}$ is optimal for $(\overline{\mathcal{M}})$ `"if and only if"`
  its marginals arise from an optimal solution of $(\mathcal{C})$. On `(prop1CounterMonitoring,
  prop1CounterSecurity)` with $r = 2 < n^* = 3$, all standing assumptions hold jointly and
  `prop1CounterStrategy` achieves the optimal relaxed value $4/5$, yet its marginals sum to
  $1 \neq 2$, violating $\sum_x \rho_x = r$ in $(\mathcal{C})$. Both $(\mathcal{C}_{\le})$ and the
  full-budget strategy `prop1FullBudgetStrategy` restore exact equivalence.
-/

public section

namespace Papers.arxiv_2304_04131

private lemma expectedPostSecurity_convexCombPair {𝒰 𝒳 : Type*} [DecidableEq 𝒰] [Fintype 𝒳]
    (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) {r : ℕ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) (σ₁ σ₂ : Convexity.StdSimplex ℝ (Action 𝒳 r)) (u : 𝒰) :
    expectedPostSecurity U φ (Convexity.convexCombPair s t hs ht hst σ₁ σ₂) u =
      s * expectedPostSecurity U φ σ₁ u + t * expectedPostSecurity U φ σ₂ u := by
  simp only [expectedPostSecurity_apply, Convexity.StdSimplex.weights_convexCombPair,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have h : ∀ X : Action 𝒳 r, (s * σ₁.weights X + t * σ₂.weights X) * postSecurity U φ X.1 u =
      s * (σ₁.weights X * postSecurity U φ X.1 u) +
        t * (σ₂.weights X * postSecurity U φ X.1 u) := fun _ ↦ by ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]

section NetworkedSystemBenchmark

/-- Monitoring sets of the 3-location, 7-component overlapping networked system:
$U_0 = \{0, 1, 2\}$, $U_1 = \{2, 3, 4\}$, and $U_2 = \{3, 5, 6\}$. -/
def exampleMonitoring : Fin 3 → Finset (Fin 7)
  | 0 => {0, 1, 2}
  | 1 => {2, 3, 4}
  | 2 => {3, 5, 6}

/-- Heterogeneous initial component security levels in $[0, 1)$ for the 7-component benchmark
network: $\varphi_2 = \varphi_3 = 1/5$, $\varphi_0 = \varphi_4 = \varphi_6 = 1/2$, and
$\varphi_1 = \varphi_5 = 4/5$. -/
noncomputable def exampleSecurity : Fin 7 → ℝ
  | 0 => 1 / 2 | 1 => 4 / 5 | 2 => 1 / 5 | 3 => 1 / 5 | 4 => 1 / 2 | 5 => 4 / 5 | 6 => 1 / 2

/-- Pure 2-sensor placement $X = \{1, 2\}$ selecting the second and third sensor locations. -/
def examplePlacement : Finset (Fin 3) := {1, 2}

/-- Pure action in `Action (Fin 3) 2` corresponding to `examplePlacement`. -/
def examplePlacementAction : Action (Fin 3) 2 := ⟨examplePlacement, by decide⟩

/-- Uniform mixed monitoring strategy over the three 2-location subsets $\{0, 1\}$, $\{0, 2\}$,
and $\{1, 2\}$ in `Action (Fin 3) 2`. -/
noncomputable def uniformPairStrategy : Convexity.StdSimplex ℝ (Action (Fin 3) 2) :=
  Convexity.convexCombPair (1 / 3 : ℝ) (2 / 3 : ℝ) (by norm_num) (by norm_num) (by norm_num)
    (Convexity.StdSimplex.single ⟨{0, 1}, by decide⟩)
    (Convexity.convexCombPair (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
      (Convexity.StdSimplex.single ⟨{0, 2}, by decide⟩)
      (Convexity.StdSimplex.single ⟨{1, 2}, by decide⟩))

/-- Every sensor location in `exampleMonitoring` monitors a nonempty set of components. -/
theorem exampleMonitoring_nonempty : ∀ x : Fin 3, (exampleMonitoring x).Nonempty := by
  intro x; fin_cases x <;> decide

/-- Every component in `Fin 7` is covered by at least one monitoring set of `exampleMonitoring`. -/
theorem exampleMonitoring_covers : ∀ u : Fin 7, ∃ x : Fin 3, u ∈ exampleMonitoring x := by
  intro u; fin_cases u <;> decide

/-- Every initial component security level in `exampleSecurity` lies in $[0, 1)$. -/
theorem exampleSecurity_bounds :
    ∀ u : Fin 7, 0 ≤ exampleSecurity u ∧ exampleSecurity u < 1 := by
  intro u; fin_cases u <;> norm_num [exampleSecurity]

/-- The component triple $\{0, 4, 6\}$ forms a set packing for `exampleMonitoring`, since each
monitoring set contains exactly one element of $\{0, 4, 6\}$. -/
theorem isSetPacking_exampleTriple :
    IsSetPacking exampleMonitoring ({0, 4, 6} : Finset (Fin 7)) := by
  rw [isSetPacking_def]; intro x; fin_cases x <;> decide

/-- The maximum set packing cardinality of `exampleMonitoring` equals $3$. -/
theorem maxSetPackingCard_exampleMonitoring : maxSetPackingCard exampleMonitoring = 3 := by
  have hcard : ({0, 4, 6} : Finset (Fin 7)).card = 3 := by decide
  have h1 := card_le_maxSetPackingCard isSetPacking_exampleTriple; rw [hcard] at h1
  have h2 := (maxSetPackingCard_le_minSetCoverCard exampleMonitoring_covers).trans
    (minSetCoverCard_le_card_univ exampleMonitoring_covers)
  have h3 : Fintype.card (Fin 3) = 3 := by decide
  omega

/-- The minimum set cover cardinality of `exampleMonitoring` equals $3$. -/
theorem minSetCoverCard_exampleMonitoring : minSetCoverCard exampleMonitoring = 3 := by
  have h1 := maxSetPackingCard_le_minSetCoverCard exampleMonitoring_covers
  rw [maxSetPackingCard_exampleMonitoring] at h1
  have h2 := minSetCoverCard_le_card_univ exampleMonitoring_covers
  have h3 : Fintype.card (Fin 3) = 3 := by decide
  omega

/-- Placing two sensors on `examplePlacement = {1, 2}` monitors precisely $\{2, 3, 4, 5, 6\}$. -/
theorem monitoredSet_examplePlacement :
    monitoredSet exampleMonitoring examplePlacement = {2, 3, 4, 5, 6} := by
  ext u; simp only [mem_monitoredSet_iff, examplePlacement]; fin_cases u <;> decide

/-- Under sensor placement `examplePlacement`, every component in $\{2, 3, 4, 5, 6\}$ attains
post-security level $1$. -/
theorem postSecurity_examplePlacement_monitored :
    ∀ u ∈ ({2, 3, 4, 5, 6} : Finset (Fin 7)),
      postSecurity exampleMonitoring exampleSecurity examplePlacement u = 1 := by
  intro u hu; rw [postSecurity_apply, monitoredSet_examplePlacement]; simp [hu]

/-- Under sensor placement `examplePlacement`, the unmonitored components $0$ and $1$ retain their
initial security levels $1/2$ and $4/5$. -/
theorem postSecurity_examplePlacement_unmonitored :
    postSecurity exampleMonitoring exampleSecurity examplePlacement 0 = 1 / 2 ∧
      postSecurity exampleMonitoring exampleSecurity examplePlacement 1 = 4 / 5 := by
  rw [postSecurity_apply, postSecurity_apply, monitoredSet_examplePlacement]
  have h0 : (0 : Fin 7) ∉ ({2, 3, 4, 5, 6} : Finset (Fin 7)) := by decide
  have h1 : (1 : Fin 7) ∉ ({2, 3, 4, 5, 6} : Finset (Fin 7)) := by decide
  simp [h0, h1, exampleSecurity]

/-- Across all seven components under `examplePlacement`, the lowest post-security level is $1/2$,
and component $0$ is the unique most vulnerable component attaining $1/2$. -/
theorem postSecurity_examplePlacement_min :
    ∀ u : Fin 7, 1 / 2 ≤ postSecurity exampleMonitoring exampleSecurity examplePlacement u ∧
      (postSecurity exampleMonitoring exampleSecurity examplePlacement u = 1 / 2 ↔ u = 0) := by
  intro u; rw [postSecurity_apply, monitoredSet_examplePlacement]
  fin_cases u <;> simp [exampleSecurity] <;> norm_num

/-- The pure strategy concentrated on `examplePlacementAction` achieves network monitoring
objective $1/2$. -/
theorem monitoringObj_examplePlacement :
    monitoringObj exampleMonitoring exampleSecurity 2
        (Convexity.StdSimplex.single examplePlacementAction) = 1 / 2 := by
  refine le_antisymm ((monitoringObj_le_expectedPostSecurity _ _ 2 _ 0).trans_eq
    ((expectedPostSecurity_single _ _ examplePlacementAction 0).trans
      postSecurity_examplePlacement_unmonitored.1)) ?_
  rw [le_monitoringObj_iff]; intro u; rw [expectedPostSecurity_single]
  exact (postSecurity_examplePlacement_min u).1

private lemma marginalProb_uniformPairStrategy (x : Fin 3) :
    marginalProb uniformPairStrategy x = 2 / 3 := by
  fin_cases x <;> (simp [uniformPairStrategy, marginalProb_def]; norm_num)

private lemma nodeBasis_uniformPairStrategy : nodeBasis uniformPairStrategy = Finset.univ := by
  ext x; simp only [Finset.mem_univ, iff_true, mem_nodeBasis_iff_marginalProb_pos,
    marginalProb_uniformPairStrategy]; norm_num

private lemma locCriticality_exampleMonitoring (x : Fin 3) :
    locCriticality exampleMonitoring exampleSecurity x = 1 / 5 := by
  refine le_antisymm ?_ ?_
  · fin_cases x
    · exact (locCriticality_le (by decide : (2 : Fin 7) ∈ exampleMonitoring 0)).trans_eq rfl
    · exact (locCriticality_le (by decide : (2 : Fin 7) ∈ exampleMonitoring 1)).trans_eq rfl
    · exact (locCriticality_le (by decide : (3 : Fin 7) ∈ exampleMonitoring 2)).trans_eq rfl
  · rw [locCriticality_of_nonempty (exampleMonitoring_nonempty x), Finset.le_inf'_iff]
    fin_cases x <;> intro u hu <;> fin_cases u <;>
      simp_all [exampleMonitoring, exampleSecurity] <;> norm_num

private lemma relaxedObj_uniformPairStrategy_example :
    relaxedObj exampleMonitoring exampleSecurity 2 uniformPairStrategy = 11 / 15 := by
  rw [relaxedObj_eq_min_restrictedObj, nodeBasis_uniformPairStrategy,
    unmonitoredMin_of_isSetCover (isSetCover_univ exampleMonitoring_covers)]
  have hrest : restrictedObj exampleMonitoring exampleSecurity 2 Finset.univ
      uniformPairStrategy = 11 / 15 := by
    rw [restrictedObj_of_nonempty _ _ _ Finset.univ_nonempty]
    have hpt : ∀ x ∈ (Finset.univ : Finset (Fin 3)),
        expectedLocPostSecurity exampleMonitoring exampleSecurity uniformPairStrategy x =
          11 / 15 := fun x _ ↦ by
      rw [expectedLocPostSecurity_eq, locCriticality_exampleMonitoring,
        marginalProb_uniformPairStrategy]; norm_num
    rw [Finset.inf'_congr Finset.univ_nonempty rfl hpt, Finset.inf'_const]
  rw [hrest]; norm_num

private lemma relaxedObj_example_le (σ : Convexity.StdSimplex ℝ (Action (Fin 3) 2)) :
    relaxedObj exampleMonitoring exampleSecurity 2 σ ≤ 11 / 15 := by
  by_cases hB : nodeBasis σ = Finset.univ
  · have hle_x : ∀ x : Fin 3, relaxedObj exampleMonitoring exampleSecurity 2 σ ≤
        1 / 5 + (4 / 5) * marginalProb σ x := fun x ↦ by
      have h1 : relaxedObj exampleMonitoring exampleSecurity 2 σ ≤
          expectedLocPostSecurity exampleMonitoring exampleSecurity σ x := by
        rw [relaxedObj_eq_min_restrictedObj]
        exact (min_le_left _ _).trans
          (restrictedObj_le_expectedLocPostSecurity (hB ▸ Finset.mem_univ x) σ)
      rwa [expectedLocPostSecurity_eq, locCriticality_exampleMonitoring,
        show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num] at h1
    have hsum := sum_marginalProb_le σ; rw [Fin.sum_univ_three] at hsum; norm_num at hsum
    linarith [hle_x 0, hle_x 1, hle_x 2]
  · obtain ⟨x₀, -, hx₀⟩ : ∃ x₀ ∈ (Finset.univ : Finset (Fin 3)), x₀ ∉ nodeBasis σ := by
      by_contra hall; push Not at hall
      exact hB (Finset.eq_univ_iff_forall.mpr fun x ↦ hall x (Finset.mem_univ x))
    let u₀ : Fin 7 := ![0, 4, 6] x₀
    have hu₀_not : u₀ ∉ monitoredSet exampleMonitoring (nodeBasis σ) := by
      rw [mem_monitoredSet_iff]; rintro ⟨x, hxB, hux⟩
      have hxx₀ : x = x₀ := by revert hux; fin_cases x₀ <;> fin_cases x <;> decide
      exact hx₀ (hxx₀ ▸ hxB)
    have hu₀_val : exampleSecurity u₀ = 1 / 2 := by fin_cases x₀ <;> rfl
    have hle : relaxedObj exampleMonitoring exampleSecurity 2 σ ≤ exampleSecurity u₀ := by
      rw [relaxedObj_eq_min_restrictedObj]
      exact (min_le_right _ _).trans (unmonitoredMin_le_of_not_mem hu₀_not)
    linarith

/-- For sensor budget $r = 2$, the optimal value of the relaxed problem $(\overline{\mathcal{M}})$
on `(exampleMonitoring, exampleSecurity)` equals $11/15$. -/
theorem relaxedValue_example : relaxedValue exampleMonitoring exampleSecurity 2 = 11 / 15 := by
  refine le_antisymm (relaxedValue_def exampleMonitoring exampleSecurity 2 ▸
    csSup_le (Set.univ_nonempty.image _) fun _ ⟨σ, _, hσ⟩ ↦ hσ ▸ relaxedObj_example_le σ) ?_
  exact relaxedObj_uniformPairStrategy_example ▸
    relaxedObj_le_relaxedValue exampleMonitoring exampleSecurity 2 uniformPairStrategy

/-- For sensor budget $r = 2$, the optimal value of the covering mixed-integer program
$(\mathcal{C})$ on `(exampleMonitoring, exampleSecurity)` equals $11/15$. -/
theorem coveringMIPValue_example :
    coveringMIPValue exampleMonitoring exampleSecurity 2 = 11 / 15 := by
  rw [← relaxedValue_eq_coveringMIPValue (fun u ↦ (exampleSecurity_bounds u).2.le) (by decide),
    relaxedValue_example]

private lemma monitoringObj_uniformPairStrategy_example :
    monitoringObj exampleMonitoring exampleSecurity 2 uniformPairStrategy = 5 / 6 := by
  have hexp : ∀ u : Fin 7,
      5 / 6 ≤ expectedPostSecurity exampleMonitoring exampleSecurity uniformPairStrategy u ∧
        (u = 0 → expectedPostSecurity exampleMonitoring exampleSecurity uniformPairStrategy u =
          5 / 6) := by
    intro u
    simp only [uniformPairStrategy, expectedPostSecurity_convexCombPair,
      expectedPostSecurity_single, postSecurity_apply, mem_monitoredSet_iff]
    fin_cases u <;> simp [exampleMonitoring, exampleSecurity] <;> norm_num
  exact le_antisymm
    ((monitoringObj_le_expectedPostSecurity _ _ 2 _ 0).trans_eq ((hexp 0).2 rfl))
    (le_monitoringObj_iff.mpr fun u ↦ (hexp u).1)

private lemma harmonicWeightSum_exampleTriple :
    harmonicWeightSum exampleSecurity ({0, 4, 6} : Finset (Fin 7)) = 6 := by
  rw [harmonicWeightSum_def]
  have h04 : (0 : Fin 7) ∉ ({4, 6} : Finset (Fin 7)) := by decide
  have h46 : (4 : Fin 7) ∉ ({6} : Finset (Fin 7)) := by decide
  rw [Finset.sum_insert h04, Finset.sum_insert h46, Finset.sum_singleton]
  norm_num [exampleSecurity]

/-- For sensor budget $r = 2$, the optimal network monitoring value $z^*_{(\mathcal{M})}$ on
`(exampleMonitoring, exampleSecurity)` equals $5/6$ and is attained by `uniformPairStrategy`. -/
theorem monitoringValue_example :
    monitoringValue exampleMonitoring exampleSecurity 2 = 5 / 6 ∧
      IsMaxOn (monitoringObj exampleMonitoring exampleSecurity 2) Set.univ uniformPairStrategy := by
  have hlb : 5 / 6 ≤ monitoringValue exampleMonitoring exampleSecurity 2 :=
    monitoringObj_uniformPairStrategy_example ▸
      monitoringObj_le_monitoringValue exampleMonitoring exampleSecurity 2 uniformPairStrategy
  have hub : monitoringValue exampleMonitoring exampleSecurity 2 ≤ 5 / 6 := by
    have hpack := monitoringValue_le_of_isSetPacking
      (fun u ↦ (exampleSecurity_bounds u).2) 2 (by decide) isSetPacking_exampleTriple
    have hcard : ({0, 4, 6} : Finset (Fin 7)).card = 3 := by decide
    rw [hcard, harmonicWeightSum_exampleTriple] at hpack; norm_num at hpack; exact hpack
  have hval := le_antisymm hub hlb
  exact ⟨hval, fun τ _ ↦ by
    rw [monitoringObj_uniformPairStrategy_example, ← hval]
    exact monitoringObj_le_monitoringValue exampleMonitoring exampleSecurity 2 τ⟩

/-- For sensor budget $r = 2$, the nonlinear set-packing upper bound on
`(exampleMonitoring, exampleSecurity)` is tight and equals $5/6$. -/
theorem packingUpperBound_example :
    packingUpperBound exampleMonitoring exampleSecurity 2 = 5 / 6 := by
  refine le_antisymm ?_ (monitoringValue_example.1 ▸
    monitoringValue_le_packingUpperBound (fun u ↦ (exampleSecurity_bounds u).2) 2)
  have hpack := packingUpperBound_le_of_isSetPacking exampleSecurity 2 (by decide)
    isSetPacking_exampleTriple
  have hcard : ({0, 4, 6} : Finset (Fin 7)).card = 3 := by decide
  rw [hcard, harmonicWeightSum_exampleTriple] at hpack; norm_num at hpack; exact hpack

/-- For sensor budget $r = 2$, the optimal value of the set-packing mixed-integer program
$(\mathcal{P})$ on `(exampleMonitoring, exampleSecurity)` equals $6$. -/
theorem packingMIPValue_example :
    packingMIPValue exampleMonitoring exampleSecurity 2 = 6 := by
  have hr : 2 < maxSetPackingCard exampleMonitoring := by
    rw [maxSetPackingCard_exampleMonitoring]; decide
  have hvpos := packingMIPValue_pos (fun u ↦ (exampleSecurity_bounds u).2) hr
  have heq := packingUpperBound_eq_one_sub_one_div_packingMIPValue
    (fun u ↦ (exampleSecurity_bounds u).2) hr
  rw [packingUpperBound_example] at heq; field_simp [hvpos.ne'] at heq; linarith

/-- Joint non-vacuous instantiation on `(exampleMonitoring, exampleSecurity)` at sensor budget
$r = 2$: strict relaxation gap $11/15 < 5/6$, tight set-packing upper bound, covering MIP
attainment with Dziubiński–Roy coordination strategy reconstruction, and set-packing MIP
attainment with $1 - 1 / z^*_{(\mathcal{P})} = 5/6$. -/
theorem example_joint_instantiation :
    relaxedValue exampleMonitoring exampleSecurity 2 <
        monitoringValue exampleMonitoring exampleSecurity 2 ∧
      monitoringValue exampleMonitoring exampleSecurity 2 =
        packingUpperBound exampleMonitoring exampleSecurity 2 ∧
      (∃ y z ρ,
        IsCoveringMIPOptimal exampleMonitoring exampleSecurity 2 y z ρ ∧ z = 11 / 15 ∧
          ∃ σ : Convexity.StdSimplex ℝ (Action (Fin 3) 2),
            (∀ x : Fin 3, marginalProb σ x = ρ x) ∧ σ.weights.support.card ≤ 4 ∧
            IsMaxOn (relaxedObj exampleMonitoring exampleSecurity 2) Set.univ σ ∧
            11 / 15 ≤ monitoringObj exampleMonitoring exampleSecurity 2 σ) ∧
      (∃ t y z,
        IsPackingMIPOptimal exampleMonitoring exampleSecurity 2 t y z ∧
          packingMIPObj (Fin 7) 2 t = 6 ∧
          packingUpperBound exampleMonitoring exampleSecurity 2 =
            1 - 1 / packingMIPObj (Fin 7) 2 t) := by
  have hφlt : ∀ u : Fin 7, exampleSecurity u < 1 := fun u ↦ (exampleSecurity_bounds u).2
  have hφle : ∀ u : Fin 7, exampleSecurity u ≤ 1 := fun u ↦ (hφlt u).le
  have hr_cov : 2 < minSetCoverCard exampleMonitoring := by
    rw [minSetCoverCard_exampleMonitoring]; decide
  have hr_pack : 2 < maxSetPackingCard exampleMonitoring := by
    rw [maxSetPackingCard_exampleMonitoring]; decide
  refine ⟨by rw [relaxedValue_example, monitoringValue_example.1]; norm_num,
    monitoringValue_example.1.trans packingUpperBound_example.symm, ?_, ?_⟩
  · obtain ⟨y, z, ρ, hopt, hz⟩ :=
      exists_isCoveringMIPOptimal_of_lt_minSetCoverCard exampleMonitoring_covers hφle hr_cov
    obtain ⟨σ, hmarg, hsupp, _, _, hmax, _, hmon_lb⟩ :=
      exists_strategy_of_isCoveringMIPOptimal hφle hopt
    have hcard_le : (Finset.univ.filter fun x : Fin 3 ↦ ρ x ≠ 0).card ≤ 3 :=
      (Finset.card_le_univ _).trans_eq (by simp)
    exact ⟨y, z, ρ, hopt, hz.trans coveringMIPValue_example, σ, hmarg, by omega, hmax,
      coveringMIPValue_example ▸ hmon_lb⟩
  · obtain ⟨t, y, z, hopt, ht⟩ := exists_isPackingMIPOptimal hφlt hr_pack
    exact ⟨t, y, z, hopt, ht.trans packingMIPValue_example, by
      rw [packingUpperBound_example, ht, packingMIPValue_example]; norm_num⟩

end NetworkedSystemBenchmark

section CoveringOnlyIfCounterexample

/-- Three-location, four-component star-overlap monitoring family:
$U_0 = \{0, 1\}$, $U_1 = \{0, 2\}$, and $U_2 = \{0, 3\}$. -/
def prop1CounterMonitoring : Fin 3 → Finset (Fin 4)
  | 0 => {0, 1} | 1 => {0, 2} | 2 => {0, 3}

/-- Component security profile assigning $0$ to the shared component $0$ and $4/5$ to each private
component $1, 2, 3$. -/
noncomputable def prop1CounterSecurity : Fin 4 → ℝ
  | 0 => 0 | _ => 4 / 5

/-- Pure single-sensor strategy placing one sensor at location $0$ under budget $r = 2$. -/
noncomputable def prop1CounterStrategy : Convexity.StdSimplex ℝ (Action (Fin 3) 2) :=
  Convexity.StdSimplex.single ⟨{0}, by decide⟩

/-- Pure full-budget strategy placing two sensors at $\{0, 1\}$ under budget $r = 2$. -/
noncomputable def prop1FullBudgetStrategy : Convexity.StdSimplex ℝ (Action (Fin 3) 2) :=
  Convexity.StdSimplex.single ⟨{0, 1}, by decide⟩

/-- Every monitoring set in `prop1CounterMonitoring` is nonempty. -/
theorem prop1CounterMonitoring_nonempty :
    ∀ x : Fin 3, (prop1CounterMonitoring x).Nonempty := by
  intro x; fin_cases x <;> decide

/-- Every component in `Fin 4` is covered by `prop1CounterMonitoring`. -/
theorem prop1CounterMonitoring_covers :
    ∀ u : Fin 4, ∃ x : Fin 3, u ∈ prop1CounterMonitoring x := by
  intro u; fin_cases u <;> decide

/-- Every component security level in `prop1CounterSecurity` lies in $[0, 1)$. -/
theorem prop1CounterSecurity_bounds :
    ∀ u : Fin 4, 0 ≤ prop1CounterSecurity u ∧ prop1CounterSecurity u < 1 := by
  intro u; fin_cases u <;> norm_num [prop1CounterSecurity]

private lemma isSetPacking_prop1CounterTriple :
    IsSetPacking prop1CounterMonitoring ({1, 2, 3} : Finset (Fin 4)) := by
  rw [isSetPacking_def]; intro x; fin_cases x <;> decide

/-- The minimum set cover cardinality of `prop1CounterMonitoring` equals $3$ (strictly exceeding
budget $r = 2$). -/
theorem minSetCoverCard_prop1CounterMonitoring :
    minSetCoverCard prop1CounterMonitoring = 3 := by
  have hcard : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
  have h1 := (card_le_maxSetPackingCard isSetPacking_prop1CounterTriple).trans
    (maxSetPackingCard_le_minSetCoverCard prop1CounterMonitoring_covers)
  rw [hcard] at h1
  have h2 := minSetCoverCard_le_card_univ prop1CounterMonitoring_covers
  have h3 : Fintype.card (Fin 3) = 3 := by decide
  omega

private lemma locCriticality_prop1Counter (x : Fin 3) :
    locCriticality prop1CounterMonitoring prop1CounterSecurity x = 0 := by
  have hmem : (0 : Fin 4) ∈ prop1CounterMonitoring x := by fin_cases x <;> decide
  exact le_antisymm ((locCriticality_le hmem).trans_eq rfl)
    (locCriticality_nonneg (fun u ↦ (prop1CounterSecurity_bounds u).1) x)

private lemma relaxedObj_prop1Counter_single (X : Action (Fin 3) 2) (hXne : X.1.Nonempty)
    (u₀ : Fin 4) (hu₀_not : u₀ ∉ monitoredSet prop1CounterMonitoring X.1) (hu₀_ne : u₀ ≠ 0) :
    relaxedObj prop1CounterMonitoring prop1CounterSecurity 2
        (Convexity.StdSimplex.single X) = 4 / 5 := by
  rw [relaxedObj_eq_min_restrictedObj, nodeBasis_single]
  have hrest : restrictedObj prop1CounterMonitoring prop1CounterSecurity 2 X.1
      (Convexity.StdSimplex.single X) = 1 := by
    rw [restrictedObj_of_nonempty _ _ _ hXne]
    have hpt : ∀ x ∈ X.1, expectedLocPostSecurity prop1CounterMonitoring prop1CounterSecurity
        (Convexity.StdSimplex.single X) x = 1 := fun x hx ↦ by
      rw [expectedLocPostSecurity_eq, locCriticality_prop1Counter]; simp [hx]
    rw [Finset.inf'_congr hXne rfl hpt, Finset.inf'_const]
  have hne : (Finset.univ \ monitoredSet prop1CounterMonitoring X.1).Nonempty :=
    ⟨u₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u₀, hu₀_not⟩⟩
  have hunm : unmonitoredMin prop1CounterMonitoring prop1CounterSecurity X.1 = 4 / 5 := by
    rw [unmonitoredMin_of_nonempty hne]
    refine le_antisymm ?_ ?_
    · have hval : prop1CounterSecurity u₀ = 4 / 5 := by
        fin_cases u₀ <;> simp_all [prop1CounterSecurity]
      exact (Finset.inf'_le _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u₀, hu₀_not⟩)).trans_eq hval
    · rw [Finset.le_inf'_iff]; intro u hu
      obtain ⟨x₀, hx₀⟩ := hXne
      have h0mem : (0 : Fin 4) ∈ monitoredSet prop1CounterMonitoring X.1 :=
        mem_monitoredSet_iff.mpr ⟨x₀, hx₀, by fin_cases x₀ <;> decide⟩
      have hu0 : u ≠ 0 := fun h ↦ (Finset.mem_sdiff.mp hu).2 (h ▸ h0mem)
      fin_cases u <;> simp_all [prop1CounterSecurity]
  rw [hrest, hunm]; norm_num

private lemma relaxedObj_prop1CounterStrategy_eq :
    relaxedObj prop1CounterMonitoring prop1CounterSecurity 2 prop1CounterStrategy = 4 / 5 :=
  relaxedObj_prop1Counter_single ⟨{0}, by decide⟩ (by decide) 2
    (by simp only [mem_monitoredSet_iff]; decide) (by decide)

private lemma relaxedObj_prop1FullBudgetStrategy_eq :
    relaxedObj prop1CounterMonitoring prop1CounterSecurity 2 prop1FullBudgetStrategy = 4 / 5 :=
  relaxedObj_prop1Counter_single ⟨{0, 1}, by decide⟩ (by decide) 3
    (by simp only [mem_monitoredSet_iff]; decide) (by decide)

private lemma relaxedObj_prop1Counter_le (σ : Convexity.StdSimplex ℝ (Action (Fin 3) 2)) :
    relaxedObj prop1CounterMonitoring prop1CounterSecurity 2 σ ≤ 4 / 5 := by
  by_cases hB : nodeBasis σ = Finset.univ
  · have hle_x : ∀ x : Fin 3,
        relaxedObj prop1CounterMonitoring prop1CounterSecurity 2 σ ≤ marginalProb σ x := fun x ↦ by
      have h1 : relaxedObj prop1CounterMonitoring prop1CounterSecurity 2 σ ≤
          expectedLocPostSecurity prop1CounterMonitoring prop1CounterSecurity σ x := by
        rw [relaxedObj_eq_min_restrictedObj]
        exact (min_le_left _ _).trans
          (restrictedObj_le_expectedLocPostSecurity (hB ▸ Finset.mem_univ x) σ)
      rwa [expectedLocPostSecurity_eq, locCriticality_prop1Counter, sub_zero, one_mul,
        zero_add] at h1
    have hsum := sum_marginalProb_le σ; rw [Fin.sum_univ_three] at hsum; norm_num at hsum
    linarith [hle_x 0, hle_x 1, hle_x 2]
  · obtain ⟨x₀, -, hx₀⟩ : ∃ x₀ ∈ (Finset.univ : Finset (Fin 3)), x₀ ∉ nodeBasis σ := by
      by_contra hall; push Not at hall
      exact hB (Finset.eq_univ_iff_forall.mpr fun x ↦ hall x (Finset.mem_univ x))
    let u₀ : Fin 4 := ![1, 2, 3] x₀
    have hu₀_not : u₀ ∉ monitoredSet prop1CounterMonitoring (nodeBasis σ) := by
      rw [mem_monitoredSet_iff]; rintro ⟨x, hxB, hux⟩
      have hxx₀ : x = x₀ := by revert hux; fin_cases x₀ <;> fin_cases x <;> decide
      exact hx₀ (hxx₀ ▸ hxB)
    have hu₀_val : prop1CounterSecurity u₀ = 4 / 5 := by fin_cases x₀ <;> rfl
    rw [relaxedObj_eq_min_restrictedObj]
    exact (min_le_right _ _).trans ((unmonitoredMin_le_of_not_mem hu₀_not).trans_eq hu₀_val)

/-- Optimal value $z^*_{(\overline{\mathcal{M}})} = 4/5$ on `(prop1CounterMonitoring,
prop1CounterSecurity)` at sensor budget $r = 2$. -/
theorem relaxedValue_prop1Counter :
    relaxedValue prop1CounterMonitoring prop1CounterSecurity 2 = 4 / 5 :=
  le_antisymm
    (relaxedValue_def prop1CounterMonitoring prop1CounterSecurity 2 ▸
      csSup_le (Set.univ_nonempty.image _) fun _ ⟨σ, _, hσ⟩ ↦ hσ ▸ relaxedObj_prop1Counter_le σ)
    (relaxedObj_prop1CounterStrategy_eq ▸
      relaxedObj_le_relaxedValue prop1CounterMonitoring prop1CounterSecurity 2 prop1CounterStrategy)

/-- Optimal value $z^*_{(\mathcal{C})} = 4/5$ on `(prop1CounterMonitoring, prop1CounterSecurity)`
at sensor budget $r = 2$. -/
theorem coveringMIPValue_prop1Counter :
    coveringMIPValue prop1CounterMonitoring prop1CounterSecurity 2 = 4 / 5 := by
  rw [← relaxedValue_eq_coveringMIPValue
    (fun u ↦ (prop1CounterSecurity_bounds u).2.le) (by decide), relaxedValue_prop1Counter]

/-- `prop1CounterStrategy` is a global maximizer of `relaxedObj` achieving the optimal relaxed
value $4/5$. -/
theorem isMaxOn_relaxedObj_prop1CounterStrategy :
    IsMaxOn (relaxedObj prop1CounterMonitoring prop1CounterSecurity 2) Set.univ
        prop1CounterStrategy ∧
      relaxedObj prop1CounterMonitoring prop1CounterSecurity 2 prop1CounterStrategy =
        relaxedValue prop1CounterMonitoring prop1CounterSecurity 2 := by
  have heq := relaxedObj_prop1CounterStrategy_eq.trans relaxedValue_prop1Counter.symm
  exact ⟨fun τ _ ↦ heq.symm ▸
    relaxedObj_le_relaxedValue prop1CounterMonitoring prop1CounterSecurity 2 τ, heq⟩

/-- The marginal inclusion probabilities of `prop1CounterStrategy` sum to $1$, strictly less than
the sensor budget $r = 2$. -/
theorem sum_marginalProb_prop1CounterStrategy :
    ∑ x : Fin 3, marginalProb prop1CounterStrategy x = 1 ∧
      ∑ x : Fin 3, marginalProb prop1CounterStrategy x ≠ (2 : ℝ) := by
  have h1 : ∑ x : Fin 3, marginalProb prop1CounterStrategy x = 1 := by
    rw [Fin.sum_univ_three]; simp [prop1CounterStrategy]
  exact ⟨h1, by linarith⟩

/-- Even feasibility in $(\mathcal{C})$ fails for the marginal vector of `prop1CounterStrategy`,
since every feasible $(y, z, \rho)$ of $(\mathcal{C})$ satisfies $\sum_x \rho_x = 2$, whereas
$\sum_x \mathbb{P}_{X \sim \sigma^{1^*}}(x \in X) = 1$. -/
theorem not_exists_isCoveringMIPFeasible_prop1CounterStrategy :
    ¬ ∃ y z ρ, IsCoveringMIPFeasible prop1CounterMonitoring prop1CounterSecurity 2 y z ρ ∧
        ∀ x : Fin 3, ρ x = marginalProb prop1CounterStrategy x := by
  rintro ⟨y, z, ρ, hfeas, hρ⟩
  have hsum : ∑ x : Fin 3, ρ x = (2 : ℝ) := (isCoveringMIPFeasible_iff.mp hfeas).2.2.2.1
  simp_rw [hρ] at hsum
  exact sum_marginalProb_prop1CounterStrategy.2 hsum

/-- Counterexample to the literal equality-budget `"only if"` claim: although all standing
assumptions hold jointly and `prop1CounterStrategy` is optimal for $(\overline{\mathcal{M}})$, no
optimal solution $(y, z, \rho)$ of $(\mathcal{C})$ realizes its marginal probabilities because
$\sum_x \mathbb{P}(x \in X) = 1 \neq 2$. -/
theorem not_exists_isCoveringMIPOptimal_prop1CounterStrategy :
    ¬ ∃ y z ρ, IsCoveringMIPOptimal prop1CounterMonitoring prop1CounterSecurity 2 y z ρ ∧
        ∀ x : Fin 3, ρ x = marginalProb prop1CounterStrategy x := by
  rintro ⟨y, z, ρ, hopt, hρ⟩
  exact not_exists_isCoveringMIPFeasible_prop1CounterStrategy
    ⟨y, z, ρ, (isCoveringMIPOptimal_iff.mp hopt).1, hρ⟩

/-- The inequality-budget covering MIP $(\mathcal{C}_{\le})$ admits an optimal solution whose
marginals match `prop1CounterStrategy`. -/
theorem exists_isCoveringMIPLeOptimal_prop1CounterStrategy :
    ∃ y z ρ, IsCoveringMIPLeOptimal prop1CounterMonitoring prop1CounterSecurity 2 y z ρ ∧
      ∀ x : Fin 3, ρ x = marginalProb prop1CounterStrategy x :=
  (isMaxOn_relaxedObj_iff_exists_isCoveringMIPLeOptimal
    (fun u ↦ (prop1CounterSecurity_bounds u).2.le) prop1CounterStrategy).mp
      isMaxOn_relaxedObj_prop1CounterStrategy.1

/-- The full-budget strategy `prop1FullBudgetStrategy` is also optimal for
$(\overline{\mathcal{M}})$ and its marginals arise from an optimal solution of the equality-budget
covering MIP $(\mathcal{C})$. -/
theorem exists_isCoveringMIPOptimal_prop1FullBudgetStrategy :
    IsMaxOn (relaxedObj prop1CounterMonitoring prop1CounterSecurity 2) Set.univ
        prop1FullBudgetStrategy ∧
      ∃ y z ρ, IsCoveringMIPOptimal prop1CounterMonitoring prop1CounterSecurity 2 y z ρ ∧
        ∀ x : Fin 3, ρ x = marginalProb prop1FullBudgetStrategy x := by
  have heq := relaxedObj_prop1FullBudgetStrategy_eq.trans relaxedValue_prop1Counter.symm
  have hmax : IsMaxOn (relaxedObj prop1CounterMonitoring prop1CounterSecurity 2) Set.univ
      prop1FullBudgetStrategy :=
    fun τ _ ↦ heq.symm ▸ relaxedObj_le_relaxedValue prop1CounterMonitoring prop1CounterSecurity 2 τ
  have hsum : ∑ x : Fin 3, marginalProb prop1FullBudgetStrategy x = (2 : ℝ) := by
    rw [Fin.sum_univ_three]; simp [prop1FullBudgetStrategy]; norm_num
  exact ⟨hmax, (isMaxOn_relaxedObj_and_sum_eq_iff_exists_isCoveringMIPOptimal
    (fun u ↦ (prop1CounterSecurity_bounds u).2.le) prop1FullBudgetStrategy).mp ⟨hmax, hsum⟩⟩

end CoveringOnlyIfCounterexample

section SpecialCaseWitnesses

/-- Pairwise disjoint monitoring sets on `Fin 3` partitioning six components into two-element
blocks: $U_0 = \{0, 1\}$, $U_1 = \{2, 3\}$, and $U_2 = \{4, 5\}$. -/
def disjointMonitoring : Fin 3 → Finset (Fin 6)
  | 0 => {0, 1} | 1 => {2, 3} | 2 => {4, 5}

/-- Heterogeneous initial security levels in $[0, 1)$ for `disjointMonitoring` inducing distinct
location criticalities $(0, 1/2, 3/5)$. -/
noncomputable def disjointSecurity : Fin 6 → ℝ
  | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | 3 => 3 / 4 | 4 => 3 / 5 | 5 => 4 / 5

/-- Joint standing and pairwise-disjointness hypotheses on `(disjointMonitoring,
disjointSecurity)`. -/
theorem disjoint_standing_assumptions :
    (∀ x : Fin 3, (disjointMonitoring x).Nonempty) ∧
      (∀ u : Fin 6, ∃ x : Fin 3, u ∈ disjointMonitoring x) ∧
      (∀ u : Fin 6, 0 ≤ disjointSecurity u ∧ disjointSecurity u < 1) ∧
      Pairwise (fun x x' : Fin 3 ↦ Disjoint (disjointMonitoring x) (disjointMonitoring x')) :=
  ⟨fun x ↦ by fin_cases x <;> decide,
   fun u ↦ by fin_cases u <;> decide,
   fun u ↦ by fin_cases u <;> norm_num [disjointSecurity],
   fun x x' hne ↦ by fin_cases x <;> fin_cases x' <;> simp_all [disjointMonitoring]⟩

private lemma locCriticality_disjoint :
    locCriticality disjointMonitoring disjointSecurity 0 = 0 ∧
      locCriticality disjointMonitoring disjointSecurity 1 = 1 / 2 ∧
      locCriticality disjointMonitoring disjointSecurity 2 = 3 / 5 := by
  obtain ⟨hUne, _, hbnd, _⟩ := disjoint_standing_assumptions
  refine ⟨le_antisymm ((locCriticality_le (by decide : (0 : Fin 6) ∈ disjointMonitoring 0)).trans_eq
      rfl) (locCriticality_nonneg (fun u ↦ (hbnd u).1) 0),
    le_antisymm ((locCriticality_le (by decide : (2 : Fin 6) ∈ disjointMonitoring 1)).trans_eq rfl)
      ?_,
    le_antisymm ((locCriticality_le (by decide : (4 : Fin 6) ∈ disjointMonitoring 2)).trans_eq rfl)
      ?_⟩
  · rw [locCriticality_of_nonempty (hUne 1), Finset.le_inf'_iff]
    intro u hu; fin_cases u <;> simp_all [disjointMonitoring, disjointSecurity]; norm_num
  · rw [locCriticality_of_nonempty (hUne 2), Finset.le_inf'_iff]
    intro u hu; fin_cases u <;> simp_all [disjointMonitoring, disjointSecurity]; norm_num

private def disjointUnivEquiv :
    Fin (Finset.univ : Finset (Fin 3)).card ≃ ↥(Finset.univ : Finset (Fin 3)) where
  toFun i := ⟨⟨i.1, by
      have h := i.2; simp only [Finset.card_univ, Fintype.card_fin] at h; exact h⟩,
    Finset.mem_univ _⟩
  invFun x := ⟨x.1.1, by simp⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

private lemma disjointUnivEquiv_symm_val (y : Fin 3) :
    (disjointUnivEquiv.symm ⟨y, Finset.mem_univ y⟩).1 = y.1 := rfl

private lemma monotone_disjointUnivEquiv :
    Monotone (fun i ↦ locCriticality disjointMonitoring disjointSecurity
      (disjointUnivEquiv i).1) := by
  have hmono3 : Monotone (locCriticality disjointMonitoring disjointSecurity) := by
    intro a b hab; obtain ⟨h0, h1, h2⟩ := locCriticality_disjoint
    fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
  exact fun _ _ hij ↦ hmono3 (Fin.le_iff_val_le_val.mpr hij)

/-- Non-degenerate heterogeneous witness with pairwise disjoint monitoring sets at sensor budget
$r = 2 < n^* = 3$: exact zero relaxation gap `relaxedValue = monitoringValue = 9 / 11` and an
optimal strategy realizing strictly fractional heterogeneous marginals $(9/11, 7/11, 6/11)$ with
support size at most $4$. -/
theorem disjoint_heterogeneous_witness :
    minSetCoverCard disjointMonitoring = 3 ∧
      maxSetPackingCard disjointMonitoring = 3 ∧
      relaxedValue disjointMonitoring disjointSecurity 2 = 9 / 11 ∧
      monitoringValue disjointMonitoring disjointSecurity 2 = 9 / 11 ∧
      ∃ σ : Convexity.StdSimplex ℝ (Action (Fin 3) 2),
        marginalProb σ 0 = 9 / 11 ∧ marginalProb σ 1 = 7 / 11 ∧ marginalProb σ 2 = 6 / 11 ∧
        IsMaxOn (monitoringObj disjointMonitoring disjointSecurity 2) Set.univ σ ∧
        monitoringObj disjointMonitoring disjointSecurity 2 σ = 9 / 11 ∧
        σ.weights.support.card ≤ 4 := by
  obtain ⟨hUne, hUcov, hbnd, hdisj⟩ := disjoint_standing_assumptions
  have hφlt : ∀ u : Fin 6, disjointSecurity u < 1 := fun u ↦ (hbnd u).2
  have hcard3 : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
  have hk : criticalCount disjointMonitoring disjointSecurity 2 Finset.univ = 3 :=
    le_antisymm ((criticalCount_le_card _ _ 2 Finset.univ).trans_eq hcard3)
      (add_one_le_criticalCount_of_lt_card (hcard3 ▸ by decide) (fun x _ ↦ hUne x) hφlt)
  let e3 : Fin 3 ≃ ↥(Finset.univ : Finset (Fin 3)) :=
    { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩, invFun := Subtype.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ by ext; rfl }
  have hmono3 : Monotone (fun i ↦ locCriticality disjointMonitoring disjointSecurity (e3 i).1) := by
    intro a b hab; obtain ⟨h0, h1, h2⟩ := locCriticality_disjoint
    fin_cases a <;> fin_cases b <;> simp_all [e3] <;> norm_num
  have hS : criticalHarmonicSum disjointMonitoring disjointSecurity 2 Finset.univ = 11 / 2 := by
    rw [criticalHarmonicSum_eq_of_monotone 2 hcard3.symm hmono3]
    obtain ⟨h0, h1, h2⟩ := locCriticality_disjoint
    have hsum3 : ∀ (k : ℕ) (hk3 : k = 3) (f : Fin k → ℝ),
        ∑ l : Fin k, f l = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
      rintro _ rfl f; exact Fin.sum_univ_three f
    rw [hsum3 _ hk]; dsimp [e3]; rw [h0, h1, h2]; norm_num
  obtain ⟨hrel, hmon⟩ := monitoringValue_eq_of_pairwise_disjoint_of_lt_card (r := 2)
    hUne hUcov hφlt hdisj (by simp)
  rw [hk, hS] at hrel hmon; norm_num at hrel hmon
  obtain ⟨σ, hcrit, hmax, hval, hsupp⟩ :=
    exists_optimal_monitoringStrategy_of_pairwise_disjoint (r := 2)
      hUne hUcov hφlt hdisj (by simp) monotone_disjointUnivEquiv
  obtain ⟨hc0, hc1, hc2⟩ := locCriticality_disjoint
  have hcrit' := (isCriticalMarginal_iff.mp hcrit).1
  have hm0 : marginalProb σ 0 = 9 / 11 := by
    have h := hcrit' (disjointUnivEquiv.symm ⟨0, Finset.mem_univ 0⟩)
    simp only [Equiv.apply_symm_apply, disjointUnivEquiv_symm_val, hk, hS, hc0] at h
    norm_num at h; exact h
  have hm1 : marginalProb σ 1 = 7 / 11 := by
    have h := hcrit' (disjointUnivEquiv.symm ⟨1, Finset.mem_univ 1⟩)
    simp only [Equiv.apply_symm_apply, disjointUnivEquiv_symm_val, hk, hS, hc1] at h
    norm_num at h; exact h
  have hm2 : marginalProb σ 2 = 6 / 11 := by
    have h := hcrit' (disjointUnivEquiv.symm ⟨2, Finset.mem_univ 2⟩)
    simp only [Equiv.apply_symm_apply, disjointUnivEquiv_symm_val, hk, hS, hc2] at h
    norm_num at h; exact h
  rw [hk] at hsupp
  exact ⟨minSetCoverCard_eq_card_of_pairwise_disjoint hUne hUcov hdisj,
    maxSetPackingCard_eq_card_of_pairwise_disjoint hUne hUcov hdisj,
    hrel, hmon, σ, hm0, hm1, hm2, hmax, hval.trans hmon, hsupp⟩

/-- Homogeneous security profile $\varphi_u = 1/2$ across all seven components of
`exampleMonitoring`. -/
noncomputable def homogeneousSecurity : Fin 7 → ℝ := fun _ ↦ 1 / 2

/-- The monitoring sets of `exampleMonitoring` are not pairwise disjoint, since component $2$ lies
in both $U_0$ and $U_1$. -/
theorem not_pairwise_disjoint_exampleMonitoring :
    ¬ Pairwise fun x x' : Fin 3 ↦ Disjoint (exampleMonitoring x) (exampleMonitoring x') := by
  intro hdisj
  exact Finset.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 1))
    (by decide : (2 : Fin 7) ∈ exampleMonitoring 0)
    (by decide : (2 : Fin 7) ∈ exampleMonitoring 1)

/-- Non-degenerate overlapping homogeneous witness on `exampleMonitoring` with constant initial
security $\varphi_u = 1/2$ and budget $r = 2 < n^* = m^* = 3$: exact optimal values
`relaxedValue = monitoringValue = 5 / 6` and an optimal uniform-marginal strategy assigning
probability $2/3$ to every location with support size at most $4$. -/
theorem homogeneous_overlapping_witness :
    (¬ Pairwise fun x x' : Fin 3 ↦ Disjoint (exampleMonitoring x) (exampleMonitoring x')) ∧
      relaxedValue exampleMonitoring homogeneousSecurity 2 = 5 / 6 ∧
      monitoringValue exampleMonitoring homogeneousSecurity 2 = 5 / 6 ∧
      ∃ σ : Convexity.StdSimplex ℝ (Action (Fin 3) 2),
        (∀ x : Fin 3, marginalProb σ x = 2 / 3) ∧ σ.weights.support.card ≤ 4 ∧
        IsMaxOn (relaxedObj exampleMonitoring homogeneousSecurity 2) Set.univ σ ∧
        IsMaxOn (monitoringObj exampleMonitoring homogeneousSecurity 2) Set.univ σ ∧
        monitoringObj exampleMonitoring homogeneousSecurity 2 σ = 5 / 6 := by
  have hr : 2 ≤ minSetCoverCard exampleMonitoring := by
    rw [minSetCoverCard_exampleMonitoring]; decide
  obtain ⟨hrel, hlb, hub⟩ := homogeneous_monitoringValue_bounds exampleMonitoring_nonempty
    exampleMonitoring_covers (by norm_num : (1 / 2 : ℝ) < 1)
    (fun _ ↦ rfl : ∀ u : Fin 7, homogeneousSecurity u = 1 / 2) hr
  rw [minSetCoverCard_exampleMonitoring] at hrel hlb
  rw [maxSetPackingCard_exampleMonitoring] at hub
  norm_num at hrel hlb hub
  have hmon56 : monitoringValue exampleMonitoring homogeneousSecurity 2 = 5 / 6 :=
    le_antisymm hub hlb
  have hcard : (Finset.univ : Finset (Fin 3)).card = minSetCoverCard exampleMonitoring := by
    rw [minSetCoverCard_exampleMonitoring]; decide
  obtain ⟨σ, hmarg, _, hsupp, hmax_rel, _, hmon_lb⟩ := exists_uniform_minSetCover_strategy
    exampleMonitoring_nonempty (by norm_num : (1 / 2 : ℝ) < 1)
    (fun _ ↦ rfl : ∀ u : Fin 7, homogeneousSecurity u = 1 / 2)
    (isSetCover_univ exampleMonitoring_covers) hcard hr
  rw [minSetCoverCard_exampleMonitoring] at hmarg hsupp hmon_lb
  norm_num at hmon_lb
  have hmarg23 : ∀ x : Fin 3, marginalProb σ x = 2 / 3 := fun x ↦ by
    simpa using (hmarg x).trans (by norm_num)
  have hobj56 : monitoringObj exampleMonitoring homogeneousSecurity 2 σ = 5 / 6 :=
    le_antisymm
      ((monitoringObj_le_monitoringValue exampleMonitoring homogeneousSecurity 2 σ).trans_eq hmon56)
      (le_monitoringObj_iff.mpr hmon_lb)
  exact ⟨not_pairwise_disjoint_exampleMonitoring, hrel, hmon56, σ, hmarg23, hsupp, hmax_rel,
    fun τ _ ↦ by
      rw [hobj56, ← hmon56]
      exact monitoringObj_le_monitoringValue exampleMonitoring homogeneousSecurity 2 τ,
    hobj56⟩

end SpecialCaseWitnesses

end Papers.arxiv_2304_04131
