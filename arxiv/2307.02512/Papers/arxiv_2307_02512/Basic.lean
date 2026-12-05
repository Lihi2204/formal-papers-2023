module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "Application of the Deffuant
   model in money exchange", arXiv:2307.02512 (v1), https://arxiv.org/abs/2307.02512. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.Independence.InfinitePi

/-!
# Deffuant Money Exchange Dynamics, Update Graphs, and Dispersion Identity

This module formalizes the foundational definitions, conservation laws, transaction regimes,
dispersion identity, and stochastic assumptions of Hsin-Lun Li, *Application of the Deffuant
model in money exchange* (`arXiv:2307.02512v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_02512.deffuantStep`: one pairwise bounded-confidence opinion update step
  of the original Deffuant dynamics, together with total-opinion conservation, `[0, 1]`-invariance,
  and order preservation for `μ ≤ 1 / 2`.
* `Papers.arxiv_2307_02512.updateGraph`: the social graph for update obtained by intersecting
  a candidate edge finset `U` with the edge set of a social graph `H`.
* `Papers.arxiv_2307_02512.IsDeltaTrivial` and
  `Papers.arxiv_2307_02512.AllComponentsDeltaTrivial`: vertexwise and connected-componentwise
  `δ`-triviality with respect to an agent wealth or opinion vector.
* `Papers.arxiv_2307_02512.moneyStep` and `Papers.arxiv_2307_02512.moneyTrajectory`:
  deterministic and sample-path money exchange updates, total-money conservation, richer/poorer
  transaction regimes, measurability, and uniform bounds from credibility limits.
* `Papers.arxiv_2307_02512.pairwiseSqDispersion` and
  `Papers.arxiv_2307_02512.pairwiseSqDispersion_sub_moneyStep`: the pairwise squared wealth
  dispersion `∑ i, ∑ j, (m i - m j) ^ 2`, its exact one-step difference identity, and sharp
  antitone and monotone criteria when `μ(t) ∈ [0, 1]` or `μ(t) ∈ (-∞, 0] ∪ [1, ∞)`.
* `Papers.arxiv_2307_02512.candidateSupport` and `Papers.arxiv_2307_02512.IsMoneyExchange`:
  the candidate-pair support and stochastic money exchange assumptions, together with a concrete
  three-agent probability space instantiation.

## Source correspondence

* `\label{Deffuant model}` (Section 1): `deffuantStep`, `sum_deffuantStep`,
  `deffuantStep_mem_Icc`, `deffuantStep_le_of_le_half`.
* Definition 1 (Section 1, social graph and social graph for update): `SimpleGraph (Fin n)` and
  `updateGraph`.
* Definition 2 (Section 1, `δ`-triviality): `IsDeltaTrivial`, `AllComponentsDeltaTrivial`.
* `\label{money transfer system}` and Section 1 transaction regimes: `moneyStep`,
  `moneyTrajectory`, `sum_moneyStep`, `sum_moneyTrajectory`, `moneyStep_le_of_le_half`,
  `moneyStep_ge_of_gt_half`, `poorer_le_richer_moneyStep_of_mem_Ioo`,
  `richer_moneyStep_le_poorer_of_one_lt`, `richer_le_richer_moneyStep_of_neg`,
  `candidateSupport`, `IsMoneyExchange`.
* `\label{key}` (Section 3, pairwise squared dispersion identity and monotonicity):
  `pairwiseSqDispersion`, `pairwiseSqDispersion_sub_moneyStep`,
  `pairwiseSqDispersion_moneyTrajectory_sub_succ`, `antitone_pairwiseSqDispersion_of_mem_Icc`,
  `monotone_pairwiseSqDispersion_of_le_zero_or_one_le`,
  `monotone_pairwiseSqDispersion_of_half_le_abs_sub_half`.

## Formalization Notes

* In `\label{key}` (`arXiv:2307.02512v1`, Section 3), the one-step dispersion identity holds
  unconditionally, whereas monotonicity of `Z(t)` with respect to `t` requires `μ(t)` not to
  alternate across `(0, 1)` and `(-∞, 0) ∪ (1, ∞)`: `Z(t)` is nonincreasing when `μ(t) ∈ [0, 1]`
  for all `t` (`antitone_pairwiseSqDispersion_of_mem_Icc`) and nondecreasing when
  `μ(t) ≤ 0 ∨ 1 ≤ μ(t)` for all `t` (`monotone_pairwiseSqDispersion_of_le_zero_or_one_le`). In a
  three-agent `IsMoneyExchange` probability space with `μ(0) ∈ [1 / 4, 3 / 4]` and
  `μ(1) ∈ [3 / 2, 5 / 2]`, `Z(t)` is neither nonincreasing nor nondecreasing on an event of
  positive probability (`measure_not_monotone_and_not_antitone_threeAgent_ne_zero`). Both
  downstream applications in the source assume uniform regimes on `μ(t)`
  (`sup_t |μ(t) - 1/2| < 1/2` or `inf_t |μ(t) - 1/2| ≥ 1/2`), under which the repaired
  monotonicity statements apply directly.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Sym2 unitInterval

namespace Papers.arxiv_2307_02512

/-! ### Original Deffuant Pairwise Opinion Update -/

section Deffuant

/-- One pairwise bounded-confidence opinion update step in the original Deffuant dynamics:
when distinct agents `i` and `j` satisfy `|x i - x j| ≤ ε`, both move toward each other with
convergence rate `μ`, while all other coordinates remain unchanged. -/
noncomputable def deffuantStep {n : ℕ} (ε μ : ℝ) (i j : Fin n) (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  if i ≠ j ∧ |x i - x j| ≤ ε then
    if k = i then x i + μ * (x j - x i)
    else if k = j then x j + μ * (x i - x j)
    else x k
  else x k

/-- Explicit formula for `deffuantStep`. -/
theorem deffuantStep_def {n : ℕ} (ε μ : ℝ) (i j : Fin n) (x : Fin n → ℝ) (k : Fin n) :
    deffuantStep ε μ i j x k =
      if i ≠ j ∧ |x i - x j| ≤ ε then
        if k = i then x i + μ * (x j - x i)
        else if k = j then x j + μ * (x i - x j)
        else x k
      else x k := by
  rfl

@[simp, grind =]
theorem deffuantStep_left {n : ℕ} (ε μ : ℝ) (i j : Fin n) (x : Fin n → ℝ)
    (hε : |x i - x j| ≤ ε) :
    deffuantStep ε μ i j x i = x i + μ * (x j - x i) := by
  by_cases hij : i = j
  · subst hij; simp [deffuantStep]
  · simp [deffuantStep, hij, hε]

@[simp, grind =]
theorem deffuantStep_right {n : ℕ} (ε μ : ℝ) (i j : Fin n) (x : Fin n → ℝ)
    (hε : |x i - x j| ≤ ε) :
    deffuantStep ε μ i j x j = x j + μ * (x i - x j) := by
  by_cases hij : i = j
  · subst hij; simp [deffuantStep]
  · have hji : j ≠ i := Ne.symm hij
    simp [deffuantStep, hij, hji, hε]

@[simp, grind =]
theorem deffuantStep_of_ne {n : ℕ} (ε μ : ℝ) {i j k : Fin n} (x : Fin n → ℝ)
    (hki : k ≠ i) (hkj : k ≠ j) :
    deffuantStep ε μ i j x k = x k := by
  simp [deffuantStep, hki, hkj]

@[simp, grind =]
theorem deffuantStep_self {n : ℕ} (ε μ : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    deffuantStep ε μ i i x = x := by
  ext k; simp [deffuantStep]

@[simp, grind =]
theorem deffuantStep_of_gt {n : ℕ} {ε : ℝ} (μ : ℝ) {i j : Fin n} {x : Fin n → ℝ}
    (hε : ε < |x i - x j|) :
    deffuantStep ε μ i j x = x := by
  ext k; simp [deffuantStep, not_le.mpr hε]

/-- Symmetry of the pairwise Deffuant opinion update in the selected pair `(i, j)`. -/
theorem deffuantStep_comm {n : ℕ} (ε μ : ℝ) (i j : Fin n) (x : Fin n → ℝ) :
    deffuantStep ε μ i j x = deffuantStep ε μ j i x := by
  by_cases hε : |x i - x j| ≤ ε
  · have hε' : |x j - x i| ≤ ε := by rwa [abs_sub_comm]
    ext k
    by_cases hki : k = i
    · subst hki; rw [deffuantStep_left ε μ k j x hε, deffuantStep_right ε μ j k x hε']
    · by_cases hkj : k = j
      · subst hkj; rw [deffuantStep_right ε μ i k x hε, deffuantStep_left ε μ k i x hε']
      · rw [deffuantStep_of_ne ε μ x hki hkj, deffuantStep_of_ne ε μ x hkj hki]
  · have hgt : ε < |x i - x j| := lt_of_not_ge hε
    have hgt' : ε < |x j - x i| := by rwa [abs_sub_comm]
    rw [deffuantStep_of_gt μ hgt, deffuantStep_of_gt μ hgt']

/-- The pairwise Deffuant opinion update preserves the sum of all agents' opinions. -/
@[simp, grind =]
theorem sum_deffuantStep {n : ℕ} (ε μ : ℝ) (i j : Fin n) (x : Fin n → ℝ) :
    ∑ k : Fin n, deffuantStep ε μ i j x k = ∑ k : Fin n, x k := by
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hε : |x i - x j| ≤ ε
    · have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
      have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj,
        ← Finset.add_sum_erase (Finset.univ : Finset (Fin n)) x hi,
        ← Finset.add_sum_erase _ x hj,
        deffuantStep_left ε μ i j x hε, deffuantStep_right ε μ i j x hε]
      have hrest :
          ∑ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j, deffuantStep ε μ i j x k =
            ∑ k ∈ ((Finset.univ : Finset (Fin n)).erase i).erase j, x k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rcases Finset.mem_erase.mp hk with ⟨hkj, hk'⟩
        exact deffuantStep_of_ne ε μ x (Finset.mem_erase.mp hk').1 hkj
      rw [hrest]; ring
    · rw [deffuantStep_of_gt μ (lt_of_not_ge hε)]

/-- If `μ ∈ [0, 1]` and all opinions lie in `[0, 1]`, the updated opinions remain in `[0, 1]`. -/
theorem deffuantStep_mem_Icc {n : ℕ} {ε μ : ℝ} {i j : Fin n} {x : Fin n → ℝ}
    (hμ : μ ∈ Set.Icc 0 1) (hx : ∀ k, x k ∈ Set.Icc 0 1) (k : Fin n) :
    deffuantStep ε μ i j x k ∈ Set.Icc 0 1 := by
  rcases hμ with ⟨hμ0, hμ1⟩
  rcases hx i with ⟨hxi0, hxi1⟩
  rcases hx j with ⟨hxj0, hxj1⟩
  unfold deffuantStep
  split_ifs
  · exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨by nlinarith, by nlinarith⟩
  · exact hx k
  · exact hx k

/-- In particular, for the standard Deffuant regime `μ ∈ (0, 1 / 2]`, `[0, 1]` is invariant. -/
theorem deffuantStep_mem_Icc_of_mem_Ioc {n : ℕ} {ε μ : ℝ} {i j : Fin n} {x : Fin n → ℝ}
    (hμ : μ ∈ Set.Ioc 0 (1 / 2)) (hx : ∀ k, x k ∈ Set.Icc 0 1) (k : Fin n) :
    deffuantStep ε μ i j x k ∈ Set.Icc 0 1 :=
  deffuantStep_mem_Icc ⟨hμ.1.le, by linarith [hμ.2]⟩ hx k

/-- When `x i ≤ x j` and `μ ≤ 1 / 2`, the pairwise Deffuant update preserves the relative order
of agents `i` and `j`. -/
theorem deffuantStep_le_of_le_half {n : ℕ} (ε : ℝ) {μ : ℝ} {i j : Fin n} {x : Fin n → ℝ}
    (hx : x i ≤ x j) (hμ : μ ≤ 1 / 2) :
    deffuantStep ε μ i j x i ≤ deffuantStep ε μ i j x j := by
  by_cases hε : |x i - x j| ≤ ε
  · rw [deffuantStep_left ε μ i j x hε, deffuantStep_right ε μ i j x hε]; nlinarith
  · rw [deffuantStep_of_gt μ (lt_of_not_ge hε)]; exact hx

end Deffuant

/-! ### Social Graph for Update and `δ`-Triviality -/

section UpdateGraph

/-- The social graph for update obtained by restricting the edge set of a social graph `H` to a
candidate finset `U` of unordered vertex pairs. -/
def updateGraph {n : ℕ} (H : SimpleGraph (Fin n)) (U : Finset (Sym2 (Fin n))) :
    SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet ((U : Set (Sym2 (Fin n))) ∩ H.edgeSet)

/-- Explicit formula for `updateGraph`. -/
theorem updateGraph_def {n : ℕ} (H : SimpleGraph (Fin n)) (U : Finset (Sym2 (Fin n))) :
    updateGraph H U = SimpleGraph.fromEdgeSet ((U : Set (Sym2 (Fin n))) ∩ H.edgeSet) := by
  rfl

@[simp, grind =]
theorem updateGraph_adj {n : ℕ} {H : SimpleGraph (Fin n)} {U : Finset (Sym2 (Fin n))}
    {i j : Fin n} :
    (updateGraph H U).Adj i j ↔ s(i, j) ∈ U ∧ H.Adj i j := by
  simp only [updateGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_inter_iff, Finset.mem_coe,
    SimpleGraph.mem_edgeSet]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.2.ne⟩⟩

@[simp, grind =]
theorem edgeSet_updateGraph {n : ℕ} (H : SimpleGraph (Fin n)) (U : Finset (Sym2 (Fin n))) :
    (updateGraph H U).edgeSet = (U : Set (Sym2 (Fin n))) ∩ H.edgeSet := by
  ext e; induction e using Sym2.ind with | _ i j => simp

/-- The social graph for update is always a spanning subgraph of the social graph `H`. -/
theorem updateGraph_le {n : ℕ} (H : SimpleGraph (Fin n)) (U : Finset (Sym2 (Fin n))) :
    updateGraph H U ≤ H := fun _ _ hij ↦ (updateGraph_adj.mp hij).2

@[simp, grind =]
theorem updateGraph_empty {n : ℕ} (H : SimpleGraph (Fin n)) :
    updateGraph H ∅ = ⊥ := by
  ext i j; simp

/-- If `p` and `q` are not adjacent in `H`, updating along `{s(p, q)}` yields the empty graph. -/
theorem updateGraph_singleton_of_not_adj {n : ℕ} {H : SimpleGraph (Fin n)} {p q : Fin n}
    (hpq : ¬ H.Adj p q) :
    updateGraph H {s(p, q)} = ⊥ := by
  ext i j
  simp only [updateGraph_adj, Finset.mem_singleton, Sym2.eq_iff, SimpleGraph.bot_adj, iff_false,
    not_and]
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hadj
  · exact hpq hadj
  · exact hpq hadj.symm

/-- A vertex set equipped with real values `m` is `δ`-trivial if all pairs of vertices have values
within `δ` of one another. -/
def IsDeltaTrivial {W : Type*} (m : W → ℝ) (δ : ℝ) : Prop :=
  ∀ u v : W, |m u - m v| ≤ δ

/-- Explicit formula for `IsDeltaTrivial`. -/
theorem isDeltaTrivial_def {W : Type*} (m : W → ℝ) (δ : ℝ) :
    IsDeltaTrivial m δ = ∀ u v : W, |m u - m v| ≤ δ := by
  rfl

@[simp, grind =]
theorem isDeltaTrivial_iff {W : Type*} {m : W → ℝ} {δ : ℝ} :
    IsDeltaTrivial m δ ↔ ∀ u v : W, |m u - m v| ≤ δ := by
  rfl

/-- Every connected component of a graph `H` is `δ`-trivial with respect to `m`. -/
def AllComponentsDeltaTrivial {V : Type*} (H : SimpleGraph V) (m : V → ℝ) (δ : ℝ) : Prop :=
  ∀ C : H.ConnectedComponent, IsDeltaTrivial (fun u : C.supp ↦ m u) δ

/-- Explicit formula for `AllComponentsDeltaTrivial`. -/
theorem allComponentsDeltaTrivial_def {V : Type*} (H : SimpleGraph V) (m : V → ℝ) (δ : ℝ) :
    AllComponentsDeltaTrivial H m δ =
      ∀ C : H.ConnectedComponent, IsDeltaTrivial (fun u : C.supp ↦ m u) δ := by
  rfl

@[simp, grind =]
theorem allComponentsDeltaTrivial_iff {V : Type*} {H : SimpleGraph V} {m : V → ℝ} {δ : ℝ} :
    AllComponentsDeltaTrivial H m δ ↔ ∀ u v : V, H.Reachable u v → |m u - m v| ≤ δ := by
  constructor
  · intro h u v huv
    exact h (H.connectedComponentMk u) ⟨u, rfl⟩ ⟨v, SimpleGraph.ConnectedComponent.eq.mpr huv.symm⟩
  · intro h C u v
    exact h u.1 v.1 (C.reachable_of_mem_supp u.2 v.2)

/-- Adjacent vertices in a graph whose connected components are all `δ`-trivial differ in value by
at most `δ`. -/
theorem AllComponentsDeltaTrivial.abs_sub_le_of_adj {V : Type*} {H : SimpleGraph V} {m : V → ℝ}
    {δ : ℝ} (h : AllComponentsDeltaTrivial H m δ) {u v : V} (hadj : H.Adj u v) :
    |m u - m v| ≤ δ :=
  allComponentsDeltaTrivial_iff.mp h u v hadj.reachable

/-- Every component of the empty graph is `δ`-trivial whenever `0 ≤ δ`. -/
theorem allComponentsDeltaTrivial_bot {V : Type*} (m : V → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    AllComponentsDeltaTrivial (⊥ : SimpleGraph V) m δ := by
  rw [allComponentsDeltaTrivial_iff]
  intro u v huv
  rw [SimpleGraph.reachable_bot] at huv
  subst huv; simpa using hδ

/-- On a connected graph, componentwise `δ`-triviality coincides with global `δ`-triviality. -/
theorem allComponentsDeltaTrivial_iff_isDeltaTrivial_of_connected {V : Type*} {H : SimpleGraph V}
    {m : V → ℝ} {δ : ℝ} (hH : H.Connected) :
    AllComponentsDeltaTrivial H m δ ↔ IsDeltaTrivial m δ := by
  rw [allComponentsDeltaTrivial_iff, isDeltaTrivial_iff]
  exact ⟨fun h u v ↦ h u v (hH u v), fun h u v _ ↦ h u v⟩

/-- For `0 ≤ δ` and a singleton candidate `{s(p, q)}`, all components of `updateGraph H {s(p, q)}`
are `δ`-trivial if and only if `H.Adj p q` implies `|m p - m q| ≤ δ`. -/
theorem allComponentsDeltaTrivial_updateGraph_singleton_iff {n : ℕ} {H : SimpleGraph (Fin n)}
    {p q : Fin n} {m : Fin n → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) :
    AllComponentsDeltaTrivial (updateGraph H {s(p, q)}) m δ ↔ (H.Adj p q → |m p - m q| ≤ δ) := by
  constructor
  · intro h hadj
    exact h.abs_sub_le_of_adj (updateGraph_adj.mpr ⟨Finset.mem_singleton_self _, hadj⟩)
  · intro h
    rw [allComponentsDeltaTrivial_iff]
    intro u v huv
    rw [SimpleGraph.reachable_iff_reflTransGen] at huv
    have hcases : u = v ∨ H.Adj p q ∧ (u = p ∧ v = q ∨ u = q ∧ v = p) := by
      induction huv using Relation.ReflTransGen.head_induction_on with
      | refl => exact Or.inl rfl
      | @head x y hxy _ ih =>
        rcases updateGraph_adj.mp hxy with ⟨hmem, hadj_xy⟩
        rw [Finset.mem_singleton, Sym2.eq_iff] at hmem
        rcases hmem with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hadj : H.Adj p q := hx ▸ hy ▸ hadj_xy
          rcases ih with hv | ⟨_, ⟨hy', hv⟩ | ⟨hy', hv⟩⟩
          · exact Or.inr ⟨hadj, Or.inl ⟨hx, hv.symm.trans hy⟩⟩
          · exact False.elim (hadj.ne (hy.symm.trans hy').symm)
          · exact Or.inl (hx.trans hv.symm)
        · have hadj : H.Adj p q := (hx ▸ hy ▸ hadj_xy).symm
          rcases ih with hv | ⟨_, ⟨hy', hv⟩ | ⟨hy', hv⟩⟩
          · exact Or.inr ⟨hadj, Or.inr ⟨hx, hv.symm.trans hy⟩⟩
          · exact Or.inl (hx.trans hv.symm)
          · exact False.elim (hadj.ne (hy.symm.trans hy'))
    rcases hcases with rfl | ⟨hadj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simpa using hδ
    · exact h hadj
    · rw [abs_sub_comm]; exact h hadj

end UpdateGraph

/-! ### Deterministic Money Exchange Step, Regimes, and Trajectory -/

section MoneyStep

/-- Deterministic one-step money update on `Fin n` along candidate finset `U` and social graph `H`
at transaction parameter `μ`. When `U = {s(p, q)}` with `H.Adj p q`, agent `p` updates to
`m p + μ * (m q - m p)` and agent `q` updates to `m q + μ * (m p - m q)`. -/
noncomputable def moneyStep {n : ℕ} (H : SimpleGraph (Fin n)) (U : Finset (Sym2 (Fin n)))
    (μ : ℝ) (m : Fin n → ℝ) (i : Fin n) : ℝ := by
  classical
  exact m i + ∑ j : Fin n, if s(i, j) ∈ U ∧ H.Adj i j then μ * (m j - m i) else 0

/-- Explicit formula for `moneyStep`. -/
theorem moneyStep_def {n : ℕ} (H : SimpleGraph (Fin n)) (U : Finset (Sym2 (Fin n)))
    (μ : ℝ) (m : Fin n → ℝ) (i : Fin n) :
    moneyStep H U μ m i = by
      classical
      exact m i + ∑ j : Fin n, if s(i, j) ∈ U ∧ H.Adj i j then μ * (m j - m i) else 0 := by
  rfl

@[simp, grind =]
theorem moneyStep_empty {n : ℕ} (H : SimpleGraph (Fin n)) (μ : ℝ) (m : Fin n → ℝ) :
    moneyStep H ∅ μ m = m := by
  ext i; classical simp [moneyStep]

@[simp, grind =]
theorem moneyStep_zero {n : ℕ} (H : SimpleGraph (Fin n)) (U : Finset (Sym2 (Fin n)))
    (m : Fin n → ℝ) :
    moneyStep H U 0 m = m := by
  ext i; classical simp [moneyStep]

@[simp, grind =]
theorem moneyStep_singleton_left {n : ℕ} {H : SimpleGraph (Fin n)} {p q : Fin n}
    (hadj : H.Adj p q) (μ : ℝ) (m : Fin n → ℝ) :
    moneyStep H {s(p, q)} μ m p = m p + μ * (m q - m p) := by
  classical
  rw [moneyStep_def]
  have hsum :
      (∑ j : Fin n,
          if s(p, j) ∈ ({s(p, q)} : Finset (Sym2 (Fin n))) ∧ H.Adj p j then μ * (m j - m p)
          else 0) =
        ∑ j : Fin n, if j = q then μ * (m j - m p) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ if_congr ?_ rfl rfl
    rw [Finset.mem_singleton, Sym2.eq_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨_, hjq⟩ | ⟨hpq, _⟩, _⟩
      · exact hjq
      · exact False.elim (hadj.ne hpq)
    · rintro rfl
      exact ⟨Or.inl ⟨rfl, rfl⟩, hadj⟩
  rw [hsum]; simp

@[simp, grind =]
theorem moneyStep_singleton_right {n : ℕ} {H : SimpleGraph (Fin n)} {p q : Fin n}
    (hadj : H.Adj p q) (μ : ℝ) (m : Fin n → ℝ) :
    moneyStep H {s(p, q)} μ m q = m q + μ * (m p - m q) := by
  rw [Sym2.eq_swap]
  exact moneyStep_singleton_left hadj.symm μ m

@[simp, grind =]
theorem moneyStep_singleton_of_ne {n : ℕ} (H : SimpleGraph (Fin n)) {p q i : Fin n}
    (μ : ℝ) (m : Fin n → ℝ) (hip : i ≠ p) (hiq : i ≠ q) :
    moneyStep H {s(p, q)} μ m i = m i := by
  classical
  rw [moneyStep_def]
  suffices (∑ j : Fin n,
      if s(i, j) ∈ ({s(p, q)} : Finset (Sym2 (Fin n))) ∧ H.Adj i j then μ * (m j - m i)
      else 0) = 0 by rw [this, add_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr ?_
  rw [Finset.mem_singleton, Sym2.eq_iff]
  rintro ⟨⟨rfl, _⟩ | ⟨rfl, _⟩, _⟩
  · exact False.elim (hip rfl)
  · exact False.elim (hiq rfl)

@[simp, grind =]
theorem moneyStep_singleton_of_not_adj {n : ℕ} {H : SimpleGraph (Fin n)} {p q : Fin n}
    (hpq : ¬ H.Adj p q) (μ : ℝ) (m : Fin n → ℝ) :
    moneyStep H {s(p, q)} μ m = m := by
  ext i
  classical
  rw [moneyStep_def]
  suffices (∑ j : Fin n,
      if s(i, j) ∈ ({s(p, q)} : Finset (Sym2 (Fin n))) ∧ H.Adj i j then μ * (m j - m i)
      else 0) = 0 by rw [this, add_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr ?_
  rw [Finset.mem_singleton, Sym2.eq_iff]
  rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hadj⟩
  · exact False.elim (hpq hadj)
  · exact False.elim (hpq hadj.symm)

/-- If no candidate pair in `U` is an edge of `H`, the money vector is unchanged. -/
theorem moneyStep_eq_self_of_disjoint {n : ℕ} {H : SimpleGraph (Fin n)}
    {U : Finset (Sym2 (Fin n))} (h : (U : Set (Sym2 (Fin n))) ∩ H.edgeSet = ∅)
    (μ : ℝ) (m : Fin n → ℝ) :
    moneyStep H U μ m = m := by
  ext i
  classical
  rw [moneyStep_def]
  suffices (∑ j : Fin n, if s(i, j) ∈ U ∧ H.Adj i j then μ * (m j - m i) else 0) = 0 by
    rw [this, add_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr ?_
  rintro ⟨hU, hadj⟩
  have hmem : s(i, j) ∈ (U : Set (Sym2 (Fin n))) ∩ H.edgeSet := ⟨hU, H.mem_edgeSet.mpr hadj⟩
  rw [h] at hmem
  exact False.elim hmem

/-- Conservation of total money across a single `moneyStep`. -/
@[simp, grind =]
theorem sum_moneyStep {n : ℕ} (H : SimpleGraph (Fin n)) (U : Finset (Sym2 (Fin n)))
    (μ : ℝ) (m : Fin n → ℝ) :
    ∑ i : Fin n, moneyStep H U μ m i = ∑ i : Fin n, m i := by
  classical
  simp_rw [moneyStep_def, Finset.sum_add_distrib]
  let f : Fin n → Fin n → ℝ := fun i j ↦
    if s(i, j) ∈ U ∧ H.Adj i j then μ * (m j - m i) else 0
  have hskew : ∀ i j : Fin n, f j i = -f i j := by
    intro i j; dsimp [f]
    rw [Sym2.eq_swap (a := j) (b := i), H.adj_comm]
    split_ifs <;> ring
  have hsum_zero : (∑ i : Fin n, ∑ j : Fin n, f i j) = 0 := by
    have hswap : (∑ i : Fin n, ∑ j : Fin n, f i j) = -(∑ i : Fin n, ∑ j : Fin n, f i j) := by
      calc
        (∑ i : Fin n, ∑ j : Fin n, f i j)
          = ∑ i : Fin n, ∑ j : Fin n, f j i := Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, -f i j :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hskew i j
        _ = -(∑ i : Fin n, ∑ j : Fin n, f i j) := by simp [Finset.sum_neg_distrib]
    linarith
  change (∑ i : Fin n, m i) + (∑ i : Fin n, ∑ j : Fin n, f i j) = ∑ i : Fin n, m i
  rw [hsum_zero, add_zero]

/-- Updated wealth difference between two adjacent transacting agents `i` and `j`. -/
theorem moneyStep_singleton_sub {n : ℕ} {H : SimpleGraph (Fin n)} {i j : Fin n}
    (hadj : H.Adj i j) (μ : ℝ) (m : Fin n → ℝ) :
    moneyStep H {s(i, j)} μ m i - moneyStep H {s(i, j)} μ m j =
      (1 - 2 * μ) * (m i - m j) := by
  rw [moneyStep_singleton_left hadj, moneyStep_singleton_right hadj]; ring

/-- When `m i ≤ m j` and `μ ≤ 1 / 2`, the richer agent `j` remains at least as rich as `i` after a
pairwise update along `{s(i, j)}`. -/
theorem moneyStep_le_of_le_half {n : ℕ} (H : SimpleGraph (Fin n)) {i j : Fin n} {μ : ℝ}
    {m : Fin n → ℝ} (hm : m i ≤ m j) (hμ : μ ≤ 1 / 2) :
    moneyStep H {s(i, j)} μ m i ≤ moneyStep H {s(i, j)} μ m j := by
  by_cases hadj : H.Adj i j
  · have hsub := moneyStep_singleton_sub hadj μ m; nlinarith
  · rw [moneyStep_singleton_of_not_adj hadj]; exact hm

/-- When `H.Adj i j`, `m i ≤ m j`, and `1 / 2 ≤ μ`, the relative wealth order of `i` and `j`
reverses weakly after their transaction. -/
theorem moneyStep_ge_of_gt_half {n : ℕ} {H : SimpleGraph (Fin n)} {i j : Fin n} {μ : ℝ}
    {m : Fin n → ℝ} (hadj : H.Adj i j) (hm : m i ≤ m j) (hμ : 1 / 2 ≤ μ) :
    moneyStep H {s(i, j)} μ m j ≤ moneyStep H {s(i, j)} μ m i := by
  have hsub := moneyStep_singleton_sub hadj μ m
  have hnonneg : 0 ≤ (1 - 2 * μ) * (m i - m j) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr hm)
  linarith

/-- Strict wealth-order reversal for adjacent agents when `m i < m j` and `1 / 2 < μ`. -/
theorem moneyStep_lt_of_gt_half {n : ℕ} {H : SimpleGraph (Fin n)} {i j : Fin n} {μ : ℝ}
    {m : Fin n → ℝ} (hadj : H.Adj i j) (hm : m i < m j) (hμ : 1 / 2 < μ) :
    moneyStep H {s(i, j)} μ m j < moneyStep H {s(i, j)} μ m i := by
  have hsub := moneyStep_singleton_sub hadj μ m
  have hpos : 0 < (1 - 2 * μ) * (m i - m j) :=
    mul_pos_of_neg_of_neg (by linarith) (sub_neg.mpr hm)
  linarith

/-- For `μ ∈ (0, 1)` and adjacent agents with `m i ≤ m j`, the richer agent `j` ends the
transaction with at least the poorer agent's pre-transaction wealth `m i` and at most `m j`. -/
theorem poorer_le_richer_moneyStep_of_mem_Ioo {n : ℕ} {H : SimpleGraph (Fin n)} {i j : Fin n}
    {μ : ℝ} {m : Fin n → ℝ} (hadj : H.Adj i j) (hm : m i ≤ m j) (hμ : μ ∈ Set.Ioo 0 1) :
    m i ≤ moneyStep H {s(i, j)} μ m j ∧ moneyStep H {s(i, j)} μ m j ≤ m j := by
  rw [moneyStep_singleton_right hadj]
  rcases hμ with ⟨hμ0, hμ1⟩
  have hdiff : 0 ≤ m j - m i := sub_nonneg.mpr hm
  exact ⟨by linarith [mul_nonneg (by linarith : 0 ≤ 1 - μ) hdiff],
    by linarith [mul_nonneg hμ0.le hdiff]⟩

/-- For `1 < μ` and adjacent agents with `m i ≤ m j`, the richer agent `j` ends the transaction
with at most the poorer agent's pre-transaction wealth `m i`. -/
theorem richer_moneyStep_le_poorer_of_one_lt {n : ℕ} {H : SimpleGraph (Fin n)} {i j : Fin n}
    {μ : ℝ} {m : Fin n → ℝ} (hadj : H.Adj i j) (hm : m i ≤ m j) (hμ : 1 < μ) :
    moneyStep H {s(i, j)} μ m j ≤ m i := by
  rw [moneyStep_singleton_right hadj]
  linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - μ ≤ 0) (sub_nonneg.mpr hm)]

/-- For `μ < 0` and adjacent agents with `m i ≤ m j`, the richer agent `j` ends the transaction
with at least its own pre-transaction wealth `m j`. -/
theorem richer_le_richer_moneyStep_of_neg {n : ℕ} {H : SimpleGraph (Fin n)} {i j : Fin n}
    {μ : ℝ} {m : Fin n → ℝ} (hadj : H.Adj i j) (hm : m i ≤ m j) (hμ : μ < 0) :
    m j ≤ moneyStep H {s(i, j)} μ m j := by
  rw [moneyStep_singleton_right hadj]
  linarith [mul_nonneg_of_nonpos_of_nonpos hμ.le (sub_nonpos.mpr hm)]

/-- Sample-path trajectory `m(t)(i)(ω)` of the money exchange process over sample space `Ω`,
initialized at `m₀` and evolving at time `t` along social graph `G t`, candidate finset `U t ω`,
and transaction parameter `μ t ω`. -/
noncomputable def moneyTrajectory {n : ℕ} {Ω : Type*} (G : ℕ → SimpleGraph (Fin n))
    (U : ℕ → Ω → Finset (Sym2 (Fin n))) (μ : ℕ → Ω → ℝ) (m₀ : Fin n → Ω → ℝ) :
    ℕ → Fin n → Ω → ℝ
  | 0 => m₀
  | t + 1 => fun i ω ↦
      moneyStep (G t) (U t ω) (μ t ω) (fun j ↦ moneyTrajectory G U μ m₀ t j ω) i

/-- Explicit recursion formula for `moneyTrajectory`. -/
theorem moneyTrajectory_def {n : ℕ} {Ω : Type*} (G : ℕ → SimpleGraph (Fin n))
    (U : ℕ → Ω → Finset (Sym2 (Fin n))) (μ : ℕ → Ω → ℝ) (m₀ : Fin n → Ω → ℝ) (t : ℕ) :
    moneyTrajectory G U μ m₀ t =
      @Nat.rec (fun _ ↦ Fin n → Ω → ℝ) m₀
        (fun s prev i ω ↦ moneyStep (G s) (U s ω) (μ s ω) (fun j ↦ prev j ω) i) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (fun i ω ↦ moneyStep (G t) (U t ω) (μ t ω) (fun j ↦ moneyTrajectory G U μ m₀ t j ω) i) =
      fun i ω ↦ moneyStep (G t) (U t ω) (μ t ω)
        (fun j ↦ (@Nat.rec (fun _ ↦ Fin n → Ω → ℝ) m₀
          (fun s prev i ω ↦ moneyStep (G s) (U s ω) (μ s ω) (fun j ↦ prev j ω) i) t) j ω) i
    rw [← ih]

@[simp, grind =]
theorem moneyTrajectory_zero {n : ℕ} {Ω : Type*} (G : ℕ → SimpleGraph (Fin n))
    (U : ℕ → Ω → Finset (Sym2 (Fin n))) (μ : ℕ → Ω → ℝ) (m₀ : Fin n → Ω → ℝ) :
    moneyTrajectory G U μ m₀ 0 = m₀ := by
  rfl

@[simp, grind =]
theorem moneyTrajectory_succ {n : ℕ} {Ω : Type*} (G : ℕ → SimpleGraph (Fin n))
    (U : ℕ → Ω → Finset (Sym2 (Fin n))) (μ : ℕ → Ω → ℝ) (m₀ : Fin n → Ω → ℝ)
    (t : ℕ) (i : Fin n) (ω : Ω) :
    moneyTrajectory G U μ m₀ (t + 1) i ω =
      moneyStep (G t) (U t ω) (μ t ω) (fun j ↦ moneyTrajectory G U μ m₀ t j ω) i := by
  rfl

/-- Total money across all agents is conserved at every time step along every sample path. -/
theorem sum_moneyTrajectory {n : ℕ} {Ω : Type*} (G : ℕ → SimpleGraph (Fin n))
    (U : ℕ → Ω → Finset (Sym2 (Fin n))) (μ : ℕ → Ω → ℝ) (m₀ : Fin n → Ω → ℝ)
    (t : ℕ) (ω : Ω) :
    ∑ i : Fin n, moneyTrajectory G U μ m₀ t i ω = ∑ i : Fin n, m₀ i ω := by
  induction t with
  | zero => rfl
  | succ t ih => simp_rw [moneyTrajectory_succ, sum_moneyStep, ih]

/-- Pointwise measurability of one `moneyStep` given measurable `U`, `μ`, and `m`. -/
theorem measurable_moneyStep {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (H : SimpleGraph (Fin n)) {U : Ω → Finset (Sym2 (Fin n))} {μ : Ω → ℝ}
    {m : Fin n → Ω → ℝ} (hU : Measurable U) (hμ : Measurable μ)
    (hm : ∀ j : Fin n, Measurable (m j)) (i : Fin n) :
    Measurable (fun ω ↦ moneyStep H (U ω) (μ ω) (fun j ↦ m j ω) i) := by
  classical
  simp_rw [moneyStep_def]
  refine (hm i).add (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  by_cases hadj : H.Adj i j
  · simp_rw [and_iff_left hadj]
    exact Measurable.ite (hU (measurableSet_mem_finset s(i, j)))
      (hμ.mul ((hm j).sub (hm i))) measurable_const
  · have hfalse : ∀ ω, (if s(i, j) ∈ U ω ∧ H.Adj i j then μ ω * (m j ω - m i ω) else 0) = 0 :=
      fun _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hadj h.2)
    simp_rw [hfalse]
    exact measurable_const

/-- Every coordinate `moneyTrajectory G U μ m₀ t i` is measurable whenever `U`, `μ`, and `m₀` are
measurable. -/
theorem measurable_moneyTrajectory {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (G : ℕ → SimpleGraph (Fin n)) {U : ℕ → Ω → Finset (Sym2 (Fin n))} {μ : ℕ → Ω → ℝ}
    {m₀ : Fin n → Ω → ℝ} (hU : ∀ t, Measurable (U t)) (hμ : ∀ t, Measurable (μ t))
    (hm₀ : ∀ i, Measurable (m₀ i)) (t : ℕ) (i : Fin n) :
    Measurable (moneyTrajectory G U μ m₀ t i) := by
  induction t generalizing i with
  | zero => exact hm₀ i
  | succ t ih => exact measurable_moneyStep (G t) (hU t) (hμ t) ih i

/-- Deterministic upper bound on an agent's wealth from lower credibility bounds `-d k ≤ m k` and
the total wealth `∑ k, m k`. -/
theorem le_sum_add_sum_erase_of_neg_le {n : ℕ} {m d : Fin n → ℝ}
    (hm : ∀ k : Fin n, -d k ≤ m k) (i : Fin n) :
    m i ≤ (∑ k : Fin n, m k) + ∑ k ∈ (Finset.univ : Finset (Fin n)).erase i, d k := by
  have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
  rw [← Finset.add_sum_erase _ m hi]
  have hnonneg : 0 ≤ ∑ k ∈ (Finset.univ : Finset (Fin n)).erase i, (m k + d k) :=
    Finset.sum_nonneg fun k _ ↦ by linarith [hm k]
  rw [Finset.sum_add_distrib] at hnonneg
  linarith

/-- Uniform absolute-value bound on each agent's wealth from credibility bounds `-d k ≤ m k` with
`0 < d k`. -/
theorem abs_le_abs_sum_add_sum_of_neg_le {n : ℕ} {m d : Fin n → ℝ}
    (hm : ∀ k : Fin n, -d k ≤ m k) (hd : ∀ k : Fin n, 0 < d k) (i : Fin n) :
    |m i| ≤ |∑ k : Fin n, m k| + ∑ k : Fin n, d k := by
  have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
  have hd_le : d i ≤ ∑ k : Fin n, d k := Finset.single_le_sum (fun k _ ↦ (hd k).le) hi
  have herase_le : ∑ k ∈ (Finset.univ : Finset (Fin n)).erase i, d k ≤ ∑ k : Fin n, d k := by
    rw [← Finset.add_sum_erase _ d hi]; linarith [hd i]
  exact abs_le.mpr ⟨by linarith [hm i, abs_nonneg (∑ k : Fin n, m k)],
    by linarith [le_sum_add_sum_erase_of_neg_le hm i, le_abs_self (∑ k : Fin n, m k)]⟩

/-- Uniform trajectory bound deduced from credibility limits and total-money conservation. -/
theorem abs_moneyTrajectory_le_of_neg_le {n : ℕ} {Ω : Type*}
    (G : ℕ → SimpleGraph (Fin n)) (U : ℕ → Ω → Finset (Sym2 (Fin n)))
    (μ : ℕ → Ω → ℝ) (m₀ : Fin n → Ω → ℝ) {d : Fin n → ℝ} {t : ℕ} {ω : Ω}
    (hm : ∀ k : Fin n, -d k ≤ moneyTrajectory G U μ m₀ t k ω)
    (hd : ∀ k : Fin n, 0 < d k) (i : Fin n) :
    |moneyTrajectory G U μ m₀ t i ω| ≤ |∑ k : Fin n, m₀ k ω| + ∑ k : Fin n, d k := by
  have h := abs_le_abs_sum_add_sum_of_neg_le hm hd i
  rwa [sum_moneyTrajectory] at h

end MoneyStep

/-! ### Pairwise Squared Dispersion and Step Identity -/

section Dispersion

/-- Pairwise squared wealth dispersion `Z(m) = ∑ i, ∑ j, (m i - m j) ^ 2`. -/
def pairwiseSqDispersion {n : ℕ} (m : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (m i - m j) ^ 2

/-- Explicit formula for `pairwiseSqDispersion`. -/
theorem pairwiseSqDispersion_def {n : ℕ} (m : Fin n → ℝ) :
    pairwiseSqDispersion m = ∑ i : Fin n, ∑ j : Fin n, (m i - m j) ^ 2 := by
  rfl

/-- Pairwise squared dispersion is always nonnegative. -/
theorem pairwiseSqDispersion_nonneg {n : ℕ} (m : Fin n → ℝ) :
    0 ≤ pairwiseSqDispersion m :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Pairwise squared dispersion vanishes if and only if all agents have equal wealth. -/
@[simp, grind =]
theorem pairwiseSqDispersion_eq_zero_iff {n : ℕ} {m : Fin n → ℝ} :
    pairwiseSqDispersion m = 0 ↔ ∀ i j : Fin n, m i = m j := by
  rw [pairwiseSqDispersion_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- Expansion of `pairwiseSqDispersion` in terms of `∑ i, m i ^ 2` and `(∑ i, m i) ^ 2`. -/
theorem pairwiseSqDispersion_eq_two_mul_sum_sq_sub {n : ℕ} (m : Fin n → ℝ) :
    pairwiseSqDispersion m =
      2 * (n : ℝ) * (∑ i : Fin n, m i ^ 2) - 2 * (∑ i : Fin n, m i) ^ 2 := by
  rw [pairwiseSqDispersion_def]
  have hexp :
      (∑ i : Fin n, ∑ j : Fin n, (m i - m j) ^ 2) =
        (∑ i : Fin n, ∑ _j : Fin n, m i ^ 2) -
          2 * (∑ i : Fin n, ∑ j : Fin n, m i * m j) +
          (∑ _i : Fin n, ∑ j : Fin n, m j ^ 2) := by
    have h1 : ∀ i j : Fin n, (m i - m j) ^ 2 = (m i ^ 2 - 2 * (m i * m j)) + m j ^ 2 :=
      fun _ _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hleft : (∑ i : Fin n, ∑ _j : Fin n, m i ^ 2) = (n : ℝ) * ∑ i : Fin n, m i ^ 2 := by
    simp [Finset.mul_sum]
  have hright : (∑ _i : Fin n, ∑ j : Fin n, m j ^ 2) = (n : ℝ) * ∑ j : Fin n, m j ^ 2 := by
    simp
  have hmid : (∑ i : Fin n, ∑ j : Fin n, m i * m j) = (∑ i : Fin n, m i) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  rw [hexp, hleft, hright, hmid]; ring

/-- Polynomial form of the dispersion change across an active pairwise transaction `{s(p, q)}`
with `H.Adj p q`, valid for all `μ : ℝ` without division. -/
theorem pairwiseSqDispersion_sub_moneyStep_singleton_eq_mul {n : ℕ}
    {H : SimpleGraph (Fin n)} {p q : Fin n} (hadj : H.Adj p q) (μ : ℝ) (m : Fin n → ℝ) :
    pairwiseSqDispersion m - pairwiseSqDispersion (moneyStep H {s(p, q)} μ m) =
      4 * (n : ℝ) * μ * (1 - μ) * (m p - m q) ^ 2 := by
  let m' := moneyStep H {s(p, q)} μ m
  rw [pairwiseSqDispersion_eq_two_mul_sum_sq_sub m,
    pairwiseSqDispersion_eq_two_mul_sum_sq_sub m', sum_moneyStep]
  have hdiff :
      2 * (n : ℝ) * (∑ i : Fin n, m i ^ 2) - 2 * (∑ i : Fin n, m i) ^ 2 -
          (2 * (n : ℝ) * (∑ i : Fin n, m' i ^ 2) - 2 * (∑ i : Fin n, m i) ^ 2) =
        2 * (n : ℝ) * ∑ i : Fin n, (m i ^ 2 - m' i ^ 2) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hdiff]
  have hp : p ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ p
  have hq : q ∈ (Finset.univ : Finset (Fin n)).erase p :=
    Finset.mem_erase.mpr ⟨hadj.ne.symm, Finset.mem_univ q⟩
  rw [← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hq]
  have hrest :
      ∑ i ∈ ((Finset.univ : Finset (Fin n)).erase p).erase q, (m i ^ 2 - m' i ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rcases Finset.mem_erase.mp hi with ⟨hiq, hi'⟩
    rw [show m' i = m i from moneyStep_singleton_of_ne H μ m (Finset.mem_erase.mp hi').1 hiq,
      sub_self]
  rw [hrest, add_zero, show m' p = m p + μ * (m q - m p) from moneyStep_singleton_left hadj μ m,
    show m' q = m q + μ * (m p - m q) from moneyStep_singleton_right hadj μ m]
  ring

/-- Single-agent form of the dispersion change across an active pairwise transaction `{s(p, q)}`
when `H.Adj p q` and `μ ≠ 0`. -/
theorem pairwiseSqDispersion_sub_moneyStep_singleton {n : ℕ}
    {H : SimpleGraph (Fin n)} {p q : Fin n} (hadj : H.Adj p q) {μ : ℝ} (hμ : μ ≠ 0)
    (m : Fin n → ℝ) :
    pairwiseSqDispersion m - pairwiseSqDispersion (moneyStep H {s(p, q)} μ m) =
      4 * (n : ℝ) * (1 / μ - 1) * (m p - moneyStep H {s(p, q)} μ m p) ^ 2 := by
  rw [pairwiseSqDispersion_sub_moneyStep_singleton_eq_mul hadj μ m,
    moneyStep_singleton_left hadj μ m]
  have hcancel : (1 / μ - 1) * μ ^ 2 = μ * (1 - μ) := by field_simp [hμ]
  linear_combination -4 * (n : ℝ) * (m p - m q) ^ 2 * hcancel

/-- Exact one-step identity for the pairwise squared dispersion `pairwiseSqDispersion` along any
candidate finset `U` of cardinality at most `1` containing no diagonal elements. -/
theorem pairwiseSqDispersion_sub_moneyStep {n : ℕ} (H : SimpleGraph (Fin n))
    {U : Finset (Sym2 (Fin n))} (hcard : U.card ≤ 1)
    (hdiag : ∀ e ∈ U, ¬ e.IsDiag) (μ : ℝ) (m : Fin n → ℝ) :
    pairwiseSqDispersion m - pairwiseSqDispersion (moneyStep H U μ m) =
      2 * (n : ℝ) * (1 / μ - 1) * (if μ ≠ 0 then 1 else 0) *
        ∑ i : Fin n, (m i - moneyStep H U μ m i) ^ 2 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, moneyStep_empty]; simp
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
    induction e using Sym2.ind with
    | _ p q =>
      have hpq : p ≠ q := by
        have hnd := hdiag s(p, q) (Finset.mem_singleton_self _)
        rwa [Sym2.mk_isDiag_iff] at hnd
      by_cases hadj : H.Adj p q
      · by_cases hμ : μ = 0
        · subst hμ; simp
        · simp only [hμ, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
          rw [pairwiseSqDispersion_sub_moneyStep_singleton hadj hμ m]
          let m' := moneyStep H {s(p, q)} μ m
          have hp : p ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ p
          have hq : q ∈ (Finset.univ : Finset (Fin n)).erase p :=
            Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
          have hsum : (∑ i : Fin n, (m i - m' i) ^ 2) = 2 * (m p - m' p) ^ 2 := by
            rw [← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hq]
            have hrest :
                ∑ i ∈ ((Finset.univ : Finset (Fin n)).erase p).erase q, (m i - m' i) ^ 2 = 0 := by
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              rcases Finset.mem_erase.mp hi with ⟨hiq, hi'⟩
              rw [show m' i = m i from moneyStep_singleton_of_ne H μ m (Finset.mem_erase.mp hi').1
                hiq, sub_self, sq, mul_zero]
            rw [hrest, add_zero,
              show m' p = m p + μ * (m q - m p) from moneyStep_singleton_left hadj μ m,
              show m' q = m q + μ * (m p - m q) from moneyStep_singleton_right hadj μ m]
            ring
          change 4 * (n : ℝ) * (1 / μ - 1) * (m p - m' p) ^ 2 =
            2 * (n : ℝ) * (1 / μ - 1) * ∑ i : Fin n, (m i - m' i) ^ 2
          rw [hsum]; ring
      · rw [moneyStep_singleton_of_not_adj hadj]; simp

/-- Sample-path version of the one-step dispersion identity for `moneyTrajectory`. -/
theorem pairwiseSqDispersion_moneyTrajectory_sub_succ {n : ℕ} {Ω : Type*}
    (G : ℕ → SimpleGraph (Fin n)) {U : ℕ → Ω → Finset (Sym2 (Fin n))}
    (hcard : ∀ t ω, (U t ω).card ≤ 1)
    (hdiag : ∀ t ω e, e ∈ U t ω → ¬ e.IsDiag)
    (μ : ℕ → Ω → ℝ) (m₀ : Fin n → Ω → ℝ) (t : ℕ) (ω : Ω) :
    pairwiseSqDispersion (fun i ↦ moneyTrajectory G U μ m₀ t i ω) -
        pairwiseSqDispersion (fun i ↦ moneyTrajectory G U μ m₀ (t + 1) i ω) =
      2 * (n : ℝ) * (1 / μ t ω - 1) * (if μ t ω ≠ 0 then 1 else 0) *
        ∑ i : Fin n,
          (moneyTrajectory G U μ m₀ t i ω - moneyTrajectory G U μ m₀ (t + 1) i ω) ^ 2 :=
  pairwiseSqDispersion_sub_moneyStep (G t) (hcard t ω) (hdiag t ω) (μ t ω)
    (fun i ↦ moneyTrajectory G U μ m₀ t i ω)

/-- Repaired nonincreasing monotonicity of `pairwiseSqDispersion`: when `μ t ∈ [0, 1]` at every
step, `pairwiseSqDispersion (m t)` is `Antitone` in `t`. -/
theorem antitone_pairwiseSqDispersion_of_mem_Icc {n : ℕ} {G : ℕ → SimpleGraph (Fin n)}
    {U : ℕ → Finset (Sym2 (Fin n))} {μ : ℕ → ℝ} {m : ℕ → Fin n → ℝ}
    (hm : ∀ t, m (t + 1) = moneyStep (G t) (U t) (μ t) (m t))
    (hcard : ∀ t, (U t).card ≤ 1)
    (hdiag : ∀ t e, e ∈ U t → ¬ e.IsDiag)
    (hμ : ∀ t, μ t ∈ Set.Icc 0 1) :
    Antitone (fun t ↦ pairwiseSqDispersion (m t)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  have hstep := pairwiseSqDispersion_sub_moneyStep (G t) (hcard t) (hdiag t) (μ t) (m t)
  rw [← hm t] at hstep
  by_cases hμ0 : μ t = 0
  · simp only [hμ0, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_mul] at hstep; linarith
  · rcases hμ t with ⟨hge0, hle1⟩
    have hfactor : 0 ≤ 1 / μ t - 1 := by
      linarith [one_le_one_div (lt_of_le_of_ne hge0 (Ne.symm hμ0)) hle1]
    have hsum : 0 ≤ ∑ i : Fin n, (m t i - m (t + 1) i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simp only [hμ0, ne_eq, not_false_eq_true, ↓reduceIte, mul_one] at hstep
    linarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)) hfactor) hsum]

/-- Repaired nondecreasing monotonicity of `pairwiseSqDispersion`: when `μ t ≤ 0 ∨ 1 ≤ μ t` at
every step, `pairwiseSqDispersion (m t)` is `Monotone` in `t`. -/
theorem monotone_pairwiseSqDispersion_of_le_zero_or_one_le {n : ℕ} {G : ℕ → SimpleGraph (Fin n)}
    {U : ℕ → Finset (Sym2 (Fin n))} {μ : ℕ → ℝ} {m : ℕ → Fin n → ℝ}
    (hm : ∀ t, m (t + 1) = moneyStep (G t) (U t) (μ t) (m t))
    (hcard : ∀ t, (U t).card ≤ 1)
    (hdiag : ∀ t e, e ∈ U t → ¬ e.IsDiag)
    (hμ : ∀ t, μ t ≤ 0 ∨ 1 ≤ μ t) :
    Monotone (fun t ↦ pairwiseSqDispersion (m t)) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_
  have hstep := pairwiseSqDispersion_sub_moneyStep (G t) (hcard t) (hdiag t) (μ t) (m t)
  rw [← hm t] at hstep
  by_cases hμ0 : μ t = 0
  · simp only [hμ0, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_mul] at hstep; linarith
  · have hfactor : 1 / μ t - 1 ≤ 0 := by
      rcases hμ t with hle0 | hge1
      · linarith [one_div_neg.mpr (lt_of_le_of_ne hle0 hμ0)]
      · linarith [div_le_one_of_le₀ hge1 (by linarith : 0 ≤ μ t)]
    have hsum : 0 ≤ ∑ i : Fin n, (m t i - m (t + 1) i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simp only [hμ0, ne_eq, not_false_eq_true, ↓reduceIte, mul_one] at hstep
    linarith [mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ)) hfactor) hsum]

/-- Equivalent formulation of nondecreasing dispersion under `1 / 2 ≤ |μ t - 1 / 2|` for all `t`. -/
theorem monotone_pairwiseSqDispersion_of_half_le_abs_sub_half {n : ℕ}
    {G : ℕ → SimpleGraph (Fin n)} {U : ℕ → Finset (Sym2 (Fin n))} {μ : ℕ → ℝ}
    {m : ℕ → Fin n → ℝ}
    (hm : ∀ t, m (t + 1) = moneyStep (G t) (U t) (μ t) (m t))
    (hcard : ∀ t, (U t).card ≤ 1)
    (hdiag : ∀ t e, e ∈ U t → ¬ e.IsDiag)
    (hμ : ∀ t, 1 / 2 ≤ |μ t - 1 / 2|) :
    Monotone (fun t ↦ pairwiseSqDispersion (m t)) := by
  refine monotone_pairwiseSqDispersion_of_le_zero_or_one_le hm hcard hdiag fun t ↦ ?_
  rcases le_abs.mp (hμ t) with hright | hleft
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

end Dispersion

/-! ### Stochastic Money Exchange Assumptions and Candidate Support -/

section Stochastic

/-- Support of the i.i.d. candidate-pair process `U`, defined as the set of finsets `a` assigned
nonzero measure at time `0`. -/
def candidateSupport {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (U : ℕ → Ω → Finset (Sym2 (Fin n))) (P : Measure Ω) : Set (Finset (Sym2 (Fin n))) :=
  {a | P {ω | U 0 ω = a} ≠ 0}

/-- Explicit formula for `candidateSupport`. -/
theorem candidateSupport_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (U : ℕ → Ω → Finset (Sym2 (Fin n))) (P : Measure Ω) :
    candidateSupport U P = {a | P {ω | U 0 ω = a} ≠ 0} := by
  rfl

@[simp, grind =]
theorem mem_candidateSupport_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {U : ℕ → Ω → Finset (Sym2 (Fin n))} {P : Measure Ω} {a : Finset (Sym2 (Fin n))} :
    a ∈ candidateSupport U P ↔ P {ω | U 0 ω = a} ≠ 0 := by
  rfl

/-- The candidate support `candidateSupport U P` is always finite since `Fin n` is finite. -/
theorem candidateSupport_finite {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (U : ℕ → Ω → Finset (Sym2 (Fin n))) (P : Measure Ω) :
    (candidateSupport U P).Finite :=
  Set.toFinite _

/-- Standing stochastic assumptions of the Deffuant-based money exchange process over a measurable
space `Ω` with measure `P`:
* initial money `m₀ i` (`i : Fin n`) and transaction parameters `μ t` (`t : ℕ`) are mutually
  independent random variables with atomless (continuous) laws;
* agent credibility limits `d i > 0` lower-bound `moneyTrajectory G U μ m₀ t i ω ≥ -d i` at all
  times;
* candidate finsets `U t` are i.i.d. measurable random variables of cardinality at most `1` with
  no self-loops, vanishing (`U t ω = ∅`) precisely when `μ t ω = 0`. -/
class IsMoneyExchange {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (G : ℕ → SimpleGraph (Fin n))
    (U : ℕ → Ω → Finset (Sym2 (Fin n)))
    (μ : ℕ → Ω → ℝ)
    (m₀ : Fin n → Ω → ℝ)
    (d : Fin n → ℝ)
    (P : Measure Ω) : Prop where
  /-- Initial wealths are measurable. -/
  measurable_m0 : ∀ i : Fin n, Measurable (m₀ i)
  /-- Transaction parameters are measurable at every step. -/
  measurable_μ : ∀ t : ℕ, Measurable (μ t)
  /-- Initial wealths `m₀` and transaction parameters `μ` are mutually independent. -/
  indep_m0_μ : ProbabilityTheory.iIndepFun (Sum.elim m₀ μ) P
  /-- Each initial wealth `m₀ i` has atomless distribution under `P`. -/
  nullSingleton_m0 : ∀ i : Fin n, MeasureTheory.NullSingletonClass (Measure.map (m₀ i) P)
  /-- Each transaction parameter `μ t` has atomless distribution under `P`. -/
  nullSingleton_μ : ∀ t : ℕ, MeasureTheory.NullSingletonClass (Measure.map (μ t) P)
  /-- Every agent has a strictly positive credibility limit `d i > 0`. -/
  d_pos : ∀ i : Fin n, 0 < d i
  /-- No agent exceeds its debt credibility limit `-d i` at any time `t`. -/
  credibility_le : ∀ (t : ℕ) (i : Fin n) (ω : Ω), -d i ≤ moneyTrajectory G U μ m₀ t i ω
  /-- Candidate pair finsets `U t` are measurable at every step. -/
  measurable_U : ∀ t : ℕ, Measurable (U t)
  /-- Candidate pair finsets `(U t)` are mutually independent across time. -/
  iIndepFun_U : ProbabilityTheory.iIndepFun U P
  /-- Candidate pair finsets `U t` are identically distributed with `U 0`. -/
  identDistrib_U : ∀ t : ℕ, ProbabilityTheory.IdentDistrib (U t) (U 0) P P
  /-- At most one unordered pair of agents is selected at each step. -/
  card_U_le_one : ∀ (t : ℕ) (ω : Ω), (U t ω).card ≤ 1
  /-- Selected candidate pairs never lie on the diagonal. -/
  not_isDiag_of_mem_U : ∀ (t : ℕ) (ω : Ω) {e : Sym2 (Fin n)}, e ∈ U t ω → ¬ e.IsDiag
  /-- `U t ω` is empty if and only if `μ t ω = 0`. -/
  U_eq_empty_iff_μ_eq_zero : ∀ (t : ℕ) (ω : Ω), U t ω = ∅ ↔ μ t ω = 0

namespace IsMoneyExchange

section Consequences

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {G : ℕ → SimpleGraph (Fin n)}
  {U : ℕ → Ω → Finset (Sym2 (Fin n))}
  {μ : ℕ → Ω → ℝ}
  {m₀ : Fin n → Ω → ℝ}
  {d : Fin n → ℝ}
  {P : Measure Ω}

/-- Measurability of `moneyTrajectory` under `[IsMoneyExchange G U μ m₀ d P]`. -/
theorem measurable_moneyTrajectory [inst : IsMoneyExchange G U μ m₀ d P] (t : ℕ) (i : Fin n) :
    Measurable (moneyTrajectory G U μ m₀ t i) :=
  Papers.arxiv_2307_02512.measurable_moneyTrajectory G
    inst.measurable_U inst.measurable_μ inst.measurable_m0 t i

/-- Samplewise uniform bound on `moneyTrajectory` under `[IsMoneyExchange G U μ m₀ d P]`. -/
theorem abs_moneyTrajectory_le [inst : IsMoneyExchange G U μ m₀ d P]
    (t : ℕ) (i : Fin n) (ω : Ω) :
    |moneyTrajectory G U μ m₀ t i ω| ≤ |∑ k : Fin n, m₀ k ω| + ∑ k : Fin n, d k :=
  abs_moneyTrajectory_le_of_neg_le G U μ m₀ (fun k ↦ inst.credibility_le t k ω) inst.d_pos i

/-- Every initial wealth `m₀ i` takes any fixed real value `c` with measure zero. -/
theorem measure_m0_eq [inst : IsMoneyExchange G U μ m₀ d P] (i : Fin n) (c : ℝ) :
    P {ω | m₀ i ω = c} = 0 := by
  have hmap : Measure.map (m₀ i) P {c} = P {ω | m₀ i ω = c} :=
    Measure.map_apply (inst.measurable_m0 i) (measurableSet_singleton c)
  rw [← hmap]
  exact @measure_singleton _ _ _ (inst.nullSingleton_m0 i) c

/-- Every transaction parameter `μ t` takes any fixed real value `c` with measure zero. -/
theorem measure_μ_eq [inst : IsMoneyExchange G U μ m₀ d P] (t : ℕ) (c : ℝ) :
    P {ω | μ t ω = c} = 0 := by
  have hmap : Measure.map (μ t) P {c} = P {ω | μ t ω = c} :=
    Measure.map_apply (inst.measurable_μ t) (measurableSet_singleton c)
  rw [← hmap]
  exact @measure_singleton _ _ _ (inst.nullSingleton_μ t) c

/-- In an `IsMoneyExchange` process, `P {ω | μ t ω = 0} = 0` at every step `t`. -/
theorem measure_μ_eq_zero [IsMoneyExchange G U μ m₀ d P] (t : ℕ) :
    P {ω | μ t ω = 0} = 0 :=
  measure_μ_eq (G := G) (U := U) (m₀ := m₀) (d := d) t 0

/-- Identical distribution of `U t` and `U 0` gives equality of point probabilities for all `a`. -/
theorem measure_U_eq [inst : IsMoneyExchange G U μ m₀ d P]
    (t : ℕ) (a : Finset (Sym2 (Fin n))) :
    P {ω | U t ω = a} = P {ω | U 0 ω = a} :=
  (inst.identDistrib_U t).measure_mem_eq (measurableSet_singleton a)

/-- In an `IsMoneyExchange` process, `P {ω | U t ω = ∅} = 0` at every step `t`. -/
theorem measure_U_eq_empty [inst : IsMoneyExchange G U μ m₀ d P] (t : ℕ) :
    P {ω | U t ω = ∅} = 0 := by
  have heq : {ω : Ω | U t ω = ∅} = {ω : Ω | μ t ω = 0} :=
    Set.ext fun ω ↦ inst.U_eq_empty_iff_μ_eq_zero t ω
  rw [heq]
  exact measure_μ_eq_zero (G := G) (U := U) (m₀ := m₀) (d := d) t

/-- The empty finset never belongs to `candidateSupport U P`. -/
theorem empty_notMem_candidateSupport [IsMoneyExchange G U μ m₀ d P] :
    ∅ ∉ candidateSupport U P := by
  rw [mem_candidateSupport_iff]
  exact not_not.mpr (measure_U_eq_empty (G := G) (U := U) (μ := μ) (m₀ := m₀) (d := d) (P := P) 0)

/-- Every element of `candidateSupport U P` is a singleton `{e}` for an off-diagonal pair
`e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet`. -/
theorem candidateSupport_subset_singleton_offDiag [inst : IsMoneyExchange G U μ m₀ d P] :
    candidateSupport U P ⊆ {a | ∃ e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet, a = {e}} := by
  intro a ha
  have ha_ne_empty : a ≠ ∅ := by
    rintro rfl
    exact empty_notMem_candidateSupport
      (G := G) (U := U) (μ := μ) (m₀ := m₀) (d := d) (P := P) ha
  rw [mem_candidateSupport_iff] at ha
  have hnonempty : {ω : Ω | U 0 ω = a}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at ha
    exact ha rfl
  rcases hnonempty with ⟨ω₀, hω₀⟩
  change U 0 ω₀ = a at hω₀
  have hcard1 : a.card = 1 :=
    Nat.le_antisymm (hω₀ ▸ inst.card_U_le_one 0 ω₀)
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ha_ne_empty))
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard1
  have hnot_diag : ¬ e.IsDiag :=
    inst.not_isDiag_of_mem_U 0 ω₀ (hω₀ ▸ Finset.mem_singleton_self e)
  refine ⟨e, ?_, rfl⟩
  induction e using Sym2.ind with
  | _ p q =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
    rwa [Sym2.mk_isDiag_iff] at hnot_diag

/-- If the union of `candidateSupport U P` covers all off-diagonal pairs, then every off-diagonal
singleton `{e}` lies in `candidateSupport U P`. -/
theorem singleton_mem_candidateSupport_of_edgeSet_top_subset [IsMoneyExchange G U μ m₀ d P]
    (hcov : (⊤ : SimpleGraph (Fin n)).edgeSet ⊆
      ⋃ a ∈ candidateSupport U P, (a : Set (Sym2 (Fin n))))
    {e : Sym2 (Fin n)} (he : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet) :
    {e} ∈ candidateSupport U P := by
  rcases Set.mem_iUnion₂.mp (hcov he) with ⟨a, ha, hea⟩
  rcases candidateSupport_subset_singleton_offDiag
    (G := G) (U := U) (μ := μ) (m₀ := m₀) (d := d) (P := P) ha with ⟨_, _, rfl⟩
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hea
  rwa [hea]

/-- Trajectory one-step dispersion identity for an `IsMoneyExchange` process. -/
theorem pairwiseSqDispersion_sub_succ [inst : IsMoneyExchange G U μ m₀ d P] (t : ℕ) (ω : Ω) :
    pairwiseSqDispersion (fun i ↦ moneyTrajectory G U μ m₀ t i ω) -
        pairwiseSqDispersion (fun i ↦ moneyTrajectory G U μ m₀ (t + 1) i ω) =
      2 * (n : ℝ) * (1 / μ t ω - 1) * (if μ t ω ≠ 0 then 1 else 0) *
        ∑ i : Fin n,
          (moneyTrajectory G U μ m₀ t i ω - moneyTrajectory G U μ m₀ (t + 1) i ω) ^ 2 :=
  pairwiseSqDispersion_moneyTrajectory_sub_succ G
    inst.card_U_le_one (fun s ω' _ he ↦ inst.not_isDiag_of_mem_U s ω' he) μ m₀ t ω

end Consequences

end IsMoneyExchange

end Stochastic

/-! ### Concrete Three-Agent Instantiation and Non-Monotonicity Witness -/

section ThreeAgentWitness

/-- Sample space for the concrete three-agent money exchange probability space, given by an
infinite product of unit intervals `I = [0, 1]` indexed by `(Fin 3 ⊕ ℕ) ⊕ ℕ`. -/
abbrev ThreeAgentSample := ((Fin 3 ⊕ ℕ) ⊕ ℕ) → I

/-- Product probability measure on `ThreeAgentSample`. -/
noncomputable def threeAgentMeasure : Measure ThreeAgentSample :=
  Measure.infinitePi fun _ ↦ (volume : Measure I)

/-- `threeAgentMeasure` is a probability measure. -/
instance instIsProbabilityMeasureThreeAgent : IsProbabilityMeasure threeAgentMeasure := by
  unfold threeAgentMeasure; infer_instance

/-- Constant complete social graph on three agents. -/
def threeAgentGraph : ℕ → SimpleGraph (Fin 3) := fun _ ↦ ⊤

private noncomputable def threeAgentEdgeChoice (x : I) : Finset (Sym2 (Fin 3)) :=
  if (x : ℝ) < 1 / 3 then {s(0, 1)}
  else if (x : ℝ) < 2 / 3 then {s(1, 2)}
  else {s(0, 2)}

/-- I.i.d. candidate finset process on `ThreeAgentSample`. -/
noncomputable def threeAgentCandidates (t : ℕ) (ω : ThreeAgentSample) :
    Finset (Sym2 (Fin 3)) :=
  threeAgentEdgeChoice (ω (Sum.inr t))

private noncomputable def threeAgentShift (t : ℕ) : ℝ := if t = 1 then 3 / 2 else 1 / 4
private noncomputable def threeAgentScale (t : ℕ) : ℝ := if t = 1 then 1 else 1 / 2

/-- Independent continuous transaction-rate process on `ThreeAgentSample`, supported on
`[1 / 4, 3 / 4]` at `t = 0` and `t ≥ 2`, and on `[3 / 2, 5 / 2]` at `t = 1`. -/
noncomputable def threeAgentRate (t : ℕ) (ω : ThreeAgentSample) : ℝ :=
  threeAgentShift t + threeAgentScale t * (ω (Sum.inl (Sum.inr t)) : ℝ)

/-- Independent continuous initial wealths on `ThreeAgentSample`, supported on `[0, 1]`, `[2, 3]`,
and `[4, 5]` for agents `0`, `1`, and `2`, respectively. -/
noncomputable def threeAgentInitialMoney (i : Fin 3) (ω : ThreeAgentSample) : ℝ :=
  2 * (i.1 : ℝ) + 1 * (ω (Sum.inl (Sum.inl i)) : ℝ)

/-- Credibility vector `d = (20, 20, 20)` for the three-agent witness. -/
def threeAgentCredibility : Fin 3 → ℝ := fun _ ↦ 20

private lemma measurable_threeAgentEdgeChoice : Measurable threeAgentEdgeChoice := by
  unfold threeAgentEdgeChoice
  have hm : Measurable (fun x : I ↦ (x : ℝ)) := measurable_subtype_coe
  refine Measurable.ite (measurableSet_lt hm measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const

private lemma nullSingleton_affine_eval (idx : (Fin 3 ⊕ ℕ) ⊕ ℕ) {a b : ℝ} (hb : b ≠ 0) :
    NullSingletonClass
      (Measure.map (fun ω : ThreeAgentSample ↦ a + b * (ω idx : ℝ)) threeAgentMeasure) := by
  let f : I → ℝ := fun x ↦ a + b * (x : ℝ)
  have hf : Measurable f := measurable_const.add (measurable_const.mul measurable_subtype_coe)
  have heval : Measurable (fun ω : ThreeAgentSample ↦ ω idx) := measurable_pi_apply idx
  have hcomp :
      Measure.map (fun ω : ThreeAgentSample ↦ a + b * (ω idx : ℝ)) threeAgentMeasure =
        Measure.map f (volume : Measure I) := by
    change Measure.map (f ∘ fun ω : ThreeAgentSample ↦ ω idx) threeAgentMeasure = _
    rw [← Measure.map_map hf heval, threeAgentMeasure,
      Measure.infinitePi_map_eval (fun _ : (Fin 3 ⊕ ℕ) ⊕ ℕ ↦ (volume : Measure I)) idx]
  rw [hcomp]
  refine ⟨fun c ↦ ?_⟩
  rw [Measure.map_apply hf (measurableSet_singleton c)]
  have hsub : (f ⁻¹' {c}).Subsingleton := by
    intro x hx y hy
    simp only [Set.mem_preimage, Set.mem_singleton_iff, f] at hx hy
    exact Subtype.ext (mul_left_cancel₀ hb (by linarith))
  exact hsub.measure_zero _

private lemma moneyStep_mem_Icc_of_mem_Icc {H : SimpleGraph (Fin 3)} {U : Finset (Sym2 (Fin 3))}
    (hcard : U.card ≤ 1) {μ L R : ℝ} (hμ : μ ∈ Set.Icc 0 1) {m : Fin 3 → ℝ}
    (hm : ∀ i, m i ∈ Set.Icc L R) (i : Fin 3) :
    moneyStep H U μ m i ∈ Set.Icc L R := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, moneyStep_empty]; exact hm i
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
    induction e using Sym2.ind with
    | _ p q =>
      by_cases hadj : H.Adj p q
      · rcases hμ with ⟨hμ0, hμ1⟩
        rcases hm p with ⟨hpL, hpR⟩
        rcases hm q with ⟨hqL, hqR⟩
        by_cases hip : i = p
        · subst hip; rw [moneyStep_singleton_left hadj]; exact ⟨by nlinarith, by nlinarith⟩
        · by_cases hiq : i = q
          · subst hiq; rw [moneyStep_singleton_right hadj]; exact ⟨by nlinarith, by nlinarith⟩
          · rw [moneyStep_singleton_of_ne H μ m hip hiq]; exact hm i
      · rw [moneyStep_singleton_of_not_adj hadj]; exact hm i

private lemma threeAgentCandidates_card_le_one (t : ℕ) (ω : ThreeAgentSample) :
    (threeAgentCandidates t ω).card ≤ 1 := by
  unfold threeAgentCandidates threeAgentEdgeChoice; split_ifs <;> simp

private lemma threeAgentCandidates_not_isDiag (t : ℕ) (ω : ThreeAgentSample)
    {e : Sym2 (Fin 3)} (he : e ∈ threeAgentCandidates t ω) : ¬ e.IsDiag := by
  unfold threeAgentCandidates threeAgentEdgeChoice at he
  split_ifs at he <;> (rw [Finset.mem_singleton] at he; subst he; decide)

private lemma threeAgentTrajectory_mem_Icc_init (ω : ThreeAgentSample) (i : Fin 3) :
    moneyTrajectory threeAgentGraph threeAgentCandidates threeAgentRate
      threeAgentInitialMoney 0 i ω ∈ Set.Icc (0 : ℝ) 5 := by
  simp only [moneyTrajectory_zero, threeAgentInitialMoney]
  have hx := (ω (Sum.inl (Sum.inl i))).2
  have hi : (i.1 : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ i.2
  exact ⟨by linarith [hx.1, (Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i.1)], by linarith [hx.2]⟩

private lemma threeAgentTrajectory_mem_Icc_one (ω : ThreeAgentSample) (i : Fin 3) :
    moneyTrajectory threeAgentGraph threeAgentCandidates threeAgentRate
      threeAgentInitialMoney 1 i ω ∈ Set.Icc (0 : ℝ) 5 := by
  rw [moneyTrajectory_succ]
  have hμ : threeAgentRate 0 ω ∈ Set.Icc (0 : ℝ) 1 := by
    unfold threeAgentRate threeAgentShift threeAgentScale
    simp only [zero_ne_one, ↓reduceIte]
    have hx := (ω (Sum.inl (Sum.inr 0))).2
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact moneyStep_mem_Icc_of_mem_Icc (threeAgentCandidates_card_le_one 0 ω) hμ
    (threeAgentTrajectory_mem_Icc_init ω) i

private lemma threeAgentTrajectory_mem_Icc_all (t : ℕ) (ω : ThreeAgentSample) (i : Fin 3) :
    moneyTrajectory threeAgentGraph threeAgentCandidates threeAgentRate
      threeAgentInitialMoney t i ω ∈ Set.Icc (-20 : ℝ) 20 := by
  match t with
  | 0 =>
    rcases threeAgentTrajectory_mem_Icc_init ω i with ⟨h0, h5⟩
    exact ⟨by linarith, by linarith⟩
  | 1 =>
    rcases threeAgentTrajectory_mem_Icc_one ω i with ⟨h0, h5⟩
    exact ⟨by linarith, by linarith⟩
  | 2 =>
    rw [moneyTrajectory_succ]
    have hm1 := threeAgentTrajectory_mem_Icc_one ω
    have hμ1 : threeAgentRate 1 ω ∈ Set.Icc ((3 : ℝ) / 2) ((5 : ℝ) / 2) := by
      unfold threeAgentRate threeAgentShift threeAgentScale
      simp only [↓reduceIte]
      have hx := (ω (Sum.inl (Sum.inr 1))).2
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (threeAgentCandidates_card_le_one 1 ω) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, moneyStep_empty]
      exact ⟨by linarith [(hm1 i).1], by linarith [(hm1 i).2]⟩
    · obtain ⟨e, heq⟩ := Finset.card_eq_one.mp h1
      rw [heq]
      induction e using Sym2.ind with
      | _ p q =>
        by_cases hadj : (threeAgentGraph 1).Adj p q
        · rcases hm1 p with ⟨hp0, hp5⟩
          rcases hm1 q with ⟨hq0, hq5⟩
          rcases hμ1 with ⟨hμL, hμR⟩
          by_cases hip : i = p
          · subst hip; rw [moneyStep_singleton_left hadj]; exact ⟨by nlinarith, by nlinarith⟩
          · by_cases hiq : i = q
            · subst hiq; rw [moneyStep_singleton_right hadj]; exact ⟨by nlinarith, by nlinarith⟩
            · rw [moneyStep_singleton_of_ne _ _ _ hip hiq]
              exact ⟨by linarith [(hm1 i).1], by linarith [(hm1 i).2]⟩
        · rw [moneyStep_singleton_of_not_adj hadj]
          exact ⟨by linarith [(hm1 i).1], by linarith [(hm1 i).2]⟩
  | s + 3 =>
    have ih := threeAgentTrajectory_mem_Icc_all (s + 2) ω
    rw [moneyTrajectory_succ]
    have hμ : threeAgentRate (s + 2) ω ∈ Set.Icc (0 : ℝ) 1 := by
      unfold threeAgentRate threeAgentShift threeAgentScale
      have hne : s + 2 ≠ 1 := by omega
      simp only [hne, ↓reduceIte]
      have hx := (ω (Sum.inl (Sum.inr (s + 2)))).2
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact moneyStep_mem_Icc_of_mem_Icc (threeAgentCandidates_card_le_one (s + 2) ω) hμ ih i

/-- The concrete three-agent probability space satisfies all standing `IsMoneyExchange`
assumptions. -/
instance instIsMoneyExchangeThreeAgent :
    IsMoneyExchange threeAgentGraph threeAgentCandidates threeAgentRate
      threeAgentInitialMoney threeAgentCredibility threeAgentMeasure where
  measurable_m0 i :=
    measurable_const.add (measurable_const.mul
      (measurable_subtype_coe.comp (measurable_pi_apply (Sum.inl (Sum.inl i)))))
  measurable_μ t :=
    measurable_const.add (measurable_const.mul
      (measurable_subtype_coe.comp (measurable_pi_apply (Sum.inl (Sum.inr t)))))
  indep_m0_μ := by
    let hcoord : ((Fin 3 ⊕ ℕ) ⊕ ℕ) → I → ℝ := fun idx x ↦
      match idx with
      | Sum.inl (Sum.inl i) => 2 * (i.1 : ℝ) + 1 * (x : ℝ)
      | Sum.inl (Sum.inr t) => threeAgentShift t + threeAgentScale t * (x : ℝ)
      | Sum.inr _ => 0
    have hh : ∀ idx, Measurable (hcoord idx) := by
      rintro ((i | t) | _)
      · exact measurable_const.add (measurable_const.mul measurable_subtype_coe)
      · exact measurable_const.add (measurable_const.mul measurable_subtype_coe)
      · exact measurable_const
    have hind := iIndepFun_infinitePi
      (P := fun _ : (Fin 3 ⊕ ℕ) ⊕ ℕ ↦ (volume : Measure I)) hh
    have hpre := iIndepFun.precomp
      (f := fun idx (ω : ThreeAgentSample) ↦ hcoord idx (ω idx)) Sum.inl_injective hind
    have heq :
        (fun k (ω : ThreeAgentSample) ↦ hcoord (Sum.inl k) (ω (Sum.inl k))) =
          Sum.elim threeAgentInitialMoney threeAgentRate := by
      ext (i | t) ω <;> rfl
    simpa [threeAgentMeasure, heq] using hpre
  nullSingleton_m0 i := nullSingleton_affine_eval (Sum.inl (Sum.inl i)) one_ne_zero
  nullSingleton_μ t := by
    have hb : threeAgentScale t ≠ 0 := by
      unfold threeAgentScale; split_ifs <;> norm_num
    exact nullSingleton_affine_eval (Sum.inl (Sum.inr t)) hb
  d_pos _ := by norm_num [threeAgentCredibility]
  credibility_le t i ω := by
    simpa [threeAgentCredibility] using (threeAgentTrajectory_mem_Icc_all t ω i).1
  measurable_U t := measurable_threeAgentEdgeChoice.comp (measurable_pi_apply (Sum.inr t))
  iIndepFun_U := by
    let hcoord : ((Fin 3 ⊕ ℕ) ⊕ ℕ) → I → Finset (Sym2 (Fin 3)) :=
      fun _ x ↦ threeAgentEdgeChoice x
    have hh : ∀ idx, Measurable (hcoord idx) := fun _ ↦ measurable_threeAgentEdgeChoice
    have hind := iIndepFun_infinitePi
      (P := fun _ : (Fin 3 ⊕ ℕ) ⊕ ℕ ↦ (volume : Measure I)) hh
    have hpre := iIndepFun.precomp
      (f := fun idx (ω : ThreeAgentSample) ↦ hcoord idx (ω idx)) Sum.inr_injective hind
    exact hpre
  identDistrib_U t := by
    have hmt : Measurable (fun ω : ThreeAgentSample ↦ ω (Sum.inr t)) :=
      measurable_pi_apply (Sum.inr t)
    have hm0 : Measurable (fun ω : ThreeAgentSample ↦ ω (Sum.inr 0)) :=
      measurable_pi_apply (Sum.inr 0)
    refine ⟨(measurable_threeAgentEdgeChoice.comp hmt).aemeasurable,
      (measurable_threeAgentEdgeChoice.comp hm0).aemeasurable, ?_⟩
    change Measure.map (threeAgentEdgeChoice ∘ fun ω : ThreeAgentSample ↦ ω (Sum.inr t))
        threeAgentMeasure =
      Measure.map (threeAgentEdgeChoice ∘ fun ω : ThreeAgentSample ↦ ω (Sum.inr 0))
        threeAgentMeasure
    rw [← Measure.map_map measurable_threeAgentEdgeChoice hmt,
      ← Measure.map_map measurable_threeAgentEdgeChoice hm0, threeAgentMeasure,
      Measure.infinitePi_map_eval (fun _ : (Fin 3 ⊕ ℕ) ⊕ ℕ ↦ (volume : Measure I)) (Sum.inr t),
      Measure.infinitePi_map_eval (fun _ : (Fin 3 ⊕ ℕ) ⊕ ℕ ↦ (volume : Measure I)) (Sum.inr 0)]
  card_U_le_one := threeAgentCandidates_card_le_one
  not_isDiag_of_mem_U t ω _ he := threeAgentCandidates_not_isDiag t ω he
  U_eq_empty_iff_μ_eq_zero t ω := by
    have hU : threeAgentCandidates t ω ≠ ∅ := by
      unfold threeAgentCandidates threeAgentEdgeChoice; split_ifs <;> simp
    have hμ : threeAgentRate t ω ≠ 0 := by
      unfold threeAgentRate threeAgentShift threeAgentScale
      have hx := (ω (Sum.inl (Sum.inr t))).2.1
      split_ifs <;> linarith
    exact ⟨fun h ↦ False.elim (hU h), fun h ↦ False.elim (hμ h)⟩

/-- In the three-agent `IsMoneyExchange` probability space with `μ(0) ∈ [1 / 4, 3 / 4]` and
`μ(1) ∈ [3 / 2, 5 / 2]`, the event on which `Z(1) < Z(0)` and `Z(1) < Z(2)` (so `Z(t)` is neither
`Monotone` nor `Antitone` in `t`) has strictly nonzero probability. -/
theorem measure_not_monotone_and_not_antitone_threeAgent_ne_zero :
    threeAgentMeasure
      {ω | ¬ Monotone (fun t ↦ pairwiseSqDispersion
            (fun i ↦ moneyTrajectory threeAgentGraph threeAgentCandidates threeAgentRate
              threeAgentInitialMoney t i ω)) ∧
          ¬ Antitone (fun t ↦ pairwiseSqDispersion
            (fun i ↦ moneyTrajectory threeAgentGraph threeAgentCandidates threeAgentRate
              threeAgentInitialMoney t i ω))} ≠ 0 := by
  let E : Set ThreeAgentSample :=
    (threeAgentCandidates 0 ⁻¹' {{s(0, 1)}}) ∩ (threeAgentCandidates 1 ⁻¹' {{s(1, 2)}})
  have hsub :
      E ⊆ {ω | ¬ Monotone (fun t ↦ pairwiseSqDispersion
            (fun i ↦ moneyTrajectory threeAgentGraph threeAgentCandidates threeAgentRate
              threeAgentInitialMoney t i ω)) ∧
          ¬ Antitone (fun t ↦ pairwiseSqDispersion
            (fun i ↦ moneyTrajectory threeAgentGraph threeAgentCandidates threeAgentRate
              threeAgentInitialMoney t i ω))} := by
    rintro ω ⟨hU0, hU1⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hU0 hU1
    let Z : ℕ → ℝ := fun t ↦ pairwiseSqDispersion
      (fun i ↦ moneyTrajectory threeAgentGraph threeAgentCandidates threeAgentRate
        threeAgentInitialMoney t i ω)
    have hadj01 : (threeAgentGraph 0).Adj 0 1 := by simp [threeAgentGraph]
    have hadj12 : (threeAgentGraph 1).Adj 1 2 := by simp [threeAgentGraph]
    have hm0_0 : threeAgentInitialMoney 0 ω ∈ Set.Icc (0 : ℝ) 1 := by
      have hx := (ω (Sum.inl (Sum.inl 0))).2
      simp only [threeAgentInitialMoney, Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, one_mul]
      exact hx
    have hm0_1 : threeAgentInitialMoney 1 ω ∈ Set.Icc (2 : ℝ) 3 := by
      have hx := (ω (Sum.inl (Sum.inl 1))).2
      simp only [threeAgentInitialMoney, Fin.val_one, Nat.cast_one, mul_one, one_mul]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hm0_2 : threeAgentInitialMoney 2 ω ∈ Set.Icc (4 : ℝ) 5 := by
      have hx := (ω (Sum.inl (Sum.inl 2))).2
      simp only [threeAgentInitialMoney, Fin.val_two, Nat.cast_ofNat, one_mul]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hμ0 : threeAgentRate 0 ω ∈ Set.Icc ((1 : ℝ) / 4) ((3 : ℝ) / 4) := by
      unfold threeAgentRate threeAgentShift threeAgentScale
      simp only [zero_ne_one, ↓reduceIte]
      have hx := (ω (Sum.inl (Sum.inr 0))).2
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hμ1 : threeAgentRate 1 ω ∈ Set.Icc ((3 : ℝ) / 2) ((5 : ℝ) / 2) := by
      unfold threeAgentRate threeAgentShift threeAgentScale
      simp only [↓reduceIte, one_mul]
      have hx := (ω (Sum.inl (Sum.inr 1))).2
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hZ01 : Z 1 < Z 0 := by
      have hstep :
          Z 0 - Z 1 =
            4 * (3 : ℝ) * threeAgentRate 0 ω * (1 - threeAgentRate 0 ω) *
              (threeAgentInitialMoney 0 ω - threeAgentInitialMoney 1 ω) ^ 2 := by
        dsimp [Z]
        change pairwiseSqDispersion (fun i ↦ threeAgentInitialMoney i ω) -
            pairwiseSqDispersion
              (moneyStep (threeAgentGraph 0) (threeAgentCandidates 0 ω) (threeAgentRate 0 ω)
                (fun i ↦ threeAgentInitialMoney i ω)) = _
        rw [hU0]
        exact pairwiseSqDispersion_sub_moneyStep_singleton_eq_mul hadj01
          (threeAgentRate 0 ω) (fun i ↦ threeAgentInitialMoney i ω)
      have hsq : 1 ≤ (threeAgentInitialMoney 0 ω - threeAgentInitialMoney 1 ω) ^ 2 := by
        nlinarith [hm0_0.2, hm0_1.1]
      have hcoef : (3 : ℝ) / 16 ≤ threeAgentRate 0 ω * (1 - threeAgentRate 0 ω) := by
        nlinarith [hμ0.1, hμ0.2]
      nlinarith
    have hZ12 : Z 1 < Z 2 := by
      let m1 : Fin 3 → ℝ := fun i ↦
        moneyTrajectory threeAgentGraph threeAgentCandidates threeAgentRate
          threeAgentInitialMoney 1 i ω
      have hm1_1_le : m1 1 ≤ 3 := by
        dsimp [m1]
        rw [moneyTrajectory_succ, hU0, moneyStep_singleton_right hadj01, moneyTrajectory_zero]
        nlinarith [hm0_0.2, hm0_1.1, hm0_1.2, hμ0.1, hμ0.2]
      have hm1_2_ge : 4 ≤ m1 2 := by
        dsimp [m1]
        rw [moneyTrajectory_succ, hU0,
          moneyStep_singleton_of_ne _ _ _ (by decide) (by decide), moneyTrajectory_zero]
        exact hm0_2.1
      have hstep :
          Z 1 - Z 2 =
            4 * (3 : ℝ) * threeAgentRate 1 ω * (1 - threeAgentRate 1 ω) *
              (m1 1 - m1 2) ^ 2 := by
        dsimp [Z, m1]
        change pairwiseSqDispersion m1 -
            pairwiseSqDispersion
              (moneyStep (threeAgentGraph 1) (threeAgentCandidates 1 ω) (threeAgentRate 1 ω) m1) = _
        rw [hU1]
        exact pairwiseSqDispersion_sub_moneyStep_singleton_eq_mul hadj12 (threeAgentRate 1 ω) m1
      have hsq : 1 ≤ (m1 1 - m1 2) ^ 2 := by nlinarith
      have hcoef : threeAgentRate 1 ω * (1 - threeAgentRate 1 ω) ≤ -(3 : ℝ) / 4 := by
        nlinarith [hμ1.1, hμ1.2]
      nlinarith
    exact ⟨fun hmono ↦ not_le_of_gt hZ01 (hmono (Nat.zero_le 1)),
      fun hanti ↦ not_le_of_gt hZ12 (hanti (Nat.le_succ 1))⟩
  intro hnull
  have hE0 : threeAgentMeasure E = 0 := measure_mono_null hsub hnull
  have hind := (IsMoneyExchange.iIndepFun_U
    (G := threeAgentGraph) (U := threeAgentCandidates) (μ := threeAgentRate)
    (m₀ := threeAgentInitialMoney) (d := threeAgentCredibility)
    (P := threeAgentMeasure)).indepFun (show (0 : ℕ) ≠ 1 by decide)
  have hprod :
      threeAgentMeasure E =
        threeAgentMeasure (threeAgentCandidates 0 ⁻¹' {{s(0, 1)}}) *
          threeAgentMeasure (threeAgentCandidates 1 ⁻¹' {{s(1, 2)}}) :=
    hind.measure_inter_preimage_eq_mul {{s(0, 1)}} {{s(1, 2)}}
      (measurableSet_singleton _) (measurableSet_singleton _)
  let aThird : I := ⟨1 / 3, by constructor <;> norm_num⟩
  let twoThirds : I := ⟨2 / 3, by constructor <;> norm_num⟩
  have h0_pos : threeAgentMeasure (threeAgentCandidates 0 ⁻¹' {{s(0, 1)}}) ≠ 0 := by
    have hsub0 : (fun ω : ThreeAgentSample ↦ ω (Sum.inr 0)) ⁻¹' Set.Iio aThird ⊆
        threeAgentCandidates 0 ⁻¹' {{s(0, 1)}} := by
      intro ω hω
      have hlt : (ω (Sum.inr 0) : ℝ) < 1 / 3 := hω
      rw [Set.mem_preimage, Set.mem_singleton_iff]
      unfold threeAgentCandidates threeAgentEdgeChoice
      simp only [hlt, ↓reduceIte]
    intro h0
    have hpre0 := measure_mono_null hsub0 h0
    rw [← Measure.map_apply (measurable_pi_apply (Sum.inr 0)) measurableSet_Iio,
      threeAgentMeasure,
      Measure.infinitePi_map_eval (fun _ : (Fin 3 ⊕ ℕ) ⊕ ℕ ↦ (volume : Measure I)) (Sum.inr 0),
      unitInterval.volume_Iio] at hpre0
    norm_num [aThird] at hpre0
  have h1_pos : threeAgentMeasure (threeAgentCandidates 1 ⁻¹' {{s(1, 2)}}) ≠ 0 := by
    have hsub1 : (fun ω : ThreeAgentSample ↦ ω (Sum.inr 1)) ⁻¹' Set.Ico aThird twoThirds ⊆
        threeAgentCandidates 1 ⁻¹' {{s(1, 2)}} := by
      intro ω hω
      rcases hω with ⟨hge, hlt⟩
      have hge' : ¬ ((ω (Sum.inr 1) : ℝ) < 1 / 3) := not_lt.mpr hge
      have hlt' : (ω (Sum.inr 1) : ℝ) < 2 / 3 := hlt
      rw [Set.mem_preimage, Set.mem_singleton_iff]
      unfold threeAgentCandidates threeAgentEdgeChoice
      simp only [hge', hlt', ↓reduceIte]
    intro h1
    have hpre1 := measure_mono_null hsub1 h1
    rw [← Measure.map_apply (measurable_pi_apply (Sum.inr 1)) measurableSet_Ico,
      threeAgentMeasure,
      Measure.infinitePi_map_eval (fun _ : (Fin 3 ⊕ ℕ) ⊕ ℕ ↦ (volume : Measure I)) (Sum.inr 1),
      unitInterval.volume_Ico] at hpre1
    norm_num [aThird, twoThirds] at hpre1
  rw [hprod] at hE0
  exact mul_ne_zero h0_pos h1_pos hE0

end ThreeAgentWitness

end Papers.arxiv_2307_02512
