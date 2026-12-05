module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kann and Michelle Feng, "A Repulsive
   Bounded-Confidence Model of Opinion Dynamics in Polarized Communities", arXiv:2301.02210 (v1),
   https://arxiv.org/abs/2301.02210v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Neighborhoods
public import Papers.arxiv_2301_02210.Defs
public import Papers.arxiv_2301_02210.SpreadMetrics
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Node Stabilization and Step-Averaging Reformulations

This module formalizes the first part of Section 4 of Claudia Kann and
Michelle Feng, *A Repulsive Bounded-Confidence Model of Opinion Dynamics in Polarized Communities*
(`arXiv:2301.02210v1`):

1. **Two-node stabilization (`ex_article.tex:163–195`)**: `twoNode_stabilizes` and
   `card_two_converges_and_span_le` prove via the four interaction regimes (disconnected, outside
   confidence, repulsive within confidence, attractive within confidence) that any two-node network
   stabilizes in one step and satisfies `opinionSpan xT ≤ max c (opinionSpan x₀)`.
2. **Active neighbor partition and averaging formula (`lemma:average`, )**:
   defines `posNeighbors` ($V_i^+$), `upperRepNeighbors` ($U_i$), `lowerRepNeighbors` ($L_i$), and
   `activeNeighbors`, proves pairwise disjointness and `repulsiveDenom` equality, derives
   `repulsiveStep_eq_average` and `repulsiveStep_eq_average_sum`, and specializes all sets to
   `SignedOpinionNetwork.completeRepulsive`.
3. **Group-averaging formula (`lemma:grouping`, `ex_article.tex:237–256`)**: defines `groupAvg`
   and proves `repulsiveStep_eq_grouping`.
4. **Purely attractive HK contrast**: proves `repulsiveStep_mem_Icc_of_repulsive_eq_bot` and
   `opinionSpan_repulsiveStep_le_of_repulsive_eq_bot`.

## Formalization Notes

None for the formalized statements; in the two-node repulsive case (`ex_article.tex:180–187`),
`twoNode_stabilizes` handles all orderings of `x₀ 0` and `x₀ 1` including the tied case
`x₀ 0 = x₀ 1` resolved by `scaledForce` using the vertex linear order.
-/

public section

namespace Papers.arxiv_2301_02210

open Filter
open scoped Topology

/-! ### Two-node stabilization and opinion-span bound -/

section TwoNode

private theorem card_two_stabilizes_aux {V : Type*} [Fintype V] [LinearOrder V]
    {v₀ v₁ : V} (hlt : v₀ < v₁) (huniv : ∀ v : V, v = v₀ ∨ v = v₁)
    (G : SignedOpinionNetwork V) {c : ℝ} (hc : 0 < c) (x₀ : V → ℝ) :
    ∃ xT : V → ℝ,
      (∀ t ≥ 1, repulsiveTrajectory G c x₀ t = xT) ∧
      Tendsto (repulsiveTrajectory G c x₀) atTop (𝓝 xT) ∧
      |xT v₀ - xT v₁| ≤ max c |x₀ v₀ - x₀ v₁| := by
  have hne : v₀ ≠ v₁ := hlt.ne
  have huniv_eq : (Finset.univ : Finset V) = {v₀, v₁} := by ext v; simp [huniv v]
  have hsum_two : ∀ f : V → ℝ, (∑ j : V, f j) = f v₀ + f v₁ := fun f ↦ by
    rw [huniv_eq, Finset.sum_pair hne]
  have htraj_step : ∀ x₁ : V → ℝ, repulsiveStep G c x₀ = x₁ →
      repulsiveStep G c x₁ = x₁ → ∀ t ≥ 1, repulsiveTrajectory G c x₀ t = x₁ := by
    intro x₁ h0 h1 t ht
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
    rw [repulsiveTrajectory_def, Function.iterate_succ_apply, ← repulsiveTrajectory_def, h0]
    exact repulsiveTrajectory_eq_const_of_fixed h1 k
  have hstep_fixed : ∀ (x : V → ℝ)
      (h01 : ∀ j, j ≠ v₀ → G.adjEntry v₀ j = 0 ∨ c ≤ |x j - x v₀|)
      (h10 : ∀ j, j ≠ v₁ → G.adjEntry v₁ j = 0 ∨ c ≤ |x j - x v₁|),
      repulsiveStep G c x = x := fun x h01 h10 ↦ by
    funext v; rcases huniv v with hv | hv <;> rw [hv]
    · exact repulsiveStep_eq_self_of_forall h01
    · exact repulsiveStep_eq_self_of_forall h10
  by_cases hadj0 : G.adjEntry v₀ v₁ = 0
  · have hfix : repulsiveStep G c x₀ = x₀ := hstep_fixed x₀
      (fun j hj ↦ Or.inl (by
        rcases huniv j with rfl | rfl <;> first | exact (hj rfl).elim | exact hadj0))
      (fun j hj ↦ Or.inl (by
        rcases huniv j with rfl | rfl
        · rw [G.adjEntry_symm, hadj0]
        · exact (hj rfl).elim))
    exact ⟨x₀, fun t _ ↦ repulsiveTrajectory_eq_const_of_fixed hfix t,
      tendsto_atTop_of_eventually_const (i₀ := 0) fun t _ ↦
        repulsiveTrajectory_eq_const_of_fixed hfix t,
      le_max_right _ _⟩
  · by_cases hfar : c ≤ |x₀ v₀ - x₀ v₁|
    · have hfar' : c ≤ |x₀ v₁ - x₀ v₀| := by simpa [abs_sub_comm] using hfar
      have hfix : repulsiveStep G c x₀ = x₀ := hstep_fixed x₀
        (fun j hj ↦ Or.inr (by
          rcases huniv j with rfl | rfl <;> first | exact (hj rfl).elim | exact hfar'))
        (fun j hj ↦ Or.inr (by
          rcases huniv j with rfl | rfl <;> first | exact hfar | exact (hj rfl).elim))
      exact ⟨x₀, fun t _ ↦ repulsiveTrajectory_eq_const_of_fixed hfix t,
        tendsto_atTop_of_eventually_const (i₀ := 0) fun t _ ↦
          repulsiveTrajectory_eq_const_of_fixed hfix t,
        le_max_right _ _⟩
    · have hclose : |x₀ v₀ - x₀ v₁| < c := lt_of_not_ge hfar
      have hclose' : |x₀ v₁ - x₀ v₀| < c := by simpa [abs_sub_comm] using hclose
      rcases G.adjEntry_cases v₀ v₁ with h1 | hm1 | h0
      · have ha01 : G.attractive.Adj v₀ v₁ := (G.adjEntry_eq_one_iff.mp h1).resolve_left hne
        have h1' : G.adjEntry v₁ v₀ = 1 := G.adjEntry_of_attractive_adj ha01.symm
        have hden0 : repulsiveDenom G c x₀ v₀ = 2 := by
          rw [repulsiveDenom_def, hsum_two]; simp [hc, hclose', h1]; norm_num
        have hden1 : repulsiveDenom G c x₀ v₁ = 2 := by
          rw [repulsiveDenom_def, hsum_two]; simp [hc, hclose, h1']; norm_num
        have hsf01 := scaledForce_eq_sub_of_nonneg (c := c) (x := x₀) (by rw [h1]; norm_num)
        have hsf10 := scaledForce_eq_sub_of_nonneg (c := c) (x := x₀) (by rw [h1']; norm_num)
        let x₁ := repulsiveStep G c x₀
        have hx₁0 : x₁ v₀ = (x₀ v₀ + x₀ v₁) / 2 := by
          dsimp [x₁]; rw [repulsiveStep_def, hsum_two, hden0]; simp [hc, hclose', h1, hsf01]; ring
        have hx₁1 : x₁ v₁ = (x₀ v₀ + x₀ v₁) / 2 := by
          dsimp [x₁]; rw [repulsiveStep_def, hsum_two, hden1]; simp [hc, hclose, h1', hsf10]; ring
        have heq : x₁ v₀ = x₁ v₁ := hx₁0.trans hx₁1.symm
        have hfix : repulsiveStep G c x₁ = x₁ := by
          funext v; rcases huniv v with h | h <;> rw [h, repulsiveStep_def, hsum_two]
          · have hsf : scaledForce G c x₁ v₀ v₁ = 0 := by
              rw [scaledForce_eq_sub_of_nonneg (by rw [h1]; norm_num), heq, sub_self]
            simp [hc, hsf]
          · have hsf : scaledForce G c x₁ v₁ v₀ = 0 := by
              rw [scaledForce_eq_sub_of_nonneg (by rw [h1']; norm_num), heq, sub_self]
            simp [hc, hsf]
        have ht := htraj_step x₁ rfl hfix
        refine ⟨x₁, ht, tendsto_atTop_of_eventually_const (i₀ := 1) ht, ?_⟩
        rw [heq, sub_self, abs_zero]
        exact le_max_of_le_left hc.le
      · have hr01 : G.repulsive.Adj v₀ v₁ := G.adjEntry_eq_neg_one_iff.mp hm1
        have hr10 : G.repulsive.Adj v₁ v₀ := hr01.symm
        have hm1' : G.adjEntry v₁ v₀ = -1 := G.adjEntry_of_repulsive_adj hr10
        have hden0 : repulsiveDenom G c x₀ v₀ = 2 := by
          rw [repulsiveDenom_def, hsum_two]; simp [hc, hclose', hm1]; norm_num
        have hden1 : repulsiveDenom G c x₀ v₁ = 2 := by
          rw [repulsiveDenom_def, hsum_two]; simp [hc, hclose, hm1']; norm_num
        let x₁ := repulsiveStep G c x₀
        have hstep0 : x₁ v₀ = x₀ v₀ - scaledForce G c x₀ v₀ v₁ / 2 := by
          dsimp [x₁]; rw [repulsiveStep_def, hsum_two, hden0]; simp [hc, hclose', hm1]; ring
        have hstep1 : x₁ v₁ = x₀ v₁ - scaledForce G c x₀ v₁ v₀ / 2 := by
          dsimp [x₁]; rw [repulsiveStep_def, hsum_two, hden1]; simp [hc, hclose, hm1']; ring
        have hgap : |x₁ v₀ - x₁ v₁| = c := by
          rcases lt_trichotomy (x₀ v₀) (x₀ v₁) with hlt_x | heq_x | hgt_x
          · have hp : 0 < x₀ v₁ - x₀ v₀ := sub_pos.mpr hlt_x
            have hlt' : x₀ v₁ - x₀ v₀ < c := by simpa [abs_of_pos hp] using hclose'
            have hsf01 : scaledForce G c x₀ v₀ v₁ = c - (x₀ v₁ - x₀ v₀) := by
              rw [scaledForce_eq_of_repulsive_lt hr01 hlt_x, abs_of_pos hp,
                abs_of_pos (sub_pos.mpr hlt')]
            have hsf10 : scaledForce G c x₀ v₁ v₀ = -(c - (x₀ v₁ - x₀ v₀)) := by
              rw [scaledForce_eq_of_repulsive_gt hr10 hlt_x, abs_sub_comm (x₀ v₀) (x₀ v₁),
                abs_of_pos hp, abs_of_pos (sub_pos.mpr hlt')]
            have hd : x₁ v₁ - x₁ v₀ = c := by linarith
            rw [abs_sub_comm, hd, abs_of_pos hc]
          · have hsf01 := scaledForce_eq_of_repulsive_eq_lt (c := c) hr01 heq_x.symm hlt
            have hsf10 := scaledForce_eq_of_repulsive_eq_gt (c := c) hr10 heq_x hlt
            have hd : x₁ v₁ - x₁ v₀ = c := by linarith
            rw [abs_sub_comm, hd, abs_of_pos hc]
          · have hp : 0 < x₀ v₀ - x₀ v₁ := sub_pos.mpr hgt_x
            have hlt' : x₀ v₀ - x₀ v₁ < c := by simpa [abs_of_pos hp] using hclose
            have hsf01 : scaledForce G c x₀ v₀ v₁ = -(c - (x₀ v₀ - x₀ v₁)) := by
              rw [scaledForce_eq_of_repulsive_gt hr01 hgt_x, abs_sub_comm (x₀ v₁) (x₀ v₀),
                abs_of_pos hp, abs_of_pos (sub_pos.mpr hlt')]
            have hsf10 : scaledForce G c x₀ v₁ v₀ = c - (x₀ v₀ - x₀ v₁) := by
              rw [scaledForce_eq_of_repulsive_lt hr10 hgt_x, abs_of_pos hp,
                abs_of_pos (sub_pos.mpr hlt')]
            have hd : x₁ v₀ - x₁ v₁ = c := by linarith
            rw [hd, abs_of_pos hc]
        have hgap' : |x₁ v₁ - x₁ v₀| = c := by rwa [abs_sub_comm]
        have hfix : repulsiveStep G c x₁ = x₁ := hstep_fixed x₁
          (fun j hj ↦ Or.inr (by
            rcases huniv j with rfl | rfl <;> first | exact (hj rfl).elim | exact hgap'.ge))
          (fun j hj ↦ Or.inr (by
            rcases huniv j with rfl | rfl <;> first | exact hgap.ge | exact (hj rfl).elim))
        have ht := htraj_step x₁ rfl hfix
        refine ⟨x₁, ht, tendsto_atTop_of_eventually_const (i₀ := 1) ht, ?_⟩
        rw [hgap]
        exact le_max_left _ _
      · exact (hadj0 h0).elim

/-- **Section 4 Proposition (`ex_article.tex:163–168`)**: Any two-node signed opinion network
`G : SignedOpinionNetwork (Fin 2)` with positive confidence bound `0 < c` stabilizes in a single
step to a limiting opinion vector `xT` satisfying `|xT 0 - xT 1| ≤ max c |x₀ 0 - x₀ 1|`. -/
theorem twoNode_stabilizes (G : SignedOpinionNetwork (Fin 2)) {c : ℝ} (hc : 0 < c)
    (x₀ : Fin 2 → ℝ) :
    ∃ xT : Fin 2 → ℝ,
      (∀ t ≥ 1, repulsiveTrajectory G c x₀ t = xT) ∧
      Tendsto (repulsiveTrajectory G c x₀) atTop (𝓝 xT) ∧
      |xT 0 - xT 1| ≤ max c |x₀ 0 - x₀ 1| :=
  card_two_stabilizes_aux (v₀ := (0 : Fin 2)) (v₁ := (1 : Fin 2)) (by decide)
    (fun v ↦ by fin_cases v <;> simp) G hc x₀

/-- General two-node convergence and span bound on any two-element linearly ordered vertex set
`V` (`Fintype.card V = 2`): `repulsiveTrajectory G c x₀` converges to a limiting opinion profile
`xT` with `opinionSpan xT ≤ max c (opinionSpan x₀)`. -/
theorem card_two_converges_and_span_le {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (hcard : Fintype.card V = 2) (G : SignedOpinionNetwork V) {c : ℝ} (hc : 0 < c)
    (x₀ : V → ℝ) :
    ∃ xT : V → ℝ,
      Tendsto (repulsiveTrajectory G c x₀) atTop (𝓝 xT) ∧
      opinionSpan xT ≤ max c (opinionSpan x₀) := by
  let v₀ : V := Finset.univ.min' Finset.univ_nonempty
  let v₁ : V := Finset.univ.max' Finset.univ_nonempty
  have hv_le : v₀ ≤ v₁ := Finset.min'_le _ _ (Finset.max'_mem _ _)
  have hne : v₀ ≠ v₁ := by
    intro heq
    have hsub : (Finset.univ : Finset V) ⊆ {v₀} := fun v _ ↦ by
      have h1 : v₀ ≤ v := Finset.min'_le _ v (Finset.mem_univ v)
      have h2 : v ≤ v₀ := heq ▸ Finset.le_max' _ v (Finset.mem_univ v)
      exact Finset.mem_singleton.mpr (le_antisymm h2 h1)
    have hle : Fintype.card V ≤ 1 := by simpa using Finset.card_le_card hsub
    omega
  have hpair : ({v₀, v₁} : Finset V) = Finset.univ := by
    refine Finset.eq_univ_of_card {v₀, v₁} ?_
    rw [Finset.card_pair hne, hcard]
  have huniv : ∀ v : V, v = v₀ ∨ v = v₁ := fun v ↦ by
    have hv : v ∈ ({v₀, v₁} : Finset V) := hpair.symm ▸ Finset.mem_univ v
    simpa [Finset.mem_insert, Finset.mem_singleton] using hv
  have hspan : ∀ x : V → ℝ, opinionSpan x = |x v₀ - x v₁| := fun x ↦ by
    have hsup : Finset.univ.sup' Finset.univ_nonempty x = max (x v₀) (x v₁) := by
      refine le_antisymm (Finset.sup'_le _ _ fun v _ ↦ ?_)
        (max_le (Finset.le_sup' x (Finset.mem_univ v₀)) (Finset.le_sup' x (Finset.mem_univ v₁)))
      rcases huniv v with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hinf : Finset.univ.inf' Finset.univ_nonempty x = min (x v₀) (x v₁) := by
      refine le_antisymm
        (le_min (Finset.inf'_le x (Finset.mem_univ v₀)) (Finset.inf'_le x (Finset.mem_univ v₁)))
        (Finset.le_inf' _ _ fun v _ ↦ ?_)
      rcases huniv v with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    rw [opinionSpan_def, hsup, hinf]
    rcases le_total (x v₀) (x v₁) with h | h
    · rw [max_eq_right h, min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
  obtain ⟨xT, _, htend, hbd⟩ := card_two_stabilizes_aux (lt_of_le_of_ne hv_le hne) huniv G hc x₀
  exact ⟨xT, htend, by simpa [hspan] using hbd⟩

end TwoNode

/-! ### Active neighbor sets and step-averaging formula (`lemma:average`) -/

section NeighborSets

variable {V : Type*}

/-- Positive active neighbor set $V_i^+(t) = \{j \in V : A_{ij} = 1 \text{ and } |x_j - x_i| < c\}$.
-/
noncomputable def posNeighbors [Fintype V] (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ)
    (i : V) : Finset V :=
  @Finset.filter V (fun j ↦ G.adjEntry i j = 1 ∧ |x j - x i| < c)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `posNeighbors`. -/
theorem posNeighbors_def [Fintype V] (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i : V) :
    posNeighbors G c x i =
      @Finset.filter V (fun j ↦ G.adjEntry i j = 1 ∧ |x j - x i| < c)
        (Classical.decPred _) Finset.univ := by
  unfold posNeighbors
  rfl

@[simp, grind =]
theorem mem_posNeighbors_iff [Fintype V] {G : SignedOpinionNetwork V} {c : ℝ} {x : V → ℝ}
    {i j : V} :
    j ∈ posNeighbors G c x i ↔ (i = j ∨ G.attractive.Adj i j) ∧ |x j - x i| < c := by
  rw [posNeighbors_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp [SignedOpinionNetwork.adjEntry_eq_one_iff]

/-- Membership characterization of `posNeighbors` directly in terms of `G.adjEntry i j = 1`. -/
theorem mem_posNeighbors_iff_adjEntry [Fintype V] {G : SignedOpinionNetwork V} {c : ℝ}
    {x : V → ℝ} {i j : V} :
    j ∈ posNeighbors G c x i ↔ G.adjEntry i j = 1 ∧ |x j - x i| < c := by
  rw [mem_posNeighbors_iff, SignedOpinionNetwork.adjEntry_eq_one_iff]

/-- Self-loop membership `i ∈ posNeighbors G c x i` for positive confidence bound `0 < c`. -/
theorem self_mem_posNeighbors [Fintype V] (G : SignedOpinionNetwork V) {c : ℝ} (hc : 0 < c)
    (x : V → ℝ) (i : V) : i ∈ posNeighbors G c x i := by
  simp [hc]

/-- Upper repulsive active neighbor set $U_i(t)$ of nodes `j` repelling `i` downward:
`A_{ij} = -1` and either `0 < x j - x i < c` or `(x j = x i ∧ i < j)`. -/
noncomputable def upperRepNeighbors [LinearOrder V] [Fintype V] (G : SignedOpinionNetwork V)
    (c : ℝ) (x : V → ℝ) (i : V) : Finset V :=
  @Finset.filter V
    (fun j ↦ G.adjEntry i j = -1 ∧ ((x i < x j ∧ x j - x i < c) ∨ (x j = x i ∧ i < j)))
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `upperRepNeighbors`. -/
theorem upperRepNeighbors_def [LinearOrder V] [Fintype V] (G : SignedOpinionNetwork V) (c : ℝ)
    (x : V → ℝ) (i : V) :
    upperRepNeighbors G c x i =
      @Finset.filter V
        (fun j ↦ G.adjEntry i j = -1 ∧ ((x i < x j ∧ x j - x i < c) ∨ (x j = x i ∧ i < j)))
        (Classical.decPred _) Finset.univ := by
  unfold upperRepNeighbors
  rfl

@[simp, grind =]
theorem mem_upperRepNeighbors_iff [LinearOrder V] [Fintype V] {G : SignedOpinionNetwork V}
    {c : ℝ} {x : V → ℝ} {i j : V} :
    j ∈ upperRepNeighbors G c x i ↔
      G.repulsive.Adj i j ∧ ((x i < x j ∧ x j - x i < c) ∨ (x j = x i ∧ i < j)) := by
  rw [upperRepNeighbors_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp [SignedOpinionNetwork.adjEntry_eq_neg_one_iff]

/-- Membership characterization of `upperRepNeighbors` in terms of `G.adjEntry i j = -1`. -/
theorem mem_upperRepNeighbors_iff_adjEntry [LinearOrder V] [Fintype V]
    {G : SignedOpinionNetwork V} {c : ℝ} {x : V → ℝ} {i j : V} :
    j ∈ upperRepNeighbors G c x i ↔
      G.adjEntry i j = -1 ∧ ((x i < x j ∧ x j - x i < c) ∨ (x j = x i ∧ i < j)) := by
  rw [mem_upperRepNeighbors_iff, SignedOpinionNetwork.adjEntry_eq_neg_one_iff]

/-- Lower repulsive active neighbor set $L_i(t)$ of nodes `j` repelling `i` upward:
`A_{ij} = -1` and either `0 < x i - x j < c` or `(x j = x i ∧ j < i)`. -/
noncomputable def lowerRepNeighbors [LinearOrder V] [Fintype V] (G : SignedOpinionNetwork V)
    (c : ℝ) (x : V → ℝ) (i : V) : Finset V :=
  @Finset.filter V
    (fun j ↦ G.adjEntry i j = -1 ∧ ((x j < x i ∧ x i - x j < c) ∨ (x j = x i ∧ j < i)))
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `lowerRepNeighbors`. -/
theorem lowerRepNeighbors_def [LinearOrder V] [Fintype V] (G : SignedOpinionNetwork V) (c : ℝ)
    (x : V → ℝ) (i : V) :
    lowerRepNeighbors G c x i =
      @Finset.filter V
        (fun j ↦ G.adjEntry i j = -1 ∧ ((x j < x i ∧ x i - x j < c) ∨ (x j = x i ∧ j < i)))
        (Classical.decPred _) Finset.univ := by
  unfold lowerRepNeighbors
  rfl

@[simp, grind =]
theorem mem_lowerRepNeighbors_iff [LinearOrder V] [Fintype V] {G : SignedOpinionNetwork V}
    {c : ℝ} {x : V → ℝ} {i j : V} :
    j ∈ lowerRepNeighbors G c x i ↔
      G.repulsive.Adj i j ∧ ((x j < x i ∧ x i - x j < c) ∨ (x j = x i ∧ j < i)) := by
  rw [lowerRepNeighbors_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  simp [SignedOpinionNetwork.adjEntry_eq_neg_one_iff]

/-- Membership characterization of `lowerRepNeighbors` in terms of `G.adjEntry i j = -1`. -/
theorem mem_lowerRepNeighbors_iff_adjEntry [LinearOrder V] [Fintype V]
    {G : SignedOpinionNetwork V} {c : ℝ} {x : V → ℝ} {i j : V} :
    j ∈ lowerRepNeighbors G c x i ↔
      G.adjEntry i j = -1 ∧ ((x j < x i ∧ x i - x j < c) ∨ (x j = x i ∧ j < i)) := by
  rw [mem_lowerRepNeighbors_iff, SignedOpinionNetwork.adjEntry_eq_neg_one_iff]

/-- Combined set of active neighbors $V_i^+(t) \cup U_i(t) \cup L_i(t)$. -/
noncomputable def activeNeighbors [LinearOrder V] [Fintype V] (G : SignedOpinionNetwork V)
    (c : ℝ) (x : V → ℝ) (i : V) : Finset V :=
  posNeighbors G c x i ∪ upperRepNeighbors G c x i ∪ lowerRepNeighbors G c x i

/-- Definitional expansion of `activeNeighbors`. -/
theorem activeNeighbors_def [LinearOrder V] [Fintype V] (G : SignedOpinionNetwork V) (c : ℝ)
    (x : V → ℝ) (i : V) :
    activeNeighbors G c x i =
      posNeighbors G c x i ∪ upperRepNeighbors G c x i ∪ lowerRepNeighbors G c x i := by
  unfold activeNeighbors
  rfl

/-- Membership characterization of `activeNeighbors`. -/
theorem mem_activeNeighbors_iff [LinearOrder V] [Fintype V] {G : SignedOpinionNetwork V} {c : ℝ}
    {x : V → ℝ} {i j : V} :
    j ∈ activeNeighbors G c x i ↔
      j ∈ posNeighbors G c x i ∨ j ∈ upperRepNeighbors G c x i ∨
        j ∈ lowerRepNeighbors G c x i := by
  rw [activeNeighbors_def]
  simp [Finset.mem_union]

section DisjointAndAverage

variable [LinearOrder V] [Fintype V]

/-- `posNeighbors` and `upperRepNeighbors` are disjoint. -/
theorem disjoint_posNeighbors_upperRepNeighbors (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ)
    (i : V) : Disjoint (posNeighbors G c x i) (upperRepNeighbors G c x i) := by
  refine Finset.disjoint_left.mpr fun j hp hu ↦ ?_
  rw [mem_posNeighbors_iff_adjEntry] at hp
  rw [mem_upperRepNeighbors_iff_adjEntry] at hu
  linarith [hp.1, hu.1]

/-- `posNeighbors` and `lowerRepNeighbors` are disjoint. -/
theorem disjoint_posNeighbors_lowerRepNeighbors (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ)
    (i : V) : Disjoint (posNeighbors G c x i) (lowerRepNeighbors G c x i) := by
  refine Finset.disjoint_left.mpr fun j hp hl ↦ ?_
  rw [mem_posNeighbors_iff_adjEntry] at hp
  rw [mem_lowerRepNeighbors_iff_adjEntry] at hl
  linarith [hp.1, hl.1]

/-- `upperRepNeighbors` and `lowerRepNeighbors` are disjoint. -/
theorem disjoint_upperRepNeighbors_lowerRepNeighbors (G : SignedOpinionNetwork V) (c : ℝ)
    (x : V → ℝ) (i : V) : Disjoint (upperRepNeighbors G c x i) (lowerRepNeighbors G c x i) := by
  refine Finset.disjoint_left.mpr fun j hu hl ↦ ?_
  rw [mem_upperRepNeighbors_iff] at hu
  rw [mem_lowerRepNeighbors_iff] at hl
  rcases hu.2 with ⟨hxi, _⟩ | ⟨heq, hij⟩ <;> rcases hl.2 with ⟨hxj, _⟩ | ⟨heq', hji⟩
  · exact lt_asymm hxi hxj
  · linarith
  · linarith
  · exact lt_asymm hij hji

/-- For `0 < c`, every vertex in `upperRepNeighbors` lies strictly within confidence
`|x j - x i| < c`. -/
theorem abs_sub_lt_of_mem_upperRepNeighbors {G : SignedOpinionNetwork V} {c : ℝ} (hc : 0 < c)
    {x : V → ℝ} {i j : V} (hj : j ∈ upperRepNeighbors G c x i) : |x j - x i| < c := by
  rw [mem_upperRepNeighbors_iff] at hj
  rcases hj.2 with ⟨hxi, hlt⟩ | ⟨heq, _⟩
  · rwa [abs_of_pos (sub_pos.mpr hxi)]
  · simpa [heq] using hc

/-- For `0 < c`, every vertex in `lowerRepNeighbors` lies strictly within confidence
`|x j - x i| < c`. -/
theorem abs_sub_lt_of_mem_lowerRepNeighbors {G : SignedOpinionNetwork V} {c : ℝ} (hc : 0 < c)
    {x : V → ℝ} {i j : V} (hj : j ∈ lowerRepNeighbors G c x i) : |x j - x i| < c := by
  rw [mem_lowerRepNeighbors_iff] at hj
  rcases hj.2 with ⟨hxj, hlt⟩ | ⟨heq, _⟩
  · rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hxj)]
  · simpa [heq] using hc

/-- For `0 < c`, `j ∈ activeNeighbors G c x i` iff `G.adjEntry i j ≠ 0` and `|x j - x i| < c`. -/
theorem mem_activeNeighbors_iff_of_pos {G : SignedOpinionNetwork V} {c : ℝ} (hc : 0 < c)
    {x : V → ℝ} {i j : V} :
    j ∈ activeNeighbors G c x i ↔ G.adjEntry i j ≠ 0 ∧ |x j - x i| < c := by
  constructor
  · intro hj
    rcases mem_activeNeighbors_iff.mp hj with hp | hu | hl
    · rw [mem_posNeighbors_iff_adjEntry] at hp
      exact ⟨by rw [hp.1]; norm_num, hp.2⟩
    · have hadj := (mem_upperRepNeighbors_iff_adjEntry.mp hu).1
      exact ⟨by rw [hadj]; norm_num, abs_sub_lt_of_mem_upperRepNeighbors hc hu⟩
    · have hadj := (mem_lowerRepNeighbors_iff_adjEntry.mp hl).1
      exact ⟨by rw [hadj]; norm_num, abs_sub_lt_of_mem_lowerRepNeighbors hc hl⟩
  · rintro ⟨hne, hlt⟩
    rw [mem_activeNeighbors_iff]
    rcases G.adjEntry_cases i j with h1 | hm1 | h0
    · exact Or.inl (mem_posNeighbors_iff_adjEntry.mpr ⟨h1, hlt⟩)
    · have hr : G.repulsive.Adj i j := G.adjEntry_eq_neg_one_iff.mp hm1
      have hij : i ≠ j := G.repulsive.ne_of_adj hr
      rcases lt_trichotomy (x i) (x j) with hxi | heq | hxj
      · refine Or.inr (Or.inl (mem_upperRepNeighbors_iff_adjEntry.mpr ⟨hm1, Or.inl ⟨hxi, ?_⟩⟩))
        rwa [abs_of_pos (sub_pos.mpr hxi)] at hlt
      · rcases lt_or_gt_of_ne hij with hlt_id | hgt_id
        · exact Or.inr (Or.inl (mem_upperRepNeighbors_iff_adjEntry.mpr
            ⟨hm1, Or.inr ⟨heq.symm, hlt_id⟩⟩))
        · exact Or.inr (Or.inr (mem_lowerRepNeighbors_iff_adjEntry.mpr
            ⟨hm1, Or.inr ⟨heq.symm, hgt_id⟩⟩))
      · refine Or.inr (Or.inr (mem_lowerRepNeighbors_iff_adjEntry.mpr ⟨hm1, Or.inl ⟨hxj, ?_⟩⟩))
        rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hxj)] at hlt
    · exact (hne h0).elim

private theorem sum_filter_abs_sub_lt_eq_active (G : SignedOpinionNetwork V) {c : ℝ} (hc : 0 < c)
    (x : V → ℝ) (i : V) (f : V → ℝ) (hf0 : ∀ j, G.adjEntry i j = 0 → f j = 0) :
    (∑ j : V, if |x j - x i| < c then f j else 0) = ∑ j ∈ activeNeighbors G c x i, f j := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hna ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, ((mem_activeNeighbors_iff_of_pos hc).mp hj).2⟩
  · rw [Finset.mem_filter] at hj
    by_cases hadj : G.adjEntry i j = 0
    · exact hf0 j hadj
    · exact (hna ((mem_activeNeighbors_iff_of_pos hc).mpr ⟨hadj, hj.2⟩)).elim

/-- The cardinality of `activeNeighbors G c x i` is the sum of the cardinalities of
`posNeighbors`, `upperRepNeighbors`, and `lowerRepNeighbors`. -/
theorem card_activeNeighbors (G : SignedOpinionNetwork V) (c : ℝ) (x : V → ℝ) (i : V) :
    (activeNeighbors G c x i).card =
      (posNeighbors G c x i).card +
        (upperRepNeighbors G c x i).card +
        (lowerRepNeighbors G c x i).card := by
  rw [activeNeighbors_def,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨disjoint_posNeighbors_lowerRepNeighbors G c x i,
        disjoint_upperRepNeighbors_lowerRepNeighbors G c x i⟩),
    Finset.card_union_of_disjoint (disjoint_posNeighbors_upperRepNeighbors G c x i)]

/-- For `0 < c`, `repulsiveDenom G c x i` equals `#V_i^+ + #U_i + #L_i`. -/
theorem repulsiveDenom_eq_card_sum (G : SignedOpinionNetwork V) {c : ℝ} (hc : 0 < c)
    (x : V → ℝ) (i : V) :
    repulsiveDenom G c x i =
      ((posNeighbors G c x i).card : ℝ) +
        ((upperRepNeighbors G c x i).card : ℝ) +
        ((lowerRepNeighbors G c x i).card : ℝ) := by
  have hcast : ((activeNeighbors G c x i).card : ℝ) =
      ((posNeighbors G c x i).card : ℝ) +
        ((upperRepNeighbors G c x i).card : ℝ) +
        ((lowerRepNeighbors G c x i).card : ℝ) := by
    exact_mod_cast card_activeNeighbors G c x i
  rw [← hcast, repulsiveDenom_def,
    sum_filter_abs_sub_lt_eq_active G hc x i _ (fun j hj ↦ by simp [hj])]
  have hones : (∑ j ∈ activeNeighbors G c x i, |(G.adjEntry i j : ℝ)|) =
      ∑ _j ∈ activeNeighbors G c x i, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases G.adjEntry_cases i j with h1 | hm1 | h0
    · simp [h1]
    · simp [hm1]
    · exact ((mem_activeNeighbors_iff_of_pos hc).mp hj |>.1 h0).elim
  rw [hones, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- For `0 < c`, the cardinality sum `#V_i^+ + #U_i + #L_i` is strictly positive. -/
theorem card_sum_pos (G : SignedOpinionNetwork V) {c : ℝ} (hc : 0 < c) (x : V → ℝ) (i : V) :
    0 < ((posNeighbors G c x i).card : ℝ) +
      ((upperRepNeighbors G c x i).card : ℝ) +
      ((lowerRepNeighbors G c x i).card : ℝ) := by
  rw [← repulsiveDenom_eq_card_sum G hc x i]
  exact repulsiveDenom_pos G hc x i

/-- **Lemma `lemma:average` (`ex_article.tex:201–214`, )**: for `0 < c`,
`repulsiveStep G c x i` equals the uniform average of `x j` over `posNeighbors`, `x j - c` over
`upperRepNeighbors`, and `x j + c` over `lowerRepNeighbors`. -/
theorem repulsiveStep_eq_average (G : SignedOpinionNetwork V) {c : ℝ} (hc : 0 < c)
    (x : V → ℝ) (i : V) :
    repulsiveStep G c x i =
      (∑ j ∈ posNeighbors G c x i, x j +
        ∑ j ∈ upperRepNeighbors G c x i, (x j - c) +
        ∑ j ∈ lowerRepNeighbors G c x i, (x j + c)) /
        (((posNeighbors G c x i).card : ℝ) +
          ((upperRepNeighbors G c x i).card : ℝ) +
          ((lowerRepNeighbors G c x i).card : ℝ)) := by
  let D : ℝ := ((posNeighbors G c x i).card : ℝ) +
    ((upperRepNeighbors G c x i).card : ℝ) +
    ((lowerRepNeighbors G c x i).card : ℝ)
  have hD_pos : 0 < D := card_sum_pos G hc x i
  have hden : repulsiveDenom G c x i = D := repulsiveDenom_eq_card_sum G hc x i
  have hnum : (∑ j : V, if |x j - x i| < c then (G.adjEntry i j : ℝ) * scaledForce G c x i j
      else 0) =
      (∑ j ∈ posNeighbors G c x i, (x j - x i)) +
        (∑ j ∈ upperRepNeighbors G c x i, ((x j - c) - x i)) +
        (∑ j ∈ lowerRepNeighbors G c x i, ((x j + c) - x i)) := by
    rw [sum_filter_abs_sub_lt_eq_active G hc x i _ (fun j hj ↦ by simp [hj]), activeNeighbors_def,
      Finset.sum_union (Finset.disjoint_union_left.mpr
        ⟨disjoint_posNeighbors_lowerRepNeighbors G c x i,
          disjoint_upperRepNeighbors_lowerRepNeighbors G c x i⟩),
      Finset.sum_union (disjoint_posNeighbors_upperRepNeighbors G c x i)]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have h1 : G.adjEntry i j = 1 := (mem_posNeighbors_iff_adjEntry.mp hj).1
        rw [h1, Int.cast_one, one_mul, scaledForce_eq_sub_of_nonneg (by rw [h1]; norm_num)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨hr, hcond⟩ := mem_upperRepNeighbors_iff.mp hj
        rw [G.adjEntry_of_repulsive_adj hr, Int.cast_neg, Int.cast_one]
        rcases hcond with ⟨hxi, hlt⟩ | ⟨heq, hij⟩
        · rw [scaledForce_eq_of_repulsive_lt hr hxi, abs_of_pos (sub_pos.mpr hxi),
            abs_of_pos (sub_pos.mpr hlt)]
          ring
        · rw [scaledForce_eq_of_repulsive_eq_lt hr heq hij, heq]
          ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hr, hcond⟩ := mem_lowerRepNeighbors_iff.mp hj
      rw [G.adjEntry_of_repulsive_adj hr, Int.cast_neg, Int.cast_one]
      rcases hcond with ⟨hxj, hlt⟩ | ⟨heq, hji⟩
      · rw [scaledForce_eq_of_repulsive_gt hr hxj, abs_sub_comm (x j) (x i),
          abs_of_pos (sub_pos.mpr hxj), abs_of_pos (sub_pos.mpr hlt)]
        ring
      · rw [scaledForce_eq_of_repulsive_eq_gt hr heq hji, heq]
        ring
  rw [repulsiveStep_def, hden, hnum]
  have hrearr :
      (∑ j ∈ posNeighbors G c x i, (x j - x i)) +
        (∑ j ∈ upperRepNeighbors G c x i, ((x j - c) - x i)) +
        (∑ j ∈ lowerRepNeighbors G c x i, ((x j + c) - x i)) =
      (∑ j ∈ posNeighbors G c x i, x j +
        ∑ j ∈ upperRepNeighbors G c x i, (x j - c) +
        ∑ j ∈ lowerRepNeighbors G c x i, (x j + c)) - D * x i := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, D]
    ring
  rw [hrearr, sub_div, mul_div_cancel_left₀ _ hD_pos.ne']
  ring

/-- Combined-sum form of `repulsiveStep_eq_average`: sums `x j` over `activeNeighbors` and collects
the `± c` repulsion offsets into `(#L_i - #U_i) * c`. -/
theorem repulsiveStep_eq_average_sum (G : SignedOpinionNetwork V) {c : ℝ} (hc : 0 < c)
    (x : V → ℝ) (i : V) :
    repulsiveStep G c x i =
      (∑ j ∈ activeNeighbors G c x i, x j +
        (((lowerRepNeighbors G c x i).card : ℝ) -
          ((upperRepNeighbors G c x i).card : ℝ)) * c) /
        (((posNeighbors G c x i).card : ℝ) +
          ((upperRepNeighbors G c x i).card : ℝ) +
          ((lowerRepNeighbors G c x i).card : ℝ)) := by
  rw [repulsiveStep_eq_average G hc x i]
  congr 1
  rw [activeNeighbors_def,
    Finset.sum_union (Finset.disjoint_union_left.mpr
      ⟨disjoint_posNeighbors_lowerRepNeighbors G c x i,
        disjoint_upperRepNeighbors_lowerRepNeighbors G c x i⟩),
    Finset.sum_union (disjoint_posNeighbors_upperRepNeighbors G c x i),
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-! #### Specialization to `SignedOpinionNetwork.completeRepulsive` -/

omit [LinearOrder V] in
/-- On `completeRepulsive V` with `0 < c`, `posNeighbors` reduces to `{i}`. -/
theorem posNeighbors_completeRepulsive {c : ℝ} (hc : 0 < c) (x : V → ℝ) (i : V) :
    posNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i = {i} := by
  ext j
  simp only [mem_posNeighbors_iff, SignedOpinionNetwork.completeRepulsive_attractive,
    SimpleGraph.bot_adj, or_false, Finset.mem_singleton]
  exact ⟨fun ⟨h, _⟩ ↦ h.symm, fun h ↦ ⟨h.symm, by simpa [h] using hc⟩⟩

/-- Membership characterization of `upperRepNeighbors` on `completeRepulsive V`. -/
theorem mem_upperRepNeighbors_completeRepulsive_iff {c : ℝ} {x : V → ℝ} {i j : V} :
    j ∈ upperRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i ↔
      (x i < x j ∧ x j - x i < c) ∨ (x j = x i ∧ i < j) := by
  rw [mem_upperRepNeighbors_iff, SignedOpinionNetwork.completeRepulsive_repulsive,
    SimpleGraph.top_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
  rcases h with ⟨hxi, _⟩ | ⟨_, hij⟩
  · exact fun hij ↦ by subst hij; exact lt_irrefl _ hxi
  · exact hij.ne

/-- Membership characterization of `lowerRepNeighbors` on `completeRepulsive V`. -/
theorem mem_lowerRepNeighbors_completeRepulsive_iff {c : ℝ} {x : V → ℝ} {i j : V} :
    j ∈ lowerRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i ↔
      (x j < x i ∧ x i - x j < c) ∨ (x j = x i ∧ j < i) := by
  rw [mem_lowerRepNeighbors_iff, SignedOpinionNetwork.completeRepulsive_repulsive,
    SimpleGraph.top_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
  rcases h with ⟨hxj, _⟩ | ⟨_, hji⟩
  · exact fun hij ↦ by subst hij; exact lt_irrefl _ hxj
  · exact hji.ne'

/-- On `completeRepulsive V` with `0 < c`, `j ∈ activeNeighbors` iff `|x j - x i| < c`. -/
theorem mem_activeNeighbors_completeRepulsive_iff {c : ℝ} (hc : 0 < c) {x : V → ℝ} {i j : V} :
    j ∈ activeNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i ↔ |x j - x i| < c := by
  rw [mem_activeNeighbors_iff_of_pos hc]
  simp [SignedOpinionNetwork.adjEntry_completeRepulsive]
  split_ifs <;> norm_num

end DisjointAndAverage

end NeighborSets

/-! ### Grouping formula (`lemma:grouping`) -/

section Grouping

variable {V : Type*}

/-- Mean opinion `\overline{W}(t) = (\sum_{j \in W} x_j) / |W|` over a finset `W : Finset V`. -/
noncomputable def groupAvg (W : Finset V) (x : V → ℝ) : ℝ :=
  (∑ j ∈ W, x j) / (W.card : ℝ)

/-- Definitional expansion of `groupAvg`. -/
theorem groupAvg_def (W : Finset V) (x : V → ℝ) :
    groupAvg W x = (∑ j ∈ W, x j) / (W.card : ℝ) := by
  unfold groupAvg
  rfl

/-- Summing the constant `groupAvg W x` over `W` always recovers `∑ j ∈ W, x j`, including for
`W = ∅`. -/
theorem sum_groupAvg_eq_sum (W : Finset V) (x : V → ℝ) :
    (∑ _j ∈ W, groupAvg W x) = ∑ j ∈ W, x j := by
  rw [Finset.sum_const, nsmul_eq_mul, groupAvg_def]
  by_cases hW : W.card = 0
  · simp [Finset.card_eq_zero.mp hW]
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hW)

/-- **Lemma `lemma:grouping` (`ex_article.tex:237–256`)**: for `0 < c` and any subset
`W ⊆ activeNeighbors G c x i`, the opinions in `W` inside `repulsiveStep_eq_average_sum` can be
replaced by their group average `groupAvg W x`. -/
theorem repulsiveStep_eq_grouping [LinearOrder V] [Fintype V] (G : SignedOpinionNetwork V)
    {c : ℝ} (hc : 0 < c) (x : V → ℝ) (i : V) {W : Finset V}
    (hW : W ⊆ activeNeighbors G c x i) :
    repulsiveStep G c x i =
      (∑ j ∈ activeNeighbors G c x i \ W, x j +
        ∑ _j ∈ W, groupAvg W x +
        (((lowerRepNeighbors G c x i).card : ℝ) -
          ((upperRepNeighbors G c x i).card : ℝ)) * c) /
        (((posNeighbors G c x i).card : ℝ) +
          ((upperRepNeighbors G c x i).card : ℝ) +
          ((lowerRepNeighbors G c x i).card : ℝ)) := by
  rw [repulsiveStep_eq_average_sum G hc x i, sum_groupAvg_eq_sum, Finset.sum_sdiff hW]

end Grouping

/-! ### Purely attractive Hegselmann--Krause non-expansion -/

section PurelyAttractive

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- When `G` has no repulsive edges (`G.repulsive = ⊥`), `upperRepNeighbors G c x i = ∅`. -/
theorem upperRepNeighbors_eq_empty_of_repulsive_eq_bot (G : SignedOpinionNetwork V)
    (hrep : G.repulsive = ⊥) (c : ℝ) (x : V → ℝ) (i : V) :
    upperRepNeighbors G c x i = ∅ := by
  ext j; simp [hrep]

/-- When `G` has no repulsive edges (`G.repulsive = ⊥`), `lowerRepNeighbors G c x i = ∅`. -/
theorem lowerRepNeighbors_eq_empty_of_repulsive_eq_bot (G : SignedOpinionNetwork V)
    (hrep : G.repulsive = ⊥) (c : ℝ) (x : V → ℝ) (i : V) :
    lowerRepNeighbors G c x i = ∅ := by
  ext j; simp [hrep]

/-- When `G.repulsive = ⊥` and `0 < c`, `repulsiveStep G c x i` is the unweighted average over
`posNeighbors G c x i`. -/
theorem repulsiveStep_eq_posNeighbors_avg_of_repulsive_eq_bot (G : SignedOpinionNetwork V)
    (hrep : G.repulsive = ⊥) {c : ℝ} (hc : 0 < c) (x : V → ℝ) (i : V) :
    repulsiveStep G c x i =
      (∑ j ∈ posNeighbors G c x i, x j) / ((posNeighbors G c x i).card : ℝ) := by
  rw [repulsiveStep_eq_average G hc x i,
    upperRepNeighbors_eq_empty_of_repulsive_eq_bot G hrep c x i,
    lowerRepNeighbors_eq_empty_of_repulsive_eq_bot G hrep c x i]
  simp

/-- In a purely attractive network (`G.repulsive = ⊥`) with `0 < c`, every updated opinion lies
between `min_j x_j` and `max_j x_j`. -/
theorem repulsiveStep_mem_Icc_of_repulsive_eq_bot (G : SignedOpinionNetwork V)
    (hrep : G.repulsive = ⊥) {c : ℝ} (hc : 0 < c) (x : V → ℝ) (i : V) [Nonempty V] :
    Finset.univ.inf' Finset.univ_nonempty x ≤ repulsiveStep G c x i ∧
      repulsiveStep G c x i ≤ Finset.univ.sup' Finset.univ_nonempty x := by
  rw [repulsiveStep_eq_posNeighbors_avg_of_repulsive_eq_bot G hrep hc x i]
  have hpos : (0 : ℝ) < ((posNeighbors G c x i).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, self_mem_posNeighbors G hc x i⟩
  constructor
  · rw [le_div_iff₀ hpos, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j _ ↦ Finset.inf'_le x (Finset.mem_univ j)
  · rw [div_le_iff₀ hpos, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j _ ↦ Finset.le_sup' x (Finset.mem_univ j)

/-- In a purely attractive network (`G.repulsive = ⊥`) with `0 < c`, a single update step cannot
increase the opinion span: `opinionSpan (repulsiveStep G c x) ≤ opinionSpan x`. -/
theorem opinionSpan_repulsiveStep_le_of_repulsive_eq_bot (G : SignedOpinionNetwork V)
    (hrep : G.repulsive = ⊥) {c : ℝ} (hc : 0 < c) (x : V → ℝ) [Nonempty V] :
    opinionSpan (repulsiveStep G c x) ≤ opinionSpan x := by
  rw [opinionSpan_def, opinionSpan_def]
  have hsup := Finset.sup'_le Finset.univ_nonempty (repulsiveStep G c x) fun i _ ↦
    (repulsiveStep_mem_Icc_of_repulsive_eq_bot G hrep hc x i).2
  have hinf := Finset.le_inf' Finset.univ_nonempty (repulsiveStep G c x) fun i _ ↦
    (repulsiveStep_mem_Icc_of_repulsive_eq_bot G hrep hc x i).1
  linarith

end PurelyAttractive

end Papers.arxiv_2301_02210
