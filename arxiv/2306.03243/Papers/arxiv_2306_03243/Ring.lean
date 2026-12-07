module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazanin Hasheminejad, Pouria Ramazi,
   "Equilibration of Coordinating Imitation and Best-Response Dynamics", arXiv:2306.03243 (v3),
   https://arxiv.org/abs/2306.03243v3, DOI: https://doi.org/10.1109/LCSYS.2023.3292049. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2306_03243.LinearGraph

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Equilibration of Ring-Structured Populations

This file formalizes Proposition `prop_ring_equilibrates` (`main.tex:420-422`) of
`arXiv:2306.03243v3`, showing that every ring network `SimpleGraph.cycleGraph n` equilibrates
under the coordinating best-response and imitation dynamics with an arbitrary persistent
activation sequence.

## Main declarations

- `prop_ring_equilibrates`: Proposition `prop_ring_equilibrates` (`main.tex:420-422`).

## Source correspondence

Formalizes Section 3.2 (`main.tex:418-432`, Proposition `prop_ring_equilibrates`) of
`arXiv:2306.03243v3`.

## Formalization Notes

None in the declarations of this file.
-/

public section

namespace Papers.arxiv_2306_03243

/-! ### Small rings ($n \le 2$) -/

private def pathGraphTwoIsoCycleGraphTwo :
    SimpleGraph.pathGraph 2 ≃g SimpleGraph.cycleGraph 2 where
  toEquiv := Equiv.refl (Fin 2)
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> decide

private theorem equilibrates_cycleGraph_le_two {n : ℕ} (hn : n ≤ 2)
    {π : Fin n → Matrix Strategy Strategy ℝ} (rule : Fin n → UpdateRule)
    (hπ : ∀ i, IsCoordinatingPayoff (π i)) :
    Equilibrates (SimpleGraph.cycleGraph n) π rule := by
  rcases Nat.eq_or_lt_of_le hn with rfl | h1
  · have hpath := prop_equlibrationOfPathStructuredPopulations 2
      (π := π ∘ pathGraphTwoIsoCycleGraphTwo)
      (rule := rule ∘ pathGraphTwoIsoCycleGraphTwo)
      (fun i ↦ hπ (pathGraphTwoIsoCycleGraphTwo i))
    exact equilibrates_of_iso pathGraphTwoIsoCycleGraphTwo hpath
  · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h1) with rfl | h0
    · rw [equilibrates_def]
      intro x₀ a _
      refine ⟨0, ?_⟩
      rw [isEquilibrium_iff_forall_updateAgent_eq]
      intro i
      exact updateAgent_eq_self_of_forall_adj_eq (SimpleGraph.cycleGraph 1) (hπ i)
        (fun _ hj ↦ absurd hj SimpleGraph.cycleGraph_one_adj)
    · have hn0 : n = 0 := by omega
      subst hn0
      rw [equilibrates_def]
      intro x₀ a _
      refine ⟨0, ?_⟩
      rw [isEquilibrium_iff_forall_updateAgent_eq]
      intro i
      exact i.elim0

/-! ### Ring neighbor geometry and border count ($n \ge 3$) -/

private theorem fin_sub_one_ne_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n) :
    v - 1 ≠ v + 1 := by
  intro h
  have h2 : v = v + 1 + 1 := by
    calc v = v - 1 + 1 := (sub_add_cancel v 1).symm
      _ = v + 1 + 1 := by rw [h]
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hval := congrArg Fin.val h2
  rw [Fin.val_add, Fin.val_add, h1] at hval
  have hv := v.isLt
  by_cases hlt1 : v.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt1] at hval
    by_cases hlt2 : v.val + 1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlt2] at hval
      omega
    · have heq : v.val + 1 + 1 = n := by omega
      rw [heq, Nat.mod_self] at hval
      omega
  · have heq : v.val + 1 = n := by omega
    rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hval
    omega

private theorem fin_sub_one_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n) :
    v - 1 ≠ v := by
  intro h
  have h2 : v = v + 1 := by
    calc v = v - 1 + 1 := (sub_add_cancel v 1).symm
      _ = v + 1 := by rw [h]
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hval := congrArg Fin.val h2
  rw [Fin.val_add, h1] at hval
  have hv := v.isLt
  by_cases hlt : v.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · have heq : v.val + 1 = n := by omega
    rw [heq, Nat.mod_self] at hval
    omega

private theorem cycleGraph_adj_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔ v = u - 1 ∨ v = u + 1 := by
  constructor
  · intro h
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with h1 | h2
    · exact Or.inr h1
    · exact Or.inl (eq_sub_of_add_eq h2.symm)
  · rintro (rfl | rfl)
    · conv_lhs => rw [← sub_add_cancel u 1]
      exact (TauCeti.cycleGraph_adj_add_one hn (u - 1)).symm
    · exact TauCeti.cycleGraph_adj_add_one hn u

private theorem cycleGraph_neighborFinset_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n) :
    (SimpleGraph.cycleGraph n).neighborFinset v = {v - 1, v + 1} := by
  ext w
  simp [SimpleGraph.mem_neighborFinset, cycleGraph_adj_iff hn]

private theorem cycleGraph_ncard_neighborSet {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n) :
    ((SimpleGraph.cycleGraph n).neighborSet v).ncard = 2 := by
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
    cycleGraph_neighborFinset_eq hn, Finset.card_pair (fin_sub_one_ne_add_one hn v)]

private theorem cycleGraph_utility_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (π : Fin n → Matrix Strategy Strategy ℝ) (v : Fin n) (x : Fin n → Strategy) :
    utility (SimpleGraph.cycleGraph n) π v x =
      π v (x v) (x (v - 1)) + π v (x v) (x (v + 1)) := by
  rw [utility_eq_sum_neighborFinset, cycleGraph_neighborFinset_eq hn,
    Finset.sum_pair (fin_sub_one_ne_add_one hn v)]

private noncomputable def ringBorderSet {n : ℕ} [NeZero n]
    (x : Fin n → Strategy) : Finset (Fin n) :=
  let _ : DecidableEq (Fin n) := Classical.decEq (Fin n)
  Finset.univ.filter fun v : Fin n ↦ x v ≠ x (v + 1)

private noncomputable def ringNumBorders {n : ℕ} [NeZero n] (x : Fin n → Strategy) : ℕ :=
  (ringBorderSet x).card

private theorem ringNumBorders_split {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (x : Fin n → Strategy) (u : Fin n) :
    ringNumBorders x =
      ((ringBorderSet x) \ {u - 1, u}).card +
        ((if x (u - 1) ≠ x u then 1 else 0) + (if x u ≠ x (u + 1) then 1 else 0)) := by
  classical
  have hpart : (ringBorderSet x).card =
      ((ringBorderSet x) \ {u - 1, u}).card + ((ringBorderSet x) ∩ {u - 1, u}).card :=
    (Finset.card_sdiff_add_card_inter (ringBorderSet x) {u - 1, u}).symm
  have hinter : (ringBorderSet x) ∩ {u - 1, u} =
      ({u - 1, u} : Finset (Fin n)).filter fun v ↦ x v ≠ x (v + 1) := by
    ext v
    simp [ringBorderSet, and_comm]
  have hne : u - 1 ≠ u := fin_sub_one_ne_self hn u
  have hcard_pair : (({u - 1, u} : Finset (Fin n)).filter fun v ↦ x v ≠ x (v + 1)).card =
      (if x (u - 1) ≠ x u then 1 else 0) + (if x u ≠ x (u + 1) then 1 else 0) := by
    by_cases h1 : x (u - 1) = x u <;> by_cases h2 : x u = x (u + 1)
    · simp [Finset.filter_insert, Finset.filter_singleton, h1, h2]
    · simp [Finset.filter_insert, Finset.filter_singleton, h1, h2]
    · simp only [Finset.filter_insert, Finset.filter_singleton, sub_add_cancel, ne_eq, h2,
        ↓reduceIte, not_true_eq_false]
      split_ifs <;> simp
    · simp [Finset.filter_insert, Finset.filter_singleton, h1, h2, hne]
  rw [ringNumBorders, hpart, hinter, hcard_pair]

private theorem ringBorderSet_sdiff_step {n : ℕ} [NeZero n]
    (π : Fin n → Matrix Strategy Strategy ℝ) (rule : Fin n → UpdateRule)
    (u : Fin n) (x : Fin n → Strategy) :
    (ringBorderSet (step (SimpleGraph.cycleGraph n) π rule u x)) \ {u - 1, u} =
      (ringBorderSet x) \ {u - 1, u} := by
  classical
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, ringBorderSet,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hv, hnot⟩
    refine ⟨?_, hnot⟩
    push Not at hnot
    have hv_ne : v ≠ u := hnot.2
    have hv1_ne : v + 1 ≠ u := fun h ↦ hnot.1 (eq_sub_of_add_eq h)
    rwa [step_of_ne _ _ _ hv_ne, step_of_ne _ _ _ hv1_ne] at hv
  · rintro ⟨hv, hnot⟩
    refine ⟨?_, hnot⟩
    push Not at hnot
    have hv_ne : v ≠ u := hnot.2
    have hv1_ne : v + 1 ≠ u := fun h ↦ hnot.1 (eq_sub_of_add_eq h)
    rwa [step_of_ne _ _ _ hv_ne, step_of_ne _ _ _ hv1_ne]

private theorem ringNumBorders_step_le_and_eq_imp {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {π : Fin n → Matrix Strategy Strategy ℝ} (rule : Fin n → UpdateRule)
    {u : Fin n} (hπ : IsCoordinatingPayoff (π u)) (x : Fin n → Strategy) :
    ringNumBorders (step (SimpleGraph.cycleGraph n) π rule u x) ≤ ringNumBorders x ∧
      (step (SimpleGraph.cycleGraph n) π rule u x ≠ x →
        ringNumBorders (step (SimpleGraph.cycleGraph n) π rule u x) = ringNumBorders x →
        x (u - 1) ≠ x (u + 1)) := by
  rw [ringNumBorders_split hn (step (SimpleGraph.cycleGraph n) π rule u x) u,
    ringNumBorders_split hn x u, ringBorderSet_sdiff_step]
  have hy_prev : step (SimpleGraph.cycleGraph n) π rule u x (u - 1) = x (u - 1) :=
    step_of_ne _ _ _ (fin_sub_one_ne_self hn u) x
  have hy_next : step (SimpleGraph.cycleGraph n) π rule u x (u + 1) = x (u + 1) := by
    refine step_of_ne _ _ _ (fun h ↦ fin_sub_one_ne_self hn u ?_) x
    calc u - 1 = (u + 1) - 1 := by rw [h]
      _ = u := add_sub_cancel_right u 1
  rw [hy_prev, hy_next]
  by_cases hsw : step (SimpleGraph.cycleGraph n) π rule u x u = x u
  · have hy_eq : step (SimpleGraph.cycleGraph n) π rule u x = x :=
      (step_eq_self_iff (SimpleGraph.cycleGraph n) π rule u x).mpr (by simpa using hsw)
    rw [hsw]
    exact ⟨le_rfl, fun hne _ ↦ absurd hy_eq hne⟩
  · have hy_oth : step (SimpleGraph.cycleGraph n) π rule u x u = (x u).other :=
      Strategy.ne_iff_eq_other.mp hsw
    have hex : ∃ j, (SimpleGraph.cycleGraph n).Adj u j ∧ x j = (x u).other := by
      refine exists_adj_eq_other_of_updateAgent_ne (SimpleGraph.cycleGraph n) (rule := rule) hπ ?_
      simpa using hsw
    obtain ⟨j, hadj, hxj⟩ := hex
    rw [cycleGraph_adj_iff hn] at hadj
    rw [hy_oth]
    rcases Strategy.eq_or_eq_other (x u) (x (u - 1)) with hL | hL <;>
      rcases Strategy.eq_or_eq_other (x u) (x (u + 1)) with hR | hR
    · exfalso
      rcases hadj with rfl | rfl
      · exact Strategy.other_ne (x u) (hxj.symm.trans hL)
      · exact Strategy.other_ne (x u) (hxj.symm.trans hR)
    · rw [hL, hR]
      simp only [ne_eq, not_false_eq_true, ↓reduceIte, not_true_eq_false, Strategy.ne_other]
      exact ⟨by omega, fun _ _ ↦ trivial⟩
    · rw [hL, hR]
      simp only [ne_eq, not_false_eq_true, ↓reduceIte, not_true_eq_false, Strategy.other_ne]
      exact ⟨by omega, fun _ _ ↦ trivial⟩
    · rw [hL, hR]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Strategy.other_ne, not_false_eq_true]
      exact ⟨by omega, fun _ heq ↦ by omega⟩

/-! ### Periodic non-equilibrating ring dynamics ($n \ge 3$) -/

private theorem ringNumBorders_trajectory_antitone {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {π : Fin n → Matrix Strategy Strategy ℝ} (rule : Fin n → UpdateRule)
    (hπ : ∀ i, IsCoordinatingPayoff (π i)) (a : ℕ → Fin n) (x₀ : Fin n → Strategy)
    {s t : ℕ} (hst : s ≤ t) :
    ringNumBorders (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t) ≤
      ringNumBorders (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  clear hst
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, trajectory_succ]
    exact (ringNumBorders_step_le_and_eq_imp hn rule (hπ _) _).1.trans ih

private theorem trajectory_periodic_mul {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (a : ℕ → V)
    (x₀ : V → Strategy) {T t₀ : ℕ}
    (hper : ∀ t : ℕ, trajectory G π rule a x₀ (t₀ + t + T) = trajectory G π rule a x₀ (t₀ + t))
    (k : ℕ) :
    trajectory G π rule a x₀ (t₀ + k * T) = trajectory G π rule a x₀ t₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : t₀ + (k + 1) * T = t₀ + k * T + T := by ring
    rw [h1, hper (k * T), ih]

private theorem neighbors_ne_of_periodic_switch {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {π : Fin n → Matrix Strategy Strategy ℝ} (rule : Fin n → UpdateRule)
    (hπ : ∀ i, IsCoordinatingPayoff (π i)) (a : ℕ → Fin n) (x₀ : Fin n → Strategy)
    {T t₀ : ℕ} (hT : 0 < T)
    (hper : ∀ t : ℕ, trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t₀ + t + T) =
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t₀ + t))
    {t : ℕ} (ht : t₀ ≤ t) {v : Fin n}
    (hsw : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t + 1) v ≠
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t v) :
    trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t (v - 1) ≠
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t (v + 1) := by
  have hat : v = a t := eq_active_of_trajectory_succ_ne _ _ _ _ _ hsw
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hle1 : ringNumBorders (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t₀ + d + 1)) ≤
      ringNumBorders (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t₀ + d)) :=
    ringNumBorders_trajectory_antitone hn rule hπ a x₀ (by omega)
  have hle2 :
      ringNumBorders (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t₀ + (d + 1) * T)) ≤
        ringNumBorders (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t₀ + d + 1)) := by
    refine ringNumBorders_trajectory_antitone hn rule hπ a x₀ ?_
    have : d + 1 ≤ (d + 1) * T := Nat.le_mul_of_pos_right (d + 1) hT
    omega
  have hle3 : ringNumBorders (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t₀ + d)) ≤
      ringNumBorders (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₀) :=
    ringNumBorders_trajectory_antitone hn rule hπ a x₀ (by omega)
  rw [trajectory_periodic_mul _ _ _ _ _ hper (d + 1)] at hle2
  have heq_bord :
      ringNumBorders (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t₀ + d + 1)) =
        ringNumBorders (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t₀ + d)) := by
    omega
  have hstep_ne :
      step (SimpleGraph.cycleGraph n) π rule (a (t₀ + d))
          (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t₀ + d)) ≠
        trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t₀ + d) := by
    intro hEq
    exact hsw (congrFun hEq v)
  have hres :=
    (ringNumBorders_step_le_and_eq_imp hn rule (hπ (a (t₀ + d)))
      (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t₀ + d))).2 hstep_ne heq_bord
  rwa [← hat] at hres

private theorem exists_opposite_switch_after {V : Type*} [Fintype V] (G : SimpleGraph V)
    (π : V → Matrix Strategy Strategy ℝ) (rule : V → UpdateRule) (a : ℕ → V)
    (x₀ : V → Strategy) {T t₀ : ℕ} (hT : 0 < T)
    (hper : ∀ t : ℕ, trajectory G π rule a x₀ (t₀ + t + T) = trajectory G π rule a x₀ (t₀ + t))
    {t₁ : ℕ} (ht₁ : t₀ ≤ t₁) {v : V}
    (hsw₁ : trajectory G π rule a x₀ (t₁ + 1) v ≠ trajectory G π rule a x₀ t₁ v) :
    ∃ t₂ : ℕ, t₁ < t₂ ∧ t₂ < t₁ + T ∧
      trajectory G π rule a x₀ t₂ v = (trajectory G π rule a x₀ t₁ v).other ∧
      trajectory G π rule a x₀ (t₂ + 1) v = trajectory G π rule a x₀ t₁ v ∧
      ∀ τ : ℕ, t₁ + 1 ≤ τ → τ ≤ t₂ →
        trajectory G π rule a x₀ τ v = (trajectory G π rule a x₀ t₁ v).other := by
  classical
  let C := trajectory G π rule a x₀ t₁ v
  have hC1 : trajectory G π rule a x₀ (t₁ + 1) v = C.other := Strategy.ne_iff_eq_other.mp hsw₁
  have hCT : trajectory G π rule a x₀ (t₁ + T) v = C := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht₁
    exact congrFun (hper d) v
  let S : Finset ℕ :=
    (Finset.Icc (t₁ + 1) (t₁ + T)).filter fun s ↦ trajectory G π rule a x₀ s v = C
  have hSne : S.Nonempty :=
    ⟨t₁ + T, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hCT⟩⟩
  let sStar := S.min' hSne
  have hsStar_mem : sStar ∈ S := Finset.min'_mem S hSne
  rw [Finset.mem_filter, Finset.mem_Icc] at hsStar_mem
  have hsStar_ne : sStar ≠ t₁ + 1 := by
    intro hEq
    rw [hEq, hC1] at hsStar_mem
    exact Strategy.other_ne C hsStar_mem.2
  obtain ⟨t₂, ht₂_eq⟩ : ∃ t₂, sStar = t₂ + 1 := ⟨sStar - 1, by omega⟩
  have hstay : ∀ τ : ℕ, t₁ + 1 ≤ τ → τ ≤ t₂ → trajectory G π rule a x₀ τ v = C.other := by
    intro τ hτ1 hτ2
    by_contra hne
    have hτC : trajectory G π rule a x₀ τ v = C := not_not.mp (mt Strategy.ne_iff_eq_other.mp hne)
    have hτS : τ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hτ1, by omega⟩, hτC⟩
    have hle : sStar ≤ τ := Finset.min'_le S τ hτS
    omega
  refine ⟨t₂, by omega, by omega, hstay t₂ (by omega) le_rfl, ?_, hstay⟩
  rw [← ht₂_eq]
  exact hsStar_mem.2

private theorem impossible_ring_switch_pair_right {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {π : Fin n → Matrix Strategy Strategy ℝ} (rule : Fin n → UpdateRule)
    (hπ : ∀ i, IsCoordinatingPayoff (π i)) (a : ℕ → Fin n) (x₀ : Fin n → Strategy)
    {v : Fin n} {D : Strategy} {t₁ t₂ : ℕ}
    (hx1_prev : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₁ (v - 1) = D.other)
    (hx1_v : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₁ v = D)
    (hx1_next : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₁ (v + 1) = D)
    (hx2_prev : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₂ (v - 1) = D.other)
    (hx2_v : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₂ v = D.other)
    (hx2_next : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₂ (v + 1) = D)
    (hsw1 : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t₁ + 1) v ≠
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₁ v)
    (hsw2 : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t₂ + 1) v ≠
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₂ v) :
    False := by
  have hat1 : v = a t₁ := eq_active_of_trajectory_succ_ne _ _ _ _ _ hsw1
  have hat2 : v = a t₂ := eq_active_of_trajectory_succ_ne _ _ _ _ _ hsw2
  have hupd1 : updateAgent (SimpleGraph.cycleGraph n) π rule v
      (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₁) ≠
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₁ v := by
    rw [hat1, ← trajectory_succ_self]
    exact hat1 ▸ hsw1
  have hupd2 : updateAgent (SimpleGraph.cycleGraph n) π rule v
      (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₂) ≠
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₂ v := by
    rw [hat2, ← trajectory_succ_self]
    exact hat2 ▸ hsw2
  have hu_prev : utility (SimpleGraph.cycleGraph n) π (v - 1)
      (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₁) ≤
      utility (SimpleGraph.cycleGraph n) π (v - 1)
        (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₂) := by
    refine utility_le_of_deg_le_two (SimpleGraph.cycleGraph n) (hπ (v - 1))
      (cycleGraph_ncard_neighborSet hn (v - 1)).le
      ((cycleGraph_adj_iff hn (v - 1) v).mpr (Or.inr (sub_add_cancel v 1).symm))
      hx1_prev hx2_prev ?_ hx2_v
    rw [Strategy.other_other]
    exact hx1_v
  have hno := not_tendToSwitch_of_tendToSwitch_deg_le_two (SimpleGraph.cycleGraph n) hπ
    (cycleGraph_ncard_neighborSet hn (v + 1)).le (cycleGraph_ncard_neighborSet hn v)
    ((cycleGraph_adj_iff hn (v + 1) v).mpr (Or.inl (add_sub_cancel_right v 1).symm))
    ((cycleGraph_adj_iff hn v (v - 1)).mpr (Or.inl rfl))
    (fin_sub_one_ne_add_one hn v).symm
    hx1_next hx1_v hx1_prev hx2_next hx2_v hx2_prev hu_prev hupd1
  exact hupd2 hno

private theorem rule_imitator_and_next_switches {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {π : Fin n → Matrix Strategy Strategy ℝ} (rule : Fin n → UpdateRule)
    (hπ : ∀ i, IsCoordinatingPayoff (π i)) (a : ℕ → Fin n) (x₀ : Fin n → Strategy)
    {T t₀ : ℕ} (hT : 0 < T)
    (hper : ∀ t : ℕ, trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t₀ + t + T) =
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t₀ + t))
    {v : Fin n} (hsw : ∃ t ≥ t₀, trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t + 1) v ≠
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t v) :
    rule v = .imitator ∧
      ∃ t' ≥ t₀, trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t' + 1) (v + 1) ≠
        trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t' (v + 1) := by
  obtain ⟨t₁, ht₁, hsw₁⟩ := hsw
  obtain ⟨t₂, ht₂_gt, _, ht₂_v, ht₂_succ, _⟩ :=
    exists_opposite_switch_after _ π rule a x₀ hT hper ht₁ hsw₁
  have hsw₂ : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t₂ + 1) v ≠
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₂ v := by
    rw [ht₂_v, ht₂_succ]
    exact Strategy.ne_other _
  have hnb₁ : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₁ (v - 1) ≠
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₁ (v + 1) :=
    neighbors_ne_of_periodic_switch hn rule hπ a x₀ hT hper ht₁ hsw₁
  have hnb₂ : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₂ (v - 1) ≠
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₂ (v + 1) :=
    neighbors_ne_of_periodic_switch hn rule hπ a x₀ hT hper (by omega) hsw₂
  have hrule : rule v = .imitator := by
    cases hr : rule v with
    | imitator => rfl
    | bestResponder =>
      exfalso
      have hat1 : v = a t₁ := eq_active_of_trajectory_succ_ne _ _ _ _ _ hsw₁
      have hat2 : v = a t₂ := eq_active_of_trajectory_succ_ne _ _ _ _ _ hsw₂
      have hupd1 : updateAgent (SimpleGraph.cycleGraph n) π rule v
          (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₁) ≠
          trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₁ v := by
        rw [hat1, ← trajectory_succ_self]
        exact hat1 ▸ hsw₁
      have hupd2 : updateAgent (SimpleGraph.cycleGraph n) π rule v
          (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₂) ≠
          trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₂ v := by
        rw [hat2, ← trajectory_succ_self]
        exact hat2 ▸ hsw₂
      have hcnt : ∀ x : Fin n → Strategy, x (v - 1) ≠ x (v + 1) → ∀ s : Strategy,
          neighborStrategyCount (SimpleGraph.cycleGraph n) x v s = 1 := by
        intro x hne s
        classical
        rw [neighborStrategyCount_eq_card_filter, cycleGraph_neighborFinset_eq hn]
        rcases Strategy.eq_or_eq_other s (x (v - 1)) with hL | hL
        · have hR : x (v + 1) = s.other := Strategy.ne_iff_eq_other.mp (hL ▸ hne.symm)
          have hfilt : ({v - 1, v + 1} : Finset (Fin n)).filter (fun j ↦ x j = s) = {v - 1} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hj⟩
              · rfl
              · exact absurd (hR.symm.trans hj) (Strategy.other_ne s)
            · rintro rfl
              exact ⟨Or.inl rfl, hL⟩
          rw [hfilt, Finset.card_singleton]
        · have hR : x (v + 1) = s := by
            rcases Strategy.eq_or_eq_other s (x (v + 1)) with hR | hR
            · exact hR
            · exact absurd (hL.trans hR.symm) hne
          have hfilt : ({v - 1, v + 1} : Finset (Fin n)).filter (fun j ↦ x j = s) = {v + 1} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hj⟩
              · exact absurd (hL.symm.trans hj) (Strategy.other_ne s)
              · rfl
            · rintro rfl
              exact ⟨Or.inr rfl, hR⟩
          rw [hfilt, Finset.card_singleton]
      have hlt := not_bestResponder_opposite_switch (SimpleGraph.cycleGraph n) (hπ v) hr
        rfl ht₂_v hupd1 hupd2
      rw [hcnt _ hnb₁, hcnt _ hnb₂] at hlt
      exact lt_irrefl 1 hlt
  refine ⟨hrule, ?_⟩
  by_contra hno_next
  push Not at hno_next
  have hconst_next : ∀ t ≥ t₀, trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t (v + 1) =
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₀ (v + 1) := by
    intro t ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    clear ht
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, hno_next (t₀ + d) (by omega), ih]
  let D := trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₀ (v + 1)
  have h1_next : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₁ (v + 1) = D :=
    hconst_next t₁ ht₁
  have h2_next : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₂ (v + 1) = D :=
    hconst_next t₂ (by omega)
  have h1_prev : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₁ (v - 1) = D.other :=
    Strategy.ne_iff_eq_other.mp (h1_next ▸ hnb₁)
  have h2_prev : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₂ (v - 1) = D.other :=
    Strategy.ne_iff_eq_other.mp (h2_next ▸ hnb₂)
  rcases Strategy.eq_or_eq_other D (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₁ v) with
    hC | hC
  · have h2_v : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₂ v = D.other := by
      rw [ht₂_v, hC]
    exact impossible_ring_switch_pair_right hn rule hπ a x₀
      h1_prev hC h1_next h2_prev h2_v h2_next hsw₁ hsw₂
  · have h2_v : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₂ v = D := by
      rw [ht₂_v, hC, Strategy.other_other]
    exact impossible_ring_switch_pair_right hn rule hπ a x₀
      h2_prev h2_v h2_next h1_prev hC h1_next hsw₂ hsw₁

/-! ### Cycle potential contradiction ($n \ge 3$) -/

private def ringCyclePotential {n : ℕ} (π : Fin n → Matrix Strategy Strategy ℝ) (v : Fin n) : ℝ :=
  π v .A .A + π v .A .B + π v .B .B + π v .B .A

private theorem cycleGraph_utility_le_of_adj_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {π : Fin n → Matrix Strategy Strategy ℝ} (hπ : ∀ i, IsCoordinatingPayoff (π i))
    {v w : Fin n} (hadj : (SimpleGraph.cycleGraph n).Adj v w)
    {x : Fin n → Strategy} {s : Strategy} (hxw : x w = s) (hxv : x v = s.other) :
    utility (SimpleGraph.cycleGraph n) π w x ≤ π w s s.other + π w s s := by
  rw [cycleGraph_utility_eq hn]
  have hdiag : ∀ z : Strategy, π w s z ≤ π w s s := by
    intro z
    rcases Strategy.eq_or_eq_other s z with hsz | hsz
    · rw [hsz]
    · rw [hsz]
      exact (hπ w).lt_diag s |>.le
  rw [cycleGraph_adj_iff hn] at hadj
  rcases hadj with h1 | h2
  · have hv : w + 1 = v := (eq_add_of_sub_eq h1.symm).symm
    rw [hv, hxw, hxv]
    linarith [hdiag (x (w - 1))]
  · have hv : w - 1 = v := (eq_sub_of_add_eq h2.symm).symm
    rw [hv, hxw, hxv]
    linarith [hdiag (x (w + 1))]

private theorem cycleGraph_utility_ge_of_adj_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {π : Fin n → Matrix Strategy Strategy ℝ} (hπ : ∀ i, IsCoordinatingPayoff (π i))
    {v w : Fin n} (hadj : (SimpleGraph.cycleGraph n).Adj v w)
    {x : Fin n → Strategy} {s : Strategy} (hxw : x w = s) (hxv : x v = s) :
    π w s s + π w s s.other ≤ utility (SimpleGraph.cycleGraph n) π w x := by
  rw [cycleGraph_utility_eq hn]
  have hdiag : ∀ z : Strategy, π w s s.other ≤ π w s z := by
    intro z
    rcases Strategy.eq_or_eq_other s z with hsz | hsz
    · rw [hsz]
      exact (hπ w).lt_diag s |>.le
    · rw [hsz]
  rw [cycleGraph_adj_iff hn] at hadj
  rcases hadj with h1 | h2
  · have hv : w + 1 = v := (eq_add_of_sub_eq h1.symm).symm
    rw [hv, hxw, hxv]
    linarith [hdiag (x (w - 1))]
  · have hv : w - 1 = v := (eq_sub_of_add_eq h2.symm).symm
    rw [hv, hxw, hxv]
    linarith [hdiag (x (w + 1))]

private theorem ring_switch_direction_dichotomy {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {π : Fin n → Matrix Strategy Strategy ℝ} (rule : Fin n → UpdateRule)
    (hπ : ∀ i, IsCoordinatingPayoff (π i)) (a : ℕ → Fin n) (x₀ : Fin n → Strategy)
    {T t₀ : ℕ} (hT : 0 < T)
    (hper : ∀ t : ℕ, trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t₀ + t + T) =
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t₀ + t))
    {v : Fin n} (hr : rule v = .imitator)
    (hsw : ∃ t ≥ t₀, trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t + 1) v ≠
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t v) :
    (ringCyclePotential π (v - 1) < ringCyclePotential π (v + 1) ∧
      ∀ t ≥ t₀, trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t + 1) v ≠
        trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t v →
        trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t (v + 1) =
          (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t v).other) ∨
    (ringCyclePotential π (v + 1) < ringCyclePotential π (v - 1) ∧
      ∀ t ≥ t₀, trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t + 1) v ≠
        trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t v →
        trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t (v + 1) =
          trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t v) := by
  obtain ⟨t₁, ht₁, hsw₁⟩ := hsw
  obtain ⟨t₂, ht₂_gt, _, ht₂_v, ht₂_succ, _⟩ :=
    exists_opposite_switch_after _ π rule a x₀ hT hper ht₁ hsw₁
  have hAB : ∃ t_AB ≥ t₀,
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t_AB v = .A ∧
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t_AB + 1) v = .B := by
    cases hC : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₁ v with
    | A =>
      refine ⟨t₁, ht₁, hC, ?_⟩
      have := Strategy.ne_iff_eq_other.mp hsw₁
      simpa [hC] using this
    | B =>
      refine ⟨t₂, by omega, ?_, ?_⟩
      · simpa [hC] using ht₂_v
      · simpa [hC] using ht₂_succ
  have hBA : ∃ t_BA ≥ t₀,
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t_BA v = .B ∧
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t_BA + 1) v = .A := by
    cases hC : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t₁ v with
    | A =>
      refine ⟨t₂, by omega, ?_, ?_⟩
      · simpa [hC] using ht₂_v
      · simpa [hC] using ht₂_succ
    | B =>
      refine ⟨t₁, ht₁, hC, ?_⟩
      have := Strategy.ne_iff_eq_other.mp hsw₁
      simpa [hC] using this
  obtain ⟨t_AB, ht_AB, hAB_v, hAB_succ⟩ := hAB
  obtain ⟨t_BA, ht_BA, hBA_v, hBA_succ⟩ := hBA
  have him_AB : ImitatorPrefers (SimpleGraph.cycleGraph n) π v
      (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t_AB) .B := by
    have hsw_AB : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t_AB + 1) v ≠
        trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t_AB v := by simp [hAB_v, hAB_succ]
    have hat : v = a t_AB := eq_active_of_trajectory_succ_ne _ _ _ _ _ hsw_AB
    have hupd : updateAgent (SimpleGraph.cycleGraph n) π rule v
        (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t_AB) ≠
        trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t_AB v := by
      rw [hat, ← trajectory_succ_self]
      exact hat ▸ hsw_AB
    rw [updateAgent_imitator_ne_iff _ π rule hr, hAB_v] at hupd
    exact hupd
  have him_BA : ImitatorPrefers (SimpleGraph.cycleGraph n) π v
      (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t_BA) .A := by
    have hsw_BA : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t_BA + 1) v ≠
        trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t_BA v := by simp [hBA_v, hBA_succ]
    have hat : v = a t_BA := eq_active_of_trajectory_succ_ne _ _ _ _ _ hsw_BA
    have hupd : updateAgent (SimpleGraph.cycleGraph n) π rule v
        (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t_BA) ≠
        trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t_BA v := by
      rw [hat, ← trajectory_succ_self]
      exact hat ▸ hsw_BA
    rw [updateAgent_imitator_ne_iff _ π rule hr, hBA_v] at hupd
    exact hupd
  have hpot_of_switch : ∀ {t : ℕ} {s : Strategy},
      ImitatorPrefers (SimpleGraph.cycleGraph n) π v
        (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t) s →
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t v = s.other →
      ∀ w₁ w₂ : Fin n, (w₁ = v - 1 ∧ w₂ = v + 1 ∨ w₁ = v + 1 ∧ w₂ = v - 1) →
        trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t w₁ = s →
        trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t w₂ = s.other →
        π w₂ s.other s.other + π w₂ s.other s < π w₁ s s.other + π w₁ s s := by
    intro t s him htv w₁ w₂ hpair hw₁ hw₂
    rw [imitatorPrefers_iff] at him
    obtain ⟨j, hj_adj, hj_s, hgt⟩ := him
    have hadj_w₁ : (SimpleGraph.cycleGraph n).Adj v w₁ := by
      rw [cycleGraph_adj_iff hn]
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hadj_w₂ : (SimpleGraph.cycleGraph n).Adj v w₂ := by
      rw [cycleGraph_adj_iff hn]
      rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hj_eq : j = w₁ := by
      rw [cycleGraph_adj_iff hn] at hj_adj
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hj_adj with rfl | rfl
        · rfl
        · exact absurd (hj_s.symm.trans hw₂) (Strategy.ne_other s)
      · rcases hj_adj with rfl | rfl
        · exact absurd (hj_s.symm.trans hw₂) (Strategy.ne_other s)
        · rfl
    rw [hj_eq] at hgt
    have hlt := hgt w₂ hadj_w₂ hw₂
    have hle1 := cycleGraph_utility_le_of_adj_ne hn hπ hadj_w₁ hw₁ htv
    have hle2 := cycleGraph_utility_ge_of_adj_eq hn hπ hadj_w₂ hw₂ htv
    simp only [Strategy.other_other] at hle2
    linarith
  have hcheck_AB : ∀ t ≥ t₀,
      trajectory (SimpleGraph.cycleGraph n) π rule a x₀ (t + 1) v ≠
        trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t v →
      (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t (v - 1) = .A ∧
        trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t (v + 1) = .B) ∨
      (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t (v - 1) = .B ∧
        trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t (v + 1) = .A) := by
    intro t ht hswt
    have hnb := neighbors_ne_of_periodic_switch hn rule hπ a x₀ hT hper ht hswt
    cases hL : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t (v - 1) <;>
      cases hR : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t (v + 1) <;> simp_all
  rcases hcheck_AB t_AB ht_AB (by simp [hAB_v, hAB_succ]) with
    ⟨hAB_L, hAB_R⟩ | ⟨hAB_L, hAB_R⟩
  · have hineq1 : π (v - 1) .A .A + π (v - 1) .A .B < π (v + 1) .B .A + π (v + 1) .B .B :=
      hpot_of_switch him_AB hAB_v (v + 1) (v - 1) (Or.inr ⟨rfl, rfl⟩) hAB_R hAB_L
    have hBA_LR : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t_BA (v - 1) = .B ∧
        trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t_BA (v + 1) = .A := by
      rcases hcheck_AB t_BA ht_BA (by simp [hBA_v, hBA_succ]) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso
        have hineq2 := hpot_of_switch him_BA hBA_v (v - 1) (v + 1)
          (Or.inl ⟨rfl, rfl⟩) h1 h2
        simp only [Strategy.other_A] at hineq2
        linarith
      · exact ⟨h1, h2⟩
    have hineq2 := hpot_of_switch him_BA hBA_v (v + 1) (v - 1)
      (Or.inr ⟨rfl, rfl⟩) hBA_LR.2 hBA_LR.1
    simp only [Strategy.other_A] at hineq2
    have hpot : ringCyclePotential π (v - 1) < ringCyclePotential π (v + 1) := by
      unfold ringCyclePotential
      linarith
    refine Or.inl ⟨hpot, fun t ht hswt ↦ ?_⟩
    rcases hcheck_AB t ht hswt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases htv : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t v
      · simp [h2]
      · exfalso
        have hat : v = a t := eq_active_of_trajectory_succ_ne _ _ _ _ _ hswt
        have him : ImitatorPrefers (SimpleGraph.cycleGraph n) π v
            (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t) .A := by
          have hupd : updateAgent (SimpleGraph.cycleGraph n) π rule v
              (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t) ≠
              trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t v := by
            rw [hat, ← trajectory_succ_self]
            exact hat ▸ hswt
          rw [updateAgent_imitator_ne_iff _ π rule hr, htv] at hupd
          exact hupd
        have hineq_t := hpot_of_switch him htv (v - 1) (v + 1) (Or.inl ⟨rfl, rfl⟩) h1 h2
        simp only [Strategy.other_A] at hineq_t
        linarith
    · cases htv : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t v
      · exfalso
        have hat : v = a t := eq_active_of_trajectory_succ_ne _ _ _ _ _ hswt
        have him : ImitatorPrefers (SimpleGraph.cycleGraph n) π v
            (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t) .B := by
          have hupd : updateAgent (SimpleGraph.cycleGraph n) π rule v
              (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t) ≠
              trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t v := by
            rw [hat, ← trajectory_succ_self]
            exact hat ▸ hswt
          rw [updateAgent_imitator_ne_iff _ π rule hr, htv] at hupd
          exact hupd
        have hineq_t := hpot_of_switch him htv (v - 1) (v + 1) (Or.inl ⟨rfl, rfl⟩) h1 h2
        simp only [Strategy.other_B] at hineq_t
        linarith
      · simp [h2]
  · have hineq1 : π (v + 1) .A .A + π (v + 1) .A .B < π (v - 1) .B .A + π (v - 1) .B .B :=
      hpot_of_switch him_AB hAB_v (v - 1) (v + 1) (Or.inl ⟨rfl, rfl⟩) hAB_L hAB_R
    have hBA_LR : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t_BA (v - 1) = .A ∧
        trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t_BA (v + 1) = .B := by
      rcases hcheck_AB t_BA ht_BA (by simp [hBA_v, hBA_succ]) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
      · exfalso
        have hineq2 := hpot_of_switch him_BA hBA_v (v + 1) (v - 1)
          (Or.inr ⟨rfl, rfl⟩) h2 h1
        simp only [Strategy.other_A] at hineq2
        linarith
    have hineq2 := hpot_of_switch him_BA hBA_v (v - 1) (v + 1)
      (Or.inl ⟨rfl, rfl⟩) hBA_LR.1 hBA_LR.2
    simp only [Strategy.other_A] at hineq2
    have hpot : ringCyclePotential π (v + 1) < ringCyclePotential π (v - 1) := by
      unfold ringCyclePotential
      linarith
    refine Or.inr ⟨hpot, fun t ht hswt ↦ ?_⟩
    rcases hcheck_AB t ht hswt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases htv : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t v
      · exfalso
        have hat : v = a t := eq_active_of_trajectory_succ_ne _ _ _ _ _ hswt
        have him : ImitatorPrefers (SimpleGraph.cycleGraph n) π v
            (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t) .B := by
          have hupd : updateAgent (SimpleGraph.cycleGraph n) π rule v
              (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t) ≠
              trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t v := by
            rw [hat, ← trajectory_succ_self]
            exact hat ▸ hswt
          rw [updateAgent_imitator_ne_iff _ π rule hr, htv] at hupd
          exact hupd
        have hineq_t := hpot_of_switch him htv (v + 1) (v - 1) (Or.inr ⟨rfl, rfl⟩) h2 h1
        simp only [Strategy.other_B] at hineq_t
        linarith
      · simp [h2]
    · cases htv : trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t v
      · simp [h2]
      · exfalso
        have hat : v = a t := eq_active_of_trajectory_succ_ne _ _ _ _ _ hswt
        have him : ImitatorPrefers (SimpleGraph.cycleGraph n) π v
            (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t) .A := by
          have hupd : updateAgent (SimpleGraph.cycleGraph n) π rule v
              (trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t) ≠
              trajectory (SimpleGraph.cycleGraph n) π rule a x₀ t v := by
            rw [hat, ← trajectory_succ_self]
            exact hat ▸ hswt
          rw [updateAgent_imitator_ne_iff _ π rule hr, htv] at hupd
          exact hupd
        have hineq_t := hpot_of_switch him htv (v + 1) (v - 1) (Or.inr ⟨rfl, rfl⟩) h2 h1
        simp only [Strategy.other_A] at hineq_t
        linarith

private theorem equilibrates_cycleGraph_ge_three {n : ℕ} (hn : 3 ≤ n)
    {π : Fin n → Matrix Strategy Strategy ℝ} (rule : Fin n → UpdateRule)
    (hπ : ∀ i, IsCoordinatingPayoff (π i)) :
    Equilibrates (SimpleGraph.cycleGraph n) π rule := by
  have : NeZero n := ⟨by omega⟩
  by_contra hnot_eq
  rw [equilibrates_def] at hnot_eq
  push Not at hnot_eq
  obtain ⟨x₀, a, ha, hneq⟩ := hnot_eq
  obtain ⟨b, hb_pers, hb_per, hb_neq⟩ :=
    lem_periodic_activation_seq (SimpleGraph.cycleGraph n) π rule ha hneq
  rw [isEventuallyPeriodic_def] at hb_per
  obtain ⟨T, hT, t₀, hper_both⟩ := hb_per
  have hper : ∀ t : ℕ, trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (t₀ + t + T) =
      trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (t₀ + t) :=
    fun t ↦ (hper_both t).2
  have hnot_const : ∃ t ≥ t₀, trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (t + 1) ≠
      trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t := by
    by_contra hall_eq
    push Not at hall_eq
    have hconst : ∀ t ≥ t₀, trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t =
        trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t₀ := by
      intro t ht
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
      clear ht
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, hall_eq (t₀ + d) (by omega), ih]
    obtain ⟨Teq, hTeq⟩ :=
      (exists_isEquilibrium_iff_eventually_const (SimpleGraph.cycleGraph n) π rule hb_pers x₀).mpr
        ⟨t₀, hconst⟩
    exact hb_neq Teq hTeq
  obtain ⟨t₁, ht₁, hsw_traj⟩ := hnot_const
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin n,
      trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (t₁ + 1) v₀ ≠
        trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t₁ v₀ := by
    by_contra hall_v
    push Not at hall_v
    exact hsw_traj (funext hall_v)
  let stepFin : Fin n → ℕ → Fin n := fun w k ↦ Nat.rec w (fun _ acc ↦ acc + 1) k
  have hstepFin_zero : ∀ w : Fin n, stepFin w 0 = w := fun _ ↦ rfl
  have hstepFin_succ : ∀ (w : Fin n) (k : ℕ), stepFin w (k + 1) = stepFin w k + 1 :=
    fun _ _ ↦ rfl
  have hstepFin_val : ∀ (w : Fin n) (k : ℕ), (stepFin w k).val = (w.val + k) % n := by
    intro w k
    have h1 : (1 : Fin n).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    induction k with
    | zero =>
      simp only [hstepFin_zero, Nat.add_zero]
      exact (Nat.mod_eq_of_lt w.isLt).symm
    | succ k ih =>
      rw [hstepFin_succ, Fin.val_add, ih, h1, Nat.mod_add_mod, Nat.add_assoc]
  have hstepFin_sub : ∀ w v : Fin n, stepFin w (v - w).val = v := by
    intro w v
    ext
    rw [hstepFin_val, Fin.val_sub, Nat.add_mod_mod]
    have hv := v.isLt
    have hw := w.isLt
    have hsum : w.val + (n - w.val + v.val) = n + v.val := by omega
    rw [hsum, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt hv
  have hshift_sw : ∀ k : ℕ, ∃ t ≥ t₀,
      trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (t + 1) (stepFin v₀ k) ≠
        trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t (stepFin v₀ k) := by
    intro k
    induction k with
    | zero => exact ⟨t₁, ht₁, hv₀⟩
    | succ k ih =>
      rw [hstepFin_succ]
      exact (rule_imitator_and_next_switches hn rule hπ b x₀ hT hper ih).2
  have hall_sw : ∀ v : Fin n, ∃ t ≥ t₀,
      trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (t + 1) v ≠
        trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t v := by
    intro v
    rw [← hstepFin_sub v₀ v]
    exact hshift_sw (v - v₀).val
  have hall_dich : ∀ v : Fin n,
      (ringCyclePotential π (v - 1) < ringCyclePotential π (v + 1) ∧
        ∀ t ≥ t₀, trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (t + 1) v ≠
          trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t v →
          trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t (v + 1) =
            (trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t v).other) ∨
      (ringCyclePotential π (v + 1) < ringCyclePotential π (v - 1) ∧
        ∀ t ≥ t₀, trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (t + 1) v ≠
          trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t v →
          trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t (v + 1) =
            trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t v) := by
    intro v
    have hrule := (rule_imitator_and_next_switches hn rule hπ b x₀ hT hper (hall_sw v)).1
    exact ring_switch_direction_dichotomy hn rule hπ b x₀ hT hper hrule (hall_sw v)
  have hprev_of_next : ∀ (w : Fin n) (t : ℕ), t₀ ≤ t →
      trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (t + 1) w ≠
        trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t w →
      (trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t (w + 1) =
        trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t w →
        trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t (w - 1) =
          (trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t w).other) ∧
      (trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t (w + 1) =
        (trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t w).other →
        trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t (w - 1) =
          trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t w) := by
    intro w t ht hswt
    have hnb := neighbors_ne_of_periodic_switch hn rule hπ b x₀ hT hper ht hswt
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · rw [h1] at hnb
      exact Strategy.ne_iff_eq_other.mp hnb
    · rcases Strategy.eq_or_eq_other (trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t w)
        (trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t (w - 1)) with hL | hL
      · exact hL
      · exact absurd (hL.trans h1.symm) hnb
  have hdir_step : ∀ v : Fin n,
      (ringCyclePotential π (v - 1) < ringCyclePotential π (v + 1)) ↔
        (ringCyclePotential π ((v + 1) - 1) < ringCyclePotential π ((v + 1) + 1)) := by
    intro v
    have hadj_opp :
        (∀ t ≥ t₀, trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (t + 1) v ≠
          trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t v →
          trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t (v + 1) =
            (trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t v).other) →
        (∀ t ≥ t₀, trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (t + 1) (v + 1) ≠
          trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t (v + 1) →
          trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t v =
            (trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t (v + 1)).other) →
        False := by
      intro hR hL
      obtain ⟨ts, hts, hswt⟩ := hall_sw v
      let sV := (trajectory (SimpleGraph.cycleGraph n) π rule b x₀ ts v).other
      have hts1_v : trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (ts + 1) v = sV :=
        Strategy.ne_iff_eq_other.mp hswt
      have hts1_n : trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (ts + 1) (v + 1) = sV := by
        have hat : v = b ts := eq_active_of_trajectory_succ_ne _ _ _ _ _ hswt
        have hneq_bn : v + 1 ≠ b ts := by
          rw [← hat]
          intro h
          have : v + 1 - 1 = v - 1 := by rw [h]
          rw [add_sub_cancel_right] at this
          exact fin_sub_one_ne_self hn v this.symm
        rw [trajectory_succ_of_ne _ _ _ _ _ ts hneq_bn]
        have := hR ts hts hswt
        simpa [sV] using this
      have habs : ∀ k : ℕ,
          trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (ts + 1 + k) v = sV ∧
          trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (ts + 1 + k) (v + 1) = sV := by
        intro k
        induction k with
        | zero => exact ⟨hts1_v, hts1_n⟩
        | succ k ih =>
          have hv_stay :
              trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (ts + 1 + k + 1) v = sV := by
            by_contra hne
            have h1 := hR (ts + 1 + k) (by omega) (by rw [ih.1]; exact hne)
            rw [ih.1, ih.2] at h1
            exact Strategy.other_ne sV h1.symm
          have hn_stay :
              trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (ts + 1 + k + 1) (v + 1) = sV := by
            by_contra hne
            have h1 := hL (ts + 1 + k) (by omega) (by rw [ih.2]; exact hne)
            rw [ih.1, ih.2] at h1
            exact Strategy.other_ne sV h1.symm
          have hstep_eq : ts + 1 + (k + 1) = ts + 1 + k + 1 := by omega
          rw [hstep_eq]
          exact ⟨hv_stay, hn_stay⟩
      have hper_T : trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (ts + T) v =
          trajectory (SimpleGraph.cycleGraph n) π rule b x₀ ts v := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
        exact congrFun (hper d) v
      have hT_eq : ts + T = ts + 1 + (T - 1) := by omega
      have hcontr := (habs (T - 1)).1
      rw [← hT_eq, hper_T] at hcontr
      exact Strategy.other_ne (trajectory (SimpleGraph.cycleGraph n) π rule b x₀ ts v) hcontr.symm
    have hadj_same :
        (∀ t ≥ t₀, trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (t + 1) v ≠
          trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t v →
          trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t (v + 1) =
            trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t v) →
        (∀ t ≥ t₀, trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (t + 1) (v + 1) ≠
          trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t (v + 1) →
          trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t v =
            trajectory (SimpleGraph.cycleGraph n) π rule b x₀ t (v + 1)) →
        False := by
      intro hR hL
      obtain ⟨ts, hts, hswt⟩ := hall_sw v
      let sV := (trajectory (SimpleGraph.cycleGraph n) π rule b x₀ ts v).other
      have hts1_v : trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (ts + 1) v = sV :=
        Strategy.ne_iff_eq_other.mp hswt
      have hts1_n : trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (ts + 1) (v + 1) =
          sV.other := by
        have hat : v = b ts := eq_active_of_trajectory_succ_ne _ _ _ _ _ hswt
        have hneq_bn : v + 1 ≠ b ts := by
          rw [← hat]
          intro h
          have : v + 1 - 1 = v - 1 := by rw [h]
          rw [add_sub_cancel_right] at this
          exact fin_sub_one_ne_self hn v this.symm
        rw [trajectory_succ_of_ne _ _ _ _ _ ts hneq_bn]
        have := hR ts hts hswt
        simp [sV, this]
      have habs : ∀ k : ℕ,
          trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (ts + 1 + k) v = sV ∧
          trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (ts + 1 + k) (v + 1) = sV.other := by
        intro k
        induction k with
        | zero => exact ⟨hts1_v, hts1_n⟩
        | succ k ih =>
          have hv_stay :
              trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (ts + 1 + k + 1) v = sV := by
            by_contra hne
            have h1 := hR (ts + 1 + k) (by omega) (by rw [ih.1]; exact hne)
            rw [ih.1, ih.2] at h1
            exact Strategy.other_ne sV h1
          have hn_stay :
              trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (ts + 1 + k + 1) (v + 1) =
                sV.other := by
            by_contra hne
            have h1 := hL (ts + 1 + k) (by omega) (by rw [ih.2]; exact hne)
            rw [ih.1, ih.2] at h1
            exact Strategy.other_ne sV h1.symm
          have hstep_eq : ts + 1 + (k + 1) = ts + 1 + k + 1 := by omega
          rw [hstep_eq]
          exact ⟨hv_stay, hn_stay⟩
      have hper_T : trajectory (SimpleGraph.cycleGraph n) π rule b x₀ (ts + T) v =
          trajectory (SimpleGraph.cycleGraph n) π rule b x₀ ts v := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
        exact congrFun (hper d) v
      have hT_eq : ts + T = ts + 1 + (T - 1) := by omega
      have hcontr := (habs (T - 1)).1
      rw [← hT_eq, hper_T] at hcontr
      exact Strategy.other_ne (trajectory (SimpleGraph.cycleGraph n) π rule b x₀ ts v) hcontr.symm
    rcases hall_dich v with ⟨h1, hR1⟩ | ⟨h1, hR2⟩ <;>
      rcases hall_dich (v + 1) with ⟨h2, hL1⟩ | ⟨h2, hL2⟩
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · exfalso
      refine hadj_opp hR1 fun t ht hswt ↦ ?_
      have hprev := (hprev_of_next (v + 1) t ht hswt).1 (hL2 t ht hswt)
      rwa [add_sub_cancel_right] at hprev
    · exfalso
      refine hadj_same hR2 fun t ht hswt ↦ ?_
      have hprev := (hprev_of_next (v + 1) t ht hswt).2 (hL1 t ht hswt)
      rwa [add_sub_cancel_right] at hprev
    · exact ⟨fun h ↦ absurd h1 (lt_asymm h), fun h ↦ absurd h2 (lt_asymm h)⟩
  have hsum_sub : ∑ v : Fin n, ringCyclePotential π (v - 1) =
      ∑ v : Fin n, ringCyclePotential π v := by
    refine Finset.sum_bijective (fun v : Fin n ↦ v - 1) ?_ ?_ (fun _ _ ↦ rfl)
    · exact ⟨fun a b h ↦ sub_left_inj.mp h, fun b ↦ ⟨b + 1, add_sub_cancel_right b 1⟩⟩
    · intro v
      simp
  have hsum_add : ∑ v : Fin n, ringCyclePotential π (v + 1) =
      ∑ v : Fin n, ringCyclePotential π v := by
    refine Finset.sum_bijective (fun v : Fin n ↦ v + 1) ?_ ?_ (fun _ _ ↦ rfl)
    · exact ⟨fun a b h ↦ add_right_cancel h, fun b ↦ ⟨b - 1, sub_add_cancel b 1⟩⟩
    · intro v
      simp
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  rcases hall_dich 0 with ⟨h0, _⟩ | ⟨h0, _⟩
  · have hall_lt : ∀ v : Fin n, ringCyclePotential π (v - 1) < ringCyclePotential π (v + 1) := by
      have hstep_k : ∀ k : ℕ,
          ringCyclePotential π (stepFin 0 k - 1) < ringCyclePotential π (stepFin 0 k + 1) := by
        intro k
        induction k with
        | zero => exact h0
        | succ k ih =>
          rw [hstepFin_succ]
          exact (hdir_step (stepFin 0 k)).mp ih
      intro v
      have hv : stepFin 0 (v - 0).val = v := hstepFin_sub 0 v
      rw [← hv]
      exact hstep_k (v - 0).val
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hne_fin (fun v _ ↦ hall_lt v)
    linarith
  · have hall_lt : ∀ v : Fin n, ringCyclePotential π (v + 1) < ringCyclePotential π (v - 1) := by
      have hstep_k : ∀ k : ℕ,
          ringCyclePotential π (stepFin 0 k + 1) < ringCyclePotential π (stepFin 0 k - 1) := by
        intro k
        induction k with
        | zero => exact h0
        | succ k ih =>
          rw [hstepFin_succ]
          by_contra hnot
          push Not at hnot
          rcases hall_dich (stepFin 0 k + 1) with ⟨hpos, _⟩ | ⟨hneg, _⟩
          · exact absurd ((hdir_step (stepFin 0 k)).mpr hpos) (lt_asymm ih)
          · exact absurd hneg (not_lt.mpr hnot)
      intro v
      have hv : stepFin 0 (v - 0).val = v := hstepFin_sub 0 v
      rw [← hv]
      exact hstep_k (v - 0).val
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hne_fin (fun v _ ↦ hall_lt v)
    linarith

/-! ### Main proposition (`main.tex:420-422`) -/

/-- Proposition `prop_ring_equilibrates` (`main.tex:420-422`): a ring network
`SimpleGraph.cycleGraph n` equilibrates under the coordinating best-response and imitation
dynamics with an arbitrary persistent activation sequence. -/
theorem prop_ring_equilibrates (n : ℕ)
    {π : Fin n → Matrix Strategy Strategy ℝ} (rule : Fin n → UpdateRule)
    (hπ : ∀ i, IsCoordinatingPayoff (π i)) :
    Equilibrates (SimpleGraph.cycleGraph n) π rule := by
  by_cases hn : n ≤ 2
  · exact equilibrates_cycleGraph_le_two hn rule hπ
  · exact equilibrates_cycleGraph_ge_three (by omega) rule hπ

end Papers.arxiv_2306_03243
