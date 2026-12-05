module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Kobayashi, Ryoga Mahara, Souta
   Sakamoto, "EFX Allocations for Indivisible Chores: Matching-Based Approach",
   arXiv:2305.04168, https://arxiv.org/abs/2305.04168. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import CslibFrontier.Computability.Circuit.BipartiteMatching
public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Foundations.Combinatorics.FunctionalGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-!
# Preliminaries and EFX-graph (`arXiv:2305.04168`, Section 2)

This module formalizes Section 2 of Kobayashi, Mahara, and Sakamoto,
*EFX Allocations for Indivisible Chores: Matching-Based Approach* (`arXiv:2305.04168`),
reusing `BundleAllocation`, `MonotoneValuation`, and `AdditiveValuation` from
`CslibFrontier.GameTheory.FairDivision.Indivisible.Basic` together with bipartite matching
and Edmonds–Karp flow solvers from `CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching`.

## Main definitions

* `Papers.arxiv_2305_04168.choreEnvies`, `choreStronglyEnvies`, `IsChoreEFX`:
  chore envy, strong envy, and EFX allocations for chores.
* `Papers.arxiv_2305_04168.efxEdge`, `efxGraph`, `efxMinEdge`:
  the bipartite EFX-graph `G_A = (N, U; E_A)` and its minimum-cost edge set `E_A^{min}`.
* `Papers.arxiv_2305_04168.findPerfectMatching`, `efxFromMatching`, `efxFromMatchingTimed`:
  computable perfect-matching extraction via `bipartiteMatching` and timed EFX reconstruction
  in `Cslib.Algorithms.Lean.TimeM ℕ`.
* `Papers.arxiv_2305_04168.exampleCost`, `exampleAlloc`: Example 2.1.

## Main results

* `Papers.arxiv_2305_04168.efxEdge_of_card_le_one`, `exists_efxMinEdge`,
  `exists_perfectMatching_with_efxMinEdge`: Observation 2.2.
* `Papers.arxiv_2305_04168.isChoreEFX_relabel_of_matching`,
  `exists_isChoreEFX_of_hasPerfectMatching`, `efxFromMatchingTimed_spec`:
  Observation 2.3.
* `Papers.arxiv_2305_04168.efxEdge_giveGood_of_ne`, `efxEdge_giveGood_self_of_min`,
  `lemma_basic`: Lemma 2.4.
* `Papers.arxiv_2305_04168.perfectMatching_giveGood_of_efxMinEdge`:
  Corollary 2.5.
-/

public section

namespace Papers.arxiv_2305_04168

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Circuits.BipartiteMatching
open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Chore envy, strong envy, and EFX allocations -/

section FairnessDefs

variable {n m : ℕ} {R : Type*} [LinearOrder R] (V : MonotoneValuation n m R)

/-- Agent `i` envies agent `j` under chore allocation `A` when `c_i(A_j) < c_i(A_i)`. -/
@[expose] def choreEnvies (A : BundleAllocation n m) (i j : Fin n) : Prop :=
  V.val i (A.bundle j) < V.val i (A.bundle i)

/-- Agent `i` strongly envies agent `j` under chore allocation `A` when there exists a chore
`e ∈ A_i` such that `c_i(A_j) < c_i(A_i \ {e})`. -/
@[expose] def choreStronglyEnvies (A : BundleAllocation n m) (i j : Fin n) : Prop :=
  ∃ e ∈ A.bundle i, V.val i (A.bundle j) < V.val i (A.bundle i \ {e})

/-- An allocation `A` of chores is EFX if for all agents `i, j` and every
chore `e ∈ A_i`, `c_i(A_i \ {e}) ≤ c_i(A_j)`. -/
@[expose] def IsChoreEFX (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n, ∀ e ∈ A.bundle i, V.val i (A.bundle i \ {e}) ≤ V.val i (A.bundle j)

theorem isChoreEFX_iff_not_stronglyEnvies (A : BundleAllocation n m) :
    IsChoreEFX V A ↔ ∀ i j : Fin n, ¬ choreStronglyEnvies V A i j := by
  constructor
  · intro h i j ⟨e, he, hlt⟩
    exact not_lt_of_ge (h i j e he) hlt
  · intro h i j e he
    exact not_lt.mp fun hlt => h i j ⟨e, he, hlt⟩

/-- Characterization matching Section 2 (`max_{e ∈ A_i} c_i(A_i \ {e}) ≤ min_j c_i(A_j)`). -/
theorem isChoreEFX_iff_max_le_min (hn : 0 < n) (A : BundleAllocation n m) :
    IsChoreEFX V A ↔
      ∀ i : Fin n, ∀ hne : (A.bundle i).Nonempty,
        ((A.bundle i).image fun e => V.val i (A.bundle i \ {e})).max' (hne.image _) ≤
          (Finset.univ.image fun j : Fin n => V.val i (A.bundle j)).min'
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩ |>.image _) := by
  constructor
  · intro h i hne
    refine Finset.max'_le _ _ _ fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.le_min' _ _ _ fun y hy => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact h i j e he
  · intro h i j e he
    have hne : (A.bundle i).Nonempty := ⟨e, he⟩
    have hle := h i hne
    have h1 : V.val i (A.bundle i \ {e}) ≤
        ((A.bundle i).image fun f => V.val i (A.bundle i \ {f})).max' (hne.image _) :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem (fun f => V.val i (A.bundle i \ {f})) he)
    have h2 : (Finset.univ.image fun k : Fin n => V.val i (A.bundle k)).min'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩ |>.image _) ≤ V.val i (A.bundle j) :=
      Finset.min'_le _ _
        (Finset.mem_image_of_mem (fun k => V.val i (A.bundle k)) (Finset.mem_univ j))
    exact h1.trans (hle.trans h2)

/-- Every allocation where each agent holds at most one chore is EFX. -/
theorem isChoreEFX_of_card_le_one {A : BundleAllocation n m}
    (hcard : ∀ i : Fin n, (A.bundle i).card ≤ 1) : IsChoreEFX V A := by
  intro i j e he
  have hsub : A.bundle i \ {e} = ∅ := by
    have hcard' : (A.bundle i \ {e}).card = 0 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he), Finset.card_singleton]
      have := hcard i
      omega
    exact Finset.card_eq_zero.mp hcard'
  rw [hsub]
  exact V.mono i (Finset.empty_subset _)

/-! ### The EFX-graph `G_A` and minimum edge set `E_A^{min}` -/

/-- Edge relation `(i, u) ∈ E_A` of the EFX-graph `G_A`: agent `i` can receive bundle `A_u`
without violating the EFX condition. -/
@[expose] def efxEdge (A : BundleAllocation n m) (i u : Fin n) : Prop :=
  ∀ e ∈ A.bundle u, ∀ k : Fin n, V.val i (A.bundle u \ {e}) ≤ V.val i (A.bundle k)

/-- Decidability of `efxEdge`. -/
def instDecidableEfxEdge (A : BundleAllocation n m) (i u : Fin n) :
    Decidable (efxEdge V A i u) :=
  inferInstanceAs
    (Decidable (∀ e ∈ A.bundle u, ∀ k : Fin n, V.val i (A.bundle u \ {e}) ≤ V.val i (A.bundle k)))

/-- Boolean adjacency matrix of the EFX-graph `G_A = (N, U; E_A)` on `Fin n × Fin n`. -/
@[expose] def efxGraph (A : BundleAllocation n m) : Fin n × Fin n → Bool :=
  fun p => @decide (efxEdge V A p.1 p.2) (instDecidableEfxEdge V A p.1 p.2)

@[simp] theorem efxGraph_eq_true_iff (A : BundleAllocation n m) (i u : Fin n) :
    efxGraph V A (i, u) = true ↔ efxEdge V A i u := by
  simp only [efxGraph, decide_eq_true_eq]

/-- Minimum-cost edge relation `(i, u) ∈ E_A^{min}`: `(i, u) ∈ E_A` and `A_u` attains
`min_{k ∈ U} c_i(A_k)`. -/
@[expose] def efxMinEdge (A : BundleAllocation n m) (i u : Fin n) : Prop :=
  efxEdge V A i u ∧ ∀ k : Fin n, V.val i (A.bundle u) ≤ V.val i (A.bundle k)

theorem efxMinEdge_iff (A : BundleAllocation n m) (i u : Fin n) :
    efxMinEdge V A i u ↔ ∀ k : Fin n, V.val i (A.bundle u) ≤ V.val i (A.bundle k) := by
  refine ⟨fun h => h.2, fun h => ⟨fun e _ k => (V.mono i Finset.sdiff_subset).trans (h k), h⟩⟩

/-- Canonical minimum-cost bundle index `argmin_{u ∈ U} c_i(A_u)` for agent `i`, breaking ties
by smallest index. -/
@[expose] def minCostBundle (hn : 0 < n) (A : BundleAllocation n m) (i : Fin n) : Fin n :=
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let minC := ((Finset.univ : Finset (Fin n)).image fun u => V.val i (A.bundle u)).min'
    (hne.image _)
  ((Finset.univ : Finset (Fin n)).filter fun u => V.val i (A.bundle u) = minC).min' <| by
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp
      (((Finset.univ : Finset (Fin n)).image fun u => V.val i (A.bundle u)).min'_mem (hne.image _))
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩

theorem minCostBundle_le (hn : 0 < n) (A : BundleAllocation n m) (i k : Fin n) :
    V.val i (A.bundle (minCostBundle V hn A i)) ≤ V.val i (A.bundle k) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let minC := ((Finset.univ : Finset (Fin n)).image fun u => V.val i (A.bundle u)).min'
    (hne.image _)
  have hfilt : ((Finset.univ : Finset (Fin n)).filter fun u =>
      V.val i (A.bundle u) = minC).Nonempty := by
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp
      (((Finset.univ : Finset (Fin n)).image fun u => V.val i (A.bundle u)).min'_mem (hne.image _))
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  have heq : V.val i (A.bundle (minCostBundle V hn A i)) = minC :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hfilt)).2
  rw [heq]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

theorem efxMinEdge_minCostBundle (hn : 0 < n) (A : BundleAllocation n m) (i : Fin n) :
    efxMinEdge V A i (minCostBundle V hn A i) :=
  (efxMinEdge_iff V A i _).mpr (minCostBundle_le V hn A i)

/-- Every EFX allocation induces a perfect matching (the identity permutation) in its EFX-graph. -/
theorem hasPerfectMatching_of_isChoreEFX {A : BundleAllocation n m} (hEFX : IsChoreEFX V A) :
    HasPerfectMatching (efxGraph V A) :=
  ⟨Equiv.refl (Fin n), fun i => (efxGraph_eq_true_iff V A i i).mpr fun e he k => hEFX i k e he⟩

/-! ### Observation 2.2 -/

/-- **Observation 2.2 (i)**: if `|A_u| ≤ 1`, then `(i, u) ∈ E_A` for every
agent `i ∈ N`. -/
theorem efxEdge_of_card_le_one {A : BundleAllocation n m} {u : Fin n}
    (hcard : (A.bundle u).card ≤ 1) (i : Fin n) : efxEdge V A i u := by
  intro e he k
  have hsub : A.bundle u \ {e} = ∅ := by
    have h0 : (A.bundle u \ {e}).card = 0 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he), Finset.card_singleton]
      omega
    exact Finset.card_eq_zero.mp h0
  rw [hsub]
  exact V.mono i (Finset.empty_subset _)

/-- **Observation 2.2 (ii)**: for every agent `i ∈ N`, there exists `u ∈ U`
such that `(i, u) ∈ E_A^{min}`. -/
theorem exists_efxMinEdge (hn : 0 < n) (A : BundleAllocation n m) (i : Fin n) :
    ∃ u : Fin n, efxMinEdge V A i u :=
  ⟨minCostBundle V hn A i, efxMinEdge_minCostBundle V hn A i⟩

/-- Rotating along the periodic orbit of a periodic point `x` of `g : α → α` on a finite type
yields a cycle set `C` (every element of which is an iterate `g^[k] x`) and a permutation `σ`
agreeing with `g` on `C` and fixing elements outside `C`. -/
theorem exists_perm_rotate_periodic_cycle {α : Type*} [Finite α]
    (g : α → α) {x : α} (hx : x ∈ Function.periodicPts g) :
    ∃ (C : Finset α) (σ : Equiv.Perm α),
      x ∈ C ∧
      (∀ a ∈ C, ∃ k : ℕ, g^[k] x = a) ∧
      (∀ a ∈ C, σ a = g a) ∧
      (∀ a, a ∉ C → σ a = a) := by
  classical
  obtain ⟨p, hp_pos, hp_per⟩ := Function.mem_periodicPts.mp hx
  let minP := Function.minimalPeriod g x
  have hminP_pos : 0 < minP := Function.minimalPeriod_pos_of_mem_periodicPts hx
  have hminP_per : g^[minP] x = x := Function.iterate_minimalPeriod
  let C : Finset α := (Finset.range minP).image (fun k => g^[k] x)
  have hmem_x : x ∈ C := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hminP_pos, rfl⟩
  have hg_mem : ∀ a ∈ C, g a ∈ C := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    have hklt : k < minP := Finset.mem_range.mp hk
    rw [← Function.iterate_succ_apply' g k x, Nat.succ_eq_add_one]
    by_cases hlast : k + 1 = minP
    · rw [hlast, hminP_per]
      exact hmem_x
    · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
  have hfn_inj : Function.Injective (fun a : α => if a ∈ C then g a else a) := by
    have hinj_on : Set.InjOn g (C : Set α) := by
      intro a ha b hb hab
      obtain ⟨ka, hka, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨kb, hkb, rfl⟩ := Finset.mem_image.mp hb
      have hka_lt : ka < minP := Finset.mem_range.mp hka
      have hkb_lt : kb < minP := Finset.mem_range.mp hkb
      have hsucc : g^[ka + 1] x = g^[kb + 1] x := by
        simpa only [Function.iterate_succ_apply'] using hab
      have hmod : (ka + 1) % minP = (kb + 1) % minP := by
        have h1 : g^[(ka + 1) % minP] x = g^[ka + 1] x :=
          Function.IsPeriodicPt.iterate_mod_apply hminP_per (ka + 1)
        have h2 : g^[(kb + 1) % minP] x = g^[kb + 1] x :=
          Function.IsPeriodicPt.iterate_mod_apply hminP_per (kb + 1)
        exact Function.iterate_injOn_Iio_minimalPeriod
          (Nat.mod_lt _ hminP_pos) (Nat.mod_lt _ hminP_pos) (h1.trans (hsucc.trans h2.symm))
      have hka_eq : ka = kb := by
        by_cases h1 : ka + 1 = minP <;> by_cases h2 : kb + 1 = minP
        · omega
        · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod
          omega
        · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod
          omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
          omega
      rw [hka_eq]
    intro a b hab
    dsimp only at hab
    by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
    · rw [ite_eq_left ha, ite_eq_left hb] at hab
      exact hinj_on ha hb hab
    · rw [ite_eq_left ha, ite_eq_right hb] at hab
      exact absurd (hab ▸ hg_mem a ha) hb
    · rw [ite_eq_right ha, ite_eq_left hb] at hab
      exact absurd (hab.symm ▸ hg_mem b hb) ha
    · rw [ite_eq_right ha, ite_eq_right hb] at hab
      exact hab
  refine ⟨C, Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hfn_inj), hmem_x, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨k, rfl⟩
  · intro a ha
    change (if a ∈ C then g a else a) = g a
    exact ite_eq_left ha
  · intro a ha
    change (if a ∈ C then g a else a) = a
    exact ite_eq_right ha

/-- **Observation 2.2 (iii)**: if `G_A` has a perfect matching, then `G_A`
has a perfect matching `X` such that `(i, X(i)) ∈ E_A^{min}` for some agent `i ∈ N`. -/
theorem exists_perfectMatching_with_efxMinEdge (hn : 0 < n) {A : BundleAllocation n m}
    (hpm : HasPerfectMatching (efxGraph V A)) :
    ∃ X : Equiv.Perm (Fin n),
      (∀ i : Fin n, efxEdge V A i (X i)) ∧ ∃ i : Fin n, efxMinEdge V A i (X i) := by
  obtain ⟨Y, hY⟩ := hpm
  have hY' : ∀ i : Fin n, efxEdge V A i (Y i) := fun i => (efxGraph_eq_true_iff V A i _).mp (hY i)
  let f : Fin n → Fin n := minCostBundle V hn A
  let g : Fin n → Fin n := fun i => Y.symm (f i)
  obtain ⟨t, ht⟩ := Cslib.FunctionalGraph.exists_iterate_mem_periodicPts g ⟨0, hn⟩
  obtain ⟨C, σ, hxC, _, hσ_in, hσ_out⟩ := exists_perm_rotate_periodic_cycle g ht
  refine ⟨σ.trans Y, fun i => ?_, g^[t] ⟨0, hn⟩, ?_⟩
  · by_cases hi : i ∈ C
    · rw [Equiv.trans_apply, hσ_in i hi]
      simp only [g, Equiv.apply_symm_apply]
      exact (efxMinEdge_minCostBundle V hn A i).1
    · rw [Equiv.trans_apply, hσ_out i hi]
      exact hY' i
  · rw [Equiv.trans_apply, hσ_in _ hxC]
    simp only [g, Equiv.apply_symm_apply]
    exact efxMinEdge_minCostBundle V hn A _

/-! ### Computable perfect-matching extraction & Observation 2.3 -/

/-- **Observation 2.3 (core)**: relabeling `A` by any perfect matching `X`
of `G_A` yields an EFX allocation of the exact same chore subset. -/
theorem isChoreEFX_relabel_of_matching {A : BundleAllocation n m} {X : Equiv.Perm (Fin n)}
    (hX : ∀ i : Fin n, efxEdge V A i (X i)) :
    IsChoreEFX V (A.relabel X) :=
  fun i j e he => hX i e he (X j)

/-- **Observation 2.3 (existence)**: if `G_A` has a perfect matching, then
there exists an EFX allocation of the same chore subset `A.allocatedGoods`. -/
theorem exists_isChoreEFX_of_hasPerfectMatching {A : BundleAllocation n m}
    (hpm : HasPerfectMatching (efxGraph V A)) :
    ∃ A' : BundleAllocation n m, A'.allocatedGoods = A.allocatedGoods ∧ IsChoreEFX V A' := by
  obtain ⟨X, hX⟩ := hpm
  exact ⟨A.relabel X, BundleAllocation.allocatedGoods_relabel A X,
    isChoreEFX_relabel_of_matching V fun i => (efxGraph_eq_true_iff V A i _).mp (hX i)⟩

end FairnessDefs

section ComputableMatching

/-- Extracts a bijection `Fin n ≃ Fin n` from a matching `M : Finset (Fin n × Fin n)` of
cardinality `n`. -/
def permOfMatching {n : ℕ} {G : Fin n × Fin n → Bool}
    (M : Finset (Fin n × Fin n)) (hM : IsMatching G M) (hcard : M.card = n) :
    Equiv.Perm (Fin n) := by
  have hfst_inj : Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) := by
    intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ (hu : u₁ = u₂)
    subst hu
    exact Prod.ext rfl (hM.2.1 u₁ v₁ v₂ h₁ h₂)
  have hfst_univ : M.image Prod.fst = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by simp [Finset.card_image_of_injOn hfst_inj, hcard])
  have hsnd_inj : Set.InjOn Prod.snd (M : Set (Fin n × Fin n)) := by
    intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ (hv : v₁ = v₂)
    subst hv
    exact Prod.ext (hM.2.2 u₁ u₂ v₁ h₁ h₂) rfl
  have hsnd_univ : M.image Prod.snd = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by simp [Finset.card_image_of_injOn hsnd_inj, hcard])
  have hex_right (i : Fin n) : (Finset.univ.filter fun u : Fin n => (i, u) ∈ M).Nonempty := by
    have hi : i ∈ M.image Prod.fst := hfst_univ.symm ▸ Finset.mem_univ i
    obtain ⟨⟨_, u⟩, hmem, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hmem⟩⟩
  have hex_left (u : Fin n) : (Finset.univ.filter fun i : Fin n => (i, u) ∈ M).Nonempty := by
    have hu : u ∈ M.image Prod.snd := hsnd_univ.symm ▸ Finset.mem_univ u
    obtain ⟨⟨i, _⟩, hmem, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩⟩
  exact
    { toFun := fun i => (Finset.univ.filter fun u : Fin n => (i, u) ∈ M).min' (hex_right i)
      invFun := fun u => (Finset.univ.filter fun i : Fin n => (i, u) ∈ M).min' (hex_left u)
      left_inv := fun i => by
        have h1 : (i, (Finset.univ.filter fun u : Fin n => (i, u) ∈ M).min' (hex_right i)) ∈ M :=
          (Finset.mem_filter.mp (Finset.min'_mem _ (hex_right i))).2
        have h2 : ((Finset.univ.filter fun j : Fin n =>
            (j, (Finset.univ.filter fun u : Fin n => (i, u) ∈ M).min' (hex_right i)) ∈ M).min'
            (hex_left _),
            (Finset.univ.filter fun u : Fin n => (i, u) ∈ M).min' (hex_right i)) ∈ M :=
          (Finset.mem_filter.mp (Finset.min'_mem _ (hex_left _))).2
        exact hM.2.2 _ _ _ h2 h1
      right_inv := fun u => by
        have h1 : ((Finset.univ.filter fun i : Fin n => (i, u) ∈ M).min' (hex_left u), u) ∈ M :=
          (Finset.mem_filter.mp (Finset.min'_mem _ (hex_left u))).2
        have h2 : ((Finset.univ.filter fun i : Fin n => (i, u) ∈ M).min' (hex_left u),
            (Finset.univ.filter fun v : Fin n =>
              ((Finset.univ.filter fun i : Fin n => (i, u) ∈ M).min' (hex_left u), v) ∈ M).min'
              (hex_right _)) ∈ M :=
          (Finset.mem_filter.mp (Finset.min'_mem _ (hex_right _))).2
        exact hM.2.1 _ _ _ h2 h1 }

theorem permOfMatching_mem {n : ℕ} {G : Fin n × Fin n → Bool}
    (M : Finset (Fin n × Fin n)) (hM : IsMatching G M) (hcard : M.card = n) (i : Fin n) :
    (i, permOfMatching M hM hcard i) ∈ M := by
  have hfst_inj : Set.InjOn Prod.fst (M : Set (Fin n × Fin n)) := by
    intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ (hu : u₁ = u₂)
    subst hu
    exact Prod.ext rfl (hM.2.1 u₁ v₁ v₂ h₁ h₂)
  have hfst_univ : M.image Prod.fst = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by simp [Finset.card_image_of_injOn hfst_inj, hcard])
  have hex_right : (Finset.univ.filter fun u : Fin n => (i, u) ∈ M).Nonempty := by
    have hi : i ∈ M.image Prod.fst := hfst_univ.symm ▸ Finset.mem_univ i
    obtain ⟨⟨_, u⟩, hmem, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hmem⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hex_right)).2

theorem permOfMatching_edge {n : ℕ} {G : Fin n × Fin n → Bool}
    (M : Finset (Fin n × Fin n)) (hM : IsMatching G M) (hcard : M.card = n) (i : Fin n) :
    G (i, permOfMatching M hM hcard i) = true :=
  hM.1 _ (permOfMatching_mem M hM hcard i)

/-- Computable perfect-matching solver on `G : Fin n × Fin n → Bool` using
`CslibFrontier`'s verified `bipartiteMatching` (Edmonds–Karp) solver. -/
def findPerfectMatching {n : ℕ} (G : Fin n × Fin n → Bool) : Option (Equiv.Perm (Fin n)) :=
  let res := bipartiteMatching G
  if h : res.matching.card = n then
    some (permOfMatching res.matching (bipartiteMatching_correct G).1.1 h)
  else
    none

theorem findPerfectMatching_isSome_iff {n : ℕ} (G : Fin n × Fin n → Bool) :
    (findPerfectMatching G).isSome ↔ HasPerfectMatching G := by
  rw [← decidePerfectMatching_eq_true_iff]
  simp only [findPerfectMatching, decidePerfectMatching, decide_eq_true_eq]
  split_ifs with h <;> simp [h]

theorem findPerfectMatching_spec {n : ℕ} {G : Fin n × Fin n → Bool} {σ : Equiv.Perm (Fin n)}
    (h : findPerfectMatching G = some σ) (i : Fin n) : G (i, σ i) = true := by
  simp only [findPerfectMatching] at h
  split_ifs at h with hcard
  cases h
  exact permOfMatching_edge _ _ hcard i

/-- Polynomial upper bound on the number of Edmonds–Karp augmentations performed by
`bipartiteMatching G` on an `n × n` bipartite graph. -/
theorem bipartiteMatching_augmentations_le {n : ℕ} (G : Fin n × Fin n → Bool) :
    (bipartiteMatching G).augmentations ≤ (2 + 2 * n) ^ 2 * (n + 1) := by
  have hst : (bipartiteFinNetwork G).s ≠ (bipartiteFinNetwork G).t := fun h =>
    bipartiteNetwork_s_ne_t G ((bipartiteFinEquiv n n).injective h)
  have haug := (edmondsKarpDense_correct (N := bipartiteFinNetwork G) hst).2.2.2.2.1
  have hsym : (bipartiteFinNetwork G).symArcs.card ≤ (2 + 2 * n) ^ 2 := by
    calc (bipartiteFinNetwork G).symArcs.card
        ≤ (Finset.univ : Finset (Fin (2 + (n + n)) × Fin (2 + (n + n)))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = (2 + (n + n)) * (2 + (n + n)) := by
          simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      _ = (2 + 2 * n) ^ 2 := by
          rw [sq, show 2 + (n + n) = 2 + 2 * n by omega]
  have hhalf : (2 + (n + n)) / 2 = n + 1 := by omega
  change (edmondsKarpDense (bipartiteFinNetwork G)).augmentations ≤ _
  rw [hhalf] at haug
  exact haug.trans (Nat.mul_le_mul_right _ hsym)

/-- Work charged to one call to `bipartiteMatching` on an `n × n` bipartite graph:
each augmentation BFS traverses at most `(2 + 2 * n) ^ 2` directed edges, plus `n ^ 2` for
matching extraction. -/
@[expose] def matchingWork {n : ℕ} (G : Fin n × Fin n → Bool) : ℕ :=
  ((bipartiteMatching G).augmentations + 1) * (2 + 2 * n) ^ 2 + n * n

theorem matchingWork_le {n : ℕ} (G : Fin n × Fin n → Bool) :
    matchingWork G ≤ ((2 + 2 * n) ^ 2 * (n + 1) + 1) * (2 + 2 * n) ^ 2 + n * n := by
  have h := bipartiteMatching_augmentations_le G
  dsimp only [matchingWork]
  gcongr

/-- Computable reconstruction of an EFX allocation from an allocation `A` to `U` whose
EFX-graph has a perfect matching (Observation 2.3). -/
def efxFromMatching {n m : ℕ} {R : Type*} [LinearOrder R] (V : MonotoneValuation n m R)
    (A : BundleAllocation n m) : BundleAllocation n m :=
  match findPerfectMatching (efxGraph V A) with
  | some X => A.relabel X
  | none => A

theorem efxFromMatching_allocatedGoods {n m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation n m R) (A : BundleAllocation n m) :
    (efxFromMatching V A).allocatedGoods = A.allocatedGoods := by
  unfold efxFromMatching
  cases findPerfectMatching (efxGraph V A) with
  | none => rfl
  | some X => exact BundleAllocation.allocatedGoods_relabel A X

theorem isChoreEFX_efxFromMatching {n m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation n m R) {A : BundleAllocation n m}
    (hpm : HasPerfectMatching (efxGraph V A)) :
    IsChoreEFX V (efxFromMatching V A) := by
  have hsome : (findPerfectMatching (efxGraph V A)).isSome :=
    (findPerfectMatching_isSome_iff _).mpr hpm
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp hsome
  unfold efxFromMatching
  rw [hX]
  exact isChoreEFX_relabel_of_matching V fun i =>
    (efxGraph_eq_true_iff V A i _).mp (findPerfectMatching_spec hX i)

/-- Timed version of Observation 2.3 in `TimeM ℕ`:
charges `n * n * (m + n)` operations to construct `G_A`, `matchingWork (efxGraph V A)` for
`bipartiteMatching`, and `n` operations to relabel the bundles. -/
def efxFromMatchingTimed {n m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation n m R) (A : BundleAllocation n m) :
    TimeM ℕ (BundleAllocation n m) :=
  ⟨efxFromMatching V A, n * n * (m + n) + matchingWork (efxGraph V A) + n⟩

theorem efxFromMatchingTimed_ret {n m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation n m R) (A : BundleAllocation n m) :
    (efxFromMatchingTimed V A).ret = efxFromMatching V A := by rfl

/-- Unconditional polynomial time bound on `efxFromMatchingTimed V A`. -/
theorem efxFromMatchingTimed_time_le {n m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation n m R) (A : BundleAllocation n m) :
    (efxFromMatchingTimed V A).time ≤
      n * n * (m + n) +
        (((2 + 2 * n) ^ 2 * (n + 1) + 1) * (2 + 2 * n) ^ 2 + n * n) + n := by
  dsimp only [efxFromMatchingTimed]
  have h := matchingWork_le (efxGraph V A)
  omega

/-- **Observation 2.3 (algorithmic + polynomial time)**:
`efxFromMatchingTimed V A` produces an EFX allocation of `A.allocatedGoods` whenever `G_A`
has a perfect matching, in time bounded by an explicit polynomial in `(n, m)`. -/
theorem efxFromMatchingTimed_spec {n m : ℕ} {R : Type*} [LinearOrder R]
    (V : MonotoneValuation n m R) {A : BundleAllocation n m}
    (hpm : HasPerfectMatching (efxGraph V A)) :
    let res := efxFromMatchingTimed V A
    res.ret.allocatedGoods = A.allocatedGoods ∧
      IsChoreEFX V res.ret ∧
      res.time ≤ n * n * (m + n) +
        (((2 + 2 * n) ^ 2 * (n + 1) + 1) * (2 + 2 * n) ^ 2 + n * n) + n := by
  refine ⟨efxFromMatching_allocatedGoods V A, isChoreEFX_efxFromMatching V hpm, ?_⟩
  dsimp only [efxFromMatchingTimed]
  have h := matchingWork_le (efxGraph V A)
  omega

end ComputableMatching

/-! ### Lemma 2.4 and Corollary 2.5 -/

section BasicLemma

variable {n m : ℕ} {R : Type*}

/-- **Lemma 2.4 (ii)**, generalized to arbitrary monotone costs and any
target slot `v`: adding an unallocated chore `e` to `A_v` preserves all edges `(j, u) ∈ E_A`
with `u ≠ v`. -/
theorem efxEdge_giveGood_of_ne [LinearOrder R] (V : MonotoneValuation n m R)
    {A : BundleAllocation n m} {v : Fin n} {e : Fin m} (he : e ∉ A.allocatedGoods)
    {j u : Fin n} (huv : u ≠ v) (hedge : efxEdge V A j u) :
    efxEdge V (A.giveGood v e he) j u := by
  intro f hf k
  rw [BundleAllocation.giveGood_bundle_of_ne A e he huv] at hf ⊢
  have hsub : A.bundle k ⊆ (A.giveGood v e he).bundle k := by
    by_cases hkv : k = v
    · subst hkv
      rw [BundleAllocation.giveGood_bundle_self]
      exact Finset.subset_insert _ _
    · rw [BundleAllocation.giveGood_bundle_of_ne A e he hkv]
  exact (hedge f hf k).trans (V.mono j hsub)

/-- **Lemma 2.4 (i)**, for an agent `i` whose cost function is additive
(even if other agents have arbitrary monotone cost functions): adding a chore `e ∉ M'` with
`c_i(e) ≤ c_i(e')` for all `e' ∈ M'` to a minimum-cost bundle `u_i` preserves `(i, u_i) ∈ E_{A'}`.
-/
theorem efxEdge_giveGood_self_of_min_additive
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (V : MonotoneValuation n m R) {i : Fin n} {w : Fin m → R}
    (hadd : ∀ S : Finset (Fin m), V.val i S = ∑ f ∈ S, w f)
    {A : BundleAllocation n m} {e : Fin m} (he : e ∉ A.allocatedGoods)
    (hmin_chore : ∀ e' ∈ A.allocatedGoods, w e ≤ w e')
    {u_i : Fin n} (hmin_edge : efxMinEdge V A i u_i) :
    efxEdge V (A.giveGood u_i e he) i u_i := by
  intro f hf k
  rw [BundleAllocation.giveGood_bundle_self] at hf ⊢
  have he_not : e ∉ A.bundle u_i := fun hmem =>
    he (BundleAllocation.mem_allocatedGoods.mpr ⟨u_i, hmem⟩)
  have hAk_le : V.val i (A.bundle u_i) ≤ V.val i ((A.giveGood u_i e he).bundle k) := by
    have hsub : A.bundle k ⊆ (A.giveGood u_i e he).bundle k := by
      by_cases hku : k = u_i
      · subst hku
        rw [BundleAllocation.giveGood_bundle_self]
        exact Finset.subset_insert _ _
      · rw [BundleAllocation.giveGood_bundle_of_ne A e he hku]
    exact (hmin_edge.2 k).trans (V.mono i hsub)
  have hremove : V.val i (insert e (A.bundle u_i) \ {f}) ≤ V.val i (A.bundle u_i) := by
    rcases Finset.mem_insert.mp hf with rfl | hf_mem
    · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert he_not]
    · have hf_alloc : f ∈ A.allocatedGoods :=
        BundleAllocation.mem_allocatedGoods.mpr ⟨u_i, hf_mem⟩
      have hwe : w e ≤ w f := hmin_chore f hf_alloc
      rw [hadd, hadd]
      have hsum1 :
          (∑ x ∈ insert e (A.bundle u_i) \ {f}, w x) + w f =
            ∑ x ∈ insert e (A.bundle u_i), w x := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.sum_erase_add _ _ hf]
      have hsum2 :
          ∑ x ∈ insert e (A.bundle u_i), w x = (∑ x ∈ A.bundle u_i, w x) + w e := by
        rw [Finset.sum_insert he_not, add_comm]
      have hle :
          (∑ x ∈ insert e (A.bundle u_i) \ {f}, w x) + w f ≤
            (∑ x ∈ A.bundle u_i, w x) + w f := by
        rw [hsum1, hsum2]
        exact add_le_add le_rfl hwe
      exact le_of_add_le_add_right hle
  exact hremove.trans hAk_le

/-- **Lemma 2.4 (i)** specialized to `AdditiveValuation`. -/
theorem efxEdge_giveGood_self_of_min
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (W : AdditiveValuation n m R) {A : BundleAllocation n m} {i u_i : Fin n} {e : Fin m}
    (he : e ∉ A.allocatedGoods) (hmin_chore : ∀ e' ∈ A.allocatedGoods, W.weight i e ≤ W.weight i e')
    (hmin_edge : efxMinEdge W.toMonotoneValuation A i u_i) :
    efxEdge W.toMonotoneValuation (A.giveGood u_i e he) i u_i :=
  efxEdge_giveGood_self_of_min_additive W.toMonotoneValuation (fun _ => rfl) he hmin_chore hmin_edge

/-- **Lemma 2.4**: combined parts (i) and (ii). -/
theorem lemma_basic
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (W : AdditiveValuation n m R) {A : BundleAllocation n m} {i u_i : Fin n} {e : Fin m}
    (he : e ∉ A.allocatedGoods) (hmin_chore : ∀ e' ∈ A.allocatedGoods, W.weight i e ≤ W.weight i e')
    (hmin_edge : efxMinEdge W.toMonotoneValuation A i u_i) :
    efxEdge W.toMonotoneValuation (A.giveGood u_i e he) i u_i ∧
      ∀ j u : Fin n, u ≠ u_i →
        efxEdge W.toMonotoneValuation A j u →
          efxEdge W.toMonotoneValuation (A.giveGood u_i e he) j u :=
  ⟨efxEdge_giveGood_self_of_min W he hmin_chore hmin_edge,
    fun _ _ huv hedge => efxEdge_giveGood_of_ne W.toMonotoneValuation he huv hedge⟩

/-- **Corollary 2.5**, generalized to an additive agent `i` inside an arbitrary
monotone profile `V`: if `X` is a perfect matching in `G_A` with `(i, X(i)) ∈ E_A^{min}` and
`c_i(e) ≤ c_i(e')` for all `e' ∈ M'`, then `X` remains a perfect matching in `G_{A'}` after
adding `e` to `A_{X(i)}`. -/
theorem perfectMatching_giveGood_of_efxMinEdge_additive
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (V : MonotoneValuation n m R) {i : Fin n} {w : Fin m → R}
    (hadd : ∀ S : Finset (Fin m), V.val i S = ∑ f ∈ S, w f)
    {A : BundleAllocation n m} {X : Equiv.Perm (Fin n)}
    (hX : ∀ j : Fin n, efxEdge V A j (X j))
    (hmin_edge : efxMinEdge V A i (X i))
    {e : Fin m} (he : e ∉ A.allocatedGoods)
    (hmin_chore : ∀ e' ∈ A.allocatedGoods, w e ≤ w e') :
    ∀ j : Fin n, efxEdge V (A.giveGood (X i) e he) j (X j) := by
  intro j
  by_cases hji : j = i
  · subst hji
    exact efxEdge_giveGood_self_of_min_additive V hadd he hmin_chore hmin_edge
  · exact efxEdge_giveGood_of_ne V he (X.injective.ne hji) (hX j)

/-- **Corollary 2.5** for `AdditiveValuation`. -/
theorem perfectMatching_giveGood_of_efxMinEdge
    [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
    (W : AdditiveValuation n m R) {A : BundleAllocation n m} {X : Equiv.Perm (Fin n)}
    (hX : ∀ j : Fin n, efxEdge W.toMonotoneValuation A j (X j))
    {i : Fin n} (hmin_edge : efxMinEdge W.toMonotoneValuation A i (X i))
    {e : Fin m} (he : e ∉ A.allocatedGoods)
    (hmin_chore : ∀ e' ∈ A.allocatedGoods, W.weight i e ≤ W.weight i e') :
    ∀ j : Fin n, efxEdge W.toMonotoneValuation (A.giveGood (X i) e he) j (X j) :=
  perfectMatching_giveGood_of_efxMinEdge_additive W.toMonotoneValuation
    (fun _ => rfl) hX hmin_edge he hmin_chore

/-- Canonical minimum-cost chore for agent `i` in a nonempty remaining set `rem`, breaking ties
by smallest chore index. -/
@[expose] def minChore [AddCommMonoid R] [LinearOrder R] (W : AdditiveValuation n m R)
    (i : Fin n) (rem : Finset (Fin m)) (hrem : rem.Nonempty) : Fin m :=
  let minW := (rem.image (W.weight i)).min' (hrem.image _)
  (rem.filter fun e => W.weight i e = minW).min' <| by
    obtain ⟨e, he, hew⟩ := Finset.mem_image.mp ((rem.image (W.weight i)).min'_mem (hrem.image _))
    exact ⟨e, Finset.mem_filter.mpr ⟨he, hew⟩⟩

private theorem minChore_spec [AddCommMonoid R] [LinearOrder R] (W : AdditiveValuation n m R)
    (i : Fin n) (rem : Finset (Fin m)) (hrem : rem.Nonempty) :
    minChore W i rem hrem ∈ rem ∧
      W.weight i (minChore W i rem hrem) = (rem.image (W.weight i)).min' (hrem.image _) := by
  let minW := (rem.image (W.weight i)).min' (hrem.image _)
  have hne : (rem.filter fun e => W.weight i e = minW).Nonempty := by
    obtain ⟨e, he, hew⟩ := Finset.mem_image.mp ((rem.image (W.weight i)).min'_mem (hrem.image _))
    exact ⟨e, Finset.mem_filter.mpr ⟨he, hew⟩⟩
  exact Finset.mem_filter.mp ((rem.filter fun e => W.weight i e = minW).min'_mem hne)

theorem minChore_mem [AddCommMonoid R] [LinearOrder R] (W : AdditiveValuation n m R)
    (i : Fin n) (rem : Finset (Fin m)) (hrem : rem.Nonempty) :
    minChore W i rem hrem ∈ rem :=
  (minChore_spec W i rem hrem).1

theorem minChore_le [AddCommMonoid R] [LinearOrder R] (W : AdditiveValuation n m R)
    (i : Fin n) {rem : Finset (Fin m)} (hrem : rem.Nonempty) {e : Fin m} (he : e ∈ rem) :
    W.weight i (minChore W i rem hrem) ≤ W.weight i e := by
  rw [(minChore_spec W i rem hrem).2]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem (W.weight i) he)

end BasicLemma

/-! ### Example 2.1 (`\label{ex:1}`, Table 1 & Figure 1) -/

section Example1

/-- Cost table of Example 2.1 (`\label{ex:1}`, Table 1): `N = {1, 2, 3}`, `M = {e_1, …, e_6}`. -/
def exampleCost : AdditiveValuation 3 6 ℕ where
  weight
    | ⟨0, _⟩, ⟨0, _⟩ => 2 | ⟨0, _⟩, ⟨1, _⟩ => 0 | ⟨0, _⟩, ⟨2, _⟩ => 5
    | ⟨0, _⟩, ⟨3, _⟩ => 2 | ⟨0, _⟩, ⟨4, _⟩ => 5 | ⟨0, _⟩, ⟨5, _⟩ => 2
    | ⟨1, _⟩, ⟨0, _⟩ => 2 | ⟨1, _⟩, ⟨1, _⟩ => 4 | ⟨1, _⟩, ⟨2, _⟩ => 3
    | ⟨1, _⟩, ⟨3, _⟩ => 3 | ⟨1, _⟩, ⟨4, _⟩ => 0 | ⟨1, _⟩, ⟨5, _⟩ => 3
    | ⟨2, _⟩, _ => 1
  weight_nonneg _ _ := Nat.zero_le _

/-- Bundle allocation `A = ({e_1, e_2}, {e_3, e_4}, {e_5, e_6})` of Example 2.1. -/
def exampleAlloc : BundleAllocation 3 6 :=
  BundleAllocation.ofAssignment fun
    | ⟨0, _⟩ | ⟨1, _⟩ => 0
    | ⟨2, _⟩ | ⟨3, _⟩ => 1
    | ⟨4, _⟩ | ⟨5, _⟩ => 2

/-- Verification of Example 2.1 (`\label{ex:1}`, Figure 1): exact EFX-graph edges, minimum edges,
and resulting EFX allocation from the unique perfect matching `u ↦ u`. -/
theorem example1_verified :
    exampleAlloc.IsComplete ∧
      efxMinEdge exampleCost.toMonotoneValuation exampleAlloc 0 0 ∧
      ¬ efxEdge exampleCost.toMonotoneValuation exampleAlloc 0 1 ∧
      ¬ efxEdge exampleCost.toMonotoneValuation exampleAlloc 0 2 ∧
      ¬ efxEdge exampleCost.toMonotoneValuation exampleAlloc 1 0 ∧
      efxEdge exampleCost.toMonotoneValuation exampleAlloc 1 1 ∧
      ¬ efxMinEdge exampleCost.toMonotoneValuation exampleAlloc 1 1 ∧
      efxMinEdge exampleCost.toMonotoneValuation exampleAlloc 1 2 ∧
      efxMinEdge exampleCost.toMonotoneValuation exampleAlloc 2 0 ∧
      efxMinEdge exampleCost.toMonotoneValuation exampleAlloc 2 1 ∧
      efxMinEdge exampleCost.toMonotoneValuation exampleAlloc 2 2 ∧
      IsChoreEFX exampleCost.toMonotoneValuation exampleAlloc := by
  have hc : exampleAlloc.IsComplete := BundleAllocation.isComplete_ofAssignment _
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (efxMinEdge_iff _ _ _ _).mpr (by decide)
  · intro h; exact absurd (h 3 (by decide) 0) (by decide)
  · intro h; exact absurd (h 5 (by decide) 0) (by decide)
  · intro h; exact absurd (h 0 (by decide) 2) (by decide)
  · exact fun e he k => by revert e k; decide
  · intro h; exact absurd (h.2 2) (by decide)
  · exact (efxMinEdge_iff _ _ _ _).mpr (by decide)
  · exact (efxMinEdge_iff _ _ _ _).mpr (by decide)
  · exact (efxMinEdge_iff _ _ _ _).mpr (by decide)
  · exact (efxMinEdge_iff _ _ _ _).mpr (by decide)
  · exact fun i j e he => by revert i j e; decide

end Example1

end Papers.arxiv_2305_04168
