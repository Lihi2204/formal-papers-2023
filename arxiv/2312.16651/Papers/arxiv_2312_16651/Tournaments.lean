module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teresa I. Hoekstra-Mendoza, Miguel E.
   Licona-Velázquez, Rocío Rojas-Monroy, "The kernel-subdivision number of a digraph",
   arXiv:2312.16651 (v1), https://arxiv.org/abs/2312.16651. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Tournament
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2312_16651.KernelSubdivisionCost

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card

/-!
# Kernel-Subdivision Numbers of Tournaments

This module formalizes the tournament bounds and examples from Section 1.1 of
`arXiv:2312.16651v1` (*The kernel-subdivision number of a digraph*, by Teresa I. Hoekstra-Mendoza,
Miguel E. Licona-Velázquez, and Rocío Rojas-Monroy), proved under standard Lean axioms:

1. **General tournament bounds**: sharp bounds
   $\alpha(T) - 1 \le \kappa(T) \le \binom{\alpha(T)}{2} = \sum_{i=1}^{\alpha(T)-1} i$ for every
   finite tournament `T`.
2. **Small absorption numbers**: exact equality $\kappa(T) = \binom{\alpha(T)}{2}$ whenever
   $\alpha(T) \le 2$.
3. **Explicit tournament examples**: `fig5Tournament` ($\alpha = 2$, $\kappa = 1$) and the
   7-vertex Paley tournament `paleyTournament7` ($\alpha = 3$, $\kappa = 2 \ne 3$).

## Main declarations

- `Papers.arxiv_2312_16651.kernelSubdivisionNumber_le_choose_two_of_isTournament`
- `Papers.arxiv_2312_16651.kernelSubdivisionNumber_le_sum_of_isTournament`
- `Papers.arxiv_2312_16651.absorbentNumber_sub_one_le_kernelSubdivisionNumber_of_isTournament`
- `Papers.arxiv_2312_16651.kernelSubdivisionNumber_eq_choose_two_of_absorbentNumber_le_two`
- `Papers.arxiv_2312_16651.kernelSubdivisionNumber_eq_sum_of_absorbentNumber_le_two`
- `Papers.arxiv_2312_16651.paleyTournament7`, `Papers.arxiv_2312_16651.fig5Tournament`

## Source correspondence

- Section 1.1, Tournaments (lines 495–538):
  `kernelSubdivisionNumber_le_choose_two_of_isTournament`,
  `absorbentNumber_sub_one_le_kernelSubdivisionNumber_of_isTournament`,
  `kernelSubdivisionNumber_eq_choose_two_of_absorbentNumber_le_two`,
  `paleyTournament7`, `fig5Tournament`.

## Formalization notes

1. **Tournaments (lines 495–497)**: $\kappa(T) = \binom{\alpha(T)}{2}$ holds for $\alpha(T) \le 2$
   and as an upper bound in general, whereas `paleyTournament7` has $\alpha = 3$ and $\kappa = 2$.
-/

public section

namespace Papers.arxiv_2312_16651

open Finset Function Relation

private lemma kernelSubdivisionCost_coe_finset {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) :
    kernelSubdivisionCost D (S : Set V) =
      ((S ×ˢ S).filter fun e ↦ D.Adj e.1 e.2).card +
        (Finset.univ.filter fun u ↦ u ∉ S ∧ ∀ s ∈ S, ¬ D.Adj u s).card := by
  rw [kernelSubdivisionCost_def]; congr 1 <;> rw [← Set.ncard_coe_finset] <;> congr 1
  · ext ⟨u, v⟩; simp [and_assoc]
  · ext u; simp [D.mem_closedInNeighborSet_iff]

private lemma sum_Icc_one_sub_one_eq_choose_two (a : ℕ) :
    ∑ i ∈ Finset.Icc 1 (a - 1), i = a.choose 2 := by
  induction a with
  | zero => simp
  | succ n ih =>
    rcases n with _ | m; · simp
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih,
      Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right, add_comm]

private lemma ncard_internal_arcs_of_isTournament {V : Type*} [Finite V]
    {T : Digraph V} (hT : T.IsTournament) (S : Finset V) :
    {e : V × V | e.1 ∈ (S : Set V) ∧ e.2 ∈ (S : Set V) ∧ T.Adj e.1 e.2}.ncard =
      S.card.choose 2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have harc := (hT.induce (S : Set V)).arcCount_eq_choose_two
  rw [Digraph.arcCount_eq_ncard] at harc
  have hcard : Fintype.card ↥(S : Set V) = S.card := Fintype.card_coe S
  rw [hcard] at harc; rw [← harc]
  exact Set.ncard_congr (fun e he ↦ (⟨e.1, he.1⟩, ⟨e.2, he.2.1⟩))
    (fun ⟨_, _⟩ ⟨_, _, huv⟩ ↦ Digraph.mem_arcSet_iff.mpr (Digraph.induce_adj.mpr huv))
    (fun ⟨_, _⟩ ⟨_, _⟩ _ _ h ↦ Prod.ext (congrArg Subtype.val (congrArg Prod.fst h))
      (congrArg Subtype.val (congrArg Prod.snd h)))
    (fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hmem ↦
      ⟨(u, v), ⟨hu, hv, Digraph.induce_adj.mp (Digraph.mem_arcSet_iff.mp hmem)⟩, rfl⟩)

/-- For every finite tournament `T`, `kernelSubdivisionNumber T ≤ T.absorbingNumber.choose 2`. -/
theorem kernelSubdivisionNumber_le_choose_two_of_isTournament {V : Type*} [Finite V]
    {T : Digraph V} (hT : T.IsTournament) :
    kernelSubdivisionNumber T ≤ T.absorbingNumber.choose 2 := by
  obtain ⟨K, hK_abs, hK_card⟩ := exists_isAbsorbingSet_finset_card_eq T
  refine (kernelSubdivisionNumber_le_cost (sinkSet_subset_of_isAbsorbingSet hK_abs)).trans_eq ?_
  rw [kernelSubdivisionCost_def, ncard_internal_arcs_of_isTournament hT K, hK_card,
    isAbsorbingSet_iff_closedInNeighborSet_eq_univ.mp hK_abs, Set.compl_univ, Set.ncard_empty,
    add_zero]

/-- For every finite tournament `T`, $\kappa(T) \le \sum_{i=1}^{\alpha(T)-1} i$. -/
theorem kernelSubdivisionNumber_le_sum_of_isTournament {V : Type*} [Finite V]
    {T : Digraph V} (hT : T.IsTournament) :
    kernelSubdivisionNumber T ≤ ∑ i ∈ Finset.Icc 1 (T.absorbingNumber - 1), i :=
  sum_Icc_one_sub_one_eq_choose_two T.absorbingNumber ▸
    kernelSubdivisionNumber_le_choose_two_of_isTournament hT

/-- For every finite tournament `T`, `T.absorbingNumber - 1 ≤ kernelSubdivisionNumber T`. -/
theorem absorbentNumber_sub_one_le_kernelSubdivisionNumber_of_isTournament {V : Type*} [Finite V]
    {T : Digraph V} (hT : T.IsTournament) :
    T.absorbingNumber - 1 ≤ kernelSubdivisionNumber T := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨S, _, hcost⟩ := exists_sinkSet_subset_cost_eq_kernelSubdivisionNumber T
  let Sfin : Finset V := S.toFinset
  let Ufin : Finset V := (T.closedInNeighborSet S)ᶜ.toFinset
  have hS_coe : (Sfin : Set V) = S := Set.coe_toFinset S
  have hU_coe : (Ufin : Set V) = (T.closedInNeighborSet S)ᶜ := Set.coe_toFinset _
  have habs : T.IsAbsorbingSet ((Sfin ∪ Ufin : Finset V) : Set V) := by
    rw [T.isAbsorbingSet_iff]; intro u hu
    rw [Finset.coe_union, Set.mem_union, not_or, hS_coe, hU_coe,
      Set.mem_compl_iff, not_not] at hu
    exact (T.mem_closedInNeighborSet_iff.mp hu.2).elim (fun h ↦ (hu.1 h).elim) fun ⟨s, hs, hadj⟩ ↦
      ⟨s, Finset.mem_coe.mpr (Finset.mem_union_left _ (Set.mem_toFinset.mpr hs)), hadj⟩
  have hα_le : T.absorbingNumber ≤ Sfin.card + Ufin.card :=
    (absorbingNumber_le_card habs).trans (Finset.card_union_le Sfin Ufin)
  rw [← hcost, kernelSubdivisionCost_def, ← hU_coe, Set.ncard_coe_finset, ← hS_coe,
    ncard_internal_arcs_of_isTournament hT Sfin]
  rcases hcard : Sfin.card with _ | _ | j
  · simp only [Nat.choose_zero_succ, zero_add] at hα_le ⊢; omega
  · have hch : (0 + 1).choose 2 = 0 := by decide
    rw [hch, zero_add]; omega
  · have hchoose : j + 1 ≤ (j + 1 + 1).choose 2 := by
      rw [Nat.choose_two_right, show j + 1 + 1 - 1 = j + 1 by omega,
        Nat.le_div_iff_mul_le (by omega)]
      exact (mul_comm (j + 1) 2).trans_le (Nat.mul_le_mul_right (j + 1) (by omega))
    omega

/-- Every finite tournament `T` with `T.absorbingNumber ≤ 2` satisfies
`kernelSubdivisionNumber T = T.absorbingNumber.choose 2`. -/
theorem kernelSubdivisionNumber_eq_choose_two_of_absorbentNumber_le_two {V : Type*} [Finite V]
    {T : Digraph V} (hT : T.IsTournament) (hα : T.absorbingNumber ≤ 2) :
    kernelSubdivisionNumber T = T.absorbingNumber.choose 2 := by
  have hub := kernelSubdivisionNumber_le_choose_two_of_isTournament hT
  have hlb := absorbentNumber_sub_one_le_kernelSubdivisionNumber_of_isTournament hT
  have hcases : T.absorbingNumber = 0 ∨ T.absorbingNumber = 1 ∨ T.absorbingNumber = 2 := by omega
  rcases hcases with h | h | h
  · rw [h] at hub hlb ⊢; simp_all
  · rw [h] at hub hlb ⊢; simp_all
  · rw [h] at hub hlb ⊢; simp_all; omega

/-- Every finite tournament `T` with `T.absorbingNumber ≤ 2` satisfies
$\kappa(T) = \sum_{i=1}^{\alpha(T)-1} i$. -/
theorem kernelSubdivisionNumber_eq_sum_of_absorbentNumber_le_two {V : Type*} [Finite V]
    {T : Digraph V} (hT : T.IsTournament) (hα : T.absorbingNumber ≤ 2) :
    kernelSubdivisionNumber T = ∑ i ∈ Finset.Icc 1 (T.absorbingNumber - 1), i :=
  sum_Icc_one_sub_one_eq_choose_two T.absorbingNumber ▸
    kernelSubdivisionNumber_eq_choose_two_of_absorbentNumber_le_two hT hα

/-- The 7-vertex Paley tournament $QR_7$ on `Fin 7`, with `u → v` iff `(v - u) mod 7 ∈ {1, 2, 4}`.
-/
def paleyTournament7 : Digraph (Fin 7) where
  Adj u v := (v.1 + 7 - u.1) % 7 = 1 ∨ (v.1 + 7 - u.1) % 7 = 2 ∨ (v.1 + 7 - u.1) % 7 = 4

/-- Definitional equation for `paleyTournament7`. -/
theorem paleyTournament7_def :
    paleyTournament7 =
      { Adj := fun u v ↦
          (v.1 + 7 - u.1) % 7 = 1 ∨ (v.1 + 7 - u.1) % 7 = 2 ∨
            (v.1 + 7 - u.1) % 7 = 4 } := by rfl

/-- Adjacency characterization for `paleyTournament7`. -/
@[simp, grind =]
theorem paleyTournament7_adj (u v : Fin 7) :
    paleyTournament7.Adj u v ↔
      (v.1 + 7 - u.1) % 7 = 1 ∨ (v.1 + 7 - u.1) % 7 = 2 ∨ (v.1 + 7 - u.1) % 7 = 4 := by rfl

/-- Decidability of adjacency in `paleyTournament7`. -/
instance instDecidableRelPaleyTournament7Adj : DecidableRel paleyTournament7.Adj :=
  fun u v ↦ by rw [paleyTournament7_adj]; infer_instance

/-- `paleyTournament7` is a tournament on `Fin 7`. -/
theorem isTournament_paleyTournament7 : paleyTournament7.IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]; decide

/-- The absorption number of `paleyTournament7` equals `3`. -/
theorem absorbentNumber_paleyTournament7 : paleyTournament7.absorbingNumber = 3 := by
  apply le_antisymm
  · have habs : paleyTournament7.IsAbsorbingSet
        (({0, 1, 3} : Finset (Fin 7)) : Set (Fin 7)) := by
      rw [paleyTournament7.isAbsorbingSet_iff]; intro u hu; simp only [Finset.mem_coe] at hu
      have hdec : ∀ w : Fin 7, w ∉ ({0, 1, 3} : Finset (Fin 7)) →
          ∃ v ∈ ({0, 1, 3} : Finset (Fin 7)), paleyTournament7.Adj w v := by decide
      obtain ⟨v, hv, hadj⟩ := hdec u hu; exact ⟨v, hv, hadj⟩
    exact (absorbingNumber_le_card habs).trans (by decide)
  · rw [le_absorbingNumber_iff_finset]; intro S hS; by_contra hlt
    have hsub : ∃ a b : Fin 7, S ⊆ {a, b} := by
      by_cases hne : S.Nonempty
      · obtain ⟨a, ha⟩ := hne
        obtain ⟨b, hb⟩ := Finset.card_le_one_iff_subset_singleton.mp
          (by have := Finset.card_erase_of_mem ha; omega : (S.erase a).card ≤ 1)
        exact ⟨a, b, fun x hx ↦ if hxa : x = a then by simp [hxa]
          else Finset.mem_insert_of_mem (hb (Finset.mem_erase.mpr ⟨hxa, hx⟩))⟩
      · exact ⟨0, 0, Finset.not_nonempty_iff_eq_empty.mp hne ▸ Finset.empty_subset _⟩
    obtain ⟨a, b, hab⟩ := hsub
    have hno2 : ∀ a b : Fin 7, ∃ u : Fin 7,
        u ≠ a ∧ u ≠ b ∧ ¬ paleyTournament7.Adj u a ∧ ¬ paleyTournament7.Adj u b := by decide
    obtain ⟨u, hua, hub, hna, hnb⟩ := hno2 a b
    obtain ⟨v, hvS, hadj⟩ := paleyTournament7.isAbsorbingSet_iff.mp hS u fun hm ↦
      (Finset.mem_insert.mp (hab hm)).elim hua (hub ∘ Finset.mem_singleton.mp)
    exact (Finset.mem_insert.mp (hab hvS)).elim (fun h ↦ hna (h ▸ hadj))
      (fun h ↦ hnb (Finset.mem_singleton.mp h ▸ hadj))

/-- The kernel-subdivision number of `paleyTournament7` equals `2`. -/
theorem kernelSubdivisionNumber_paleyTournament7 :
    kernelSubdivisionNumber paleyTournament7 = 2 := by
  have hlb := absorbentNumber_sub_one_le_kernelSubdivisionNumber_of_isTournament
    isTournament_paleyTournament7
  rw [absorbentNumber_paleyTournament7] at hlb
  refine le_antisymm ?_ (by omega)
  have hnot : ∀ u : Fin 7, ∃ w : Fin 7, paleyTournament7.Adj u w := by decide
  refine (kernelSubdivisionNumber_le_cost (S := (({0, 1} : Finset (Fin 7)) : Set (Fin 7)))
    fun u hu ↦ let ⟨w, hw⟩ := hnot u; ((paleyTournament7.isSink_iff.mp hu) w hw).elim).trans_eq ?_
  rw [kernelSubdivisionCost_coe_finset]; decide

/-- `paleyTournament7` is a tournament whose kernel-subdivision number (`2`) is strictly smaller
than $\binom{\alpha}{2} = \sum_{i=1}^{\alpha - 1} i = 3$. -/
theorem paleyTournament7_kernelSubdivisionNumber_ne_choose_two :
    paleyTournament7.IsTournament ∧
      kernelSubdivisionNumber paleyTournament7 ≠ paleyTournament7.absorbingNumber.choose 2 ∧
      kernelSubdivisionNumber paleyTournament7 ≠
        ∑ i ∈ Finset.Icc 1 (paleyTournament7.absorbingNumber - 1), i := by
  refine ⟨isTournament_paleyTournament7, ?_, ?_⟩ <;>
    simp only [sum_Icc_one_sub_one_eq_choose_two, kernelSubdivisionNumber_paleyTournament7,
      absorbentNumber_paleyTournament7] <;> decide

/-- Adjacency predicate of the 6-vertex example tournament on `Fin 6`. -/
def fig5TournamentAdj (u v : Fin 6) : Prop :=
  (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
  (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
  (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 5) ∨ (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
  (u = 5 ∧ v = 2) ∨ (u = 1 ∧ v = 4) ∨ (u = 5 ∧ v = 1)

/-- The 6-vertex tournament on `Fin 6` (indexing vertices `(0, 1, 2, 4, 5, 6)` as `0..5`)
with a 2-element absorbent set `{2, 3}` and kernel-subdivision number `1`. -/
def fig5Tournament : Digraph (Fin 6) where Adj := fig5TournamentAdj

/-- Definitional equation for `fig5Tournament`. -/
theorem fig5Tournament_def : fig5Tournament = { Adj := fig5TournamentAdj } := by rfl

/-- Adjacency characterization for `fig5Tournament`. -/
@[simp, grind =]
theorem fig5Tournament_adj (u v : Fin 6) :
    fig5Tournament.Adj u v ↔
      (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
      (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
      (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 5) ∨ (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
      (u = 5 ∧ v = 2) ∨ (u = 1 ∧ v = 4) ∨ (u = 5 ∧ v = 1) := by rfl

/-- Decidability of adjacency in `fig5Tournament`. -/
instance instDecidableRelFig5TournamentAdj : DecidableRel fig5Tournament.Adj :=
  fun u v ↦ by rw [fig5Tournament_adj]; infer_instance

/-- `fig5Tournament` is a tournament on `Fin 6`. -/
theorem isTournament_fig5Tournament : fig5Tournament.IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]; decide

/-- `fig5Tournament` has absorption number `2` and kernel-subdivision number `1`. -/
theorem kernelSubdivisionNumber_fig5Tournament :
    fig5Tournament.absorbingNumber = 2 ∧ kernelSubdivisionNumber fig5Tournament = 1 := by
  have hα : fig5Tournament.absorbingNumber = 2 := by
    apply le_antisymm
    · have habs : fig5Tournament.IsAbsorbingSet
          (({2, 3} : Finset (Fin 6)) : Set (Fin 6)) := by
        rw [fig5Tournament.isAbsorbingSet_iff]; intro u hu; simp only [Finset.mem_coe] at hu
        have hdec : ∀ w : Fin 6, w ∉ ({2, 3} : Finset (Fin 6)) →
            ∃ v ∈ ({2, 3} : Finset (Fin 6)), fig5Tournament.Adj w v := by decide
        obtain ⟨v, hv, hadj⟩ := hdec u hu; exact ⟨v, hv, hadj⟩
      exact (absorbingNumber_le_card habs).trans (by decide)
    · rw [le_absorbingNumber_iff_finset]; intro S hS; by_contra hlt
      obtain ⟨a, hsub⟩ := Finset.card_le_one_iff_subset_singleton.mp (by omega : S.card ≤ 1)
      have hno1 : ∀ x : Fin 6, ∃ u : Fin 6, u ≠ x ∧ ¬ fig5Tournament.Adj u x := by decide
      obtain ⟨u, hua, hna⟩ := hno1 a
      obtain ⟨v, hvS, hadj⟩ := fig5Tournament.isAbsorbingSet_iff.mp hS u
        (fun hm ↦ hua (Finset.mem_singleton.mp (hsub hm)))
      exact hna (Finset.mem_singleton.mp (hsub hvS) ▸ hadj)
  exact ⟨hα, by rw [kernelSubdivisionNumber_eq_choose_two_of_absorbentNumber_le_two
    isTournament_fig5Tournament (by omega), hα]; decide⟩

/-- Standing-hypothesis non-vacuity witness for finite nonempty tournaments. -/
theorem nonempty_finite_tournament_witness :
    ∃ (V : Type) (T : Digraph V), Finite V ∧ Nonempty V ∧ T.IsTournament :=
  ⟨Fin 7, paleyTournament7, inferInstance, inferInstance, isTournament_paleyTournament7⟩

/-- Case-2 refutation of the literal tournament theorem (`main.tex:495–497`): the identity
$\kappa(T) = \binom{\alpha(T)}{2}$ fails even over finite nonempty tournaments, witnessed by
`paleyTournament7`. -/
theorem not_forall_tournament_kernelSubdivisionNumber_eq_choose_two :
    ¬ ∀ (V : Type) [Finite V] [Nonempty V] (T : Digraph V),
      T.IsTournament → kernelSubdivisionNumber T = T.absorbingNumber.choose 2 := by
  intro hall
  exact paleyTournament7_kernelSubdivisionNumber_ne_choose_two.2.1
    (hall (Fin 7) paleyTournament7 isTournament_paleyTournament7)

/-- Case-2 refutation of the literal tournament theorem (`main.tex:495–497`) in summation form:
$\kappa(T) = \sum_{i=1}^{\alpha(T)-1} i$ fails even over finite nonempty tournaments, witnessed by
`paleyTournament7`. -/
theorem not_forall_tournament_kernelSubdivisionNumber_eq_sum :
    ¬ ∀ (V : Type) [Finite V] [Nonempty V] (T : Digraph V),
      T.IsTournament →
        kernelSubdivisionNumber T = ∑ i ∈ Finset.Icc 1 (T.absorbingNumber - 1), i := by
  intro hall
  exact paleyTournament7_kernelSubdivisionNumber_ne_choose_two.2.2
    (hall (Fin 7) paleyTournament7 isTournament_paleyTournament7)

end Papers.arxiv_2312_16651
