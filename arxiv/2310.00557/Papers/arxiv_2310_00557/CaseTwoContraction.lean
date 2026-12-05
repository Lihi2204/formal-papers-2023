module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Guilherme Zeus Dantas e Moura,
   Runtian Zhou, "Outerplanar Tur\'an number of a cycle", arXiv:2310.00557,
   https://arxiv.org/abs/2310.00557v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2310_00557.Defs
public import Papers.arxiv_2310_00557.InnerFacesEuler
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card
import Papers.arxiv_2310_00557.EdgeMaximal
import Papers.arxiv_2310_00557.PeripheralLobes
import Papers.arxiv_2310_00557.TerminalLobes
import Papers.arxiv_2310_00557.TriangularBlocks

/-!
# Contraction Decomposition Around a `(4+)`-Innerface

This module formalizes the contraction decomposition around a `(4+)`-innerface for a
`2`-connected finite `C_k`-free outerplanar plane drawing `(G, ν, γ)` whose innerfaces all have
size at most `k - 1` (`exists_contraction_decomposition_of_four_plus_face`) in
Ervin Győri, Guilherme Zeus Dantas e Moura, and Runtian Zhou,
*"Outerplanar Tur\'an number of a cycle"* (`arXiv:2310.00557v1`), under standard Lean axioms.

Given a `(4+)`-innerface `f` of size `ℓ ≤ k - 1` having at most one non-terminal peripheral
lobe, rotating so that the sole potentially non-terminal lobe sits at index `ℓ - 1` yields a
union `S_H` of the first `ℓ - 1` terminal lobes. Concatenating paths of prescribed lengths across
the terminal lobes builds cycles of every length `ℓ ≤ len ≤ S_H.ncard`, forcing `S_H.ncard < k`.
Contracting the closing chord `s(v₀, v_{ℓ - 1})` in `G.induce S_H` then produces a `C_k`-free
outerplanar graph `H_star` paired with the remaining lobe `G' = G.induce (L'_{ℓ - 1})` such that
`|V(G')| + |V(H_star)| = |V(G)| + 1` and `|E(G')| + |E(H_star)| = |E(G)|`.

## Main declarations

- `Papers.arxiv_2310_00557.exists_contraction_decomposition_of_four_plus_face`

## Source correspondence

- `outerplanarck.tex`, lines 239–299.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_00557

open Complex Function Set SimpleGraph

universe u

/-! ### 1. Cyclic rotations, simple-path concatenation, and induced edge counting -/

section Helpers

private def rotEquiv {ℓ : ℕ} (k : Fin ℓ) : Fin ℓ ≃ Fin ℓ where
  toFun j := ⟨(k.val + j.val) % ℓ, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt)⟩
  invFun j :=
    ⟨(j.val + ℓ - k.val) % ℓ, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt)⟩
  left_inv j := by
    have hk := k.isLt; have hj := j.isLt; ext; dsimp
    by_cases h : k.val + j.val < ℓ
    · rw [Nat.mod_eq_of_lt h, show k.val + j.val + ℓ - k.val = j.val + ℓ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    · have hm : (k.val + j.val) % ℓ = k.val + j.val - ℓ := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm, show k.val + j.val - ℓ + ℓ - k.val = j.val by omega, Nat.mod_eq_of_lt hj]
  right_inv j := by
    have hk := k.isLt; have hj := j.isLt; ext; dsimp; rw [Nat.add_mod_mod,
      show k.val + (j.val + ℓ - k.val) = j.val + ℓ by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private lemma rotEquiv_cycNext {ℓ : ℕ} (k j : Fin ℓ) :
    cycNext (rotEquiv k j) = rotEquiv k (cycNext j) := by
  ext; simp [rotEquiv, val_cycNext, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private lemma rotEquiv_last {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (i₀ : Fin ℓ) :
    rotEquiv (cycNext i₀) ⟨ℓ - 1, by omega⟩ = i₀ := by
  have hi := i₀.isLt; ext; simp only [rotEquiv, val_cycNext, Equiv.coe_fn_mk]
  rw [Nat.mod_add_mod, show i₀.val + 1 + (ℓ - 1) = i₀.val + ℓ by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma mem_support_of_mem_edges_pair {V : Type*} {G : SimpleGraph V} {a b : V}
    (P : G.Walk a b) {e : Sym2 V} (he : e ∈ P.edges) : ∀ z ∈ e, z ∈ P.support := by
  intro z hz; induction e using Sym2.ind with | _ x y =>
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact P.fst_mem_support_of_mem_edges he
  · exact P.snd_mem_support_of_mem_edges he

private lemma isPath_append_of_inter_eq {V : Type*} {G : SimpleGraph V} {a b c : V}
    {P₁ : G.Walk a b} {P₂ : G.Walk b c} (hP₁ : P₁.IsPath) (hP₂ : P₂.IsPath)
    (hinter : ∀ x ∈ P₁.support, x ∈ P₂.support → x = b) : (P₁.append P₂).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hP₁.support_nodup, ?_, fun x hx y hy hEq ↦ ?_⟩
  · cases P₂ with
    | nil => simp
    | cons _ q =>
      have hnd := hP₂.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.2
  · subst hEq
    cases P₂ with
    | nil => simp at hy
    | cons _ q =>
      have hnd := hP₂.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      rw [Walk.support_cons, List.tail_cons] at hy
      have hx_b := hinter x hx (by simp [hy])
      exact hnd.1 (hx_b ▸ hy)

private lemma ncard_induce_edgeSet_eq {V : Type*} (G : SimpleGraph V) (S : Set V) :
    (G.induce S).edgeSet.ncard = {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ S}.ncard := by
  have hEq : Sym2.map Subtype.val '' (G.induce S).edgeSet = {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ S} := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [mem_image, mem_edgeSet, mem_ofPred_eq]
    refine ⟨fun ⟨e', he', hmap⟩ ↦ ?_, fun ⟨hab, hS⟩ ↦
      ⟨s(⟨a, hS a (Sym2.mem_mk_left a b)⟩, ⟨b, hS b (Sym2.mem_mk_right a b)⟩), hab, rfl⟩⟩
    induction e' using Sym2.ind with | _ u v =>
    rcases Sym2.eq_iff.mp hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨he', fun x hx ↦ (Sym2.mem_iff.mp hx).elim (· ▸ u.2) (· ▸ v.2)⟩
    · exact ⟨he'.symm, fun x hx ↦ (Sym2.mem_iff.mp hx).elim (· ▸ v.2) (· ▸ u.2)⟩
  rw [← hEq, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

private lemma mem_induce_of_mem_support_map {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : S} {p : (G.induce S).Walk u v} {x : V}
    (hx : x ∈ (p.map (Embedding.induce S).toHom).support) : x ∈ S := by
  rw [Walk.support_map, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx; exact y.2

end Helpers

/-! ### 2. Prefix lobe unions, cardinality, and path concatenation -/

section PrefixLobes

private def prefL {V : Type*} {ℓ : ℕ} (L' : Fin ℓ → Set V) (m : ℕ) : Set V :=
  ⋃ (i : Fin ℓ) (_ : i.val < m), L' i

private noncomputable def sumExcess {V : Type*} {ℓ : ℕ} (L' : Fin ℓ → Set V) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ i.val < m), ((L' i).ncard - 1)

private lemma mem_prefL_iff {V : Type*} {ℓ : ℕ} {L' : Fin ℓ → Set V} {m : ℕ} {x : V} :
    x ∈ prefL L' m ↔ ∃ i : Fin ℓ, i.val < m ∧ x ∈ L' i := by
  simp [prefL]

private lemma prefL_one {V : Type*} {ℓ : ℕ} (L' : Fin ℓ → Set V) (hℓ : 1 ≤ ℓ) :
    prefL L' 1 = L' ⟨0, by omega⟩ := by
  ext x; rw [mem_prefL_iff]
  refine ⟨fun ⟨i, hi, hx⟩ ↦ ?_, fun hx ↦ ⟨⟨0, by omega⟩, by simp, hx⟩⟩
  have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
  exact hi0 ▸ hx

private lemma prefL_succ {V : Type*} {ℓ : ℕ} (L' : Fin ℓ → Set V) {m : ℕ} (hm : m < ℓ) :
    prefL L' (m + 1) = prefL L' m ∪ L' ⟨m, hm⟩ := by
  ext x; simp only [mem_union, mem_prefL_iff]; constructor
  · rintro ⟨i, hi, hx⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
    · exact Or.inl ⟨i, hlt, hx⟩
    · exact Or.inr ((Fin.ext heq : i = ⟨m, hm⟩) ▸ hx)
  · rintro (⟨i, hi, hx⟩ | hx)
    · exact ⟨i, by omega, hx⟩
    · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, hx⟩

private lemma sumExcess_one {V : Type*} {ℓ : ℕ} (L' : Fin ℓ → Set V) (hℓ : 1 ≤ ℓ) :
    sumExcess L' 1 = (L' ⟨0, by omega⟩).ncard - 1 := by
  have hf : Finset.univ.filter (fun i : Fin ℓ ↦ i.val < 1) = {⟨0, by omega⟩} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; omega
  rw [sumExcess, hf, Finset.sum_singleton]

private lemma sumExcess_succ {V : Type*} {ℓ : ℕ} (L' : Fin ℓ → Set V) {m : ℕ} (hm : m < ℓ) :
    sumExcess L' (m + 1) = sumExcess L' m + ((L' ⟨m, hm⟩).ncard - 1) := by
  have hf : Finset.univ.filter (fun i : Fin ℓ ↦ i.val < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin ℓ ↦ i.val < m)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  have hnot : (⟨m, hm⟩ : Fin ℓ) ∉ Finset.univ.filter (fun i : Fin ℓ ↦ i.val < m) := by
    simp
  rw [sumExcess, hf, Finset.sum_insert hnot, add_comm]; rfl

private lemma le_sumExcess {V : Type*} {ℓ : ℕ} (L' : Fin ℓ → Set V)
    (h_bounds : ∀ i : Fin ℓ, 2 ≤ (L' i).ncard) (m : ℕ) : m ≤ ℓ → m ≤ sumExcess L' m := by
  induction m with
  | zero => intro _; exact Nat.zero_le _
  | succ m ih =>
    intro hm
    rw [sumExcess_succ L' (by omega)]
    have := ih (by omega)
    have hbm := h_bounds ⟨m, by omega⟩
    omega

private lemma prefL_inter_next {V : Type*} {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    {v' : Fin ℓ → V} {L' : Fin ℓ → Set V}
    (h_ends : ∀ i : Fin ℓ, v' i ∈ L' i ∧ v' (cycNext i) ∈ L' i)
    (h_inter_next : ∀ i : Fin ℓ, L' i ∩ L' (cycNext i) = {v' (cycNext i)})
    (h_inter_disj : ∀ i j : Fin ℓ, i ≠ j → j ≠ cycNext i → i ≠ cycNext j → L' i ∩ L' j = ∅)
    {m : ℕ} (hm1 : 1 ≤ m) (hm_lt : m < ℓ - 1) :
    prefL L' m ∩ L' ⟨m, by omega⟩ = {v' ⟨m, by omega⟩} := by
  let j : Fin ℓ := ⟨m, by omega⟩
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hxP, hxj⟩
    obtain ⟨i, hi, hxi⟩ := mem_prefL_iff.mp hxP
    have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega
    have hinj : i ≠ cycNext j := fun h ↦ by
      have := congrArg Fin.val h
      rw [val_cycNext, Nat.mod_eq_of_lt (by dsimp [j]; omega)] at this
      dsimp [j] at this; omega
    by_cases him : i.val + 1 = m
    · have hj_eq : j = cycNext i := by
        ext; rw [val_cycNext, Nat.mod_eq_of_lt (by omega)]; exact him.symm
      have hmem : x ∈ L' i ∩ L' (cycNext i) := ⟨hxi, hj_eq ▸ hxj⟩
      rw [h_inter_next i, ← hj_eq] at hmem; exact hmem
    · have hjni : j ≠ cycNext i := fun h ↦ by
        have := congrArg Fin.val h
        rw [val_cycNext, Nat.mod_eq_of_lt (by omega)] at this
        dsimp [j] at this; exact him this.symm
      exact False.elim (by
        rw [← mem_empty_iff_false, ← h_inter_disj i j hij hjni hinj]; exact ⟨hxi, hxj⟩)
  · rintro x rfl
    let i₀ : Fin ℓ := ⟨m - 1, by omega⟩
    have hcyc : cycNext i₀ = j := by
      ext; rw [val_cycNext, Nat.mod_eq_of_lt (by dsimp [i₀]; omega)]; dsimp [i₀, j]; omega
    refine ⟨mem_prefL_iff.mpr ⟨i₀, by dsimp [i₀]; omega, ?_⟩, (h_ends j).1⟩
    change v' j ∈ L' i₀; rw [← hcyc]; exact (h_ends i₀).2

private lemma prefL_last_inter_last {V : Type*} {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    {v' : Fin ℓ → V} {L' : Fin ℓ → Set V}
    (h_ends : ∀ i : Fin ℓ, v' i ∈ L' i ∧ v' (cycNext i) ∈ L' i)
    (h_inter_next : ∀ i : Fin ℓ, L' i ∩ L' (cycNext i) = {v' (cycNext i)})
    (h_inter_disj : ∀ i j : Fin ℓ, i ≠ j → j ≠ cycNext i → i ≠ cycNext j → L' i ∩ L' j = ∅) :
    prefL L' (ℓ - 1) ∩ L' ⟨ℓ - 1, by omega⟩ = {v' ⟨0, by omega⟩, v' ⟨ℓ - 1, by omega⟩} := by
  let j₀ : Fin ℓ := ⟨ℓ - 1, by omega⟩
  have hcyc_j₀ : cycNext j₀ = ⟨0, by omega⟩ := by
    ext; rw [val_cycNext]; dsimp [j₀]
    rw [show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hxP, hxj⟩
    obtain ⟨i, hi, hxi⟩ := mem_prefL_iff.mp hxP
    by_cases hi0 : i.val = 0
    · have hi_eq : i = cycNext j₀ := hcyc_j₀.symm ▸ Fin.ext hi0
      have hmem : x ∈ L' j₀ ∩ L' (cycNext j₀) := ⟨hxj, hi_eq ▸ hxi⟩
      rw [h_inter_next j₀, hcyc_j₀] at hmem; exact Or.inl hmem
    · by_cases hi_prev : i.val = ℓ - 2
      · have hj_eq : j₀ = cycNext i := by
          ext; rw [val_cycNext, Nat.mod_eq_of_lt (by omega)]; dsimp [j₀]; omega
        have hmem : x ∈ L' i ∩ L' (cycNext i) := ⟨hxi, hj_eq ▸ hxj⟩
        rw [h_inter_next i, ← hj_eq] at hmem; exact Or.inr hmem
      · have hij : i ≠ j₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₀] at this; omega
        have hjni : j₀ ≠ cycNext i := fun h ↦ by
          have := congrArg Fin.val h
          rw [val_cycNext, Nat.mod_eq_of_lt (by omega)] at this
          dsimp [j₀] at this; omega
        have hinj : i ≠ cycNext j₀ := fun h ↦ by
          have := congrArg Fin.val (h.trans hcyc_j₀); exact hi0 this
        exact False.elim (by
          rw [← mem_empty_iff_false, ← h_inter_disj i j₀ hij hjni hinj]; exact ⟨hxi, hxj⟩)
  · rintro x (rfl | rfl)
    · exact ⟨mem_prefL_iff.mpr ⟨⟨0, by omega⟩, by dsimp; omega, (h_ends ⟨0, by omega⟩).1⟩,
        hcyc_j₀ ▸ (h_ends j₀).2⟩
    · let i_prev : Fin ℓ := ⟨ℓ - 2, by omega⟩
      have hcyc_prev : cycNext i_prev = j₀ := by
        ext; rw [val_cycNext, Nat.mod_eq_of_lt (by dsimp [i_prev]; omega)]
        dsimp [i_prev, j₀]; omega
      refine ⟨mem_prefL_iff.mpr ⟨i_prev, by dsimp [i_prev]; omega, ?_⟩, (h_ends j₀).1⟩
      change v' j₀ ∈ L' i_prev; rw [← hcyc_prev]; exact (h_ends i_prev).2

private lemma prefL_last_union_last {V : Type*} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {L' : Fin ℓ → Set V}
    (h_cov : (⋃ i : Fin ℓ, L' i) = Set.univ) :
    prefL L' (ℓ - 1) ∪ L' ⟨ℓ - 1, by omega⟩ = Set.univ := by
  ext x; simp only [mem_union, mem_prefL_iff, mem_univ, iff_true]
  obtain ⟨i, hi⟩ := mem_iUnion.mp (h_cov ▸ mem_univ x)
  rcases Nat.lt_or_eq_of_le (Nat.le_pred_of_lt i.isLt) with hlt | heq
  · exact Or.inl ⟨i, hlt, hi⟩
  · exact Or.inr ((Fin.ext heq : i = ⟨ℓ - 1, by omega⟩) ▸ hi)

private lemma prefL_ncard_eq {V : Type*} [Finite V] {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    {v' : Fin ℓ → V} {L' : Fin ℓ → Set V}
    (h_ends : ∀ i : Fin ℓ, v' i ∈ L' i ∧ v' (cycNext i) ∈ L' i)
    (h_inter_next : ∀ i : Fin ℓ, L' i ∩ L' (cycNext i) = {v' (cycNext i)})
    (h_inter_disj : ∀ i j : Fin ℓ, i ≠ j → j ≠ cycNext i → i ≠ cycNext j → L' i ∩ L' j = ∅)
    (h_bounds : ∀ i : Fin ℓ, 2 ≤ (L' i).ncard) :
    ∀ (m : ℕ), 1 ≤ m → m ≤ ℓ - 1 → (prefL L' m).ncard = 1 + sumExcess L' m
  | 0, hm1, _ => absurd hm1 (by omega)
  | 1, _, _ => by
    rw [prefL_one L' (by omega), sumExcess_one L' (by omega)]
    have := h_bounds ⟨0, by omega⟩; omega
  | m + 2, _, hm_le => by
    have hm1 : 1 ≤ m + 1 := by omega
    have hm_lt : m + 1 < ℓ - 1 := by omega
    have ih := prefL_ncard_eq hℓ h_ends h_inter_next h_inter_disj h_bounds (m + 1) hm1 (by omega)
    have huni := prefL_succ L' (by omega : m + 1 < ℓ)
    have hinter := prefL_inter_next hℓ h_ends h_inter_next h_inter_disj hm1 hm_lt
    have hsum := Set.ncard_union_add_ncard_inter (prefL L' (m + 1)) (L' ⟨m + 1, by omega⟩)
      (Set.toFinite _) (Set.toFinite _)
    rw [← huni, hinter, Set.ncard_singleton, ih] at hsum
    change (prefL L' (m + 1 + 1)).ncard = 1 + sumExcess L' (m + 1 + 1)
    rw [sumExcess_succ L' (by omega : m + 1 < ℓ)]
    have := h_bounds ⟨m + 1, by omega⟩
    omega

private lemma exists_prefL_path {V : Type*} {G : SimpleGraph V} {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    {v' : Fin ℓ → V} {L' : Fin ℓ → Set V}
    (h_ends : ∀ i : Fin ℓ, v' i ∈ L' i ∧ v' (cycNext i) ∈ L' i)
    (h_inter_next : ∀ i : Fin ℓ, L' i ∩ L' (cycNext i) = {v' (cycNext i)})
    (h_inter_disj : ∀ i j : Fin ℓ, i ≠ j → j ≠ cycNext i → i ≠ cycNext j → L' i ∩ L' j = ∅)
    (h_bounds : ∀ i : Fin ℓ, 2 ≤ (L' i).ncard)
    (hlobe_paths : ∀ i : Fin ℓ, i.val < ℓ - 1 → ∀ d : ℕ, 1 ≤ d → d ≤ (L' i).ncard - 1 →
      ∃ P : G.Walk (v' i) (v' (cycNext i)), P.IsPath ∧ P.length = d ∧ ∀ x ∈ P.support, x ∈ L' i) :
    ∀ (m : ℕ), 1 ≤ m → m ≤ ℓ - 1 → ∀ (hm : m < ℓ) (d : ℕ), m ≤ d → d ≤ sumExcess L' m →
      ∃ P : G.Walk (v' ⟨0, by omega⟩) (v' ⟨m, hm⟩),
        P.IsPath ∧ P.length = d ∧ (∀ x ∈ P.support, x ∈ prefL L' m) ∧
        (∀ e ∈ P.edges, ∃ j : Fin ℓ, j.val < m ∧ ∀ z ∈ e, z ∈ L' j)
  | 0, hm1, _, _, _, _, _ => absurd hm1 (by omega)
  | 1, _, _, hm, d, hd1, hd2 => by
    rw [sumExcess_one L' (by omega)] at hd2
    obtain ⟨P₀, hP₀, hlen₀, hsupp₀⟩ := hlobe_paths ⟨0, by omega⟩ (by dsimp; omega) d hd1 hd2
    have hcyc0 : cycNext (⟨0, by omega⟩ : Fin ℓ) = ⟨1, hm⟩ := by
      ext; rw [val_cycNext, Nat.mod_eq_of_lt (by omega)]
    let P := P₀.copy rfl (congrArg v' hcyc0)
    refine ⟨P, (Walk.isPath_copy _ _ _).mpr hP₀, (Walk.length_copy _ _ _).trans hlen₀,
      fun x hx ↦ ?_, fun e he ↦ ?_⟩
    · rw [Walk.support_copy] at hx
      rw [prefL_one L' (by omega)]
      exact hsupp₀ x hx
    · rw [Walk.edges_copy] at he
      exact ⟨⟨0, by omega⟩, by simp,
        fun z hz ↦ hsupp₀ z (mem_support_of_mem_edges_pair P₀ he z hz)⟩
  | m + 2, _, hm_le, hm, d, hd1, hd2 => by
    have hm1 : 1 ≤ m + 1 := by omega
    have hm_lt : m + 1 < ℓ - 1 := by omega
    have hle_sum := le_sumExcess L' h_bounds (m + 1) (by omega)
    have hbm := h_bounds ⟨m + 1, by omega⟩
    rw [sumExcess_succ L' (by omega : m + 1 < ℓ)] at hd2
    let d₁ := min (d - 1) (sumExcess L' (m + 1))
    let d₂ := d - d₁
    have hd₁_ge : m + 1 ≤ d₁ := le_min (by omega) hle_sum
    have hd₁_le : d₁ ≤ sumExcess L' (m + 1) := min_le_right _ _
    have hd₁_lt_d : d₁ ≤ d - 1 := min_le_left _ _
    have hd₂_ge : 1 ≤ d₂ := by dsimp [d₂]; omega
    have hd₂_le : d₂ ≤ (L' ⟨m + 1, by omega⟩).ncard - 1 := by
      dsimp [d₂, d₁]; rcases le_total (d - 1) (sumExcess L' (m + 1)) with h | h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]; omega
    obtain ⟨P₁, hP₁, hlen₁, hsupp₁, hedges₁⟩ := exists_prefL_path hℓ h_ends h_inter_next
      h_inter_disj h_bounds hlobe_paths (m + 1) hm1 (by omega) (by omega) d₁ hd₁_ge hd₁_le
    obtain ⟨P₂₀, hP₂₀, hlen₂₀, hsupp₂₀⟩ :=
      hlobe_paths ⟨m + 1, by omega⟩ (by dsimp; omega) d₂ hd₂_ge hd₂_le
    have hcyc_next : cycNext (⟨m + 1, by omega⟩ : Fin ℓ) = ⟨m + 2, hm⟩ := by
      ext; rw [val_cycNext, Nat.mod_eq_of_lt (by omega)]
    let P₂ := P₂₀.copy rfl (congrArg v' hcyc_next)
    have hP₂ : P₂.IsPath := (Walk.isPath_copy _ _ _).mpr hP₂₀
    have hlen₂ : P₂.length = d₂ := (Walk.length_copy _ _ _).trans hlen₂₀
    have hsupp₂ : ∀ x ∈ P₂.support, x ∈ L' ⟨m + 1, by omega⟩ := fun x hx ↦ by
      rw [Walk.support_copy] at hx; exact hsupp₂₀ x hx
    have hinter_supp : ∀ x ∈ P₁.support, x ∈ P₂.support → x = v' ⟨m + 1, by omega⟩ := by
      intro x hx₁ hx₂
      have hmem : x ∈ prefL L' (m + 1) ∩ L' ⟨m + 1, by omega⟩ := ⟨hsupp₁ x hx₁, hsupp₂ x hx₂⟩
      rw [prefL_inter_next hℓ h_ends h_inter_next h_inter_disj hm1 hm_lt] at hmem
      exact mem_singleton_iff.mp hmem
    refine ⟨P₁.append P₂, isPath_append_of_inter_eq hP₁ hP₂ hinter_supp, ?_, fun x hx ↦ ?_,
      fun e he ↦ ?_⟩
    · rw [Walk.length_append, hlen₁, hlen₂]; dsimp [d₂]; omega
    · rw [prefL_succ L' (by omega : m + 1 < ℓ)]
      rw [Walk.support_append] at hx
      rcases List.mem_append.mp hx with hx₁ | hx₂
      · exact Or.inl (hsupp₁ x hx₁)
      · exact Or.inr (hsupp₂ x (List.mem_of_mem_tail hx₂))
    · rw [Walk.edges_append] at he
      rcases List.mem_append.mp he with he₁ | he₂
      · obtain ⟨j, hj_lt, hj_mem⟩ := hedges₁ e he₁
        exact ⟨j, by omega, hj_mem⟩
      · exact ⟨⟨m + 1, by omega⟩, by dsimp; omega,
          fun z hz ↦ hsupp₂ z (mem_support_of_mem_edges_pair P₂ he₂ z hz)⟩

end PrefixLobes

/-! ### 3. Common-neighbor exclusion, edge-partition counting, and contraction decomposition -/

section ContractionDecomposition

private lemma neighborSet_inter_eq_empty_of_four_plus_face {V : Type*} {G : SimpleGraph V}
    {ℓ : ℕ} (hℓ : 4 ≤ ℓ) {v' : Fin ℓ → V} {L' : Fin ℓ → Set V}
    (h_mem_v : ∀ a b : Fin ℓ, v' a ∈ L' b ↔ a = b ∨ a = cycNext b)
    (h_inter_last : prefL L' (ℓ - 1) ∩ L' ⟨ℓ - 1, by omega⟩ =
      {v' ⟨0, by omega⟩, v' ⟨ℓ - 1, by omega⟩})
    (h_inter_disj : ∀ i j : Fin ℓ, i ≠ j → j ≠ cycNext i → i ≠ cycNext j → L' i ∩ L' j = ∅)
    (h_edge_unique : ∀ ⦃x y : V⦄, G.Adj x y → ∃! i : Fin ℓ, x ∈ L' i ∧ y ∈ L' i)
    (hu₀ : v' ⟨0, by omega⟩ ∈ prefL L' (ℓ - 1))
    (hw₀ : v' ⟨ℓ - 1, by omega⟩ ∈ prefL L' (ℓ - 1)) :
    let H := G.induce (prefL L' (ℓ - 1))
    H.neighborSet ⟨v' ⟨0, by omega⟩, hu₀⟩ ∩ H.neighborSet ⟨v' ⟨ℓ - 1, by omega⟩, hw₀⟩ = ∅ := by
  intro H; ext z; simp only [mem_inter_iff, SimpleGraph.mem_neighborSet, mem_empty_iff_false,
    iff_false]
  rintro ⟨hz0, hzL⟩
  change G.Adj (v' ⟨0, by omega⟩) z.1 at hz0
  change G.Adj (v' ⟨ℓ - 1, by omega⟩) z.1 at hzL
  obtain ⟨i, ⟨h0i, hzi⟩, _⟩ := h_edge_unique hz0
  obtain ⟨j, ⟨hLj, hzj⟩, _⟩ := h_edge_unique hzL
  have hcyc_last : cycNext (⟨ℓ - 1, by omega⟩ : Fin ℓ) = ⟨0, by omega⟩ := by
    ext; rw [val_cycNext, show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
  have hcyc_prev : cycNext (⟨ℓ - 2, by omega⟩ : Fin ℓ) = ⟨ℓ - 1, by omega⟩ := by
    ext; rw [val_cycNext]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hnot_last : z.1 ∉ L' ⟨ℓ - 1, by omega⟩ := fun hz_in ↦ by
    have hmem : z.1 ∈ prefL L' (ℓ - 1) ∩ L' ⟨ℓ - 1, by omega⟩ := ⟨z.2, hz_in⟩
    rw [h_inter_last] at hmem
    rcases hmem with hEq | hEq
    · exact hz0.ne hEq.symm
    · exact hzL.ne hEq.symm
  have hi0 : i = ⟨0, by omega⟩ := by
    rcases (h_mem_v ⟨0, by omega⟩ i).mp h0i with hEq | hEq
    · exact hEq.symm
    · have hi_last : i = ⟨ℓ - 1, by omega⟩ := cycNext_injective (hEq.symm.trans hcyc_last.symm)
      exact (hnot_last (hi_last ▸ hzi)).elim
  have hjL : j = ⟨ℓ - 2, by omega⟩ := by
    rcases (h_mem_v ⟨ℓ - 1, by omega⟩ j).mp hLj with hEq | hEq
    · exact (hnot_last (hEq ▸ hzj)).elim
    · exact cycNext_injective (hEq.symm.trans hcyc_prev.symm)
  have hdisj : L' ⟨0, by omega⟩ ∩ L' ⟨ℓ - 2, by omega⟩ = ∅ := by
    refine h_inter_disj ⟨0, by omega⟩ ⟨ℓ - 2, by omega⟩ ?_ ?_ ?_
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · intro h; have := congrArg Fin.val h
      rw [val_cycNext] at this; dsimp at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
    · intro h; have := congrArg Fin.val h
      rw [val_cycNext] at this; dsimp at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have hmem : z.1 ∈ L' ⟨0, by omega⟩ ∩ L' ⟨ℓ - 2, by omega⟩ := ⟨hi0 ▸ hzi, hjL ▸ hzj⟩
  rw [hdisj] at hmem; exact hmem

private lemma induce_prefL_edgeSet_ncard_add_last {V : Type*} [Finite V] {G : SimpleGraph V}
    {ℓ : ℕ} (hℓ : 4 ≤ ℓ) {v' : Fin ℓ → V} {L' : Fin ℓ → Set V}
    (hadj_last : G.Adj (v' ⟨ℓ - 1, by omega⟩) (v' ⟨0, by omega⟩))
    (h_inter_last : prefL L' (ℓ - 1) ∩ L' ⟨ℓ - 1, by omega⟩ =
      {v' ⟨0, by omega⟩, v' ⟨ℓ - 1, by omega⟩})
    (h_edge_unique : ∀ ⦃x y : V⦄, G.Adj x y → ∃! i : Fin ℓ, x ∈ L' i ∧ y ∈ L' i)
    (hu₀ : v' ⟨0, by omega⟩ ∈ prefL L' (ℓ - 1))
    (hw₀ : v' ⟨ℓ - 1, by omega⟩ ∈ prefL L' (ℓ - 1))
    (h_ends_last : v' ⟨ℓ - 1, by omega⟩ ∈ L' ⟨ℓ - 1, by omega⟩ ∧
      v' ⟨0, by omega⟩ ∈ L' ⟨ℓ - 1, by omega⟩) :
    (G.induce (prefL L' (ℓ - 1))).edgeSet.ncard +
      (G.induce (L' ⟨ℓ - 1, by omega⟩)).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  let S_H := prefL L' (ℓ - 1)
  let L_last := L' ⟨ℓ - 1, by omega⟩
  let E_H : Set (Sym2 V) := {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ S_H}
  let E_last : Set (Sym2 V) := {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ L_last}
  have hE_union : E_H ∪ E_last = G.edgeSet := by
    ext e; induction e using Sym2.ind with | _ x y =>
    simp only [E_H, E_last, mem_union, mem_ofPred_eq, mem_edgeSet, Sym2.mem_iff,
      forall_eq_or_imp, forall_eq]
    refine ⟨fun h ↦ h.elim (·.1) (·.1), fun hxy ↦ ?_⟩
    obtain ⟨i, ⟨hxi, hyi⟩, _⟩ := h_edge_unique hxy
    rcases Nat.lt_or_eq_of_le (Nat.le_pred_of_lt i.isLt) with hlt | heq
    · exact Or.inl ⟨hxy, mem_prefL_iff.mpr ⟨i, hlt, hxi⟩, mem_prefL_iff.mpr ⟨i, hlt, hyi⟩⟩
    · have hi : i = ⟨ℓ - 1, by omega⟩ := Fin.ext heq
      rw [hi] at hxi hyi; exact Or.inr ⟨hxy, hxi, hyi⟩
  have hE_inter : E_H ∩ E_last = {s(v' ⟨0, by omega⟩, v' ⟨ℓ - 1, by omega⟩)} := by
    ext e; induction e using Sym2.ind with | _ x y =>
    simp only [E_H, E_last, mem_inter_iff, mem_ofPred_eq, mem_edgeSet, Sym2.mem_iff,
      forall_eq_or_imp, forall_eq, mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro ⟨⟨hxy, hxH, hyH⟩, ⟨_, hxL, hyL⟩⟩
      have hx : x ∈ S_H ∩ L_last := ⟨hxH, hxL⟩
      have hy : y ∈ S_H ∩ L_last := ⟨hyH, hyL⟩
      rw [h_inter_last] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy.ne rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hxy.ne rfl).elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨hadj_last.symm, hu₀, hw₀⟩, ⟨hadj_last.symm, h_ends_last.2, h_ends_last.1⟩⟩
      · exact ⟨⟨hadj_last, hw₀, hu₀⟩, ⟨hadj_last, h_ends_last.1, h_ends_last.2⟩⟩
  have hsum := Set.ncard_union_add_ncard_inter E_H E_last (Set.toFinite _) (Set.toFinite _)
  rw [hE_union, hE_inter, Set.ncard_singleton, ← ncard_induce_edgeSet_eq G S_H,
    ← ncard_induce_edgeSet_eq G L_last] at hsum
  exact hsum.symm

/-- **Contraction decomposition around a `(4+)`-innerface**: in a `2`-connected finite `C_k`-free
outerplanar plane drawing `(G, ν, γ)` whose innerfaces all have size at most `k - 1` and which has
at least one `(4+)`-innerface, there exist two `C_k`-free outerplanar graphs `G'` and `H_star` on
finite vertex types `V'` and `V_star` with `2 ≤ |V'| < |V|`, `2 ≤ |V_star| < min (k - 1) |V|`,
`|V'| + |V_star| = |V| + 1`, and `|E(G')| + |E(H_star)| = |E(G)|`. -/
theorem exists_contraction_decomposition_of_four_plus_face {V : Type u} [Finite V]
    {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) (h2 : G.IsVertexConnected 2)
    {k : ℕ} (hk : 3 ≤ k) (hFree : (cycleGraph k).Free G)
    (hf_le : ∀ f : InnerFace G ν γ, faceSize f ≤ k - 1)
    (hex : ∃ f : InnerFace G ν γ, 4 ≤ faceSize f) :
    ∃ (V' V_star : Type u) (_ : Finite V') (_ : Finite V_star)
      (G' : SimpleGraph V') (H_star : SimpleGraph V_star),
      G'.IsOuterplanar ∧ H_star.IsOuterplanar ∧
      (cycleGraph k).Free G' ∧ (cycleGraph k).Free H_star ∧
      2 ≤ Nat.card V' ∧ Nat.card V' < Nat.card V ∧
      2 ≤ Nat.card V_star ∧ Nat.card V_star < Nat.card V ∧
      Nat.card V_star < k - 1 ∧
      Nat.card V' + Nat.card V_star = Nat.card V + 1 ∧
      G'.edgeSet.ncard + H_star.edgeSet.ncard = G.edgeSet.ncard := by
  classical
  obtain ⟨f, hf, hbad⟩ := exists_innerFace_terminalTriangularBlocks hO hex
  have hf_ub : faceSize f ≤ k - 1 := hf_le f
  set ℓ := faceSize f
  set v₀ := innerFaceCycleVert hO f
  set L₀ := innerFaceLobe hO f
  obtain ⟨hv_inj, hv_adj, _, _, _, h_ends, h_inter_range, h_cov, h_inter_next, h_inter_disj,
    h_bounds, _, h_edge_unique, _, _⟩ := innerFaceLobe_spec hO f
  let bad : Set (Fin ℓ) := {i : Fin ℓ | ¬ IsTerminalTriangularBlock G ν γ
    (triangularBlockOfEdge hO.isOuterplanar (G.mem_edgeSet.mpr (hv_adj i)))}
  have hbad_sub : bad.Subsingleton := (Set.ncard_le_one (Set.toFinite bad)).mp hbad
  let i₀ : Fin ℓ := if hne : bad.Nonempty then hne.some else ⟨0, by omega⟩
  have hi₀_uniq : ∀ j ∈ bad, j = i₀ := fun j hj ↦ by
    dsimp [i₀]; split_ifs with hne <;> [exact hbad_sub hj hne.some_mem; exact (hne ⟨j, hj⟩).elim]
  let rot : Fin ℓ ≃ Fin ℓ := rotEquiv (cycNext i₀)
  have hrot_next : ∀ j : Fin ℓ, cycNext (rot j) = rot (cycNext j) := rotEquiv_cycNext _
  have hrot_last : rot ⟨ℓ - 1, by omega⟩ = i₀ := rotEquiv_last (by omega) i₀
  let v' : Fin ℓ → V := fun i ↦ v₀ (rot i)
  let L' : Fin ℓ → Set V := fun i ↦ L₀ (rot i)
  have hv'_inj : Injective v' := hv_inj.comp rot.injective
  have hv'_adj : ∀ i : Fin ℓ, G.Adj (v' i) (v' (cycNext i)) := fun i ↦ by
    dsimp [v']; rw [← hrot_next]; exact hv_adj (rot i)
  have h'_ends : ∀ i : Fin ℓ, v' i ∈ L' i ∧ v' (cycNext i) ∈ L' i := fun i ↦ by
    dsimp [v', L']; rw [← hrot_next]; exact h_ends (rot i)
  have h'_cov : (⋃ i : Fin ℓ, L' i) = Set.univ := by
    rw [← h_cov]; ext x; simp only [mem_iUnion, L']
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨rot i, hi⟩, fun ⟨m, hm⟩ ↦ ⟨rot.symm m, by simpa using hm⟩⟩
  have h'_inter_next : ∀ i : Fin ℓ, L' i ∩ L' (cycNext i) = {v' (cycNext i)} := fun i ↦ by
    dsimp [v', L']; rw [← hrot_next]; exact h_inter_next (rot i)
  have h'_inter_disj : ∀ i j : Fin ℓ,
      i ≠ j → j ≠ cycNext i → i ≠ cycNext j → L' i ∩ L' j = ∅ := fun i j hij hjni hinj ↦
    h_inter_disj (rot i) (rot j) (rot.injective.ne hij)
      (hrot_next i ▸ rot.injective.ne hjni) (hrot_next j ▸ rot.injective.ne hinj)
  have h'_bounds : ∀ i : Fin ℓ, 2 ≤ (L' i).ncard ∧ (L' i).ncard < Nat.card V :=
    fun i ↦ h_bounds (rot i)
  have h'_edge_unique : ∀ ⦃x y : V⦄, G.Adj x y → ∃! i : Fin ℓ, x ∈ L' i ∧ y ∈ L' i :=
    fun x y hxy ↦ by
      obtain ⟨m, hm, huniq⟩ := h_edge_unique hxy
      exact ⟨rot.symm m, by simpa [L'] using hm,
        fun i hi ↦ rot.eq_symm_apply.mpr (huniq (rot i) hi)⟩
  have h'_term : ∀ i : Fin ℓ, i.val < ℓ - 1 → IsTerminalTriangularBlock G ν γ
      (triangularBlockOfEdge hO.isOuterplanar (G.mem_edgeSet.mpr (hv_adj (rot i)))) := by
    intro i hi_lt
    have hrot_ne : rot i ≠ i₀ := fun h ↦ by
      have := congrArg Fin.val (rot.injective (h.trans hrot_last.symm)); dsimp at this; omega
    exact by_contra fun hnot ↦ hrot_ne (hi₀_uniq (rot i) hnot)
  have hlobe_paths : ∀ i : Fin ℓ, i.val < ℓ - 1 → ∀ d : ℕ, 1 ≤ d → d ≤ (L' i).ncard - 1 →
      ∃ P : G.Walk (v' i) (v' (cycNext i)),
        P.IsPath ∧ P.length = d ∧ ∀ x ∈ P.support, x ∈ L' i := by
    intro i hi_lt d hd1 hd2
    have hmax := isEdgeMaximalOuterplanar_induce_of_isTerminalTriangularBlock hO h2 hf
      (h'_term i hi_lt) (mem_edgeSet_triangularBlockOfEdge hO.isOuterplanar _)
    have hout := isOuterFaceEdge_induce_innerFaceLobe hO f (rot i)
    have hcard_L : 2 ≤ Nat.card ↥(L' i) := by rw [Nat.card_coe_set_eq]; exact (h'_bounds i).1
    have hle_L : d ≤ Nat.card ↥(L' i) - 1 := by rw [Nat.card_coe_set_eq]; exact hd2
    obtain ⟨p, hp, hplen⟩ := exists_path_of_isOuterFaceEdge (hO.induce (L' i)) hcard_L hmax hout
      hd1 hle_L
    have hend : v₀ (cycNext (rot i)) = v' (cycNext i) := congrArg v₀ (hrot_next i)
    rw [← hend]
    exact ⟨p.map (Embedding.induce (L' i)).toHom, hp.map Subtype.val_injective,
      (Walk.length_map _ p).trans hplen, fun _ hx ↦ mem_induce_of_mem_support_map hx⟩
  let S_H := prefL L' (ℓ - 1)
  have hS_H_ncard : S_H.ncard = 1 + sumExcess L' (ℓ - 1) :=
    prefL_ncard_eq hf h'_ends h'_inter_next h'_inter_disj (fun i ↦ (h'_bounds i).1)
      (ℓ - 1) (by omega) le_rfl
  have hS_H_lt_k : S_H.ncard < k := by
    by_contra hk_le; push Not at hk_le
    obtain ⟨P, hP, hPlen, _, hedges⟩ := exists_prefL_path hf h'_ends h'_inter_next h'_inter_disj
      (fun i ↦ (h'_bounds i).1) hlobe_paths (ℓ - 1) (by omega) le_rfl (by omega) (k - 1)
      (by omega) (by omega)
    have hcyc_last : cycNext (⟨ℓ - 1, by omega⟩ : Fin ℓ) = ⟨0, by omega⟩ := by
      ext; rw [val_cycNext, show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
    have hadj_last : G.Adj (v' ⟨ℓ - 1, by omega⟩) (v' ⟨0, by omega⟩) :=
      hcyc_last ▸ hv'_adj ⟨ℓ - 1, by omega⟩
    have hnot_edge : s(v' ⟨ℓ - 1, by omega⟩, v' ⟨0, by omega⟩) ∉ P.edges := fun he ↦ by
      obtain ⟨j, hj_lt, hj_mem⟩ := hedges _ he
      have huniq := (h'_edge_unique hadj_last).unique
        ⟨hj_mem _ (Sym2.mem_mk_left _ _), hj_mem _ (Sym2.mem_mk_right _ _)⟩
        (hcyc_last ▸ h'_ends ⟨ℓ - 1, by omega⟩)
      have := congrArg Fin.val huniq; dsimp at this; omega
    let c : G.Walk (v' ⟨ℓ - 1, by omega⟩) (v' ⟨ℓ - 1, by omega⟩) := Walk.cons hadj_last P
    have hc : c.IsCycle := (Walk.cons_isCycle_iff P hadj_last).mpr ⟨hP, hnot_edge⟩
    have hclen : c.length = k := by simp [c, hPlen]; omega
    exact (cycleGraph_free_iff_forall_isCycle hk).mp hFree _ c hc hclen
  have hcyc_last : cycNext (⟨ℓ - 1, by omega⟩ : Fin ℓ) = ⟨0, by omega⟩ := by
    ext; rw [val_cycNext, show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
  have hadj_last : G.Adj (v' ⟨ℓ - 1, by omega⟩) (v' ⟨0, by omega⟩) :=
    hcyc_last ▸ hv'_adj ⟨ℓ - 1, by omega⟩
  have hu₀_S : v' ⟨0, by omega⟩ ∈ S_H :=
    mem_prefL_iff.mpr ⟨⟨0, by omega⟩, by dsimp; omega, (h'_ends ⟨0, by omega⟩).1⟩
  have hw₀_S : v' ⟨ℓ - 1, by omega⟩ ∈ S_H := by
    let i_prev : Fin ℓ := ⟨ℓ - 2, by omega⟩
    have hcyc_prev : cycNext i_prev = ⟨ℓ - 1, by omega⟩ := by
      ext; rw [val_cycNext]; dsimp [i_prev]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    exact mem_prefL_iff.mpr ⟨i_prev, by dsimp [i_prev]; omega,
      by rw [← hcyc_prev]; exact (h'_ends i_prev).2⟩
  let H : SimpleGraph ↥S_H := G.induce S_H
  let u₀ : ↥S_H := ⟨v' ⟨0, by omega⟩, hu₀_S⟩
  let w₀ : ↥S_H := ⟨v' ⟨ℓ - 1, by omega⟩, hw₀_S⟩
  have hadj_H : H.Adj u₀ w₀ := hadj_last.symm
  let V' : Type u := ↥(L' ⟨ℓ - 1, by omega⟩)
  let V_star : Type u := Quotient (SimpleGraph.edgeSetoid s(u₀, w₀))
  let G' : SimpleGraph V' := G.induce (L' ⟨ℓ - 1, by omega⟩)
  let H_star : SimpleGraph V_star := H.contractEdge s(u₀, w₀)
  have hcard_star : Nat.card V_star + 1 = S_H.ncard := by
    have h := hadj_H.natCard_quotient_edgeSetoid_add_one
    rwa [Nat.card_coe_set_eq] at h
  have hcard_V' : Nat.card V' = (L' ⟨ℓ - 1, by omega⟩).ncard := Nat.card_coe_set_eq _
  have hrange_S : Set.range v' ⊆ S_H := by
    rintro _ ⟨i, rfl⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_pred_of_lt i.isLt) with hlt | heq
    · exact mem_prefL_iff.mpr ⟨i, hlt, (h'_ends i).1⟩
    · exact (Fin.ext heq : i = ⟨ℓ - 1, by omega⟩) ▸ hw₀_S
  have hS_ge4 : 4 ≤ S_H.ncard := by
    have hle := Set.ncard_le_ncard hrange_S (Set.toFinite S_H)
    rw [Set.ncard_range_of_injective hv'_inj, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    omega
  have hS_le_V : S_H.ncard ≤ Nat.card V := by
    have hle := Set.ncard_le_ncard (subset_univ S_H) (Set.toFinite _)
    rwa [Set.ncard_univ] at hle
  have h_inter_last := prefL_last_inter_last hf h'_ends h'_inter_next h'_inter_disj
  have h_union_last := prefL_last_union_last (by omega) h'_cov
  have hV_sum : S_H.ncard + (L' ⟨ℓ - 1, by omega⟩).ncard = Nat.card V + 2 := by
    have hsum := Set.ncard_union_add_ncard_inter S_H (L' ⟨ℓ - 1, by omega⟩)
      (Set.toFinite _) (Set.toFinite _)
    have hne0L : v' ⟨0, by omega⟩ ≠ v' ⟨ℓ - 1, by omega⟩ :=
      hv'_inj.ne fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    rw [h_union_last, h_inter_last, Set.ncard_univ, Set.ncard_pair hne0L] at hsum
    exact hsum.symm
  have h_mem_v : ∀ a b : Fin ℓ, v' a ∈ L' b ↔ a = b ∨ a = cycNext b := fun a b ↦ by
    refine ⟨fun ha ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;>
      [exact (h'_ends _).1; exact (h'_ends _).2]⟩
    have hm : v₀ (rot a) ∈ L₀ (rot b) ∩ Set.range v₀ := ⟨ha, mem_range_self _⟩
    rw [h_inter_range (rot b), mem_insert_iff, mem_singleton_iff] at hm
    exact hm.imp (fun h ↦ rot.injective (hv_inj h))
      fun h ↦ rot.injective ((hv_inj h).trans (hrot_next b))
  have hnb_empty := neighborSet_inter_eq_empty_of_four_plus_face hf h_mem_v h_inter_last
    h'_inter_disj h'_edge_unique hu₀_S hw₀_S
  have hH_edges : H.edgeSet.ncard = H_star.edgeSet.ncard + 1 := by
    have h := hadj_H.ncard_edgeSet_eq_ncard_contractEdge_add
    rw [hnb_empty, Set.ncard_empty, add_zero] at h
    exact h
  have hE_sum : H.edgeSet.ncard + G'.edgeSet.ncard = G.edgeSet.ncard + 1 :=
    induce_prefL_edgeSet_ncard_add_last hf hadj_last h_inter_last h'_edge_unique
      hu₀_S hw₀_S (hcyc_last ▸ h'_ends ⟨ℓ - 1, by omega⟩)
  have hV_star_ge2 : 2 ≤ Nat.card V_star := by omega
  have hV_star_lt_V : Nat.card V_star < Nat.card V := by omega
  have hV_star_lt_k : Nat.card V_star < k - 1 := by omega
  have hV_card_sum : Nat.card V' + Nat.card V_star = Nat.card V + 1 := by omega
  have hE_card_sum : G'.edgeSet.ncard + H_star.edgeSet.ncard = G.edgeSet.ncard := by omega
  refine ⟨V', V_star, inferInstance, inferInstance, G', H_star,
    hO.isOuterplanar.induce _,
    (hO.isOuterplanar.induce S_H).of_isMinor hadj_H.isMinor_contractEdge,
    fun hc ↦ hFree (hc.trans ⟨Copy.induce G _⟩), fun hc ↦ ?_,
    hcard_V'.symm ▸ (h'_bounds ⟨ℓ - 1, by omega⟩).1,
    hcard_V'.symm ▸ (h'_bounds ⟨ℓ - 1, by omega⟩).2,
    hV_star_ge2, hV_star_lt_V, hV_star_lt_k, hV_card_sum, hE_card_sum⟩
  obtain ⟨φ⟩ := hc
  have hle := Nat.card_le_card_of_injective φ φ.injective
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  omega

end ContractionDecomposition

end Papers.arxiv_2310_00557
