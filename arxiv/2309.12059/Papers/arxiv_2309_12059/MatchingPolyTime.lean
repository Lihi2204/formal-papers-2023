module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anantha Padmanabha, Luc Segoufin, Cristina
   Sirangelo, "A Dichotomy in the Complexity of Consistent Query Answering for Two Atom Queries
   With Self-Join", arXiv:2309.12059, https://arxiv.org/abs/2309.12059, DOI:
   https://doi.org/10.1145/3651137. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12059.Defs
public import Papers.arxiv_2309_12059.Complexity
import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching.Membership
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD

/-!
# Polynomial-time decidability of the bipartite-matching algorithm `matching`

This file reduces `MatchingLang q` in polynomial time to
`Cslib.Complexity.BipartitePerfectMatching` (which is in `P` via
`Cslib.Complexity.BipartitePerfectMatching.mem_P`), establishing that `MatchingLang q ∈ P` and
hence `CertKLang q k ∪ (MatchingLang q)ᶜ ∈ P` (`main.tex:1085-1097`, `Theorem 10.5`).

## Main results

* `matching_mem_P`: `MatchingLang q ∈ P (encDB S.arity)`.
* `certK_union_compl_matching_mem_P`: `CertKLang q k ∪ (MatchingLang q)ᶜ ∈ P (encDB S.arity)`.
-/

public section

namespace Papers.arxiv_2309_12059

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Reachability matrix for `G(D, q)` -/

private def defaultFact (d : ℕ) : Fact ℕ d := fun _ => 0

private def reachInit {S : Schema} (q : Query S) (L : List (Fact ℕ S.arity)) : List Bool :=
  let n := L.length
  let d₀ := defaultFact S.arity
  (List.range n).flatMap fun i =>
    (List.range n).map fun j =>
      factEqBool (L.getD i d₀) (L.getD j d₀) || matchesUnordBool q (L.getD i d₀) (L.getD j d₀)

private def reachStep (n : ℕ) (R : List Bool) : List Bool :=
  (List.range n).flatMap fun i =>
    (List.range n).map fun j =>
      R.getD (j + n * i) false ||
      (List.range n).any fun k => R.getD (k + n * i) false && R.getD (j + n * k) false

private theorem length_flatMap_range_map {α : Type*} (n : ℕ) (f : ℕ → ℕ → α) :
    ((List.range n).flatMap fun i => (List.range n).map fun j => f i j).length = n * n := by
  simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]

private theorem getD_flatMap_range_map (n : ℕ) (f : ℕ → ℕ → Bool) {i j : ℕ}
    (hi : i < n) (hj : j < n) :
    ((List.range n).flatMap fun a => (List.range n).map fun b => f a b).getD (j + n * i) false =
      f i j := by
  have hlen : j + n * i <
      ((List.range n).flatMap fun a => (List.range n).map fun b => f a b).length := by
    rw [length_flatMap_range_map]
    calc
      j + n * i < n + n * i := Nat.add_lt_add_right hj _
      _ = n * (i + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ n * n := Nat.mul_le_mul_left n hi
  rw [List.getD_eq_getElem _ _ hlen]
  have haux : ∀ (m : ℕ) (hi' : i < m),
      ((List.range m).flatMap fun a => (List.range n).map fun b => f a b)[j + n * i]'(by
        rw [List.length_flatMap]
        have hsum : ((List.range m).map fun a => ((List.range n).map (f a)).length).sum =
            m * n := by
          simp [List.map_const', List.sum_replicate, smul_eq_mul]
        rw [hsum]
        calc
          j + n * i < n + n * i := Nat.add_lt_add_right hj _
          _ = (i + 1) * n := by rw [Nat.succ_mul, Nat.mul_comm, Nat.add_comm]
          _ ≤ m * n := Nat.mul_le_mul_right n hi') = f i j := by
    intro m
    induction m with
    | zero => intro hi'; exact absurd hi' (Nat.not_lt_zero _)
    | succ m ih =>
      intro hi'
      have hsplit : (List.range (m + 1)).flatMap (fun a => (List.range n).map (f a)) =
          ((List.range m).flatMap fun a => (List.range n).map (f a)) ++
            (List.range n).map (f m) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hlen_l : ((List.range m).flatMap fun a => (List.range n).map (f a)).length =
          m * n := by
        simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
      by_cases him : i < m
      · have hlt : j + n * i <
            ((List.range m).flatMap fun a => (List.range n).map (f a)).length := by
          rw [hlen_l]
          calc
            j + n * i < n + n * i := Nat.add_lt_add_right hj _
            _ = (i + 1) * n := by rw [Nat.succ_mul, Nat.mul_comm, Nat.add_comm]
            _ ≤ m * n := Nat.mul_le_mul_right n him
        simp only [hsplit, List.getElem_append_left hlt]
        exact ih him
      · have him_eq : i = m := by omega
        have hge : ((List.range m).flatMap fun a => (List.range n).map (f a)).length ≤
            j + n * m := by
          rw [hlen_l, Nat.mul_comm]; omega
        simp only [hsplit, him_eq]
        rw [List.getElem_append_right hge]
        simp only [hlen_l, List.getElem_map, List.getElem_range]
        congr 1
        rw [Nat.mul_comm m n]
        omega
  exact haux n hi

private theorem length_reachInit {S : Schema} (q : Query S) (L : List (Fact ℕ S.arity)) :
    (reachInit q L).length = L.length * L.length :=
  length_flatMap_range_map L.length _

private theorem length_reachStep (n : ℕ) (R : List Bool) :
    (reachStep n R).length = n * n :=
  length_flatMap_range_map n _

private theorem reachStep_mono (n : ℕ) (R : List Bool) {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : R.getD (j + n * i) false = true) :
    (reachStep n R).getD (j + n * i) false = true := by
  unfold reachStep
  rw [getD_flatMap_range_map n _ hi hj, Bool.or_eq_true]
  exact Or.inl h

private theorem reachIter_mono {S : Schema} (q : Query S) (L : List (Fact ℕ S.arity)) :
    ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → ∀ {i j : ℕ}, i < L.length → j < L.length →
      (((reachStep L.length)^[t₁]) (reachInit q L)).getD (j + L.length * i) false = true →
      (((reachStep L.length)^[t₂]) (reachInit q L)).getD (j + L.length * i) false = true := by
  intro t₁ t₂ hle
  induction hle with
  | refl => intro _ _ _ _ h; exact h
  | @step m _ ih =>
    intro i j hi hj h
    rw [Function.iterate_succ_apply']
    exact reachStep_mono L.length _ hi hj (ih hi hj h)

private theorem reachIter_sound {S : Schema} (q : Query S) (L : List (Fact ℕ S.arity)) :
    ∀ (t i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      (((reachStep L.length)^[t]) (reachInit q L)).getD (j + L.length * i) false = true →
      (SolGraph q L.toFinset).Reachable
        ⟨L[i], List.mem_toFinset.mpr (List.getElem_mem hi)⟩
        ⟨L[j], List.mem_toFinset.mpr (List.getElem_mem hj)⟩
  | 0, i, j, hi, hj, h => by
    rw [Function.iterate_zero_apply] at h
    unfold reachInit at h
    rw [getD_flatMap_range_map L.length _ hi hj, Bool.or_eq_true,
      List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj,
      factEqBool_eq_true_iff, matchesUnordBool_eq_true_iff] at h
    rcases h with heq | hmatch
    · have : (⟨L[i], List.mem_toFinset.mpr (List.getElem_mem hi)⟩ :
          {a // a ∈ L.toFinset}) = ⟨L[j], List.mem_toFinset.mpr (List.getElem_mem hj)⟩ :=
        Subtype.ext heq
      rw [this]
    · by_cases heq : L[i] = L[j]
      · have : (⟨L[i], List.mem_toFinset.mpr (List.getElem_mem hi)⟩ :
            {a // a ∈ L.toFinset}) = ⟨L[j], List.mem_toFinset.mpr (List.getElem_mem hj)⟩ :=
          Subtype.ext heq
        rw [this]
      · exact SimpleGraph.Adj.reachable ⟨fun hsub => heq (congrArg Subtype.val hsub), hmatch⟩
  | t + 1, i, j, hi, hj, h => by
    rw [Function.iterate_succ_apply'] at h
    unfold reachStep at h
    rw [getD_flatMap_range_map L.length _ hi hj, Bool.or_eq_true] at h
    rcases h with hprev | hany
    · exact reachIter_sound q L t i j hi hj hprev
    · rw [List.any_eq_true] at hany
      rcases hany with ⟨k, hk, hpair⟩
      have hklt : k < L.length := List.mem_range.mp hk
      simp only [Bool.and_eq_true] at hpair
      exact (reachIter_sound q L t i k hi hklt hpair.1).trans
        (reachIter_sound q L t k j hklt hj hpair.2)

private theorem reachIter_of_walk {S : Schema} (q : Query S) (L : List (Fact ℕ S.arity)) :
    ∀ (t : ℕ) {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
      {u v : {a : Fact ℕ S.arity // a ∈ L.toFinset}},
      u.1 = L[i] → v.1 = L[j] →
      ∀ (p : (SolGraph q L.toFinset).Walk u v),
      p.length ≤ t + 1 →
      (((reachStep L.length)^[t]) (reachInit q L)).getD (j + L.length * i) false = true
  | 0, i, j, hi, hj, u, v, hu, hv, p, hp => by
    rw [Function.iterate_zero_apply]
    unfold reachInit
    rw [getD_flatMap_range_map L.length _ hi hj, Bool.or_eq_true,
      List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj,
      factEqBool_eq_true_iff, matchesUnordBool_eq_true_iff]
    cases p with
    | nil => exact Or.inl (hu.symm.trans hv)
    | cons hadj p' =>
      cases p' with
      | nil => exact Or.inr (hu ▸ hv ▸ hadj.2)
      | cons _ _ => simp at hp
  | t + 1, i, j, hi, hj, u, v, hu, hv, p, hp => by
    cases p with
    | nil =>
      refine reachIter_mono q L (Nat.zero_le _) hi hj ?_
      rw [Function.iterate_zero_apply]
      unfold reachInit
      rw [getD_flatMap_range_map L.length _ hi hj, Bool.or_eq_true,
        List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, factEqBool_eq_true_iff]
      exact Or.inl (hu.symm.trans hv)
    | @cons _ w _ hadj p' =>
      have hwL : w.1 ∈ L := List.mem_toFinset.mp w.2
      obtain ⟨k, hk, hwk⟩ := List.getElem_of_mem hwL
      have hstep1 : (((reachStep L.length)^[t]) (reachInit q L)).getD (k + L.length * i) false =
          true := by
        refine reachIter_mono q L (Nat.zero_le t) hi hk ?_
        rw [Function.iterate_zero_apply]
        unfold reachInit
        rw [getD_flatMap_range_map L.length _ hi hk, Bool.or_eq_true,
          List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk, matchesUnordBool_eq_true_iff]
        exact Or.inr (hu ▸ hwk.symm ▸ hadj.2)
      have hstep2 : (((reachStep L.length)^[t]) (reachInit q L)).getD (j + L.length * k) false =
          true := by
        have hp' : p'.length ≤ t + 1 := by simp at hp; omega
        exact reachIter_of_walk q L t hk hj hwk.symm hv p' hp'
      rw [Function.iterate_succ_apply']
      set prev := ((reachStep L.length)^[t]) (reachInit q L)
      unfold reachStep
      rw [getD_flatMap_range_map L.length _ hi hj, Bool.or_eq_true]
      right
      rw [List.any_eq_true]
      exact ⟨k, List.mem_range.mpr hk, by rw [hstep1, hstep2]; rfl⟩

private theorem reachMat_iff {S : Schema} (q : Query S) (L : List (Fact ℕ S.arity))
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    (((reachStep L.length)^[L.length]) (reachInit q L)).getD (j + L.length * i) false = true ↔
      (SolGraph q L.toFinset).connectedComponentMk
          ⟨L[i], List.mem_toFinset.mpr (List.getElem_mem hi)⟩ =
        (SolGraph q L.toFinset).connectedComponentMk
          ⟨L[j], List.mem_toFinset.mpr (List.getElem_mem hj)⟩ := by
  rw [SimpleGraph.ConnectedComponent.eq]
  constructor
  · exact reachIter_sound q L L.length i j hi hj
  · intro hreach
    obtain ⟨w⟩ := hreach
    let p := w.toPath
    have hnodup : p.1.support.Nodup := p.2.support_nodup
    have hcard_le : p.1.support.length ≤ Fintype.card {a : Fact ℕ S.arity // a ∈ L.toFinset} :=
      hnodup.length_le_card
    have hfin_le : Fintype.card {a : Fact ℕ S.arity // a ∈ L.toFinset} ≤ L.length := by
      rw [Fintype.card_coe]
      exact List.toFinset_card_le L
    have hplen : p.1.length ≤ L.length + 1 := by
      have hsup := p.1.length_support
      omega
    exact reachIter_of_walk q L L.length hi hj rfl rfl p.1 hplen

/-! ### Quasi-clique, clique-equivalence, and bipartite-graph encoding -/

private def isQCAt {S : Schema} (q : Query S) (L : List (Fact ℕ S.arity)) (R : List Bool)
    (i : ℕ) : Bool :=
  let n := L.length
  let d₀ := defaultFact S.arity
  (List.range n).all fun a =>
    (List.range n).all fun b =>
      !(R.getD (a + n * i) false) || !(R.getD (b + n * i) false) ||
        keyEqBool S (L.getD a d₀) (L.getD b d₀) ||
        matchesUnordBool q (L.getD a d₀) (L.getD b d₀)

private theorem isQCAt_eq_true_iff {S : Schema} (q : Query S) (L : List (Fact ℕ S.arity))
    {i : ℕ} (hi : i < L.length) :
    let R := ((reachStep L.length)^[L.length]) (reachInit q L)
    isQCAt q L R i = true ↔
      IsQuasiClique q L.toFinset ((SolGraph q L.toFinset).connectedComponentMk
        ⟨L[i], List.mem_toFinset.mpr (List.getElem_mem hi)⟩) := by
  intro R
  simp only [isQCAt, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq]
  constructor
  · intro h u v hu hv hne
    obtain ⟨a, ha, hau⟩ := List.getElem_of_mem (List.mem_toFinset.mp u.2)
    obtain ⟨b, hb, hbv⟩ := List.getElem_of_mem (List.mem_toFinset.mp v.2)
    have hsub_u : (⟨L[a], List.mem_toFinset.mpr (List.getElem_mem ha)⟩ :
        {x // x ∈ L.toFinset}) = u := Subtype.ext hau
    have hsub_v : (⟨L[b], List.mem_toFinset.mpr (List.getElem_mem hb)⟩ :
        {x // x ∈ L.toFinset}) = v := Subtype.ext hbv
    have hRa : R.getD (a + L.length * i) false = true :=
      (reachMat_iff q L hi ha).mpr (by rw [hsub_u]; exact hu.symm)
    have hRb : R.getD (b + L.length * i) false = true :=
      (reachMat_iff q L hi hb).mpr (by rw [hsub_v]; exact hv.symm)
    have hab := h a ha b hb
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb,
      keyEqBool_eq_true_iff, matchesUnordBool_eq_true_iff, hau, hbv] at hab
    rcases hab with ((h1 | h2) | h3) | h4
    · exact absurd hRa h1
    · exact absurd hRb h2
    · exact absurd h3 hne
    · exact h4
  · intro h a ha b hb
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb,
      keyEqBool_eq_true_iff, matchesUnordBool_eq_true_iff]
    by_cases hRa : R.getD (a + L.length * i) false = true
    · by_cases hRb : R.getD (b + L.length * i) false = true
      · by_cases hke : KeyEq S L[a] L[b]
        · exact Or.inl (Or.inr hke)
        · exact Or.inr (h ⟨L[a], List.mem_toFinset.mpr (List.getElem_mem ha)⟩
            ⟨L[b], List.mem_toFinset.mpr (List.getElem_mem hb)⟩
            ((reachMat_iff q L hi ha).mp hRa).symm ((reachMat_iff q L hi hb).mp hRb).symm hke)
      · exact Or.inl (Or.inl (Or.inr hRb))
    · exact Or.inl (Or.inl (Or.inl hRa))

private def sameCliqueBool {S : Schema} (q : Query S) (L : List (Fact ℕ S.arity)) (R : List Bool)
    (i j : ℕ) : Bool :=
  let d₀ := defaultFact S.arity
  if isQCAt q L R i then R.getD (j + L.length * i) false
  else factEqBool (L.getD i d₀) (L.getD j d₀)

private theorem sameCliqueBool_eq_true_iff {S : Schema} (q : Query S) (L : List (Fact ℕ S.arity))
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    sameCliqueBool q L (((reachStep L.length)^[L.length]) (reachInit q L)) i j = true ↔
      cliqueSet q L.toFinset ⟨L[i], List.mem_toFinset.mpr (List.getElem_mem hi)⟩ =
        cliqueSet q L.toFinset ⟨L[j], List.mem_toFinset.mpr (List.getElem_mem hj)⟩ := by
  set R := ((reachStep L.length)^[L.length]) (reachInit q L)
  let ui : {a // a ∈ L.toFinset} := ⟨L[i], List.mem_toFinset.mpr (List.getElem_mem hi)⟩
  let uj : {a // a ∈ L.toFinset} := ⟨L[j], List.mem_toFinset.mpr (List.getElem_mem hj)⟩
  unfold sameCliqueBool
  by_cases hqc : isQCAt q L R i = true
  · simp only [hqc, ↓reduceIte]
    rw [reachMat_iff q L hi hj]
    have hqci : IsQuasiClique q L.toFinset ((SolGraph q L.toFinset).connectedComponentMk ui) :=
      (isQCAt_eq_true_iff q L hi).mp hqc
    constructor
    · intro hcc
      exact cliqueSet_eq_of_isQuasiClique_eq hqci hcc
    · intro heq
      have huj_in : uj.1 ∈ cliqueSet q L.toFinset ui := heq ▸ mem_cliqueSet_self uj
      rcases (mem_cliqueSet_iff_of_isQuasiClique hqci).mp huj_in with ⟨_, hcc⟩
      exact hcc.symm
  · have hqcf : isQCAt q L R i = false := Bool.eq_false_iff.mpr hqc
    simp only [hqcf, Bool.false_eq_true, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, factEqBool_eq_true_iff]
    have hnqci : ¬IsQuasiClique q L.toFinset ((SolGraph q L.toFinset).connectedComponentMk ui) :=
      fun h => hqc ((isQCAt_eq_true_iff q L hi).mpr h)
    constructor
    · intro heq
      have hsub : ui = uj := Subtype.ext heq
      exact congrArg (cliqueSet q L.toFinset) hsub
    · intro heq
      have huj_in : uj.1 ∈ cliqueSet q L.toFinset ui := heq ▸ mem_cliqueSet_self uj
      rw [cliqueSet_eq_singleton_of_not_isQuasiClique hnqci, Finset.mem_singleton] at huj_in
      exact huj_in.symm

private def blockReps (S : Schema) (L : List (Fact ℕ S.arity)) : List ℕ :=
  let d₀ := defaultFact S.arity
  (List.range L.length).filter fun i =>
    (List.range i).all fun j => !(keyEqBool S (L.getD j d₀) (L.getD i d₀))

private def cliqueReps {S : Schema} (q : Query S) (L : List (Fact ℕ S.arity)) (R : List Bool) :
    List ℕ :=
  (List.range L.length).filter fun i =>
    (List.range i).all fun j => !(sameCliqueBool q L R j i)

private def matchingReduction {S : Schema} (q : Query S) (L : List (Fact ℕ S.arity)) : List Bool :=
  let n := L.length
  let d₀ := defaultFact S.arity
  let R := ((reachStep n)^[n]) (reachInit q L)
  let U := blockReps S L
  let V := cliqueReps q L R
  (List.range n).flatMap fun u =>
    (List.range n).map fun v =>
      if decide (u < U.length) then
        if decide (v < V.length) then
          (List.range n).any fun k =>
            keyEqBool S (L.getD (U.getD u 0) d₀) (L.getD k d₀) &&
            !(matchesPairBool q (L.getD k d₀) (L.getD k d₀)) &&
            sameCliqueBool q L R k (V.getD v 0)
        else false
      else true

/-! ### Correctness of `matchingReduction` -/

private theorem exists_perm_of_inj {n m : ℕ} (hm : m ≤ n) (g : Fin m → Fin n)
    (hg : Function.Injective g) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin m, σ ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ = g i := by
  classical
  let S₁ : Finset (Fin n) := Finset.univ.filter fun x => x.1 < m
  let S₂ : Finset (Fin n) := Finset.univ.image g
  have hcard1 : S₁.card = m := by
    let emb : Fin m → Fin n := fun i => ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
    have hemb_inj : Function.Injective emb := fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; exact this)
    have hbij : S₁ = Finset.univ.image emb := by
      ext x
      simp only [S₁, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hx => ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
    rw [hbij, Finset.card_image_of_injective _ hemb_inj, Finset.card_fin]
  have hcard2 : S₂.card = m := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_fin]
  have hcomp_card : Fintype.card {x : Fin n // x ∉ S₁} = Fintype.card {y : Fin n // y ∉ S₂} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard1, hcard2]
  let eComp : {x : Fin n // x ∉ S₁} ≃ {y : Fin n // y ∉ S₂} := Fintype.equivOfCardEq hcomp_card
  let f : Fin n → Fin n := fun x =>
    if hx : x.1 < m then g ⟨x.1, hx⟩
    else (eComp ⟨x, by simp [S₁, hx]⟩).1
  have hfinj : Function.Injective f := by
    intro x₁ x₂ h
    dsimp only [f] at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (by have := congrArg Fin.val (hg h); exact this)
    · have hmem : g ⟨x₁.1, h1⟩ ∈ S₂ := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      exact absurd (h ▸ hmem) (eComp ⟨x₂, by simp [S₁, h2]⟩).2
    · have hmem : g ⟨x₂.1, h2⟩ ∈ S₂ := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      exact absurd (h.symm ▸ hmem) (eComp ⟨x₁, by simp [S₁, h1]⟩).2
    · have hsub : (⟨x₁, by simp [S₁, h1]⟩ : {x : Fin n // x ∉ S₁}) =
          ⟨x₂, by simp [S₁, h2]⟩ := eComp.injective (Subtype.ext h)
      exact congrArg Subtype.val hsub
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), fun i => ?_⟩
  simp [Equiv.ofBijective_apply, f, i.2]

private theorem matchingReduction_iff {S : Schema} (q : Query S) (L : List (Fact ℕ S.arity)) :
    matchingReduction q L ∈ BipartitePerfectMatching ↔ Matching q L.toFinset := by
  classical
  set n := L.length
  set R := ((reachStep n)^[n]) (reachInit q L)
  set U := blockReps S L
  set V := cliqueReps q L R
  have hU_lt : ∀ i ∈ U, i < n := fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1
  have hV_lt : ∀ j ∈ V, j < n := fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1
  have hU_len : U.length ≤ n := (List.length_filter_le _ _).trans (by simp [n])
  have hV_len : V.length ≤ n := (List.length_filter_le _ _).trans (by simp [n])
  have hU_inj : ∀ {u₁ u₂ : ℕ} (h1 : u₁ < U.length) (h2 : u₂ < U.length),
      KeyEq S (L[U[u₁]]'(hU_lt _ (List.getElem_mem h1)))
        (L[U[u₂]]'(hU_lt _ (List.getElem_mem h2))) → u₁ = u₂ := by
    have hsorted : U.Pairwise (· < ·) :=
      List.Pairwise.filter _ List.pairwise_lt_range
    intro u₁ u₂ h1 h2 hke
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hltU : U[u₁] < U[u₂] := List.pairwise_iff_getElem.mp hsorted u₁ u₂ h1 h2 hlt
      have hall := List.all_eq_true.mp (List.mem_filter.mp (List.getElem_mem h2)).2
        U[u₁] (List.mem_range.mpr hltU)
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        List.getD_eq_getElem _ _ (hU_lt _ (List.getElem_mem h1)),
        List.getD_eq_getElem _ _ (hU_lt _ (List.getElem_mem h2)), keyEqBool_eq_true_iff] at hall
      exact hall hke
    · have hltU : U[u₂] < U[u₁] := List.pairwise_iff_getElem.mp hsorted u₂ u₁ h2 h1 hlt
      have hall := List.all_eq_true.mp (List.mem_filter.mp (List.getElem_mem h1)).2
        U[u₂] (List.mem_range.mpr hltU)
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        List.getD_eq_getElem _ _ (hU_lt _ (List.getElem_mem h2)),
        List.getD_eq_getElem _ _ (hU_lt _ (List.getElem_mem h1)), keyEqBool_eq_true_iff] at hall
      exact hall hke.symm
  have hU_surj : ∀ κ : {κ // κ ∈ blockKeys S L.toFinset},
      ∃ (u : ℕ) (hu : u < U.length), bkey S (L[U[u]]'(hU_lt _ (List.getElem_mem hu))) = κ.1 := by
    intro κ
    rcases Finset.mem_image.mp κ.2 with ⟨a, haD, haκ⟩
    obtain ⟨i₀, hi₀, hi₀a⟩ := List.getElem_of_mem (List.mem_toFinset.mp haD)
    have hex : ∃ i, ∃ hi : i < n, bkey S L[i] = κ.1 := ⟨i₀, hi₀, hi₀a.symm ▸ haκ⟩
    let m := Nat.find hex
    have hm : ∃ hi : m < n, bkey S L[m] = κ.1 := Nat.find_spec hex
    rcases hm with ⟨hmn, hmkey⟩
    have hm_in : m ∈ U := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hmn, List.all_eq_true.mpr fun j hj => ?_⟩
      have hjm : j < m := List.mem_range.mp hj
      have hjn : j < n := Nat.lt_trans hjm hmn
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        List.getD_eq_getElem _ _ hjn, List.getD_eq_getElem _ _ hmn, keyEqBool_eq_true_iff]
      intro hke
      exact Nat.find_min hex hjm ⟨hjn, Eq.trans hke hmkey⟩
    obtain ⟨u, hu, hum⟩ := List.getElem_of_mem hm_in
    refine ⟨u, hu, ?_⟩
    simpa [hum] using hmkey
  have hV_inj : ∀ {v₁ v₂ : ℕ} (h1 : v₁ < V.length) (h2 : v₂ < V.length),
      cliqueSet q L.toFinset
          ⟨L[V[v₁]]'(hV_lt _ (List.getElem_mem h1)),
            List.mem_toFinset.mpr (List.getElem_mem _)⟩ =
        cliqueSet q L.toFinset
          ⟨L[V[v₂]]'(hV_lt _ (List.getElem_mem h2)),
            List.mem_toFinset.mpr (List.getElem_mem _)⟩ → v₁ = v₂ := by
    have hsorted : V.Pairwise (· < ·) :=
      List.Pairwise.filter _ List.pairwise_lt_range
    intro v₁ v₂ h1 h2 heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hltV : V[v₁] < V[v₂] := List.pairwise_iff_getElem.mp hsorted v₁ v₂ h1 h2 hlt
      have hall := List.all_eq_true.mp (List.mem_filter.mp (List.getElem_mem h2)).2
        V[v₁] (List.mem_range.mpr hltV)
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        sameCliqueBool_eq_true_iff q L (hV_lt _ (List.getElem_mem h1))
          (hV_lt _ (List.getElem_mem h2))] at hall
      exact hall heq
    · have hltV : V[v₂] < V[v₁] := List.pairwise_iff_getElem.mp hsorted v₂ v₁ h2 h1 hlt
      have hall := List.all_eq_true.mp (List.mem_filter.mp (List.getElem_mem h1)).2
        V[v₂] (List.mem_range.mpr hltV)
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        sameCliqueBool_eq_true_iff q L (hV_lt _ (List.getElem_mem h2))
          (hV_lt _ (List.getElem_mem h1))] at hall
      exact hall heq.symm
  have hV_surj : ∀ a : {x : Fact ℕ S.arity // x ∈ L.toFinset},
      ∃ (v : ℕ) (hv : v < V.length),
        cliqueSet q L.toFinset
          ⟨L[V[v]]'(hV_lt _ (List.getElem_mem hv)),
            List.mem_toFinset.mpr (List.getElem_mem _)⟩ = cliqueSet q L.toFinset a := by
    intro a
    obtain ⟨i₀, hi₀, hi₀a⟩ := List.getElem_of_mem (List.mem_toFinset.mp a.2)
    have hex : ∃ i, ∃ hi : i < n,
        cliqueSet q L.toFinset ⟨L[i], List.mem_toFinset.mpr (List.getElem_mem hi)⟩ =
          cliqueSet q L.toFinset a :=
      ⟨i₀, hi₀, by congr 1; exact Subtype.ext hi₀a⟩
    let m := Nat.find hex
    obtain ⟨hmn, hmcl⟩ := Nat.find_spec hex
    have hm_in : m ∈ V := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr hmn, List.all_eq_true.mpr fun j hj => ?_⟩
      have hjm : j < m := List.mem_range.mp hj
      have hjn : j < n := Nat.lt_trans hjm hmn
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, sameCliqueBool_eq_true_iff q L hjn hmn]
      intro heq
      exact Nat.find_min hex hjm ⟨hjn, heq.trans hmcl⟩
    obtain ⟨v, hv, hvm⟩ := List.getElem_of_mem hm_in
    refine ⟨v, hv, ?_⟩
    simpa [hvm] using hmcl
  have hw_len : (matchingReduction q L).length = n * n :=
    length_flatMap_range_map n _
  rw [BipartitePerfectMatching.mem_iff_of_length_eq hw_len]
  have hadj_eval : ∀ (u v : Fin n),
      BipartitePerfectMatching.graph (matchingReduction q L) n (u, v) =
        if decide (u.1 < U.length) then
          if decide (v.1 < V.length) then
            (List.range n).any fun k =>
              keyEqBool S (L.getD (U.getD u.1 0) (defaultFact S.arity))
                (L.getD k (defaultFact S.arity)) &&
              !(matchesPairBool q (L.getD k (defaultFact S.arity))
                (L.getD k (defaultFact S.arity))) &&
              sameCliqueBool q L R k (V.getD v.1 0)
          else false
        else true := fun u v => by
    unfold BipartitePerfectMatching.graph BipartitePerfectMatching.adj matchingReduction
    exact getD_flatMap_range_map n _ u.2 v.2
  constructor
  · rintro ⟨σ, hσ⟩
    choose idxU hidxU_lt hidxU_key using hU_surj
    have hσ_lt : ∀ κ : {κ // κ ∈ blockKeys S L.toFinset},
        (σ ⟨idxU κ, Nat.lt_of_lt_of_le (hidxU_lt κ) hU_len⟩).1 < V.length := by
      intro κ
      have he := hσ ⟨idxU κ, Nat.lt_of_lt_of_le (hidxU_lt κ) hU_len⟩
      rw [hadj_eval] at he
      simp only [hidxU_lt κ, decide_true, ↓reduceIte] at he
      by_contra hge
      simp [hge] at he
    refine ⟨fun κ =>
      let v := (σ ⟨idxU κ, Nat.lt_of_lt_of_le (hidxU_lt κ) hU_len⟩).1
      let hv := hσ_lt κ
      cliqueSet q L.toFinset ⟨L[V[v]]'(hV_lt _ (List.getElem_mem hv)),
        List.mem_toFinset.mpr (List.getElem_mem _)⟩, ?_, ?_⟩
    · intro κ₁ κ₂ heq
      have hv_eq := hV_inj (hσ_lt κ₁) (hσ_lt κ₂) heq
      have hfin_eq : σ ⟨idxU κ₁, Nat.lt_of_lt_of_le (hidxU_lt κ₁) hU_len⟩ =
          σ ⟨idxU κ₂, Nat.lt_of_lt_of_le (hidxU_lt κ₂) hU_len⟩ := Fin.ext hv_eq
      have hu_eq : idxU κ₁ = idxU κ₂ := congrArg Fin.val (σ.injective hfin_eq)
      apply Subtype.ext
      rw [← hidxU_key κ₁, ← hidxU_key κ₂]
      simp [hu_eq]
    · intro κ
      have he := hσ ⟨idxU κ, Nat.lt_of_lt_of_le (hidxU_lt κ) hU_len⟩
      rw [hadj_eval] at he
      simp only [hidxU_lt κ, hσ_lt κ, decide_true, ↓reduceIte, List.any_eq_true,
        List.mem_range, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq] at he
      rcases he with ⟨k, hk, ⟨hke, hnself⟩, hsc⟩
      rw [List.getD_eq_getElem _ _ (hidxU_lt κ),
        List.getD_eq_getElem _ _ (hU_lt _ (List.getElem_mem (hidxU_lt κ))),
        List.getD_eq_getElem _ _ hk, keyEqBool_eq_true_iff] at hke
      rw [List.getD_eq_getElem _ _ hk, matchesPairBool_eq_true_iff] at hnself
      rw [List.getD_eq_getElem _ _ (hσ_lt κ),
        sameCliqueBool_eq_true_iff q L hk (hV_lt _ (List.getElem_mem (hσ_lt κ)))] at hsc
      exact ⟨⟨L[k], List.mem_toFinset.mpr (List.getElem_mem hk)⟩,
        Eq.trans hke.symm (hidxU_key κ), hsc.symm, hnself⟩
  · rintro ⟨f, hfinj, hfprop⟩
    have hex_v : ∀ u : Fin U.length, ∃ v : Fin V.length,
        let κ : {κ // κ ∈ blockKeys S L.toFinset} :=
          ⟨bkey S (L[U[u.1]]'(hU_lt _ (List.getElem_mem u.2))),
            Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr (List.getElem_mem _), rfl⟩⟩
        cliqueSet q L.toFinset
          ⟨L[V[v.1]]'(hV_lt _ (List.getElem_mem v.2)),
            List.mem_toFinset.mpr (List.getElem_mem _)⟩ = f κ := by
      intro u
      let κ : {κ // κ ∈ blockKeys S L.toFinset} :=
        ⟨bkey S (L[U[u.1]]'(hU_lt _ (List.getElem_mem u.2))),
          Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr (List.getElem_mem _), rfl⟩⟩
      obtain ⟨a, -, hfa, -⟩ := hfprop κ
      obtain ⟨v, hv, hveq⟩ := hV_surj a
      exact ⟨⟨v, hv⟩, hveq.trans hfa.symm⟩
    choose gv hgv using hex_v
    have hgv_inj : Function.Injective fun u : Fin U.length =>
        (⟨(gv u).1, Nat.lt_of_lt_of_le (gv u).2 hV_len⟩ : Fin n) := by
      intro u₁ u₂ heq
      have hv_eq : gv u₁ = gv u₂ := Fin.ext (by have := congrArg Fin.val heq; exact this)
      have hf_eq := (hgv u₁).symm.trans ((congrArg (fun v : Fin V.length =>
        cliqueSet q L.toFinset ⟨L[V[v.1]]'(hV_lt _ (List.getElem_mem v.2)),
          List.mem_toFinset.mpr (List.getElem_mem _)⟩) hv_eq).trans (hgv u₂))
      have hκ_eq := congrArg Subtype.val (hfinj hf_eq)
      exact Fin.ext (hU_inj u₁.2 u₂.2 hκ_eq)
    obtain ⟨σ, hσ⟩ := exists_perm_of_inj hU_len _ hgv_inj
    refine ⟨σ, fun u => ?_⟩
    rw [hadj_eval]
    by_cases hu : u.1 < U.length
    · have hσu : σ u = ⟨(gv ⟨u.1, hu⟩).1, Nat.lt_of_lt_of_le (gv ⟨u.1, hu⟩).2 hV_len⟩ :=
        hσ ⟨u.1, hu⟩
      have hv : (σ u).1 < V.length := by rw [hσu]; exact (gv ⟨u.1, hu⟩).2
      simp only [hu, hv, decide_true, ↓reduceIte, List.any_eq_true, List.mem_range,
        Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
      let κ : {κ // κ ∈ blockKeys S L.toFinset} :=
        ⟨bkey S (L[U[u.1]]'(hU_lt _ (List.getElem_mem hu))),
          Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr (List.getElem_mem _), rfl⟩⟩
      obtain ⟨a, ha_key, hfa, hanself⟩ := hfprop κ
      obtain ⟨k, hk, hka⟩ := List.getElem_of_mem (List.mem_toFinset.mp a.2)
      refine ⟨k, hk, ?_⟩
      rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv,
        List.getD_eq_getElem _ _ (hU_lt _ (List.getElem_mem hu)),
        List.getD_eq_getElem _ _ hk, keyEqBool_eq_true_iff, matchesPairBool_eq_true_iff,
        sameCliqueBool_eq_true_iff q L hk (hV_lt _ (List.getElem_mem hv))]
      have hka_sub : (⟨L[k], List.mem_toFinset.mpr (List.getElem_mem hk)⟩ :
          {x // x ∈ L.toFinset}) = a := Subtype.ext hka
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · change bkey S (L[U[u.1]]'(hU_lt _ (List.getElem_mem hu))) = bkey S L[k]
        rw [hka, ha_key]
      · rwa [hka]
      · rw [hka_sub, ← hfa]
        simpa [hσu] using (hgv ⟨u.1, hu⟩).symm
    · simp [hu]

/-! ### Polynomial-time computability of `matchingReduction` -/

private theorem computableInPolyTime_reachInit {S : Schema} (q : Query S) :
    ComputableInPolyTime (reachInit q) (encDB S.arity) encBits := by
  have hfe := computableInPolyTime_factEqBool S.arity
  have hmu := computableInPolyTime_matchesUnordBool q
  unfold reachInit
  refine ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop) ?_
  refine ComputableInPolyTime.mapToBitsWithInput (by fun_prop) ?_
  have hLi : ComputableInPolyTime
      (fun x : (List (Fact ℕ S.arity) × ℕ) × ℕ => x.1.1.getD x.1.2 (defaultFact S.arity))
      (encPair (encPair (encDB S.arity) encUnary) encUnary) (encFact S.arity) := by fun_prop
  have hLj : ComputableInPolyTime
      (fun x : (List (Fact ℕ S.arity) × ℕ) × ℕ => x.1.1.getD x.2 (defaultFact S.arity))
      (encPair (encPair (encDB S.arity) encUnary) encUnary) (encFact S.arity) := by fun_prop
  have h1 := hfe.comp (hLi.prod hLj)
  have h2 := hmu.comp (hLi.prod hLj)
  fun_prop

private theorem computableInPolyTime_reachStep :
    ComputableInPolyTime (fun p : ℕ × List Bool => reachStep p.1 p.2)
      (encPair encUnary encBits) encBits := by
  unfold reachStep
  refine ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop) ?_
  refine ComputableInPolyTime.mapToBitsWithInput (by fun_prop) ?_
  fun_prop

private theorem computableInPolyTime_reachMat {S : Schema} (q : Query S) :
    ComputableInPolyTime
      (fun L : List (Fact ℕ S.arity) => ((reachStep L.length)^[L.length]) (reachInit q L))
      (encDB S.arity) encBits := by
  refine ComputableInPolyTime.iterateWith (step := reachStep)
    (by fun_prop) (by fun_prop) (computableInPolyTime_reachInit q)
    computableInPolyTime_reachStep (bound := fun L => L.length * L.length) ?_ ?_
  · refine PolyBounded.of_forall_le 1 2 fun L => ?_
    have hlen : L.length ≤ (encDB S.arity L).length :=
      length_le_length_encList (encFact S.arity) L
    calc
      L.length * L.length ≤ ((encDB S.arity L).length + 1) * ((encDB S.arity L).length + 1) :=
        Nat.mul_le_mul (Nat.le_succ_of_le hlen) (Nat.le_succ_of_le hlen)
      _ = 1 * ((encDB S.arity L).length + 1) ^ 2 := by simp [pow_two]
  · intro L i _
    simp only [encBits_apply]
    cases i with
    | zero => exact (length_reachInit q L).le
    | succ i => rw [Function.iterate_succ_apply']; exact (length_reachStep L.length _).le

private theorem computableInPolyTime_isQCAt {S : Schema} (q : Query S) :
    ComputableInPolyTime
      (fun p : (List (Fact ℕ S.arity) × List Bool) × ℕ => isQCAt q p.1.1 p.1.2 p.2)
      (encPair (encPair (encDB S.arity) encBits) encUnary) encBool := by
  have hk := computableInPolyTime_keyEqBool S
  have hmu := computableInPolyTime_matchesUnordBool q
  unfold isQCAt
  refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
  refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
  have hLa : ComputableInPolyTime
      (fun x : (((List (Fact ℕ S.arity) × List Bool) × ℕ) × ℕ) × ℕ =>
        x.1.1.1.1.getD x.1.2 (defaultFact S.arity))
      (encPair (encPair (encPair (encPair (encDB S.arity) encBits) encUnary) encUnary) encUnary)
      (encFact S.arity) := by fun_prop
  have hLb : ComputableInPolyTime
      (fun x : (((List (Fact ℕ S.arity) × List Bool) × ℕ) × ℕ) × ℕ =>
        x.1.1.1.1.getD x.2 (defaultFact S.arity))
      (encPair (encPair (encPair (encPair (encDB S.arity) encBits) encUnary) encUnary) encUnary)
      (encFact S.arity) := by fun_prop
  have hke := hk.comp (hLa.prod hLb)
  have hma := hmu.comp (hLa.prod hLb)
  fun_prop

private theorem computableInPolyTime_sameCliqueBool {S : Schema} (q : Query S) :
    ComputableInPolyTime
      (fun p : ((List (Fact ℕ S.arity) × List Bool) × ℕ) × ℕ =>
        sameCliqueBool q p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encDB S.arity) encBits) encUnary) encUnary) encBool := by
  have hqc := (computableInPolyTime_isQCAt q).comp
    (ComputableInPolyTime.fst (encPair (encPair (encDB S.arity) encBits) encUnary) encUnary)
  have hLi : ComputableInPolyTime
      (fun p : ((List (Fact ℕ S.arity) × List Bool) × ℕ) × ℕ =>
        p.1.1.1.getD p.1.2 (defaultFact S.arity))
      (encPair (encPair (encPair (encDB S.arity) encBits) encUnary) encUnary)
      (encFact S.arity) := by fun_prop
  have hLj : ComputableInPolyTime
      (fun p : ((List (Fact ℕ S.arity) × List Bool) × ℕ) × ℕ =>
        p.1.1.1.getD p.2 (defaultFact S.arity))
      (encPair (encPair (encPair (encDB S.arity) encBits) encUnary) encUnary)
      (encFact S.arity) := by fun_prop
  have hfe := (computableInPolyTime_factEqBool S.arity).comp (hLi.prod hLj)
  unfold sameCliqueBool
  fun_prop

private theorem computableInPolyTime_blockReps (S : Schema) :
    ComputableInPolyTime (blockReps S) (encDB S.arity) (encList encUnary) := by
  have hk := computableInPolyTime_keyEqBool S
  unfold blockReps
  refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
  refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
  have hLj : ComputableInPolyTime
      (fun x : (List (Fact ℕ S.arity) × ℕ) × ℕ => x.1.1.getD x.2 (defaultFact S.arity))
      (encPair (encPair (encDB S.arity) encUnary) encUnary) (encFact S.arity) := by fun_prop
  have hLi : ComputableInPolyTime
      (fun x : (List (Fact ℕ S.arity) × ℕ) × ℕ => x.1.1.getD x.1.2 (defaultFact S.arity))
      (encPair (encPair (encDB S.arity) encUnary) encUnary) (encFact S.arity) := by fun_prop
  have hke := hk.comp (hLj.prod hLi)
  fun_prop

private theorem computableInPolyTime_cliqueReps {S : Schema} (q : Query S) :
    ComputableInPolyTime
      (fun p : List (Fact ℕ S.arity) × List Bool => cliqueReps q p.1 p.2)
      (encPair (encDB S.arity) encBits) (encList encUnary) := by
  have hsc := computableInPolyTime_sameCliqueBool q
  unfold cliqueReps
  refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
  refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
  have hswap : ComputableInPolyTime
      (fun x : ((List (Fact ℕ S.arity) × List Bool) × ℕ) × ℕ => ((x.1.1, x.2), x.1.2))
      (encPair (encPair (encPair (encDB S.arity) encBits) encUnary) encUnary)
      (encPair (encPair (encPair (encDB S.arity) encBits) encUnary) encUnary) := by fun_prop
  have hsc' := hsc.comp hswap
  fun_prop

private theorem computableInPolyTime_matchingReduction {S : Schema} (q : Query S) :
    ComputableInPolyTime (matchingReduction q) (encDB S.arity) encBits := by
  have hR := computableInPolyTime_reachMat q
  have hU := computableInPolyTime_blockReps S
  have hV := (computableInPolyTime_cliqueReps q).comp (ComputableInPolyTime.id'.prod hR)
  have hstate : ComputableInPolyTime
      (fun L : List (Fact ℕ S.arity) =>
        ((L, ((reachStep L.length)^[L.length]) (reachInit q L)),
          (blockReps S L, cliqueReps q L (((reachStep L.length)^[L.length]) (reachInit q L)))))
      (encDB S.arity)
      (encPair (encPair (encDB S.arity) encBits)
        (encPair (encList encUnary) (encList encUnary))) :=
    (ComputableInPolyTime.id'.prod hR).prod (hU.prod hV)
  let encS := encPair (encPair (encDB S.arity) encBits)
    (encPair (encList encUnary) (encList encUnary))
  have hcore : ComputableInPolyTime
      (fun s : (List (Fact ℕ S.arity) × List Bool) × (List ℕ × List ℕ) =>
        (List.range s.1.1.length).flatMap fun u =>
          (List.range s.1.1.length).map fun v =>
            if decide (u < s.2.1.length) then
              if decide (v < s.2.2.length) then
                (List.range s.1.1.length).any fun k =>
                  keyEqBool S (s.1.1.getD (s.2.1.getD u 0) (defaultFact S.arity))
                    (s.1.1.getD k (defaultFact S.arity)) &&
                  !(matchesPairBool q (s.1.1.getD k (defaultFact S.arity))
                    (s.1.1.getD k (defaultFact S.arity))) &&
                  sameCliqueBool q s.1.1 s.1.2 k (s.2.2.getD v 0)
              else false
            else true)
      encS encBits := by
    refine ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop) ?_
    refine ComputableInPolyTime.mapToBitsWithInput (by fun_prop) ?_
    have hany : ComputableInPolyTime
        (fun x : (((List (Fact ℕ S.arity) × List Bool) × (List ℕ × List ℕ)) × ℕ) × ℕ =>
          (List.range x.1.1.1.1.length).any fun k =>
            keyEqBool S (x.1.1.1.1.getD (x.1.1.2.1.getD x.1.2 0) (defaultFact S.arity))
              (x.1.1.1.1.getD k (defaultFact S.arity)) &&
            !(matchesPairBool q (x.1.1.1.1.getD k (defaultFact S.arity))
              (x.1.1.1.1.getD k (defaultFact S.arity))) &&
            sameCliqueBool q x.1.1.1.1 x.1.1.1.2 k (x.1.1.2.2.getD x.2 0))
        (encPair (encPair encS encUnary) encUnary) encBool := by
      refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
      have hLu : ComputableInPolyTime
          (fun y : ((((List (Fact ℕ S.arity) × List Bool) × (List ℕ × List ℕ)) × ℕ) × ℕ) × ℕ =>
            y.1.1.1.1.1.getD (y.1.1.1.2.1.getD y.1.1.2 0) (defaultFact S.arity))
          (encPair (encPair (encPair encS encUnary) encUnary) encUnary)
          (encFact S.arity) := by fun_prop
      have hLk : ComputableInPolyTime
          (fun y : ((((List (Fact ℕ S.arity) × List Bool) × (List ℕ × List ℕ)) × ℕ) × ℕ) × ℕ =>
            y.1.1.1.1.1.getD y.2 (defaultFact S.arity))
          (encPair (encPair (encPair encS encUnary) encUnary) encUnary)
          (encFact S.arity) := by fun_prop
      have hke := (computableInPolyTime_keyEqBool S).comp (hLu.prod hLk)
      have hmp := (computableInPolyTime_matchesPairBool q).comp (hLk.prod hLk)
      have hsc_arg : ComputableInPolyTime
          (fun y : ((((List (Fact ℕ S.arity) × List Bool) × (List ℕ × List ℕ)) × ℕ) × ℕ) × ℕ =>
            ((y.1.1.1.1, y.2), y.1.1.1.2.2.getD y.1.2 0))
          (encPair (encPair (encPair encS encUnary) encUnary) encUnary)
          (encPair (encPair (encPair (encDB S.arity) encBits) encUnary) encUnary) := by fun_prop
      have hsc := (computableInPolyTime_sameCliqueBool q).comp hsc_arg
      fun_prop
    fun_prop
  exact hcore.comp hstate

/-- For every fixed two-atom query `q`, `MatchingLang q` is decidable in polynomial time
(`main.tex:1085-1097`). -/
theorem matching_mem_P {S : Schema} (q : Query S) :
    MatchingLang q ∈ P (encDB S.arity) := by
  have hred : PolyTimeReducible (encDB S.arity) encBits (MatchingLang q)
      BipartitePerfectMatching :=
    ⟨matchingReduction q, computableInPolyTime_matchingReduction q,
      fun L => (matchingReduction_iff q L).symm⟩
  exact hred.mem_P BipartitePerfectMatching.mem_P

/-- For every fixed query `q` and fixed `k : ℕ`, the union `CertKLang q k ∪ (MatchingLang q)ᶜ`
used in `Theorem 10.5` is decidable in polynomial time. -/
theorem certK_union_compl_matching_mem_P {S : Schema} (q : Query S) (k : ℕ) :
    (CertKLang q k ∪ (MatchingLang q)ᶜ) ∈ P (encDB S.arity) := by
  have h1 := certK_mem_P q k
  have h2 := compl_mem_P (matching_mem_P q)
  rw [mem_P] at h1 h2 ⊢
  rcases h1 with ⟨d1, hd1, hd1_iff⟩
  rcases h2 with ⟨d2, hd2, hd2_iff⟩
  refine ⟨fun L => d1 L || d2 L, by fun_prop, fun L => ?_⟩
  simp only [Set.mem_union, Bool.or_eq_true, ← hd1_iff, ← hd2_iff]

end Papers.arxiv_2309_12059
