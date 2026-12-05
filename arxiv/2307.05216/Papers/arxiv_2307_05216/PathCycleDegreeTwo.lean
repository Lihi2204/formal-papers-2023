module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilien Gadouleau, David C. Kutner,
   "Words fixing the kernel network and maximum independent sets in graphs", arXiv:2307.05216
   (v1), https://arxiv.org/abs/2307.05216. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2307_05216.SmallGraphStruct

import Mathlib.Data.Fintype.Card
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Connected Degree `≤ 2` Classification and Disconnected Cut Reductions

This module proves that graph isomorphisms commute with complements, reduces disconnected graphs
and graphs with disconnected complements on `n ≥ 2` vertices via disjoint and complete cuts, and
classifies finite connected graphs on `n ≥ 3` vertices with maximum degree at most `2` as paths
or cycles (and `2`-regular connected graphs as cycles).

## Main declarations

- `Papers.arxiv_2307_05216.Iso.complGraph`
- `Papers.arxiv_2307_05216.hasPermis_of_not_connected`
- `Papers.arxiv_2307_05216.hasPermis_of_not_connected_compl`
- `Papers.arxiv_2307_05216.iso_pathGraph_or_cycleGraph_of_connected_degree_le_two`
- `Papers.arxiv_2307_05216.iso_cycleGraph_of_connected_degree_eq_two`

## Source correspondence

- Section 4.1, Theorem 4(1): connectivity and degree `≤ 2`
  structural reductions for small graphs (`n ≤ 7`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_05216

open SimpleGraph

section DegreeLeTwo

variable {V : Type*}

/-- Graph isomorphism preserves complements. -/
def Iso.complGraph {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Gᶜ ≃g Hᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' := fun {u v} ↦ by
    simp [compl_adj, e.map_rel_iff, e.injective.eq_iff]

/-- If a finite graph `G` on at least `2` vertices is not connected and all strictly smaller graphs
have a permis, then `G` has a permis via a disjoint cut. -/
theorem hasPermis_of_not_connected [Fintype V] {G : SimpleGraph V}
    (h2 : 2 ≤ Fintype.card V) (hnot : ¬ G.Connected)
    (ih : ∀ m < Fintype.card V, ∀ H : SimpleGraph (Fin m), HasPermis H) :
    HasPermis G := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  let S : Set V := {v | G.Reachable v₀ v}
  have hne : S.Nonempty := ⟨v₀, Reachable.refl v₀⟩
  have hnec : Sᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    apply hnot
    refine ⟨fun u v ↦ ?_⟩
    have hu : G.Reachable v₀ u := by
      have : u ∈ S := h.symm ▸ Set.mem_univ u
      exact this
    have hv : G.Reachable v₀ v := by
      have : v ∈ S := h.symm ▸ Set.mem_univ v
      exact this
    exact hu.symm.trans hv
  refine hasPermis_of_exists_disjoint_cut_ind hne hnec (fun u hu v hv hadj ↦ ?_) ih
  exact hv (hu.trans hadj.reachable)

/-- If the complement `Gᶜ` of a finite graph on at least `2` vertices is not connected and all
strictly smaller graphs have a permis, then `G` has a permis via a complete cut. -/
theorem hasPermis_of_not_connected_compl [Fintype V] {G : SimpleGraph V}
    (h2 : 2 ≤ Fintype.card V) (hnot : ¬ Gᶜ.Connected)
    (ih : ∀ m < Fintype.card V, ∀ H : SimpleGraph (Fin m), HasPermis H) :
    HasPermis G := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  let S : Set V := {v | Gᶜ.Reachable v₀ v}
  have hne : S.Nonempty := ⟨v₀, Reachable.refl v₀⟩
  have hnec : Sᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    apply hnot
    refine ⟨fun u v ↦ ?_⟩
    have hu : Gᶜ.Reachable v₀ u := by
      have : u ∈ S := h.symm ▸ Set.mem_univ u
      exact this
    have hv : Gᶜ.Reachable v₀ v := by
      have : v ∈ S := h.symm ▸ Set.mem_univ v
      exact this
    exact hu.symm.trans hv
  refine hasPermis_of_exists_complete_cut_ind hne hnec (fun u hu v hv ↦ ?_) ih
  by_contra hnadj
  have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
  exact hv (hu.trans (Adj.reachable (G := Gᶜ) ⟨huv, hnadj⟩))

private lemma exists_edge_exit_of_walk {G : SimpleGraph V} (P : Set V) :
    ∀ {u v : V}, G.Walk u v → u ∈ P → v ∉ P → ∃ x ∈ P, ∃ y ∉ P, G.Adj x y
  | _, _, .nil, hu, hv => absurd hu hv
  | u, _, .cons (v := z) hadj w', hu, hv => by
    by_cases hz : z ∈ P
    · exact exists_edge_exit_of_walk P w' hz hv
    · exact ⟨u, hu, z, hz, hadj⟩

/-- Every connected finite graph on `n ≥ 3` vertices with maximum degree at most `2` is isomorphic
to `SimpleGraph.pathGraph n` or `SimpleGraph.cycleGraph n`. -/
theorem iso_pathGraph_or_cycleGraph_of_connected_degree_le_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) (hconn : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ 2) :
    Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)) ∨
      Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)) := by
  classical
  let n := Fintype.card V
  let S : Finset ℕ := (Finset.range n).filter
    fun k ↦ ∃ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ p.length = k
  have hS_ne : S.Nonempty := by
    obtain ⟨v₀⟩ := hconn.nonempty
    exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      v₀, v₀, .nil, Walk.IsPath.nil, rfl⟩⟩
  let m := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨a, b, p, hp, hplen⟩ := (Finset.mem_filter.mp hm_mem).2
  have hpath_le_m : ∀ {u v : V} (q : G.Walk u v), q.IsPath → q.length ≤ m := by
    intro u v q hq
    have hq_len : q.length + 1 ≤ n := by
      have hsup : q.support.length = q.length + 1 := q.length_support
      have hcard : q.support.toFinset.card = q.support.length :=
        List.toFinset_card_of_nodup hq.support_nodup
      have hle : q.support.toFinset.card ≤ n := Finset.card_le_univ _
      omega
    exact Finset.le_max' S q.length
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), u, v, q, hq, rfl⟩)
  have hcov : ∀ v : V, v ∈ p.support := by
    by_contra hnot
    push Not at hnot
    obtain ⟨v, hv⟩ := hnot
    obtain ⟨w⟩ := hconn a v
    obtain ⟨x, hx, y, hy, hadj⟩ := exists_edge_exit_of_walk {u | u ∈ p.support} w
      (p.start_mem_support) hv
    by_cases hxa : x = a
    · subst hxa
      have hp' : (p.cons hadj.symm).IsPath := hp.cons hy
      have hlen' := hpath_le_m (p.cons hadj.symm) hp'
      rw [Walk.length_cons, hplen] at hlen'
      omega
    · by_cases hxb : x = b
      · subst hxb
        have hp' : (p.concat hadj).IsPath := hp.concat hy hadj
        have hlen' := hpath_le_m (p.concat hadj) hp'
        rw [Walk.length_concat, hplen] at hlen'
        omega
      · let k := p.support.idxOf x
        have hk_lt : k < p.support.length := List.idxOf_lt_length_of_mem hx
        have hsup_len : p.support.length = p.length + 1 := p.length_support
        have hk_get : p.getVert k = x := Walk.getVert_support_idxOf p hx
        have hk_ne0 : k ≠ 0 := by
          intro h0
          rw [h0, Walk.getVert_zero] at hk_get
          exact hxa hk_get.symm
        have hk_ne_len : k ≠ p.length := by
          intro hlen
          rw [hlen, Walk.getVert_length] at hk_get
          exact hxb hk_get.symm
        have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_ne0
        have hk_lt_len : k < p.length := by omega
        let u₁ := p.getVert (k - 1)
        let u₂ := p.getVert (k + 1)
        have hadj1 : G.Adj u₁ x := by
          have h := p.adj_getVert_succ (i := k - 1) (by omega)
          rwa [show k - 1 + 1 = k by omega, hk_get] at h
        have hadj2 : G.Adj x u₂ := by
          have h := p.adj_getVert_succ hk_lt_len
          rwa [hk_get] at h
        have hu12 : u₁ ≠ u₂ := by
          intro heq
          have h1 : k - 1 ≤ p.length := by omega
          have h2 : k + 1 ≤ p.length := by omega
          dsimp only [u₁, u₂] at heq
          rw [Walk.getVert_eq_support_getElem p h1,
            Walk.getVert_eq_support_getElem p h2] at heq
          have hinj := (List.Nodup.getElem_inj_iff hp.support_nodup).mp heq
          omega
        have hu1y : u₁ ≠ y := fun h ↦ hy (h ▸ Walk.getVert_mem_support p (k - 1))
        have hu2y : u₂ ≠ y := fun h ↦ hy (h ▸ Walk.getVert_mem_support p (k + 1))
        have hsub : ({u₁, u₂, y} : Finset V) ⊆ G.neighborFinset x := by
          intro z hz
          rw [mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hadj1.symm
          · exact hadj2
          · exact hadj
        have h3 : 3 ≤ ({u₁, u₂, y} : Finset V).card := by
          rw [Finset.card_insert_of_notMem (by simp [hu12, hu1y]),
            Finset.card_insert_of_notMem (by simp [hu2y]), Finset.card_singleton]
        have hle := Finset.card_le_card hsub
        rw [← degree] at hle
        have := hdeg x
        omega
  have hplen_eq : p.length + 1 = n := by
    have hto : p.support.toFinset = Finset.univ := by
      ext v
      simp [hcov v]
    have hcard : p.support.length = n := by
      rw [← List.toFinset_card_of_nodup hp.support_nodup, hto, Finset.card_univ]
    rw [p.length_support] at hcard
    exact hcard
  let eFun : Fin n → V := fun i ↦ p.getVert i.1
  have heInj : Function.Injective eFun := by
    intro i j hij
    have hi : i.1 ≤ p.length := by omega
    have hj : j.1 ≤ p.length := by omega
    dsimp [eFun] at hij
    rw [Walk.getVert_eq_support_getElem p hi, Walk.getVert_eq_support_getElem p hj] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hp.support_nodup).mp hij)
  have heBij : Function.Bijective eFun :=
    (Fintype.bijective_iff_injective_and_card eFun).mpr ⟨heInj, Fintype.card_fin n⟩
  let eEquiv : Fin n ≃ V := Equiv.ofBijective eFun heBij
  have hadj_succ : ∀ i j : Fin n, i.1 + 1 = j.1 → G.Adj (eEquiv i) (eEquiv j) := by
    intro i j hij
    change G.Adj (p.getVert i.1) (p.getVert j.1)
    rw [← hij]
    exact p.adj_getVert_succ (by omega)
  have hinterior : ∀ {i j : Fin n}, G.Adj (eEquiv i) (eEquiv j) →
      0 < i.1 → i.1 + 1 < n → i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
    intro i j hadj hi0 hin
    let iPrev : Fin n := ⟨i.1 - 1, by omega⟩
    let iNext : Fin n := ⟨i.1 + 1, hin⟩
    have hp1 : G.Adj (eEquiv i) (eEquiv iPrev) :=
      (hadj_succ iPrev i (by simp [iPrev]; omega)).symm
    have hp2 : G.Adj (eEquiv i) (eEquiv iNext) := hadj_succ i iNext rfl
    have hne : eEquiv iPrev ≠ eEquiv iNext := fun h ↦ by
      have := eEquiv.injective h
      dsimp only [iPrev, iNext] at this
      simp only [Fin.ext_iff] at this
      omega
    have hnb_eq : ({eEquiv iPrev, eEquiv iNext} : Finset V) = G.neighborFinset (eEquiv i) := by
      refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]
        rcases hz with rfl | rfl <;> assumption
      · rw [Finset.card_pair hne, ← degree]
        exact hdeg (eEquiv i)
    have hj_mem : eEquiv j ∈ G.neighborFinset (eEquiv i) := (mem_neighborFinset G _ _).mpr hadj
    rw [← hnb_eq, Finset.mem_insert, Finset.mem_singleton] at hj_mem
    rcases hj_mem with h1 | h2
    · have := eEquiv.injective h1
      dsimp only [iPrev] at this
      simp only [Fin.ext_iff] at this
      right; omega
    · have := eEquiv.injective h2
      dsimp only [iNext] at this
      simp only [Fin.ext_iff] at this
      left; omega
  have hchar : ∀ i j : Fin n, G.Adj (eEquiv i) (eEquiv j) →
      (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∨
      ((i.1 = 0 ∧ j.1 = n - 1) ∨ (j.1 = 0 ∧ i.1 = n - 1)) := by
    intro i j hadj
    by_cases hi : 0 < i.1 ∧ i.1 + 1 < n
    · exact Or.inl (hinterior hadj hi.1 hi.2)
    · by_cases hj : 0 < j.1 ∧ j.1 + 1 < n
      · have h := hinterior hadj.symm hj.1 hj.2
        exact Or.inl h.symm
      · have hij : i.1 ≠ j.1 := fun h ↦ G.ne_of_adj hadj (congrArg eEquiv (Fin.ext h))
        rcases (by omega : i.1 = 0 ∨ i.1 = n - 1) with hi0 | hin <;>
          rcases (by omega : j.1 = 0 ∨ j.1 = n - 1) with hj0 | hjn
        · exact False.elim (hij (hi0.trans hj0.symm))
        · exact Or.inr (Or.inl ⟨hi0, hjn⟩)
        · exact Or.inr (Or.inr ⟨hj0, hin⟩)
        · exact False.elim (hij (hin.trans hjn.symm))
  by_cases hloop : G.Adj (eEquiv ⟨0, by omega⟩) (eEquiv ⟨n - 1, by omega⟩)
  · right
    have : NeZero n := ⟨by omega⟩
    have hv1 : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
    have hn0 : 0 < n := by omega
    have hn1 : n - 1 < n := by omega
    have hsucc : ∀ a b : Fin n, b = a + 1 → G.Adj (eEquiv a) (eEquiv b) := by
      intro a b hab
      subst hab
      by_cases ha : a.1 + 1 < n
      · refine hadj_succ a (a + 1) ?_
        rw [Fin.val_add, hv1, Nat.mod_eq_of_lt ha]
      · have han : a.1 = n - 1 := by omega
        have ha' : a = ⟨n - 1, hn1⟩ := Fin.ext han
        have ha1 : a + 1 = ⟨0, hn0⟩ := Fin.ext (by
          rw [Fin.val_add, hv1, han, show n - 1 + 1 = n by omega, Nat.mod_self])
        rw [ha1, ha']
        exact hloop.symm
    refine ⟨SimpleGraph.Iso.symm ⟨eEquiv, fun {i j} ↦ ?_⟩⟩
    constructor
    · intro hadj
      rcases hchar i j hadj with (h | h) | (⟨ha, hb⟩ | ⟨hb, ha⟩)
      · have hj : j = i + 1 := Fin.ext (by
          rw [Fin.val_add, hv1, h, Nat.mod_eq_of_lt j.2])
        rw [hj]
        exact TauCeti.cycleGraph_adj_add_one (by omega) i
      · have hi : i = j + 1 := Fin.ext (by
          rw [Fin.val_add, hv1, h, Nat.mod_eq_of_lt i.2])
        rw [hi]
        exact (TauCeti.cycleGraph_adj_add_one (by omega) j).symm
      · have hi : i = j + 1 := Fin.ext (by
          rw [Fin.val_add, hv1, ha, hb, show n - 1 + 1 = n by omega, Nat.mod_self])
        rw [hi]
        exact (TauCeti.cycleGraph_adj_add_one (by omega) j).symm
      · have hj : j = i + 1 := Fin.ext (by
          rw [Fin.val_add, hv1, hb, ha, show n - 1 + 1 = n by omega, Nat.mod_self])
        rw [hj]
        exact TauCeti.cycleGraph_adj_add_one (by omega) i
    · intro hadj
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
      · exact hsucc i j h
      · exact (hsucc j i h).symm
  · left
    refine ⟨SimpleGraph.Iso.symm ⟨eEquiv, fun {i j} ↦ ?_⟩⟩
    rw [Iff.comm, pathGraph_adj]
    constructor
    · rintro (h | h)
      · exact hadj_succ i j h
      · exact (hadj_succ j i h).symm
    · intro hadj
      rcases hchar i j hadj with h | ⟨⟨ha, hb⟩ | ⟨hb, ha⟩⟩
      · exact h
      · have hi' : i = ⟨0, by omega⟩ := Fin.ext ha
        have hj' : j = ⟨n - 1, by omega⟩ := Fin.ext hb
        rw [hi', hj'] at hadj
        exact False.elim (hloop hadj)
      · have hj' : j = ⟨0, by omega⟩ := Fin.ext hb
        have hi' : i = ⟨n - 1, by omega⟩ := Fin.ext ha
        rw [hi', hj'] at hadj
        exact False.elim (hloop hadj.symm)

/-- Every connected `2`-regular finite graph on `n ≥ 3` vertices is isomorphic to
`SimpleGraph.cycleGraph n`. -/
theorem iso_cycleGraph_of_connected_degree_eq_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) (hconn : G.Connected) (hdeg : ∀ v : V, G.degree v = 2) :
    Nonempty (G ≃g SimpleGraph.cycleGraph (Fintype.card V)) := by
  rcases iso_pathGraph_or_cycleGraph_of_connected_degree_le_two hn hconn
    (fun v ↦ (hdeg v).le) with hpath | hcyc
  · exfalso
    obtain ⟨e⟩ := hpath
    have hd0 : (SimpleGraph.pathGraph (Fintype.card V)).degree ⟨0, by omega⟩ = 2 := by
      have hcard : (SimpleGraph.pathGraph (Fintype.card V)).neighborFinset ⟨0, by omega⟩ =
          (G.neighborFinset (e.symm ⟨0, by omega⟩)).map e.toEquiv.toEmbedding := by
        ext j
        simp only [mem_neighborFinset, Finset.mem_map, Equiv.toEmbedding_apply,
          RelIso.coe_fn_toEquiv]
        constructor
        · intro hadj
          refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
          rw [← e.map_rel_iff]
          simpa using hadj
        · rintro ⟨u, hu, rfl⟩
          rw [← e.map_rel_iff] at hu
          simpa using hu
      rw [degree, hcard, Finset.card_map, ← degree]
      exact hdeg _
    have hsub : (SimpleGraph.pathGraph (Fintype.card V)).neighborFinset ⟨0, by omega⟩ =
        {⟨1, by omega⟩} := by
      ext j
      rw [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
      simp only
      constructor
      · rintro (h | h) <;> omega
      · intro hj; left; omega
    rw [degree, hsub, Finset.card_singleton] at hd0
    omega
  · exact hcyc

end DegreeLeTwo

end Papers.arxiv_2307_05216
