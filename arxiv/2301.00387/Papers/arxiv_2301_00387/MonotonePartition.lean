module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Dhannya, N. S. Narayanaswamy, K. K.
   Nisha, "Exactly Hittable Interval Graphs", arXiv:2301.00387,
   https://arxiv.org/abs/2301.00387, DOI: https://doi.org/10.46298/dmtcs.10762. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00387.CanonicalModel

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Monotone Witnessed Clique Partitions (`arXiv:2301.00387`, Theorem 2 Helper)

This module proves the combinatorial core for the direct proof of Theorem 2 (`thm:EHIHeqEHIG`):
every finite connected `EHIG` equipped with a maximal-clique linear ordering `Q` admits a
minimum-size ordered clique partition `P : OrderedCliquePartition G m` together with strictly
increasing maximal-clique witnesses `p : Fin m → Fin t` (`StrictMono p`) such that every fiber
`{v | P.part v = a}` is contained in `Q (p a)`.

The proof minimizes the total variation potential `∑ |p a - p (a + 1)|` over all minimum-size
witnessed partitions and eliminates every local peak or valley via a local un-crossing swap
supported by the betweenness lemma (`between_lemma`).
-/

public section

namespace Papers.arxiv_2301_00387

open SimpleGraph

section MonotonePartition

variable {V : Type*} {G : SimpleGraph V}

/-- Every fiber of a minimum-size ordered clique partition is nonempty. -/
theorem min_partition_surjective {m : ℕ} (P : OrderedCliquePartition G m)
    (hmin : ∀ m' < m, IsEmpty (OrderedCliquePartition G m')) (a : Fin m) :
    ∃ v : V, P.part v = a := by
  by_contra hEmp
  push Not at hEmp
  have hm_pos : 0 < m := Fin.pos a
  let m' := m - 1
  have hm' : m' < m := by omega
  let shift (b : Fin m) (hb : b ≠ a) : Fin m' :=
    if hlt : b < a then ⟨b.val, by have := a.isLt; have : b.val < a.val := hlt; omega⟩
    else ⟨b.val - 1, by
      have : a.val < b.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hb (Fin.ext h.symm))
      have := b.isLt; omega⟩
  have hshift_inj : ∀ b₁ b₂ (hb₁ : b₁ ≠ a) (hb₂ : b₂ ≠ a),
      shift b₁ hb₁ = shift b₂ hb₂ → b₁ = b₂ := by
    intro b₁ b₂ hb₁ hb₂ h
    have hv : (shift b₁ hb₁).val = (shift b₂ hb₂).val := congrArg Fin.val h
    dsimp only [shift] at hv
    split_ifs at hv with h1 h2 h2
    · exact Fin.ext hv
    · have : a.val < b₂.val := lt_of_le_of_ne (not_lt.mp h2) (fun e ↦ hb₂ (Fin.ext e.symm))
      have : b₁.val < a.val := h1
      dsimp only at hv
      omega
    · have : a.val < b₁.val := lt_of_le_of_ne (not_lt.mp h1) (fun e ↦ hb₁ (Fin.ext e.symm))
      have : b₂.val < a.val := h2
      dsimp only at hv
      omega
    · have : a.val < b₁.val := lt_of_le_of_ne (not_lt.mp h1) (fun e ↦ hb₁ (Fin.ext e.symm))
      have : a.val < b₂.val := lt_of_le_of_ne (not_lt.mp h2) (fun e ↦ hb₂ (Fin.ext e.symm))
      dsimp only at hv
      exact Fin.ext (by omega)
  let P' : OrderedCliquePartition G m' :=
    { part := fun v ↦ shift (P.part v) (hEmp v)
      adj_of_eq := fun u v hne h ↦ P.adj_of_eq hne (hshift_inj _ _ (hEmp u) (hEmp v) h)
      dist_le_one := fun u v hadj ↦ by
        have hdist := P.dist_le_one hadj
        have hdist' := P.dist_le_one hadj.symm
        have hu := hEmp u
        have hv := hEmp v
        dsimp only [shift]
        split_ifs with h1 h2 h2 <;> dsimp only
        · exact hdist
        · have : a.val < (P.part v).val :=
            lt_of_le_of_ne (not_lt.mp h2) (fun e ↦ hv (Fin.ext e.symm))
          have : (P.part u).val < a.val := h1
          omega
        · have : a.val < (P.part u).val :=
            lt_of_le_of_ne (not_lt.mp h1) (fun e ↦ hu (Fin.ext e.symm))
          have : (P.part v).val < a.val := h2
          omega
        · have : a.val < (P.part u).val :=
            lt_of_le_of_ne (not_lt.mp h1) (fun e ↦ hu (Fin.ext e.symm))
          have : a.val < (P.part v).val :=
            lt_of_le_of_ne (not_lt.mp h2) (fun e ↦ hv (Fin.ext e.symm))
          omega }
  exact (hmin m' hm').false P'

/-- In a minimum-size ordered clique partition, no two distinct fibers can form a single clique. -/
theorem min_partition_not_clique_union {m : ℕ} (P : OrderedCliquePartition G m)
    (hmin : ∀ m' < m, IsEmpty (OrderedCliquePartition G m')) {a b : Fin m} (hab : a ≠ b)
    (hsub : G.IsClique ({v : V | P.part v = a} ∪ {v : V | P.part v = b})) : False := by
  by_cases hadj_idx : (a : ℕ) + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = (a : ℕ)
  · wlog hlt : (a : ℕ) + 1 = (b : ℕ) generalizing a b
    · exact this hab.symm (by rwa [Set.union_comm]) hadj_idx.symm (hadj_idx.resolve_left hlt)
    let m' := m - 1
    have hm' : m' < m := by omega
    let collapse (c : Fin m) : Fin m' :=
      if h : (c : ℕ) ≤ (a : ℕ) then ⟨c.val, by have := b.isLt; omega⟩
      else ⟨c.val - 1, by have := c.isLt; omega⟩
    let P' : OrderedCliquePartition G m' :=
      { part := fun v ↦ collapse (P.part v)
        adj_of_eq := fun u v hne h ↦ by
          have hv : (collapse (P.part u)).val = (collapse (P.part v)).val := congrArg Fin.val h
          dsimp only [collapse] at hv
          split_ifs at hv with h1 h2 h2 <;> dsimp only at hv
          · exact P.adj_of_eq hne (Fin.ext hv)
          · have hu_eq : P.part u = a := Fin.ext (by omega)
            have hv_eq : P.part v = b := Fin.ext (by omega)
            exact hsub (Or.inl hu_eq) (Or.inr hv_eq) hne
          · have hu_eq : P.part u = b := Fin.ext (by omega)
            have hv_eq : P.part v = a := Fin.ext (by omega)
            exact hsub (Or.inr hu_eq) (Or.inl hv_eq) hne
          · exact P.adj_of_eq hne (Fin.ext (by omega))
        dist_le_one := fun u v hadj ↦ by
          have hdist := P.dist_le_one hadj
          dsimp only [collapse]
          split_ifs with h1 h2 h2 <;> dsimp only <;> omega }
    exact (hmin m' hm').false P'
  · obtain ⟨u, hu⟩ := min_partition_surjective P hmin a
    obtain ⟨v, hv⟩ := min_partition_surjective P hmin b
    have huv : u ≠ v := fun h ↦ hab (hu.symm.trans (h ▸ hv))
    have hadj := hsub (Or.inl hu) (Or.inr hv) huv
    have h1 := P.dist_le_one hadj
    have h2 := P.dist_le_one hadj.symm
    have hne : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hab (Fin.ext h)
    rw [hu, hv] at h1 h2
    omega

/-- In a connected graph, any ordered clique partition with nonempty fibers has an edge between
every pair of consecutive blocks. -/
private lemma exists_edge_between_consecutive (hconn : G.Connected) {m : ℕ}
    (P : OrderedCliquePartition G m)
    (hsurj : ∀ a : Fin m, ∃ v : V, P.part v = a) (k : Fin m) (hk : (k : ℕ) + 1 < m) :
    ∃ u v : V, P.part u = k ∧ P.part v = ⟨(k : ℕ) + 1, hk⟩ ∧ G.Adj u v := by
  obtain ⟨u₀, hu₀⟩ := hsurj k
  obtain ⟨v₀, hv₀⟩ := hsurj ⟨(k : ℕ) + 1, hk⟩
  obtain ⟨w⟩ := hconn u₀ v₀
  have hstep : ∀ {x y : V} (p : G.Walk x y), (P.part x : ℕ) ≤ (k : ℕ) →
      (k : ℕ) + 1 ≤ (P.part y : ℕ) →
      ∃ u v : V, P.part u = k ∧ P.part v = ⟨(k : ℕ) + 1, hk⟩ ∧ G.Adj u v := by
    intro x y p hx hy
    induction p with
    | nil => omega
    | @cons x z y hadj rest ih =>
      by_cases hz : (P.part z : ℕ) ≤ (k : ℕ)
      · exact ih hz hy
      · have h1 := P.dist_le_one hadj.symm
        have hx_eq : P.part x = k := Fin.ext (by omega)
        have hz_eq : P.part z = ⟨(k : ℕ) + 1, hk⟩ := Fin.ext (by dsimp only; omega)
        exact ⟨x, z, hx_eq, hz_eq, hadj⟩
  exact hstep w (by rw [hu₀]) (by rw [hv₀])

variable [Finite V] {t : ℕ} {Q : Fin t → Set V}

/-- A witness pair `(P, p)` consisting of an ordered clique partition `P` of size `m` together with
maximal-clique witnesses `p : Fin m → Fin t` covering each fiber of `P`. -/
@[ext]
structure WitnessedPartition (G : SimpleGraph V) (t : ℕ) (Q : Fin t → Set V) (m : ℕ) where
  /-- The underlying ordered clique partition. -/
  P : OrderedCliquePartition G m
  /-- The maximal-clique index covering each fiber. -/
  p : Fin m → Fin t
  /-- Every vertex in fiber `a` belongs to maximal clique `Q (p a)`. -/
  fiber_sub : ∀ (a : Fin m) (v : V), P.part v = a → v ∈ Q (p a)

private def witnessSpan {m : ℕ} (p : Fin m → Fin t) : ℕ :=
  ∑ i : Fin (m - 1),
    let a : Fin m := ⟨i.val, by omega⟩
    let b : Fin m := ⟨i.val + 1, by omega⟩
    Int.natAbs ((p a : ℤ) - (p b : ℤ))

private lemma exists_witnessedPartition (hQ : IsCliqueOrdering G t Q) {m : ℕ}
    (P : OrderedCliquePartition G m) : Nonempty (WitnessedPartition G t Q m) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hex : ∀ a : Fin m, ∃ i : Fin t, ∀ v : V, P.part v = a → v ∈ Q i := by
    intro a
    let S : Finset V := Finset.univ.filter (fun v ↦ P.part v = a)
    have hcl : G.IsClique (S : Set V) := by
      intro u hu v hv hne
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact P.adj_of_eq hne (hu.trans hv.symm)
    obtain ⟨C, hC, hsub⟩ := G.exists_mem_maximalCliquesFinset_of_isClique hcl
    obtain ⟨i, hi⟩ := hQ.surj_maximal (C : Set V)
      (SimpleGraph.mem_maximalCliquesFinset_iff.mp hC)
    refine ⟨i, fun v hv ↦ ?_⟩
    rw [hi]
    exact hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
  exact ⟨⟨P, fun a ↦ Classical.choose (hex a), fun a ↦ Classical.choose_spec (hex a)⟩⟩

/-- **Between-Lemma**: For a minimum-size witnessed partition of a connected graph, any `p c`
strictly between `p a` and `p (a + 1)` must satisfy `c = a - 1` or `c = a + 2`. -/
private lemma between_lemma (hconn : G.Connected) (hQ : IsCliqueOrdering G t Q) {m : ℕ}
    (hmin : ∀ m' < m, IsEmpty (OrderedCliquePartition G m'))
    (W : WitnessedPartition G t Q m) {a c : Fin m} (ha : (a : ℕ) + 1 < m)
    (hbet : (W.p a < W.p c ∧ W.p c < W.p ⟨(a : ℕ) + 1, ha⟩) ∨
      (W.p ⟨(a : ℕ) + 1, ha⟩ < W.p c ∧ W.p c < W.p a)) :
    (c : ℕ) + 1 = (a : ℕ) ∨ (c : ℕ) = (a : ℕ) + 2 := by
  have hsurj := min_partition_surjective W.P hmin
  obtain ⟨u, v, hu, hv, hadj⟩ := exists_edge_between_consecutive hconn W.P hsurj a ha
  obtain ⟨w, hw⟩ := hsurj c
  by_contra hnot
  push Not at hnot
  have hca_ne : c ≠ a := fun h ↦ by
    subst h; rcases hbet with ⟨h1, _⟩ | ⟨_, h2⟩ <;> exact lt_irrefl _ (by assumption)
  have hca1_ne : c ≠ ⟨(a : ℕ) + 1, ha⟩ := fun h ↦ by
    subst h; rcases hbet with ⟨_, h2⟩ | ⟨h1, _⟩ <;> exact lt_irrefl _ (by assumption)
  have hu_notin : u ∉ Q (W.p c) := by
    intro huQc
    have hwu_ne : w ≠ u := fun h ↦ hca_ne (hw.symm.trans (h ▸ hu))
    have hadj_wu : G.Adj w u := hQ.isClique (W.p c) (W.fiber_sub c w hw) huQc hwu_ne
    have h1 := W.P.dist_le_one hadj_wu
    have h2 := W.P.dist_le_one hadj_wu.symm
    rw [hw, hu] at h1 h2
    have hne : (c : ℕ) ≠ (a : ℕ) := fun h ↦ hca_ne (Fin.ext h)
    have hne1 : (c : ℕ) ≠ (a : ℕ) + 1 := fun h ↦ hca1_ne (Fin.ext h)
    omega
  have hv_notin : v ∉ Q (W.p c) := by
    intro hvQc
    have hwv_ne : w ≠ v := fun h ↦ hca1_ne (hw.symm.trans (h ▸ hv))
    have hadj_wv : G.Adj w v := hQ.isClique (W.p c) (W.fiber_sub c w hw) hvQc hwv_ne
    have h1 := W.P.dist_le_one hadj_wv
    have h2 := W.P.dist_le_one hadj_wv.symm
    rw [hw, hv] at h1 h2
    dsimp only at h1 h2
    have hne : (c : ℕ) ≠ (a : ℕ) := fun h ↦ hca_ne (Fin.ext h)
    have hne1 : (c : ℕ) ≠ (a : ℕ) + 1 := fun h ↦ hca1_ne (Fin.ext h)
    omega
  obtain ⟨r, hur, hvr⟩ := hQ.exists_mem_of_adj hadj
  have hu_pa : u ∈ Q (W.p a) := W.fiber_sub a u hu
  have hv_pa1 : v ∈ Q (W.p ⟨(a : ℕ) + 1, ha⟩) := W.fiber_sub ⟨(a : ℕ) + 1, ha⟩ v hv
  rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases le_total r (W.p c) with hle | hge
    · exact hv_notin (hQ.consecutive v hle h2.le hvr hv_pa1)
    · exact hu_notin (hQ.consecutive u h1.le hge hu_pa hur)
  · rcases le_total r (W.p c) with hle | hge
    · exact hu_notin (hQ.consecutive u hle h2.le hur hu_pa)
    · exact hv_notin (hQ.consecutive v h1.le hge hv_pa1 hvr)

/-- If `a` has a neighbor in `b` while `p c` sits strictly between `p a` and `p b` with
`|c - a| ≥ 2`, then every vertex of `C_b` adjacent to `C_a` lies in `Q (p c)`. -/
private lemma nbr_in_between_clique (hQ : IsCliqueOrdering G t Q) {m : ℕ}
    (hmin : ∀ m' < m, IsEmpty (OrderedCliquePartition G m'))
    (W : WitnessedPartition G t Q m) {a b c : Fin m}
    (hfar : 2 ≤ Int.natAbs ((c : ℤ) - (a : ℤ)))
    (hbet : (W.p a < W.p c ∧ W.p c < W.p b) ∨ (W.p b < W.p c ∧ W.p c < W.p a))
    {u v : V} (hu : W.P.part u = a) (hv : W.P.part v = b) (hadj : G.Adj u v) :
    v ∈ Q (W.p c) := by
  have hsurj := min_partition_surjective W.P hmin
  obtain ⟨w, hw⟩ := hsurj c
  have hu_notin : u ∉ Q (W.p c) := by
    intro huQc
    have hwu_ne : w ≠ u := fun h ↦ by
      have : (c : ℕ) = (a : ℕ) := congrArg Fin.val (hw.symm.trans (h ▸ hu))
      omega
    have hadj_wu : G.Adj w u := hQ.isClique (W.p c) (W.fiber_sub c w hw) huQc hwu_ne
    have h1 := W.P.dist_le_one hadj_wu
    have h2 := W.P.dist_le_one hadj_wu.symm
    rw [hw, hu] at h1 h2
    omega
  obtain ⟨r, hur, hvr⟩ := hQ.exists_mem_of_adj hadj
  have hu_pa : u ∈ Q (W.p a) := W.fiber_sub a u hu
  have hv_pb : v ∈ Q (W.p b) := W.fiber_sub b v hv
  rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases le_total r (W.p c) with hle | hge
    · exact hQ.consecutive v hle h2.le hvr hv_pb
    · exact absurd (hQ.consecutive u h1.le hge hu_pa hur) hu_notin
  · rcases le_total r (W.p c) with hle | hge
    · exact absurd (hQ.consecutive u hle h2.le hur hu_pa) hu_notin
    · exact hQ.consecutive v h1.le hge hv_pb hvr

/-- Performing the un-crossing swap on an adjacent pair `(j, j + 1)` when `p` satisfies the
four-point crossing condition strictly reduces `witnessSpan`. -/
private lemma uncross_swap (hQ : IsCliqueOrdering G t Q) {m : ℕ}
    (hmin : ∀ m' < m, IsEmpty (OrderedCliquePartition G m'))
    (W : WitnessedPartition G t Q m) (j : Fin m) (hj : (j : ℕ) + 1 < m)
    (hleft : ∀ hjm : 0 < (j : ℕ),
      let jm : Fin m := ⟨(j : ℕ) - 1, by omega⟩
      (W.p jm < W.p ⟨(j : ℕ) + 1, hj⟩ ∧ W.p ⟨(j : ℕ) + 1, hj⟩ < W.p j) ∨
      (W.p j < W.p ⟨(j : ℕ) + 1, hj⟩ ∧ W.p ⟨(j : ℕ) + 1, hj⟩ < W.p jm))
    (hright : ∀ hj2 : (j : ℕ) + 2 < m,
      let j2 : Fin m := ⟨(j : ℕ) + 2, hj2⟩
      (W.p ⟨(j : ℕ) + 1, hj⟩ < W.p j ∧ W.p j < W.p j2) ∨
      (W.p j2 < W.p j ∧ W.p j < W.p ⟨(j : ℕ) + 1, hj⟩))
    (hstrict : 0 < (j : ℕ) ∨ (j : ℕ) + 2 < m) :
    ∃ W' : WitnessedPartition G t Q m, witnessSpan W'.p < witnessSpan W.p := by
  classical
  let j1 : Fin m := ⟨(j : ℕ) + 1, hj⟩
  have hne_j : j1 ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp only [j1] at this; omega
  let hasLeftNbr (v : V) : Prop :=
    ∃ hjm : 0 < (j : ℕ), ∃ u : V, W.P.part u = ⟨(j : ℕ) - 1, by omega⟩ ∧ G.Adj u v
  let hasRightNbr (v : V) : Prop :=
    ∃ hj2 : (j : ℕ) + 2 < m, ∃ z : V, W.P.part z = ⟨(j : ℕ) + 2, hj2⟩ ∧ G.Adj v z
  let newPart (v : V) : Fin m :=
    if W.P.part v = j then
      if hasLeftNbr v then j else j1
    else if W.P.part v = j1 then
      if hasRightNbr v then j1 else j
    else W.P.part v
  have hnewPart_j_L : ∀ v, W.P.part v = j → hasLeftNbr v → newPart v = j := fun v h1 h2 ↦ by
    simp only [newPart, h1, h2, ↓reduceIte]
  have hnewPart_j_nL : ∀ v, W.P.part v = j → ¬ hasLeftNbr v → newPart v = j1 := fun v h1 h2 ↦ by
    simp only [newPart, h1, h2, ↓reduceIte]
  have hnewPart_j1_R : ∀ v, W.P.part v = j1 → hasRightNbr v → newPart v = j1 := fun v h1 h2 ↦ by
    simp only [newPart, h1, h2, hne_j, ↓reduceIte]
  have hnewPart_j1_nR : ∀ v, W.P.part v = j1 → ¬ hasRightNbr v → newPart v = j := fun v h1 h2 ↦ by
    simp only [newPart, h1, h2, hne_j, ↓reduceIte]
  have hnewPart_other : ∀ v, W.P.part v ≠ j → W.P.part v ≠ j1 → newPart v = W.P.part v :=
    fun v h1 h2 ↦ by simp only [newPart, h1, h2, ↓reduceIte]
  have hnewPart_in_pair : ∀ v, W.P.part v = j ∨ W.P.part v = j1 →
      newPart v = j ∨ newPart v = j1 := by
    intro v hv
    rcases hv with h | h
    · by_cases hL : hasLeftNbr v
      · exact Or.inl (hnewPart_j_L v h hL)
      · exact Or.inr (hnewPart_j_nL v h hL)
    · by_cases hR : hasRightNbr v
      · exact Or.inr (hnewPart_j1_R v h hR)
      · exact Or.inl (hnewPart_j1_nR v h hR)
  let newP : Fin m → Fin t := fun a ↦
    if a = j then W.p j1 else if a = j1 then W.p j else W.p a
  have hmem_new : ∀ v : V, v ∈ Q (newP (newPart v)) := by
    intro v
    by_cases hvj : W.P.part v = j
    · by_cases hL : hasLeftNbr v
      · rw [hnewPart_j_L v hvj hL]
        simp only [newP, ↓reduceIte]
        obtain ⟨hjm, u, hu, hadj⟩ := hL
        exact nbr_in_between_clique hQ hmin W (a := ⟨(j : ℕ) - 1, by omega⟩) (b := j) (c := j1)
          (by change 2 ≤ Int.natAbs (((j : ℕ) + 1 : ℤ) - (((j : ℕ) - 1 : ℕ) : ℤ)); omega)
          (hleft hjm) hu hvj hadj
      · rw [hnewPart_j_nL v hvj hL]
        simp only [newP, hne_j, ↓reduceIte]
        exact W.fiber_sub j v hvj
    · by_cases hvj1 : W.P.part v = j1
      · by_cases hR : hasRightNbr v
        · rw [hnewPart_j1_R v hvj1 hR]
          simp only [newP, hne_j, ↓reduceIte]
          obtain ⟨hj2, z, hz, hadj⟩ := hR
          exact nbr_in_between_clique hQ hmin W (a := ⟨(j : ℕ) + 2, hj2⟩) (b := j1) (c := j)
            (by change 2 ≤ Int.natAbs (((j : ℕ) : ℤ) - (((j : ℕ) + 2 : ℕ) : ℤ)); omega)
            (by rcases hright hj2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inr ⟨h1, h2⟩
                · exact Or.inl ⟨h1, h2⟩)
            hz hvj1 hadj.symm
        · rw [hnewPart_j1_nR v hvj1 hR]
          simp only [newP, ↓reduceIte]
          exact W.fiber_sub j1 v hvj1
      · rw [hnewPart_other v hvj hvj1]
        simp only [newP, hvj, hvj1, ↓reduceIte]
        exact W.fiber_sub (W.P.part v) v rfl
  let P' : OrderedCliquePartition G m :=
    { part := newPart
      adj_of_eq := fun u v hne hEq ↦ by
        have hu := hmem_new u
        have hv := hmem_new v
        rw [hEq] at hu
        exact hQ.isClique (newP (newPart v)) hu hv hne
      dist_le_one := fun u v hadj ↦ by
        have hdist := W.P.dist_le_one hadj
        have hdist' := W.P.dist_le_one hadj.symm
        by_cases huj : W.P.part u = j
        · by_cases hv_pair : W.P.part v = j ∨ W.P.part v = j1
          · have hj1v : (j1 : ℕ) = (j : ℕ) + 1 := rfl
            rcases hnewPart_in_pair u (Or.inl huj) with hnu | hnu <;>
              rcases hnewPart_in_pair v hv_pair with hnv | hnv <;>
              (have := congrArg Fin.val hnu; have := congrArg Fin.val hnv; omega)
          · push Not at hv_pair
            rw [hnewPart_other v hv_pair.1 hv_pair.2]
            by_cases hL : hasLeftNbr u
            · rw [hnewPart_j_L u huj hL, ← huj]; exact hdist
            · rw [hnewPart_j_nL u huj hL]
              have hgt : (W.P.part v : ℕ) ≠ (j : ℕ) - 1 ∨ ¬ 0 < (j : ℕ) := by
                by_contra hcon
                push Not at hcon
                exact hL ⟨hcon.2, v, Fin.ext hcon.1, hadj.symm⟩
              have hv_ne_j : (W.P.part v : ℕ) ≠ (j : ℕ) := fun h ↦ hv_pair.1 (Fin.ext h)
              have hv_ne_j1 : (W.P.part v : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hv_pair.2 (Fin.ext h)
              rw [huj] at hdist hdist'
              dsimp only [j1]
              omega
        · by_cases huj1 : W.P.part u = j1
          · by_cases hv_pair : W.P.part v = j ∨ W.P.part v = j1
            · have hj1v : (j1 : ℕ) = (j : ℕ) + 1 := rfl
              rcases hnewPart_in_pair u (Or.inr huj1) with hnu | hnu <;>
                rcases hnewPart_in_pair v hv_pair with hnv | hnv <;>
                (have := congrArg Fin.val hnu; have := congrArg Fin.val hnv; omega)
            · push Not at hv_pair
              rw [hnewPart_other v hv_pair.1 hv_pair.2]
              by_cases hR : hasRightNbr u
              · rw [hnewPart_j1_R u huj1 hR, ← huj1]; exact hdist
              · rw [hnewPart_j1_nR u huj1 hR]
                rw [huj1] at hdist hdist'
                dsimp only [j1] at hdist hdist'
                have hv_ne_j : (W.P.part v : ℕ) ≠ (j : ℕ) := fun h ↦ hv_pair.1 (Fin.ext h)
                have hv_ne_j1 : (W.P.part v : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hv_pair.2 (Fin.ext h)
                omega
          · rw [hnewPart_other u huj huj1]
            by_cases hvj : W.P.part v = j
            · by_cases hLv : hasLeftNbr v
              · rw [hnewPart_j_L v hvj hLv, ← hvj]; exact hdist
              · rw [hnewPart_j_nL v hvj hLv]
                rw [hvj] at hdist
                dsimp only [j1]; omega
            · by_cases hvj1 : W.P.part v = j1
              · by_cases hRv : hasRightNbr v
                · rw [hnewPart_j1_R v hvj1 hRv, ← hvj1]; exact hdist
                · rw [hnewPart_j1_nR v hvj1 hRv]
                  have hnot_j2 : ∀ hj2 : (j : ℕ) + 2 < m,
                      (W.P.part u : ℕ) ≠ (j : ℕ) + 2 := fun hj2 h ↦
                    hRv ⟨hj2, u, Fin.ext h, hadj.symm⟩
                  rw [hvj1] at hdist hdist'
                  dsimp only [j1] at hdist hdist'
                  have hu_ne_j : (W.P.part u : ℕ) ≠ (j : ℕ) := fun h ↦ huj (Fin.ext h)
                  have hu_ne_j1 : (W.P.part u : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ huj1 (Fin.ext h)
                  have hlt_u : (W.P.part u : ℕ) < m := (W.P.part u).isLt
                  by_cases hj2 : (j : ℕ) + 2 < m
                  · have := hnot_j2 hj2; omega
                  · omega
              · rw [hnewPart_other v hvj hvj1]; exact hdist }
  let W' : WitnessedPartition G t Q m := ⟨P', newP, fun a v hv ↦ hv ▸ hmem_new v⟩
  refine ⟨W', ?_⟩
  have hterm_le : ∀ i : Fin (m - 1),
      Int.natAbs ((newP ⟨i.val, by omega⟩ : ℤ) - (newP ⟨i.val + 1, by omega⟩ : ℤ)) ≤
      Int.natAbs ((W.p ⟨i.val, by omega⟩ : ℤ) - (W.p ⟨i.val + 1, by omega⟩ : ℤ)) := by
    intro i
    by_cases h1 : i.val + 1 = (j : ℕ)
    · have hjm : 0 < (j : ℕ) := by omega
      have ha : (⟨i.val, by omega⟩ : Fin m) = ⟨(j : ℕ) - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hb : (⟨i.val + 1, by omega⟩ : Fin m) = j := Fin.ext h1
      have ha_ne1 : (⟨i.val, by omega⟩ : Fin m) ≠ j := fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega
      have ha_ne2 : (⟨i.val, by omega⟩ : Fin m) ≠ j1 := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [j1] at this; omega
      rw [hb]
      simp only [newP, ha_ne1, ha_ne2, ↓reduceIte]
      rw [ha]
      rcases hleft hjm with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
        (rw [Fin.lt_def] at hA hB; dsimp only [j1] at *; omega)
    · by_cases h2 : i.val = (j : ℕ)
      · have ha : (⟨i.val, by omega⟩ : Fin m) = j := Fin.ext h2
        have hb : (⟨i.val + 1, by omega⟩ : Fin m) = j1 := Fin.ext (by dsimp only [j1]; omega)
        rw [ha, hb]
        simp only [newP, ↓reduceIte, hne_j]
        omega
      · by_cases h3 : i.val = (j : ℕ) + 1
        · have hj2 : (j : ℕ) + 2 < m := by omega
          have ha : (⟨i.val, by omega⟩ : Fin m) = j1 := Fin.ext (by dsimp only [j1]; omega)
          have hb : (⟨i.val + 1, by omega⟩ : Fin m) = ⟨(j : ℕ) + 2, hj2⟩ :=
            Fin.ext (by dsimp only; omega)
          have hb_ne1 : (⟨(j : ℕ) + 2, hj2⟩ : Fin m) ≠ j := fun h ↦ by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hb_ne2 : (⟨(j : ℕ) + 2, hj2⟩ : Fin m) ≠ j1 := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [j1] at this; omega
          rw [ha, hb]
          simp only [newP, hne_j, hb_ne1, hb_ne2, ↓reduceIte]
          rcases hright hj2 with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
            (rw [Fin.lt_def] at hA hB; dsimp only [j1] at *; omega)
        · have ha1 : (⟨i.val, by omega⟩ : Fin m) ≠ j := fun h ↦ h2 (congrArg Fin.val h)
          have ha2 : (⟨i.val, by omega⟩ : Fin m) ≠ j1 := fun h ↦ h3 (congrArg Fin.val h)
          have hb1 : (⟨i.val + 1, by omega⟩ : Fin m) ≠ j := fun h ↦ h1 (congrArg Fin.val h)
          have hb2 : (⟨i.val + 1, by omega⟩ : Fin m) ≠ j1 := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [j1] at this; exact h2 (by omega)
          simp only [newP, ha1, ha2, hb1, hb2, ↓reduceIte]
          exact le_rfl
  refine Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ?_
  rcases hstrict with hjm | hj2
  · let i0 : Fin (m - 1) := ⟨(j : ℕ) - 1, by omega⟩
    refine ⟨i0, Finset.mem_univ i0, ?_⟩
    have ha : (⟨i0.val, by have := i0.isLt; omega⟩ : Fin m) = ⟨(j : ℕ) - 1, by omega⟩ :=
      Fin.ext rfl
    have hb : (⟨i0.val + 1, by have := i0.isLt; omega⟩ : Fin m) = j :=
      Fin.ext (by dsimp only [i0]; omega)
    have ha_ne1 : (⟨i0.val, by have := i0.isLt; omega⟩ : Fin m) ≠ j := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [i0] at this; omega
    have ha_ne2 : (⟨i0.val, by have := i0.isLt; omega⟩ : Fin m) ≠ j1 := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [i0, j1] at this; omega
    rw [hb]
    simp only [W', newP, ha_ne1, ha_ne2, ↓reduceIte]
    rw [ha]
    rcases hleft hjm with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
      (rw [Fin.lt_def] at hA hB; dsimp only [j1] at *; omega)
  · let i0 : Fin (m - 1) := ⟨(j : ℕ) + 1, by omega⟩
    refine ⟨i0, Finset.mem_univ i0, ?_⟩
    have ha : (⟨i0.val, by have := i0.isLt; omega⟩ : Fin m) = j1 :=
      Fin.ext (by dsimp only [i0, j1])
    have hb : (⟨i0.val + 1, by have := i0.isLt; omega⟩ : Fin m) = ⟨(j : ℕ) + 2, hj2⟩ :=
      Fin.ext (by dsimp only [i0])
    have hb_ne1 : (⟨(j : ℕ) + 2, hj2⟩ : Fin m) ≠ j := fun h ↦ by
      have := congrArg Fin.val h; dsimp only at this; omega
    have hb_ne2 : (⟨(j : ℕ) + 2, hj2⟩ : Fin m) ≠ j1 := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [j1] at this; omega
    rw [ha, hb]
    simp only [W', newP, hne_j, hb_ne1, hb_ne2, ↓reduceIte]
    rcases hright hj2 with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
      (rw [Fin.lt_def] at hA hB; dsimp only [j1] at *; omega)

/-- Every connected finite `EHIG` admits a minimum-size witnessed partition whose clique witnesses
`p : Fin m → Fin t` are strictly increasing (`StrictMono p`). -/
theorem exists_strictMono_min_witnessedPartition (hconn : G.Connected)
    (hQ : IsCliqueOrdering G t Q) (hEH : HasOrderedCliquePartition G) :
    ∃ (m : ℕ) (W : WitnessedPartition G t Q m),
      (∀ m' < m, IsEmpty (OrderedCliquePartition G m')) ∧ StrictMono W.p := by
  classical
  have hex_m : ∃ m : ℕ, Nonempty (OrderedCliquePartition G m) :=
    hasOrderedCliquePartition_iff.mp hEH
  let m : ℕ := Nat.find hex_m
  have hm_spec : Nonempty (OrderedCliquePartition G m) := Nat.find_spec hex_m
  have hmin : ∀ m' < m, IsEmpty (OrderedCliquePartition G m') := fun m' hm' ↦
    not_nonempty_iff.mp (Nat.find_min hex_m hm')
  obtain ⟨P₀⟩ := hm_spec
  obtain ⟨W₀⟩ := exists_witnessedPartition hQ P₀
  have hex_s : ∃ s : ℕ, ∃ W : WitnessedPartition G t Q m, witnessSpan W.p = s :=
    ⟨witnessSpan W₀.p, W₀, rfl⟩
  let s : ℕ := Nat.find hex_s
  obtain ⟨W, hWs⟩ := Nat.find_spec hex_s
  have hs_min : ∀ W' : WitnessedPartition G t Q m, s ≤ witnessSpan W'.p := fun W' ↦ by
    by_contra hlt
    push Not at hlt
    exact Nat.find_min hex_s hlt ⟨W', rfl⟩
  have hp_inj : Function.Injective W.p := by
    intro a b hab
    by_contra hne
    apply min_partition_not_clique_union W.P hmin hne
    intro u hu v hv huv
    have huQ : u ∈ Q (W.p a) := by
      rcases hu with hua | hub
      · exact W.fiber_sub a u hua
      · rw [hab]; exact W.fiber_sub b u hub
    have hvQ : v ∈ Q (W.p a) := by
      rcases hv with hva | hvb
      · exact W.fiber_sub a v hva
      · rw [hab]; exact W.fiber_sub b v hvb
    exact hQ.isClique (W.p a) huQ hvQ huv
  have hno_turn : ∀ (k : Fin m) (hk0 : 0 < (k : ℕ)) (hk1 : (k : ℕ) + 1 < m),
      let km : Fin m := ⟨(k : ℕ) - 1, by omega⟩
      let kp : Fin m := ⟨(k : ℕ) + 1, hk1⟩
      (W.p km < W.p k ∧ W.p k < W.p kp) ∨ (W.p kp < W.p k ∧ W.p k < W.p km) := by
    intro k hk0 hk1 km kp
    have hne_l : W.p km ≠ W.p k := fun h ↦ by
      have := congrArg Fin.val (hp_inj h); dsimp only [km] at this; omega
    have hne_r : W.p kp ≠ W.p k := fun h ↦ by
      have := congrArg Fin.val (hp_inj h); dsimp only [kp] at this; omega
    have hne_lr : W.p km ≠ W.p kp := fun h ↦ by
      have := congrArg Fin.val (hp_inj h); dsimp only [km, kp] at this; omega
    have hkm1 : (km : ℕ) + 1 < m := by dsimp only [km]; omega
    have hkm_eq : (⟨(km : ℕ) + 1, hkm1⟩ : Fin m) = k := Fin.ext (by dsimp only [km]; omega)
    rcases lt_or_gt_of_ne hne_l with hL | hL <;> rcases lt_or_gt_of_ne hne_r with hR | hR
    · -- Local peak: W.p km < W.p k and W.p kp < W.p k
      exfalso
      rcases lt_or_gt_of_ne hne_lr with hLR | hRL
      · -- Case P1: W.p km < W.p kp < W.p k -> uncross (k, kp)
        have hright : ∀ hk2 : (k : ℕ) + 2 < m,
            let k2 : Fin m := ⟨(k : ℕ) + 2, hk2⟩
            (W.p kp < W.p k ∧ W.p k < W.p k2) ∨ (W.p k2 < W.p k ∧ W.p k < W.p kp) := by
          intro hk2 k2
          left; refine ⟨hR, ?_⟩
          by_contra hle
          push Not at hle
          have hne_k2 : W.p k2 ≠ W.p k := fun h ↦ by
            have := congrArg Fin.val (hp_inj h); dsimp only [k2] at this; omega
          have hlt_k : W.p k2 < W.p k := lt_of_le_of_ne hle hne_k2
          have hne_k2_km : W.p k2 ≠ W.p km := fun h ↦ by
            have := congrArg Fin.val (hp_inj h); dsimp only [k2, km] at this; omega
          rcases lt_or_gt_of_ne hne_k2_km with h1 | h2
          · have hbet := between_lemma hconn hQ hmin W (a := kp) (c := km)
              (by dsimp only [kp]; omega) (Or.inr ⟨h1, hLR⟩)
            dsimp only [km, kp] at hbet; omega
          · have hbet := between_lemma hconn hQ hmin W (a := km) (c := k2) hkm1
              (Or.inl ⟨h2, hkm_eq.symm ▸ hlt_k⟩)
            dsimp only [km, k2] at hbet; omega
        obtain ⟨W', hlt⟩ := uncross_swap hQ hmin W k hk1 (fun _ ↦ Or.inl ⟨hLR, hR⟩)
          hright (Or.inl hk0)
        have := hs_min W'; omega
      · -- Case P2: W.p kp < W.p km < W.p k -> uncross (km, k)
        have hleft : ∀ hkm0 : 0 < (km : ℕ),
            let km2 : Fin m := ⟨(km : ℕ) - 1, by omega⟩
            (W.p km2 < W.p k ∧ W.p k < W.p km) ∨ (W.p km < W.p k ∧ W.p k < W.p km2) := by
          intro hkm0 km2
          have hk_ge2 : 2 ≤ (k : ℕ) := by dsimp only [km] at hkm0; omega
          right; refine ⟨hL, ?_⟩
          by_contra hle
          push Not at hle
          have hne_km2 : W.p km2 ≠ W.p k := fun h ↦ by
            have := congrArg Fin.val (hp_inj h); dsimp only [km2, km] at this; omega
          have hlt_k : W.p km2 < W.p k := lt_of_le_of_ne hle hne_km2
          have hne_km2_kp : W.p km2 ≠ W.p kp := fun h ↦ by
            have := congrArg Fin.val (hp_inj h); dsimp only [km2, km, kp] at this; omega
          rcases lt_or_gt_of_ne hne_km2_kp with h1 | h2
          · have hkm2_1 : (km2 : ℕ) + 1 < m := by dsimp only [km2, km]; omega
            have hkm2_eq : (⟨(km2 : ℕ) + 1, hkm2_1⟩ : Fin m) = km :=
              Fin.ext (by dsimp only [km2, km]; omega)
            have hbet := between_lemma hconn hQ hmin W (a := km2) (c := kp) hkm2_1
              (Or.inl ⟨h1, hkm2_eq.symm ▸ hRL⟩)
            dsimp only [km2, km, kp] at hbet; omega
          · have hbet := between_lemma hconn hQ hmin W (a := k) (c := km2) hk1
              (Or.inr ⟨h2, hlt_k⟩)
            dsimp only [km2, km] at hbet; omega
        have hleft' : ∀ hkm0 : 0 < (km : ℕ),
            let km2 : Fin m := ⟨(km : ℕ) - 1, by omega⟩
            (W.p km2 < W.p ⟨(km : ℕ) + 1, hkm1⟩ ∧ W.p ⟨(km : ℕ) + 1, hkm1⟩ < W.p km) ∨
            (W.p km < W.p ⟨(km : ℕ) + 1, hkm1⟩ ∧ W.p ⟨(km : ℕ) + 1, hkm1⟩ < W.p km2) := by
          intro hkm0
          rw [hkm_eq]; exact hleft hkm0
        have hright' : ∀ hk2 : (km : ℕ) + 2 < m,
            let k2 : Fin m := ⟨(km : ℕ) + 2, hk2⟩
            (W.p ⟨(km : ℕ) + 1, hkm1⟩ < W.p km ∧ W.p km < W.p k2) ∨
            (W.p k2 < W.p km ∧ W.p km < W.p ⟨(km : ℕ) + 1, hkm1⟩) := by
          intro hk2
          have hk2_eq : (⟨(km : ℕ) + 2, hk2⟩ : Fin m) = kp :=
            Fin.ext (by dsimp only [km, kp]; omega)
          rw [hkm_eq, hk2_eq]; exact Or.inr ⟨hRL, hL⟩
        obtain ⟨W', hlt⟩ := uncross_swap hQ hmin W km hkm1 hleft' hright'
          (Or.inr (by dsimp only [km]; omega))
        have := hs_min W'; omega
    · exact Or.inl ⟨hL, hR⟩
    · exact Or.inr ⟨hR, hL⟩
    · -- Local valley: W.p k < W.p km and W.p k < W.p kp
      exfalso
      rcases lt_or_gt_of_ne hne_lr with hLR | hRL
      · -- Case V2: W.p k < W.p km < W.p kp -> uncross (km, k)
        have hleft : ∀ hkm0 : 0 < (km : ℕ),
            let km2 : Fin m := ⟨(km : ℕ) - 1, by omega⟩
            (W.p km2 < W.p k ∧ W.p k < W.p km) ∨ (W.p km < W.p k ∧ W.p k < W.p km2) := by
          intro hkm0 km2
          have hk_ge2 : 2 ≤ (k : ℕ) := by dsimp only [km] at hkm0; omega
          left; refine ⟨?_, hL⟩
          by_contra hge
          push Not at hge
          have hne_km2 : W.p km2 ≠ W.p k := fun h ↦ by
            have := congrArg Fin.val (hp_inj h); dsimp only [km2, km] at this; omega
          have hgt_k : W.p k < W.p km2 := lt_of_le_of_ne hge hne_km2.symm
          have hne_km2_kp : W.p km2 ≠ W.p kp := fun h ↦ by
            have := congrArg Fin.val (hp_inj h); dsimp only [km2, km, kp] at this; omega
          rcases lt_or_gt_of_ne hne_km2_kp with h1 | h2
          · have hbet := between_lemma hconn hQ hmin W (a := k) (c := km2) hk1
              (Or.inl ⟨hgt_k, h1⟩)
            dsimp only [km2, km] at hbet; omega
          · have hkm2_1 : (km2 : ℕ) + 1 < m := by dsimp only [km2, km]; omega
            have hkm2_eq : (⟨(km2 : ℕ) + 1, hkm2_1⟩ : Fin m) = km :=
              Fin.ext (by dsimp only [km2, km]; omega)
            have hbet := between_lemma hconn hQ hmin W (a := km2) (c := kp) hkm2_1
              (Or.inr ⟨hkm2_eq.symm ▸ hLR, h2⟩)
            dsimp only [km2, km, kp] at hbet; omega
        have hleft' : ∀ hkm0 : 0 < (km : ℕ),
            let km2 : Fin m := ⟨(km : ℕ) - 1, by omega⟩
            (W.p km2 < W.p ⟨(km : ℕ) + 1, hkm1⟩ ∧ W.p ⟨(km : ℕ) + 1, hkm1⟩ < W.p km) ∨
            (W.p km < W.p ⟨(km : ℕ) + 1, hkm1⟩ ∧ W.p ⟨(km : ℕ) + 1, hkm1⟩ < W.p km2) := by
          intro hkm0
          rw [hkm_eq]; exact hleft hkm0
        have hright' : ∀ hk2 : (km : ℕ) + 2 < m,
            let k2 : Fin m := ⟨(km : ℕ) + 2, hk2⟩
            (W.p ⟨(km : ℕ) + 1, hkm1⟩ < W.p km ∧ W.p km < W.p k2) ∨
            (W.p k2 < W.p km ∧ W.p km < W.p ⟨(km : ℕ) + 1, hkm1⟩) := by
          intro hk2
          have hk2_eq : (⟨(km : ℕ) + 2, hk2⟩ : Fin m) = kp :=
            Fin.ext (by dsimp only [km, kp]; omega)
          rw [hkm_eq, hk2_eq]; exact Or.inl ⟨hL, hLR⟩
        obtain ⟨W', hlt⟩ := uncross_swap hQ hmin W km hkm1 hleft' hright'
          (Or.inr (by dsimp only [km]; omega))
        have := hs_min W'; omega
      · -- Case V1: W.p k < W.p kp < W.p km -> uncross (k, kp)
        have hright : ∀ hk2 : (k : ℕ) + 2 < m,
            let k2 : Fin m := ⟨(k : ℕ) + 2, hk2⟩
            (W.p kp < W.p k ∧ W.p k < W.p k2) ∨ (W.p k2 < W.p k ∧ W.p k < W.p kp) := by
          intro hk2 k2
          right; refine ⟨?_, hR⟩
          by_contra hge
          push Not at hge
          have hne_k2 : W.p k2 ≠ W.p k := fun h ↦ by
            have := congrArg Fin.val (hp_inj h); dsimp only [k2] at this; omega
          have hgt_k : W.p k < W.p k2 := lt_of_le_of_ne hge hne_k2.symm
          have hne_k2_km : W.p k2 ≠ W.p km := fun h ↦ by
            have := congrArg Fin.val (hp_inj h); dsimp only [k2, km] at this; omega
          rcases lt_or_gt_of_ne hne_k2_km with h1 | h2
          · have hbet := between_lemma hconn hQ hmin W (a := km) (c := k2) hkm1
              (Or.inr ⟨hkm_eq.symm ▸ hgt_k, h1⟩)
            dsimp only [km, k2] at hbet; omega
          · have hbet := between_lemma hconn hQ hmin W (a := kp) (c := km)
              (by dsimp only [kp]; omega) (Or.inl ⟨hRL, h2⟩)
            dsimp only [km, kp] at hbet; omega
        obtain ⟨W', hlt⟩ := uncross_swap hQ hmin W k hk1 (fun _ ↦ Or.inr ⟨hR, hRL⟩)
          hright (Or.inl hk0)
        have := hs_min W'; omega
  -- From `hno_turn`, `W.p` is either strictly increasing or strictly decreasing.
  by_cases hm2 : m ≤ 1
  · refine ⟨m, W, hmin, fun a b hab ↦ ?_⟩
    have := a.isLt; have := b.isLt; omega
  · have hm_ge2 : 2 ≤ m := by omega
    have h01_ne : W.p ⟨0, by omega⟩ ≠ W.p ⟨1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val (hp_inj h); dsimp only at this; omega
    rcases lt_or_gt_of_ne h01_ne with hinc | hdec
    · have hstep : ∀ i (hi : i + 1 < m), W.p ⟨i, by omega⟩ < W.p ⟨i + 1, hi⟩ := by
        intro i hi
        induction i with
        | zero => exact hinc
        | succ k ih =>
          have hprev := ih (by omega)
          have hnt := hno_turn ⟨k + 1, by omega⟩ (Nat.succ_pos k) hi
          rcases hnt with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2
          · exact absurd (lt_trans hprev h2) (lt_irrefl _)
      refine ⟨m, W, hmin, ?_⟩
      intro a b hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
      have haux : ∀ d (i : ℕ) (hi : i + d + 1 < m),
          W.p ⟨i, by omega⟩ < W.p ⟨i + d + 1, hi⟩ := by
        intro d
        induction d with
        | zero => intro i hi; exact hstep i hi
        | succ k ih =>
          intro i hi
          exact (ih i (by omega)).trans (hstep (i + k + 1) (by omega))
      have hb_eq : b = ⟨a.val + d + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hb_eq]
      exact haux d a.val (by omega)
    · have hstep : ∀ i (hi : i + 1 < m), W.p ⟨i + 1, hi⟩ < W.p ⟨i, by omega⟩ := by
        intro i hi
        induction i with
        | zero => exact hdec
        | succ k ih =>
          have hprev := ih (by omega)
          have hnt := hno_turn ⟨k + 1, by omega⟩ (Nat.succ_pos k) hi
          rcases hnt with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact absurd (lt_trans h1 hprev) (lt_irrefl _)
          · exact h1
      let Wrev : WitnessedPartition G t Q m :=
        { P := W.P.rev
          p := fun a ↦ W.p a.rev
          fiber_sub := fun a v hv ↦ W.fiber_sub a.rev v (by
            rw [OrderedCliquePartition.rev_part] at hv
            rw [← hv, Fin.rev_rev]) }
      refine ⟨m, Wrev, hmin, ?_⟩
      intro a b hab
      have hrev_lt : b.rev < a.rev := Fin.rev_lt_rev.mpr hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hrev_lt
      have haux : ∀ d (i : ℕ) (hi : i + d + 1 < m),
          W.p ⟨i + d + 1, hi⟩ < W.p ⟨i, by omega⟩ := by
        intro d
        induction d with
        | zero => intro i hi; exact hstep i hi
        | succ k ih =>
          intro i hi
          exact (hstep (i + k + 1) (by omega)).trans (ih i (by omega))
      have ha_eq : a.rev = ⟨b.rev.val + d + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      change W.p a.rev < W.p b.rev
      rw [ha_eq]
      exact haux d b.rev.val (by omega)

end MonotonePartition

end Papers.arxiv_2301_00387
