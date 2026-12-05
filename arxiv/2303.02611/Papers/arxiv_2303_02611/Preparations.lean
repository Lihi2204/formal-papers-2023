module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Keusch, "A solution to the 1-2-3
   conjecture", arXiv:2303.02611, https://arxiv.org/abs/2303.02611, DOI:
   https://doi.org/10.1016/j.jctb.2024.01.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.StarPartition
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Set.Card

/-!
# Proof Preparations: Alternating Bipartitions, Good R-B-Partitions, and Pair Deletions

Formalizes the structural preparation lemmas and partition definitions from
Ralph Keusch, *A Solution to the 1-2-3 Conjecture* (`arXiv:2303.02611`), Sections 2 and 3,
under standard Lean axioms:

1. **Alternating independent-set spanning bipartitions
   (`exists_isIndepSet_between_connected_alternating`)**: given a shortest `v`-`w`-path `p` in a
   finite connected simple graph `G` and a parity flag `b : Bool`, there exists an independent set
   `R ⊆ V` such that `G.between R Rᶜ` is connected and `p` alternates between `R` and `Rᶜ`
   according to `b`, together with single-vertex specializations
   (`exists_isIndepSet_between_connected_mem`, `exists_isIndepSet_between_connected_notMem`) and
   edge containment (`edges_subset_between_of_alternating`).
2. **Good `R`-`B`-partitions (`IsGoodRBPartition`)**: partitions `V = R ⊔ B` of a finite simple
   graph `G` into an independent set `R` of red vertices and an even-cardinality set `B` of blue
   vertices with `(G.between R B).Connected`, including complement characterizations,
   connectivity/bipartiteness projections, and induced-subgraph characterization on `G.induce W`.
3. **Connectedness-preserving adjacent-pair deletion (`exists_adj_induce_compl_pair_connected`,
   `exists_adj_induce_compl_pair_connected_of_two_le_degree`)**: every finite connected simple
   graph of minimum degree at least `2` admits adjacent vertices `x, y` whose deletion leaves a
   nonempty connected induced subgraph, proved via a maximum-depth leaf of a Trémaux spanning tree.
4. **Concrete `[Nontrivial]` witnesses**: positive and sharpness witnesses on `pathGraph 3`,
   `⊤ : SimpleGraph (Fin 4)`, and `starGraph (none : Option (Fin 3))`.
-/

public section

namespace Papers.arxiv_2303_02611

open SimpleGraph

/-! ### 1. Alternating Independent-Set Spanning Bipartitions (Lemma 2) -/

section AlternatingBipartition

variable {V : Type*}

private lemma not_adj_of_length_eq_dist {G : SimpleGraph V} {v w : V} {p : G.Walk v w}
    (hp : p.length = G.dist v w) {i j : ℕ} (hij : i + 1 < j) (hj : j ≤ p.length) :
    ¬ G.Adj (p.getVert i) (p.getVert j) := by
  intro hadj
  let q : G.Walk v w := (p.take i).append (Walk.cons hadj (p.drop j))
  have hlen : q.length < p.length := by
    simp only [q, Walk.length_append, Walk.length_cons, Walk.take_length, Walk.drop_length]
    rw [min_eq_left (by omega)]
    omega
  have hdist := G.dist_le q
  omega

private lemma isIndepSet_between_extend [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (v : V) (W₀ R₀ : Finset V) (hv : v ∈ W₀) :
    ∀ k : ℕ, ∀ W R : Finset V, (Finset.univ \ W).card = k →
      W₀ ⊆ W → R ⊆ W → (∀ x ∈ W₀, x ∈ R ↔ x ∈ R₀) → G.IsIndepSet (R : Set V) →
      (∀ x ∈ W, (G.between (R : Set V) ((W : Set V) \ (R : Set V))).Reachable v x) →
      ∃ R' : Set V, G.IsIndepSet R' ∧ (G.between R' R'ᶜ).Connected ∧
        (∀ x ∈ W₀, x ∈ R' ↔ x ∈ R₀) := by
  intro k
  induction k with
  | zero =>
    intro W R hk _ _ hagree hind hreach
    have hWuniv : (W : Set V) = Set.univ := by
      ext z
      simp only [Set.mem_univ, iff_true]
      by_contra hz
      have hpos : 0 < (Finset.univ \ W).card :=
        Finset.card_pos.mpr ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩⟩
      omega
    have hcompl : (W : Set V) \ (R : Set V) = (R : Set V)ᶜ := by ext a; simp [hWuniv]
    rw [hcompl] at hreach
    refine ⟨(R : Set V), hind, @Connected.mk _ (G.between (R : Set V) (R : Set V)ᶜ)
      (fun a b ↦ (hreach a (by rw [← Finset.mem_coe, hWuniv]; trivial)).symm.trans
        (hreach b (by rw [← Finset.mem_coe, hWuniv]; trivial))) ⟨v⟩, hagree⟩
  | succ k ih =>
    intro W R hk hW₀W hRW hagree hind hreach
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ W).card)
    have hzW : z ∉ W := (Finset.mem_sdiff.mp hz).2
    obtain ⟨q⟩ := hG v z
    obtain ⟨d, _, hd1, hd2⟩ := q.exists_boundary_dart (W : Set V) (hW₀W hv) hzW
    let x : V := d.fst
    let u : V := d.snd
    have hxW : x ∈ W := hd1
    have huW : u ∉ W := hd2
    have hxu : G.Adj x u := d.adj
    let W' : Finset V := insert u W
    have hcard' : (Finset.univ \ W').card = k := by
      have hu_mem : u ∈ Finset.univ \ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huW⟩
      have hsub : Finset.univ \ W' = (Finset.univ \ W).erase u := by
        ext a; simp [W']
      rw [hsub, Finset.card_erase_of_mem hu_mem, hk, Nat.add_sub_cancel]
    have hW₀W' : W₀ ⊆ W' := hW₀W.trans (Finset.subset_insert u W)
    by_cases hadjR : ∃ y ∈ R, G.Adj u y
    · obtain ⟨y, hyR, huy⟩ := hadjR
      have hle : G.between (R : Set V) ((W : Set V) \ (R : Set V)) ≤
          G.between (R : Set V) ((W' : Set V) \ (R : Set V)) := by
        intro a b hab
        refine ⟨hab.1, ?_⟩
        rcases hab.2 with ⟨haR, hbW, hbR⟩ | ⟨⟨haW, haR⟩, hbR⟩
        · exact Or.inl ⟨haR, Finset.mem_insert_of_mem hbW, hbR⟩
        · exact Or.inr ⟨⟨Finset.mem_insert_of_mem haW, haR⟩, hbR⟩
      have huR : u ∉ R := fun h ↦ huW (hRW h)
      have hreach' : ∀ a ∈ W',
          (G.between (R : Set V) ((W' : Set V) \ (R : Set V))).Reachable v a := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | haW
        · exact ((hreach y (hRW hyR)).mono hle).trans
            (Adj.reachable ⟨huy.symm, Or.inl ⟨hyR, Finset.mem_insert_self u W, huR⟩⟩)
        · exact (hreach a haW).mono hle
      exact ih W' R hcard' hW₀W' (hRW.trans (Finset.subset_insert u W)) hagree hind hreach'
    · push Not at hadjR
      let R' : Finset V := insert u R
      have hagree' : ∀ a ∈ W₀, a ∈ R' ↔ a ∈ R₀ := fun a ha ↦ by
        have hau : a ≠ u := fun h ↦ huW (hW₀W (h ▸ ha))
        simpa [R', hau] using hagree a ha
      have hind' : G.IsIndepSet (R' : Set V) := by
        rw [isIndepSet_iff, Finset.coe_insert, Set.pairwise_insert]
        refine ⟨hind, fun b hb _ ↦ ⟨hadjR b hb, fun hadj ↦ hadjR b hb hadj.symm⟩⟩
      have hle : G.between (R : Set V) ((W : Set V) \ (R : Set V)) ≤
          G.between (R' : Set V) ((W' : Set V) \ (R' : Set V)) := by
        intro a b hab
        refine ⟨hab.1, ?_⟩
        rcases hab.2 with ⟨haR, hbW, hbR⟩ | ⟨⟨haW, haR⟩, hbR⟩
        · have hbu : b ≠ u := fun h ↦ huW (h ▸ hbW)
          exact Or.inl ⟨Finset.mem_insert_of_mem haR, Finset.mem_insert_of_mem hbW,
            by simpa [R', hbu] using hbR⟩
        · have hau : a ≠ u := fun h ↦ huW (h ▸ haW)
          exact Or.inr ⟨⟨Finset.mem_insert_of_mem haW, by simpa [R', hau] using haR⟩,
            Finset.mem_insert_of_mem hbR⟩
      have hx_not_R' : x ∉ R' := by
        have hxu_ne : x ≠ u := hxu.ne
        simpa [R', hxu_ne] using fun h ↦ hadjR x h hxu.symm
      have hreach' : ∀ a ∈ W',
          (G.between (R' : Set V) ((W' : Set V) \ (R' : Set V))).Reachable v a := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | haW
        · exact ((hreach x hxW).mono hle).trans (Adj.reachable
            ⟨hxu, Or.inr ⟨⟨Finset.mem_insert_of_mem hxW, hx_not_R'⟩, Finset.mem_insert_self u R⟩⟩)
        · exact (hreach a haW).mono hle
      exact ih W' R' hcard' hW₀W' (Finset.insert_subset_insert u hRW) hagree' hind' hreach'

/-- Given a shortest `v`-`w`-path `p` in a finite connected simple graph `G` and a parity flag
`b : Bool`, there exists an independent set `R` of `G` such that `G.between R Rᶜ` is connected and
`p` alternates between `R` and `Rᶜ` with `p.getVert i ∈ R ↔ (Even i ↔ b = true)` for all
`i ≤ p.length`. -/
theorem exists_isIndepSet_between_connected_alternating [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {v w : V} (p : G.Walk v w)
    (hp : p.length = G.dist v w) (b : Bool) :
    ∃ R : Set V, G.IsIndepSet R ∧ (G.between R Rᶜ).Connected ∧
      ∀ i ≤ p.length, p.getVert i ∈ R ↔ (Even i ↔ b = true) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hp_path : p.IsPath := p.isPath_of_length_eq_dist hp
  let W₀ : Finset V := p.support.toFinset
  let R₀ : Finset V :=
    ((Finset.range (p.length + 1)).filter fun i ↦ Even i ↔ b = true).image p.getVert
  have hR₀W₀ : R₀ ⊆ W₀ := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (p.getVert_mem_support i)
  have hget_iff : ∀ i ≤ p.length, p.getVert i ∈ R₀ ↔ (Even i ↔ b = true) := fun i hi ↦ by
    constructor
    · intro hmem
      obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hmem
      rw [Finset.mem_filter, Finset.mem_range] at hj
      have hij : j = i := hp_path.getVert_injOn (by simp; omega) (by simp; omega) hjeq
      exact hij ▸ hj.2
    · intro hb
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hb⟩, rfl⟩
  have hind₀ : G.IsIndepSet (R₀ : Set V) := by
    rw [isIndepSet_iff]
    intro x hx y hy hxy hadj
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := hy
    rw [Finset.mem_filter, Finset.mem_range] at hi hj
    wlog hij : i ≤ j generalizing i j
    · exact this j hj i hi hxy.symm hadj.symm (le_of_not_ge hij)
    have hlt : i < j := lt_of_le_of_ne hij fun h ↦ hxy (by rw [h])
    have hij2 : i + 1 < j := by
      by_contra hle
      have hsucc : j = i + 1 := by omega
      have h1 := hi.2
      have h2 := hj.2
      rw [hsucc, Nat.even_add_one] at h2
      cases b <;> simp_all
    exact not_adj_of_length_eq_dist hp hij2 (by omega) hadj
  have hreach₀ : ∀ x ∈ W₀,
      (G.between (R₀ : Set V) ((W₀ : Set V) \ (R₀ : Set V))).Reachable v x := by
    have hget : ∀ n ≤ p.length,
        (G.between (R₀ : Set V) ((W₀ : Set V) \ (R₀ : Set V))).Reachable v (p.getVert n) := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        have hadj : G.Adj (p.getVert n) (p.getVert (n + 1)) := p.adj_getVert_succ (by omega)
        have h1 : p.getVert n ∈ W₀ := List.mem_toFinset.mpr (p.getVert_mem_support n)
        have h2 : p.getVert (n + 1) ∈ W₀ :=
          List.mem_toFinset.mpr (p.getVert_mem_support (n + 1))
        have hnR := hget_iff n (by omega)
        have hn1R := hget_iff (n + 1) hn
        refine (ih (by omega)).trans (Adj.reachable ⟨hadj, ?_⟩)
        by_cases hn_mem : p.getVert n ∈ R₀
        · have hn1_not : p.getVert (n + 1) ∉ R₀ := by
            rw [hn1R, Nat.even_add_one]; rw [hnR] at hn_mem; cases b <;> simp_all
          exact Or.inl ⟨hn_mem, h2, hn1_not⟩
        · have hn1_mem : p.getVert (n + 1) ∈ R₀ := by
            rw [hn1R, Nat.even_add_one]; rw [hnR] at hn_mem; cases b <;> simp_all
          exact Or.inr ⟨⟨h1, hn_mem⟩, hn1_mem⟩
    intro x hx
    rw [List.mem_toFinset, Walk.mem_support_iff_exists_getVert] at hx
    obtain ⟨n, rfl, hn⟩ := hx
    exact hget n hn
  obtain ⟨R, hind, hconn, hagree⟩ := isIndepSet_between_extend hG v W₀ R₀
    (List.mem_toFinset.mpr p.start_mem_support) (Finset.univ \ W₀).card W₀ R₀ rfl
    (Finset.Subset.refl W₀) hR₀W₀ (fun _ _ ↦ Iff.rfl) hind₀ hreach₀
  refine ⟨R, hind, hconn, fun i hi ↦ ?_⟩
  exact (hagree (p.getVert i)
    (List.mem_toFinset.mpr (p.getVert_mem_support i))).trans (hget_iff i hi)

/-- Specialization of `exists_isIndepSet_between_connected_alternating` to a single vertex
required to belong to `R`. -/
theorem exists_isIndepSet_between_connected_mem [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (y : V) :
    ∃ R : Set V, G.IsIndepSet R ∧ (G.between R Rᶜ).Connected ∧ y ∈ R := by
  obtain ⟨R, hind, hconn, halt⟩ :=
    exists_isIndepSet_between_connected_alternating hG (Walk.nil : G.Walk y y) (by simp) true
  exact ⟨R, hind, hconn, (halt 0 (by simp)).mpr (by simp)⟩

/-- Specialization of `exists_isIndepSet_between_connected_alternating` to a single vertex
required to lie outside `R`. -/
theorem exists_isIndepSet_between_connected_notMem [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (y : V) :
    ∃ R : Set V, G.IsIndepSet R ∧ (G.between R Rᶜ).Connected ∧ y ∉ R := by
  obtain ⟨R, hind, hconn, halt⟩ :=
    exists_isIndepSet_between_connected_alternating hG (Walk.nil : G.Walk y y) (by simp) false
  exact ⟨R, hind, hconn, fun hy ↦ by simpa using (halt 0 (by simp)).mp hy⟩

/-- Every edge of a walk alternating between `R` and `Rᶜ` belongs to `G.between R Rᶜ`. -/
theorem edges_subset_between_of_alternating {G : SimpleGraph V} {R : Set V}
    {v w : V} {p : G.Walk v w} {b : Bool}
    (halt : ∀ i ≤ p.length, p.getVert i ∈ R ↔ (Even i ↔ b = true)) :
    ∀ e ∈ p.edges, e ∈ (G.between R Rᶜ).edgeSet := by
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    rw [Walk.mk_mem_edges_iff_exists] at he
    obtain ⟨i, hi, heq⟩ := he
    rw [← heq]
    have hadj : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hi
    have h1 := halt i (by omega)
    have h2 := halt (i + 1) (by omega)
    rw [Nat.even_add_one] at h2
    refine ⟨hadj, ?_⟩
    by_cases hiR : p.getVert i ∈ R
    · refine Or.inl ⟨hiR, fun hmem ↦ ?_⟩
      have h1' : Even i ↔ b = true := h1.mp hiR
      have h2' : ¬Even i ↔ b = true := h2.mp hmem
      simp_all
    · refine Or.inr ⟨hiR, ?_⟩
      have h2' : p.getVert (i + 1) ∈ R ↔ (¬Even i ↔ b = true) := h2
      cases b <;> simp_all

end AlternatingBipartition

/-! ### 2. Good R-B-Partitions (Definition 6) -/

section GoodRBPartition

variable {V : Type*}

/-- A partition `V = R ⊔ B` of a finite simple graph `G` into disjoint vertex subsets `R` (red)
and `B` (blue) is a *good `R`-`B`-partition* if `R` is an independent set of `G`, the spanning
bipartite subgraph `G.between R B` is connected, and `B` has even cardinality. -/
def IsGoodRBPartition (G : SimpleGraph V) [Finite V] (R B : Set V) : Prop :=
  Disjoint R B ∧ R ∪ B = Set.univ ∧ G.IsIndepSet R ∧
    (G.between R B).Connected ∧ Even (Set.toFinite B).toFinset.card

lemma isGoodRBPartition_def (G : SimpleGraph V) [Finite V] (R B : Set V) :
    IsGoodRBPartition G R B =
      (Disjoint R B ∧ R ∪ B = Set.univ ∧ G.IsIndepSet R ∧
        (G.between R B).Connected ∧ Even B.ncard) :=
  propext (by
    rw [IsGoodRBPartition, Set.ncard_eq_toFinset_card B (Set.toFinite B)])

@[grind =]
lemma isGoodRBPartition_iff [Finite V] {G : SimpleGraph V} {R B : Set V} :
    IsGoodRBPartition G R B ↔
      Disjoint R B ∧ R ∪ B = Set.univ ∧ G.IsIndepSet R ∧
        (G.between R B).Connected ∧ Even B.ncard := by
  rw [IsGoodRBPartition, Set.ncard_eq_toFinset_card B (Set.toFinite B)]

theorem IsGoodRBPartition.disjoint [Finite V] {G : SimpleGraph V} {R B : Set V}
    (h : IsGoodRBPartition G R B) : Disjoint R B := h.1

theorem IsGoodRBPartition.union_eq_univ [Finite V] {G : SimpleGraph V} {R B : Set V}
    (h : IsGoodRBPartition G R B) : R ∪ B = Set.univ := h.2.1

theorem IsGoodRBPartition.isIndepSet [Finite V] {G : SimpleGraph V} {R B : Set V}
    (h : IsGoodRBPartition G R B) : G.IsIndepSet R := h.2.2.1

theorem IsGoodRBPartition.between_connected [Finite V] {G : SimpleGraph V} {R B : Set V}
    (h : IsGoodRBPartition G R B) : (G.between R B).Connected := h.2.2.2.1

theorem IsGoodRBPartition.even_ncard [Finite V] {G : SimpleGraph V} {R B : Set V}
    (h : IsGoodRBPartition G R B) : Even B.ncard :=
  (isGoodRBPartition_iff.mp h).2.2.2.2

theorem IsGoodRBPartition.eq_compl_left [Finite V] {G : SimpleGraph V} {R B : Set V}
    (h : IsGoodRBPartition G R B) : B = Rᶜ := by
  ext x
  constructor
  · exact fun hxB hxR ↦ Set.disjoint_left.mp h.disjoint hxR hxB
  · intro hxR
    have hmem : x ∈ R ∪ B := by rw [h.union_eq_univ]; trivial
    exact hmem.resolve_left hxR

theorem IsGoodRBPartition.eq_compl_right [Finite V] {G : SimpleGraph V} {R B : Set V}
    (h : IsGoodRBPartition G R B) : R = Bᶜ := by
  ext x
  constructor
  · exact fun hxR hxB ↦ Set.disjoint_left.mp h.disjoint hxR hxB
  · intro hxB
    have hmem : x ∈ R ∪ B := by rw [h.union_eq_univ]; trivial
    exact hmem.resolve_right hxB

theorem IsGoodRBPartition.connected [Finite V] {G : SimpleGraph V} {R B : Set V}
    (h : IsGoodRBPartition G R B) : G.Connected :=
  h.between_connected.mono between_le

theorem IsGoodRBPartition.isBipartiteWith_between [Finite V] {G : SimpleGraph V} {R B : Set V}
    (h : IsGoodRBPartition G R B) : (G.between R B).IsBipartiteWith B R := by
  rw [between_comm]
  exact between_isBipartiteWith h.disjoint.symm

/-- Constructor for `IsGoodRBPartition G R Rᶜ` from `G.IsIndepSet R`, `(G.between R Rᶜ).Connected`,
and `Even Rᶜ.ncard`. -/
theorem IsGoodRBPartition.of_compl [Finite V] {G : SimpleGraph V} {R : Set V}
    (hind : G.IsIndepSet R) (hconn : (G.between R Rᶜ).Connected) (heven : Even Rᶜ.ncard) :
    IsGoodRBPartition G R Rᶜ :=
  isGoodRBPartition_iff.mpr ⟨disjoint_compl_right, Set.union_compl_self R, hind, hconn, heven⟩

/-- Constructor for `IsGoodRBPartition G R B` when `B = Rᶜ`. -/
theorem IsGoodRBPartition.of_eq_compl [Finite V] {G : SimpleGraph V} {R B : Set V} (hB : B = Rᶜ)
    (hind : G.IsIndepSet R) (hconn : (G.between R B).Connected) (heven : Even B.ncard) :
    IsGoodRBPartition G R B := by
  subst hB
  exact IsGoodRBPartition.of_compl hind hconn heven

/-- Isomorphism between `(G.induce W).between (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B)` and
`(G.between R B).induce W`. -/
def induceBetweenIso (G : SimpleGraph V) (W R B : Set V) :
    (G.induce W).between (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B) ≃g (G.between R B).induce W where
  toEquiv := Equiv.refl W
  map_rel_iff' := by
    intro a b
    simp [between_adj]

/-- Characterization of `IsGoodRBPartition (G.induce W) (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B)`
for subsets `R, B ⊆ W` in terms of ambient sets in `V`. -/
theorem isGoodRBPartition_induce_iff [Finite V] {G : SimpleGraph V} {W R B : Set V}
    (hRW : R ⊆ W) (hBW : B ⊆ W) :
    IsGoodRBPartition (G.induce W) (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B) ↔
      Disjoint R B ∧ R ∪ B = W ∧ G.IsIndepSet R ∧
        ((G.between R B).induce W).Connected ∧ Even B.ncard := by
  have hncard : ((Subtype.val ⁻¹' B : Set W)).ncard = B.ncard := by
    have himg : Subtype.val '' (Subtype.val ⁻¹' B : Set W) = B := by
      rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr hBW]
    conv_rhs => rw [← himg]
    exact (Set.ncard_image_of_injective _ Subtype.val_injective).symm
  have hind_iff : (G.induce W).IsIndepSet (Subtype.val ⁻¹' R) ↔ G.IsIndepSet R := by
    simp only [isIndepSet_iff, Set.Pairwise, Set.mem_preimage, induce_adj]
    constructor
    · intro h x hx y hy hxy
      exact h (x := ⟨x, hRW hx⟩) hx (y := ⟨y, hRW hy⟩) hy (Subtype.coe_ne_coe.mp hxy)
    · intro h x hx y hy hxy
      exact h hx hy (Subtype.coe_ne_coe.mpr hxy)
  have hconn_iff :
      ((G.induce W).between (Subtype.val ⁻¹' R) (Subtype.val ⁻¹' B)).Connected ↔
        ((G.between R B).induce W).Connected :=
    (induceBetweenIso G W R B).connected_iff
  have hunion_iff :
      Disjoint (Subtype.val ⁻¹' R : Set W) (Subtype.val ⁻¹' B) ∧
        (Subtype.val ⁻¹' R : Set W) ∪ (Subtype.val ⁻¹' B) = Set.univ ↔
        Disjoint R B ∧ R ∪ B = W := by
    constructor
    · rintro ⟨hdisj, hunion⟩
      refine ⟨Set.disjoint_left.mpr fun x hxR hxB ↦
        Set.disjoint_left.mp hdisj (show (⟨x, hRW hxR⟩ : W) ∈ Subtype.val ⁻¹' R from hxR) hxB, ?_⟩
      ext x
      constructor
      · rintro (hxR | hxB)
        · exact hRW hxR
        · exact hBW hxB
      · intro hxW
        have hmem : (⟨x, hxW⟩ : W) ∈ (Subtype.val ⁻¹' R : Set W) ∪ (Subtype.val ⁻¹' B) := by
          rw [hunion]; trivial
        exact hmem
    · rintro ⟨hdisj, hunion⟩
      refine ⟨hdisj.preimage Subtype.val, ?_⟩
      ext ⟨x, hxW⟩
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
      rwa [← hunion] at hxW
  rw [isGoodRBPartition_iff, hind_iff, hconn_iff, hncard]
  tauto

/-- Extraction of ambient properties from a good `R`-`B`-partition on `G.induce W` using sets
`R' B' : Set W` mapped into `V` via `Subtype.val '' R'` and `Subtype.val '' B'`. -/
theorem IsGoodRBPartition.induce_image [Finite V] {G : SimpleGraph V} {W : Set V} {R' B' : Set W}
    (h : IsGoodRBPartition (G.induce W) R' B') :
    let R := Subtype.val '' R'
    let B := Subtype.val '' B'
    R ⊆ W ∧ B ⊆ W ∧ Disjoint R B ∧ R ∪ B = W ∧ G.IsIndepSet R ∧
      ((G.between R B).induce W).Connected ∧ Even B.ncard := by
  dsimp only
  have hRW : Subtype.val '' R' ⊆ W := Subtype.coe_image_subset W R'
  have hBW : Subtype.val '' B' ⊆ W := Subtype.coe_image_subset W B'
  have hpreR : Subtype.val ⁻¹' (Subtype.val '' R') = R' :=
    Set.preimage_image_eq R' Subtype.val_injective
  have hpreB : Subtype.val ⁻¹' (Subtype.val '' B') = B' :=
    Set.preimage_image_eq B' Subtype.val_injective
  have hiff := (isGoodRBPartition_induce_iff (G := G) hRW hBW).mp
    (by rwa [hpreR, hpreB])
  exact ⟨hRW, hBW, hiff.1, hiff.2.1, hiff.2.2.1, hiff.2.2.2.1, hiff.2.2.2.2⟩

end GoodRBPartition

/-! ### 3. Connectedness-Preserving Adjacent-Pair Deletion (Lemma 10) -/

section AdjacentPairDeletion

variable {V : Type*}

private lemma exists_two_neighbors_of_two_le_ncard [Finite V] {G : SimpleGraph V} {v : V}
    (hv : 2 ≤ (G.neighborSet v).ncard) :
    ∃ w₁ w₂ : V, w₁ ∈ G.neighborSet v ∧ w₂ ∈ G.neighborSet v ∧ w₁ ≠ w₂ := by
  classical
  let s : Finset V := (Set.toFinite (G.neighborSet v)).toFinset
  have hcard : 1 < s.card := by
    have hnc : (G.neighborSet v).ncard = s.card := by
      rw [← Set.ncard_coe_finset s, Set.Finite.coe_toFinset]
    omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hcard
  rw [Set.Finite.mem_toFinset] at hw₁ hw₂
  exact ⟨w₁, w₂, hw₁, hw₂, hne⟩

private lemma exists_other_neighbor_of_two_le_ncard [Finite V] {G : SimpleGraph V} {v : V}
    (hv : 2 ≤ (G.neighborSet v).ncard) (y : V) :
    ∃ w : V, G.Adj v w ∧ w ≠ y := by
  obtain ⟨w₁, w₂, hw₁, hw₂, hne⟩ := exists_two_neighbors_of_two_le_ncard hv
  by_cases hw₁y : w₁ = y
  · exact ⟨w₂, hw₂, fun h ↦ hne (hw₁y.trans h.symm)⟩
  · exact ⟨w₁, hw₁, hw₁y⟩

/-- Any finite connected simple graph `G` of minimum degree at least `2` admits adjacent vertices
`x, y` such that `G[V \ {x, y}]` is nonempty and connected. -/
theorem exists_adj_induce_compl_pair_connected [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard) :
    ∃ x y : V, G.Adj x y ∧ ({x, y}ᶜ : Set V).Nonempty ∧
      (G.induce ({x, y}ᶜ : Set V)).Connected := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨r⟩ := hG.nonempty
  obtain ⟨T, hTrem⟩ := hG.exists_isTremauxTree r
  let hT : T.IsTree := hTrem.isTree
  obtain ⟨x, _, hxmax⟩ :=
    Finset.univ.exists_max_image (fun v : V ↦ T.vertexLength r v) ⟨r, Finset.mem_univ r⟩
  have hx_no_desc : ∀ z : V, hT.IsAncestor r x z → z = x := fun z hz ↦ by
    by_contra hzx
    have hlt := hT.vertexLength_lt_of_isAncestor_ne hz (Ne.symm hzx)
    have hle := hxmax z (Finset.mem_univ z)
    omega
  have hx_depth : 2 ≤ T.vertexLength r x := by
    obtain ⟨w₁, w₂, hw₁, hw₂, hne⟩ := exists_two_neighbors_of_two_le_ncard (hdeg x)
    have hanc1 : hT.IsAncestor r w₁ x :=
      (hTrem.ancestor_or_ancestor hw₁).resolve_left fun h ↦ hw₁.ne.symm (hx_no_desc w₁ h)
    have hanc2 : hT.IsAncestor r w₂ x :=
      (hTrem.ancestor_or_ancestor hw₂).resolve_left fun h ↦ hw₂.ne.symm (hx_no_desc w₂ h)
    have hsub : ({w₁, w₂, x} : Finset V) ⊆ hT.ancestorFinset r x := fun a ha ↦ by
      rw [hT.mem_ancestorFinset_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | hax
      · exact hanc1
      · exact hanc2
      · exact hax ▸ hT.isAncestor_refl r x
    have hw₁x : w₁ ∉ ({w₂, x} : Finset V) := by simp [hne, hw₁.ne.symm]
    have hcard3 : ({w₁, w₂, x} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem hw₁x, Finset.card_pair hw₂.ne.symm]
    have hanc_card := hT.card_ancestorFinset r x
    have hle := Finset.card_mono hsub
    omega
  have hx_ne : x ≠ r := fun h ↦ by rw [h, vertexLength_self] at hx_depth; omega
  let y : V := hT.treeParent r x
  have hxy : G.Adj x y := (hTrem.le (hT.adj_treeParent hx_ne)).symm
  have hy_depth : T.vertexLength r y + 1 = T.vertexLength r x :=
    hT.vertexLength_treeParent_add_one hx_ne
  have hy_ne : y ≠ r := fun h ↦ by rw [h, vertexLength_self] at hy_depth; omega
  let S : Set V := ({x, y}ᶜ : Set V)
  have hrS : r ∈ S := by simp [S, hx_ne.symm, hy_ne.symm]
  have hcase1 : ∀ (v : V) (hvS : v ∈ S), ¬ hT.IsAncestor r y v →
      (G.induce S).Reachable ⟨r, hrS⟩ ⟨v, hvS⟩ := by
    intro v hvS hnot_anc
    let q : T.Walk r v := hT.uniquePath r v
    have hq_avoid : ∀ z ∈ q.support, z ∈ S := fun z hz hzx ↦ by
      have hmem : z ∈ ({x, y} : Set V) := by simpa [S] using hzx
      rcases hmem with rfl | rfl
      · exact hnot_anc (hT.isAncestor_trans (hT.treeParent_isAncestor hx_ne) hz)
      · exact hnot_anc hz
    let qG : G.Walk r v := q.transfer G fun _ he ↦ edgeSet_mono hTrem.le (q.edges_subset_edgeSet he)
    exact ⟨qG.induce S fun z hz ↦ hq_avoid z (by rwa [Walk.support_transfer] at hz)⟩
  refine ⟨x, y, hxy, ⟨r, hrS⟩, @Connected.mk _ (G.induce S) (fun a b ↦ ?_) ⟨⟨r, hrS⟩⟩⟩
  suffices hreach_r : ∀ v : {u : V // u ∈ S}, (G.induce S).Reachable ⟨r, hrS⟩ v from
    (hreach_r a).symm.trans (hreach_r b)
  rintro ⟨v, hvS⟩
  by_cases hanc : hT.IsAncestor r y v
  · have hvy : v ≠ y := fun h ↦ hvS (by simp [h])
    have hv_lt : T.vertexLength r y < T.vertexLength r v :=
      hT.vertexLength_lt_of_isAncestor_ne hanc hvy.symm
    have hv_eq : T.vertexLength r v = T.vertexLength r x := by
      have := hxmax v (Finset.mem_univ v); omega
    have hv_no_desc : ∀ z : V, hT.IsAncestor r v z → z = v := fun z hz ↦ by
      by_contra hzv
      have hlt := hT.vertexLength_lt_of_isAncestor_ne hz (Ne.symm hzv)
      have hle := hxmax z (Finset.mem_univ z); omega
    obtain ⟨w, hvw, hwy⟩ := exists_other_neighbor_of_two_le_ncard (hdeg v) y
    have hw_anc : hT.IsAncestor r w v :=
      (hTrem.ancestor_or_ancestor hvw).resolve_left fun h ↦ hvw.ne.symm (hv_no_desc w h)
    have hw_lt : T.vertexLength r w < T.vertexLength r v :=
      hT.vertexLength_lt_of_isAncestor_ne hw_anc hvw.ne.symm
    have hwx : w ≠ x := fun h ↦ by rw [h, hv_eq] at hw_lt; omega
    have hwS : w ∈ S := by simp [S, hwx, hwy]
    have hw_not_y : ¬ hT.IsAncestor r y w := fun hyw ↦ by
      have hle := hT.vertexLength_le_of_isAncestor hyw
      have hlt_yw := hT.vertexLength_lt_of_isAncestor_ne hyw hwy.symm
      omega
    exact (hcase1 w hwS hw_not_y).trans
      (Adj.reachable (show (G.induce S).Adj ⟨w, hwS⟩ ⟨v, hvS⟩ from hvw.symm))
  · exact hcase1 v hvS hanc

/-- Degree wrapper for `exists_adj_induce_compl_pair_connected` assuming
`[Fintype V] [DecidableRel G.Adj]` and `∀ v : V, 2 ≤ G.degree v`. -/
theorem exists_adj_induce_compl_pair_connected_of_two_le_degree
    {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (hG : G.Connected)
    (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    ∃ x y : V, G.Adj x y ∧ ({x, y}ᶜ : Set V).Nonempty ∧
      (G.induce ({x, y}ᶜ : Set V)).Connected := by
  refine exists_adj_induce_compl_pair_connected hG fun v ↦ ?_
  rw [← G.coe_neighborFinset v, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
  exact hdeg v

end AdjacentPairDeletion

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `exists_isIndepSet_between_connected_alternating`: on
`pathGraph 3`, the shortest `0`-`2`-path extends to an alternating independent set `R` with
`(pathGraph 3).between R Rᶜ` connected and `0 ∈ R`, `1 ∉ R`, `2 ∈ R`. -/
theorem exists_isIndepSet_between_connected_pathGraph_three :
    ∃ R : Set (Fin 3), (pathGraph 3).IsIndepSet R ∧
      ((pathGraph 3).between R Rᶜ).Connected ∧
      (0 : Fin 3) ∈ R ∧ (1 : Fin 3) ∉ R ∧ (2 : Fin 3) ∈ R := by
  have hconn : (pathGraph 3).Connected := (isTree_pathGraph.mpr (by decide)).connected
  let p : (pathGraph 3).Walk 0 2 :=
    Walk.cons (by decide : (pathGraph 3).Adj 0 1)
      (Walk.cons (by decide : (pathGraph 3).Adj 1 2) Walk.nil)
  have hdist : p.length = (pathGraph 3).dist 0 2 := by
    refine le_antisymm ?_ (dist_le p)
    have hgt : 1 < (pathGraph 3).dist 0 2 :=
      hconn.one_lt_dist_of_ne_of_not_adj (by decide) (by decide)
    have hle : (pathGraph 3).dist 0 2 ≤ p.length := dist_le p
    have hlen : p.length = 2 := rfl
    omega
  obtain ⟨R, hind, hbet, halt⟩ :=
    exists_isIndepSet_between_connected_alternating hconn p hdist true
  exact ⟨R, hind, hbet, (halt 0 (by simp [p])).mpr (by simp),
    fun h ↦ by have := (halt 1 (by simp [p])).mp h; simp at this,
    (halt 2 (by simp [p])).mpr (by simp)⟩

/-- Positive `[Nontrivial]` witness for `IsGoodRBPartition`: on `pathGraph 3`, the partition
`R = {1}`, `B = {0, 2}` is a good `R`-`B`-partition. -/
theorem isGoodRBPartition_pathGraph_three :
    IsGoodRBPartition (pathGraph 3) ({1} : Set (Fin 3)) ({0, 2} : Set (Fin 3)) := by
  refine isGoodRBPartition_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    fin_cases x <;> simp_all
  · ext x
    fin_cases x <;> simp
  · rw [isIndepSet_iff]
    intro x hx y hy hxy
    simp only [Set.mem_singleton_iff] at hx hy
    exact False.elim (hxy (hx.trans hy.symm))
  · have hbet : (pathGraph 3).between ({1} : Set (Fin 3)) ({0, 2} : Set (Fin 3)) = pathGraph 3 := by
      ext x y
      simp only [between_adj, Set.mem_singleton_iff, Set.mem_insert_iff]
      fin_cases x <;> fin_cases y <;> simp [pathGraph_adj]
    rw [hbet]
    exact (isTree_pathGraph.mpr (by decide)).connected
  · rw [Set.ncard_pair (by decide : (0 : Fin 3) ≠ 2)]
    exact ⟨1, rfl⟩

/-- Negative `[Nontrivial]` witness for `IsGoodRBPartition`: on `pathGraph 3`, the reversed
partition `R = {0, 2}`, `B = {1}` fails `IsGoodRBPartition` because `B` has odd cardinality `1`. -/
theorem not_isGoodRBPartition_pathGraph_three_swapped :
    ¬ IsGoodRBPartition (pathGraph 3) ({0, 2} : Set (Fin 3)) ({1} : Set (Fin 3)) := by
  intro h
  have heven := h.even_ncard
  rw [Set.ncard_singleton] at heven
  obtain ⟨k, hk⟩ := heven
  omega

/-- Positive `[Nontrivial]` witness for `exists_adj_induce_compl_pair_connected`: on the complete
graph `⊤` on `Fin 4`, every vertex has degree `3 ≥ 2`, and deleting an adjacent pair leaves a
nonempty connected graph. -/
theorem exists_adj_induce_compl_pair_connected_top_fin4 :
    ∃ x y : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj x y ∧
      ({x, y}ᶜ : Set (Fin 4)).Nonempty ∧
      ((⊤ : SimpleGraph (Fin 4)).induce ({x, y}ᶜ : Set (Fin 4))).Connected :=
  exists_adj_induce_compl_pair_connected_of_two_le_degree
    (connected_top : (⊤ : SimpleGraph (Fin 4)).Connected)
    fun v ↦ by
      rw [← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl,
        Finset.card_singleton]
      decide

/-- Sharpness witness for the minimum-degree-`2` hypothesis in
`exists_adj_induce_compl_pair_connected`: the connected `4`-vertex star
`starGraph (none : Option (Fin 3))` has minimum degree `1 < 2`, and deleting any adjacent pair
leaves a disconnected induced subgraph. -/
theorem not_exists_adj_induce_compl_pair_connected_starGraph_three :
    ¬ ∃ x y : Option (Fin 3), (starGraph (none : Option (Fin 3))).Adj x y ∧
      ({x, y}ᶜ : Set (Option (Fin 3))).Nonempty ∧
      ((starGraph (none : Option (Fin 3))).induce ({x, y}ᶜ : Set (Option (Fin 3)))).Connected := by
  rintro ⟨x, y, hxy, _, hconn⟩
  have hnone : none ∈ ({x, y} : Set (Option (Fin 3))) := by
    rw [starGraph_adj] at hxy; rcases hxy.2 with rfl | rfl <;> simp
  have hother : ∃ j k : Fin 3, j ≠ k ∧
      some j ∉ ({x, y} : Set (Option (Fin 3))) ∧ some k ∉ ({x, y} : Set (Option (Fin 3))) := by
    rcases x with _ | i <;> rcases y with _ | i'
    · exact False.elim (hxy.ne rfl)
    · fin_cases i'
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    · fin_cases i
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    · exfalso; simp at hnone
  obtain ⟨j, k, hjk, hj_not, hk_not⟩ := hother
  obtain ⟨p⟩ := hconn ⟨some j, hj_not⟩ ⟨some k, hk_not⟩
  have hne : (⟨some j, hj_not⟩ : ↥({x, y}ᶜ : Set (Option (Fin 3)))) ≠ ⟨some k, hk_not⟩ :=
    fun h ↦ hjk (Option.some.inj (congrArg Subtype.val h))
  have hadj := p.adj_snd (Walk.not_nil_of_ne hne)
  rw [induce_adj, starGraph_adj] at hadj
  rcases hadj.2 with h1 | h2
  · exact absurd h1 (Option.some_ne_none j)
  · exact absurd (h2.symm ▸ hnone) p.snd.2

end Witnesses

end Papers.arxiv_2303_02611
